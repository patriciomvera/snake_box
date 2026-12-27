import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770966892568) (lf 972878686393663536) (lf 57349)) (node (lf 3422904355) (lf 8412724189696705167388) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 9150611993433217990732) (lf 5033746499) (lf 5033746499)) (node (lf 57181383196708) (lf 134702523875376) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 42333143932933) (lf 1117004865827602439) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816082665643) (lf 8412553066105004310580) (lf 102816082665643) (lf 102816082665643)) (node (lf 50032947060803) (lf 1080983764853407834) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 134705073422430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1080958476085461016) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8043681238323460374586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 8121139304) (lf 8191075021639542636556) (lf 8121139304) (lf 8121139304))) (node (node (lf 119857371906194) (lf 1080987063388209176) (lf 119857371906194) (lf 119857371906194)) (node (lf 1581241) (lf 1116998268758081600) (lf 1581241) (lf 1581241)) (node (lf 136354476007624) (lf 1130494776672829472) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326241) (lf 828750302432985110) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335429) (lf 85770967531548) (lf 108863999836230) (lf 1335429)) (node (lf 11611185315) (lf 810742498040643628) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 16443179076) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918828892453732493) (lf 7114244107) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292645) (lf 7822338320538517733428) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 9150666049822886068324) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789599792) (lf 828750301493461000) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 29139004465157) (lf 1026922976333217816) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174817457) (lf 1080966172667199546) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 1103472078591655956) (lf 1744981) (lf 1744981)) (node (lf 7449862207) (lf 101164465553420) (lf 7449862207) (lf 7449862207))) (node (node (lf 103914654638221) (lf 774704904928591900) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325099) (lf 1008916274136924232) (lf 12819325099) (lf 12819325099)) (node (lf 53332690001951) (lf 137999447556128) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260721) (lf 7010528447911373914144) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 981883683873701940) (lf 130854232637544) (lf 4630618117)) (node (lf 1324114368157466630) (lf 8486421102795223040044) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 927851487757353094) (lf 1026940568519524438) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755017) (lf 1130525565012131902) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 1117015860944044043) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 981883680853770292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 1130496974085505032) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 972852292208853000) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957683957892) (lf 1080973869248479256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 8265042170506912530496) (lf 29140480991253) (lf 29140480991253)) (node (lf 4353854988144777773126) (lf 1103500665894404116) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 1826975) (lf 8855274910680699322396) (lf 1826975) (lf 1826975)) (node (lf 4362592303) (lf 8486529204579442917448) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018337) (lf 134701181108260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 1071957877390688292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 1116994970222805003) (lf 999910174259544138) (lf 1368199)) (node (lf 12416491657) (lf 8486484153190006341676) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 1117019159478976598) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 1103512763877933126) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 918820090991050776) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 9150593965840568942644) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1130522262853320712) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 1117009263874179096) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577454265) (lf 1116998268757917760) (lf 16577454265) (lf 16577454265)) (node (lf 66526426865737) (lf 138001058545686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7453277320681902964756) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954589) (lf 8412670146501176623132) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362469408) (lf 9150539935839179931724) (lf 4362469408) (lf 4362469408)) (node (lf 7181492323) (lf 134701315325990) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 972878685722574886) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548869) (lf 123151744958471) (lf 999895880608383024) (lf 548869)) (node (lf 15235063971) (lf 1026906484061798428) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 981901273039814740) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 1103490772168654896) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000834017446539126980612) (lf 1008922871206674443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266259734699) (lf 8043645206227906461748) (lf 102266259734699) (lf 102266259734699)) (node (lf 99740291233317385788735498) (lf 8855464099248444571744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235950) (lf 5460866824533992112136) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161207443) (lf 98961818288152) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 9150503897146556252218) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 136905708437688) (lf 8191093036038052151308) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 1117018059967332376) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 918844282260521032) (lf 136902151184565) (lf 136902151184565)) (node (lf 6308978770) (lf 134702523744288) (lf 6308978770) (lf 6308978770)) (node (lf 3211559) (lf 738672807629848598) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 864785690750451723) (lf 111063023091786) (lf 1597575)) (node (lf 125906229436579) (lf 9150422824656682041388) (lf 125906229436579) (lf 125906229436579)) (node (lf 47833655337027) (lf 9150593983432754987092) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 16443179088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 1008926169741606919) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8486421107193269551156) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633099788) (lf 1117024657037197418) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507124990128) (lf 8191093033839028895752) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980732527781374738436) (lf 954868679756480536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 9150593969139103825978) (lf 1466419) (lf 1466419)) (node (lf 48384216547348) (lf 1103478675661520916) (lf 48384216547348) (lf 48384216547348)) (node (lf 7382745150) (lf 101164465848332) (lf 7382745150) (lf 7382745150))) (node (node (lf 2214846487) (lf 7822230220953321111580) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 1080973869248593992) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 1130494776941264932) (lf 6376054863) (lf 6376054863)) (node (lf 3244351) (lf 7305766425083811184672) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 1026919677798285323) (lf 999907975236206660) (lf 9463472261)) (node (lf 15503581351) (lf 8043735273822407524396) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177349128326) (lf 1117012562409111638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642313) (lf 138002265882692) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433759) (lf 1080989262411497483) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 98963160743988) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 138001058430984) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 909801896888844296) (lf 2056439) (lf 2056439))) (node (node (lf 10256524826167014998022) (lf 1026932871938015256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 954868679890862144) (lf 3557064724) (lf 3557064724)) (node (lf 48934106603593) (lf 137998642249748) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 8191075026037589147668) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 864776897476165660) (lf 1318945) (lf 1318945)) (node (lf 11732417495893935505438) (lf 1035937872572366920) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332622901280) (lf 1130496976098770982) (lf 53332622901280) (lf 53332622901280)) (node (lf 3244363) (lf 1071946878650187812) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 105560230330379) (lf 130849266532432) (lf 79791760533807327459983364)) (node (lf 96768164659336) (lf 8412724198492798189612) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259970569) (lf 8412724223781565628506) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994217999302828) (lf 134703731245130) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10805715085) (lf 1026906483658555416) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 9150611980239078457396) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 137997836943368) (lf 62127843418185) (lf 62127843418185)) (node (lf 991351) (lf 666609716033650700) (lf 991351) (lf 991351))) (node (node (lf 48930482233353) (lf 126450683002904) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819259543) (lf 9150566950839874437184) (lf 12819259543) (lf 12819259543)) (node (lf 53332287234073) (lf 1130512368188047382) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 909828289731313684) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454621) (lf 9150539909450900865052) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 1035940071327055948) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 1103478677137915946) (lf 15369789635) (lf 15369789635)) (node (lf 3228009) (lf 855775194034716710) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 136347495104523) (lf 972881985465417790) (lf 286731)) (node (lf 8338730055520019054755) (lf 1080949679992946716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 116555346788436) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 138000521101360) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 1035944469373550603) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 7527172400960118521908) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 1080987063388291168) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 630578719991365640) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29138736029715) (lf 98963160465432) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 954865382698156090) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586627) (lf 1103500665357533196) (lf 6107586627) (lf 6107586627)) (node (lf 2056379) (lf 765688907030675468) (lf 2056379) (lf 2056379))) (node (node (lf 1946320908) (lf 131948912394264) (lf 1946320908) (lf 1946320908)) (node (lf 34638576115755) (lf 8043735289215570313288) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070931) (lf 1103490771094913056) (lf 14967070931) (lf 14967070931)) (node (lf 3326247) (lf 101165136936982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 873787397950718084) (lf 1026915279751708683) (lf 122058139484240) (lf 873787397950718084)) (node (lf 12148056197) (lf 864785693569187884) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 9150611997831264501844) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 138003608961118) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647179) (lf 1117012562409111559) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 954862082821095476) (lf 97318390243469) (lf 97318390243469)) (node (lf 15839371466) (lf 1130484879457419272) (lf 15839371466) (lf 15839371466)) (node (lf 974947) (lf 891813890416492552) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 105560230330392) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840787) (lf 1035930175990972474) (lf 3959840787) (lf 3959840787)) (node (lf 134154915848402) (lf 1103486372243030036) (lf 134154915848402) (lf 134154915848402)) (node (lf 3219847) (lf 972854491232108556) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 810733701947621404) (lf 6375596055) (lf 6375596055)) (node (lf 12953559213) (lf 8486484168583169130568) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 1130500274499485732) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 98963160465419) (lf 6979977284) (lf 11074117765)) (node (lf 11879637157) (lf 954857686116761644) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 1080987063388209238) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1130514570432561222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 1080990361923141643) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8412697181293080428596) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 137997836648456) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 1071931485487693832) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044682629126) (lf 1117004865827602456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 954868681233039424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 1130491477466808342) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7305649324896429572116) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 8412616103305648078876) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819325103) (lf 1117002666804592712) (lf 12819325103) (lf 12819325103)) (node (lf 15101313240) (lf 1103486373450989606) (lf 15101313240) (lf 15101313240)) (node (lf 3211601) (lf 828755801064947750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9731907717) (lf 1026930672914726923) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 3837319128084159971396) (lf 9150593986731289870426) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 62129856929839) (lf 138003608223824) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 810742494416699416) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1080962874132480052) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1130484879725854732) (lf 62127843418129) (lf 62127843418129)) (node (lf 974935) (lf 8781316788803793485836) (lf 974935) (lf 974935))) (node (node (lf 14698143901) (lf 1008926169741606936) (lf 14698143901) (lf 14698143901)) (node (lf 1107989974287270054) (lf 9150593972437638709312) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103972048137830297449857048) (lf 1103500666028621846) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227927) (lf 101165002719252) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453079196) (lf 85769021210652) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194305118384) (lf 9150566957436944203852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1035953273856082082) (lf 138000118349866) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3285391) (lf 101166479114282) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 1008892087498440732) (lf 118759604551748) (lf 548899)) (node (lf 55528894275589) (lf 7822230229749414133804) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 4353927054535982596166) (lf 138000521297968) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 112711552966797) (lf 1117009264881107028) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309604) (lf 8412616116499787612212) (lf 26391299309604) (lf 26391299309604)) (node (lf 119860459299010) (lf 8855473108646722584676) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856716849) (lf 828744803935240200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 954865381221548056) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766673) (lf 1008908577555529786) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 8191120057635816423436) (lf 2007229) (lf 2007229))) (node (node (lf 12684894365) (lf 7527046286976412385308) (lf 12684894365) (lf 12684894365)) (node (lf 3959832618) (lf 954873079279550536) (lf 3959832618) (lf 3959832618)) (node (lf 1826911) (lf 137999447359520) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 909809593470238742) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 1116987273641295879) (lf 118759604682840) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 9150485875051465343020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1080980466318524500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1130512370872401982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 8486457135990288580660) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839371404) (lf 1130491476527284232) (lf 15839371404) (lf 15839371404)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 810733704834072708) (lf 109956934729752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1532083) (lf 1116994970223198266) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 1130512368053829652) (lf 52232775721031) (lf 52232775721031)) (node (lf 3285391) (lf 909804097522712588) (lf 3285391) (lf 3285391))) (node (node (lf 12819112095) (lf 8043618171436002656284) (lf 12819112095) (lf 12819112095)) (node (lf 12684992669) (lf 8412724213885960978504) (lf 12684992669) (lf 12684992669)) (node (lf 123160269275294) (lf 1103490771363348516) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162439) (lf 8191120070829955956772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 1116991671687872519) (lf 108858631127110) (lf 319495)) (node (lf 11879637129) (lf 1008900880974135340) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 1080989262411497558) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320782378) (lf 1103503967784779846) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 5435957261) (lf 136347495776267) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 9150566944242804670516) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 1026937269984591896) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 1026926274868330560) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 1130496975025029142) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 8486421093999130017820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 8412670172889455689804) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101264032) (lf 1130514568285077542) (lf 15101264032) (lf 15101264032)) (node (lf 3342673) (lf 101166210383910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 1008918475777507404) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746303624) (lf 9150612001129799385178) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584210991) (lf 138004682096720) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 94563771711512) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446957) (lf 8043645209526441345082) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 1103472078054785036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 6051252709085342334988) (lf 2023655) (lf 2023655))) (node (node (lf 14698143891) (lf 1080983764853276696) (lf 14698143891) (lf 14698143891)) (node (lf 1107989973884518550) (lf 1035933474525855808) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136904298930377) (lf 1103512760656707606) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 999880487445495828) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 8412697168098940895260) (lf 1335331) (lf 1335331)) (node (lf 869298094524989600) (lf 9150593979034708475980) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731139018789) (lf 1130525563669954602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3187075) (lf 909820588586516522) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 98965106622488) (lf 101166881767472) (lf 90117)) (node (lf 11208532131) (lf 1008892085552283676) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 9150621000632472748108) (lf 13624729795) (lf 13624729795)) (node (lf 134156258156770) (lf 138001058758704) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 42334217805837) (lf 1117004866834595916) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 837768493851426868) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1117012562409242714) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 1103512765488545886) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 1116987273641295896) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 8412616119798322495546) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 1103478675124649996) (lf 5839167571) (lf 5839167571)) (node (lf 8121139288) (lf 6272631652368769122316) (lf 8121139288) (lf 8121139288))) (node (node (lf 119859250970780) (lf 1117015860944044056) (lf 119859250970780) (lf 119859250970780)) (node (lf 16711688377) (lf 9150666030031676768320) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1130496975696117792) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7969714098252183502870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 85769020735499) (lf 972886383511928902) (lf 1597573)) (node (lf 12148056227) (lf 9150395803058917769260) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 8486511196778003169364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918828892453707908) (lf 136347495612423) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292621) (lf 8043699249423435006004) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1080990361923174502) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129386946608) (lf 7969714090555602108424) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 46731190509573) (lf 1035930175722176536) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686353) (lf 1116994970223034426) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 1103473178103300116) (lf 48933972369429) (lf 48933972369429)) (node (lf 7919747166) (lf 909828289194442764) (lf 7919747166) (lf 7919747166))) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 12550824107) (lf 1026930672914841672) (lf 12550824107) (lf 12550824107)) (node (lf 6510338127) (lf 1103512761327796256) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 7453250305681208459296) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 1008905281637974068) (lf 1071961172301643838) (lf 2483200005)) (node (lf 1324114368627269638) (lf 918828889097732140) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8486430125394151096454) (lf 1035947767908483158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 134702925938750) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 1035953265466703883) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 1008905279020646452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 1103478674856214536) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 74773770567688) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519248516) (lf 1117002666804314136) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557179428) (lf 9150485886046581620800) (lf 3557179428) (lf 3557179428)) (node (lf 4353854988144777773078) (lf 1103503964429336596) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3211529) (lf 675621314945531924) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 9150422815860589019164) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 1026930673317609544) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 137999715991588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 891802890871013412) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 954868683179196480) (lf 8781650089261079969866) (lf 1630343)) (node (lf 12416589961) (lf 981879283881033772) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 131948912394326) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 1130534361642156102) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 954848888546885656) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 8486529193584326639668) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 1103503963624030216) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007253) (lf 666609715228344332) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 119852807929880) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416508055) (lf 8412697187890150195264) (lf 12416508055) (lf 12416508055)) (node (lf 48933972287513) (lf 1130507970141470742) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326223) (lf 855785094202769428) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 8486457122796149047324) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 981896874993303628) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459523) (lf 137999850209318) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 123151744958475) (lf 999895881279586352) (lf 155655)) (node (lf 11476983971) (lf 9150611967044938924060) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1008922871206690900) (lf 15235375299) (lf 15235375299)) (node (lf 134156258156708) (lf 1130512369932877872) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 81000834017453136196747268) (lf 1026937269984591879) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102266125508770) (lf 8412580087702768582708) (lf 102266125508770) (lf 102266125508770)) (node (lf 113813212455107) (lf 9150612004428334268512) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 6272523563778688778248) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1466515) (lf 1008905279020367896) (lf 1466515) (lf 1466515)) (node (lf 132503030849709) (lf 954865381355978810) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1103490769752735756) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888187405) (lf 126450951569432) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 8855355999663247949896) (lf 16711622837) (lf 16711622837)) (node (lf 6308978762) (lf 138001058627616) (lf 6308978762) (lf 6308978762)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 900814488306286603) (lf 972888582535184458) (lf 1335443)) (node (lf 12148121765) (lf 7527136367765052981292) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 8486529211176512684116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846534) (lf 16845832272) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647185) (lf 1008926172358901850) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 918833287144243252) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336164282380) (lf 1103458883646619656) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507124990128) (lf 828753600028393480) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 105558888153112) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1026922976736215098) (lf 3959857203) (lf 3959857203)) (node (lf 46734747664404) (lf 1130500273425743892) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162371) (lf 1071957875780075532) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 8043591149838238384156) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 1117002666804428872) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 1103475378200330276) (lf 6376054815) (lf 6376054815)) (node (lf 3309887) (lf 855771897110446112) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 1035926879402246196) (lf 108858631045188) (lf 10000343173)) (node (lf 1892519) (lf 8265096202707324796972) (lf 1892519) (lf 1892519)) (node (lf 1646665) (lf 1026943867054456918) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 16442327108) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1695903) (lf 1117018059967332363) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1080962874132316212) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1103486371437723656) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 972852292208951304) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1035940071326973976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 8043735284817523802176) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 1103512760522489876) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 720657311219318804) (lf 3326217) (lf 3326217))) (node (node (lf 35736342749213) (lf 9150449837458353291292) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 8855473093253559795784) (lf 12953575611) (lf 12953575611)) (node (lf 53332622835744) (lf 1130500274633703462) (lf 53332622835744) (lf 53332622835744)) (node (lf 3293515) (lf 891802891542118436) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757737479) (lf 999917871512141912) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 1008900881645305900) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333810761) (lf 8486511200076538052698) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 138002266128458) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 85769020735512) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1035926877456089140) (lf 12819226791) (lf 12819226791)) (node (lf 44535388905489) (lf 1103512759717183496) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495))) (node (node (lf 396334361072549908) (lf 7114244120) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12819161239) (lf 8412724209487914467392) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769369) (lf 1130514567211335702) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277077) (lf 101165002522644) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 981870486714236956) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 112157300277324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1130500274902138922) (lf 15369789603) (lf 15369789603)) (node (lf 3309929) (lf 828759099868315690) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 810733703893778460) (lf 104465953521726) (lf 548875)) (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 1080980466318360660) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293049477) (lf 116557293109332) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 7822320306140008218676) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 1117015860944126048) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1974385) (lf 828743704423596040) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 1080962874132037656) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460909) (lf 8855392020763685584954) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 134699570495500) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 7305676342096147333132) (lf 2056429) (lf 2056429))) (node (node (lf 17594132365324) (lf 136347495776280) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 8265096218100487585864) (lf 34088820293674) (lf 34088820293674)) (node (lf 14967070923) (lf 1103492970118201376) (lf 14967070923) (lf 14967070923)) (node (lf 3162411) (lf 909809593067536406) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 1035922479140667399) (lf 12348883024) (lf 1089541)) (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 1035944469642133588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 16443179112) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385055) (lf 1117012563415990362) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 8043735278220454035508) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758972044) (lf 1103464381204840456) (lf 13758972044) (lf 13758972044)) (node (lf 974931) (lf 101164197216264) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 1116998268757737496) (lf 117108525670533) (lf 117108525670533)) (node (lf 11289668610479358230546) (lf 8855473085556978401338) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1098997070630109332) (lf 1130507970007253012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 8855247889082935050268) (lf 6375858207) (lf 6375858207)) (node (lf 12953559197) (lf 981894677043822664) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 134702523777060) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 765702101170208804) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 1080962874132037639) (lf 118754235842628) (lf 11074183301)) (node (lf 12416508069) (lf 8855392013067104190508) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1117015860944044118) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 134703462613062) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8486484157588052852788) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1103490769484300296) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 5534689831825006821388) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 116554004594712) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 9150539929242110165056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 1103472078725873686) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260685) (lf 7453223277486374420500) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 900805694495195164) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 9150666034429723279432) (lf 12819325087) (lf 12819325087)) (node (lf 123709958062240) (lf 1130507971215212582) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244369) (lf 828759099599880230) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490004101) (lf 109958276907019) (lf 13490004101) (lf 13490004101)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 8486529214475047567450) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211047) (lf 16442523728) (lf 7584211047) (lf 7584211047))) (node (node (lf 792721505079361672) (lf 837764092583575576) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62125695688749) (lf 1116991671688314932) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1103464381473275916) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 675616914483101708) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550643859) (lf 1026940568519524376) (lf 12550643859) (lf 12550643859)) (node (lf 1107989974287270038) (lf 8486529200181396406336) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622493385) (lf 1130525562327777302) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277079) (lf 1071957876316946452) (lf 3277079) (lf 3277079))) (node (node (lf 8265006124671624773776) (lf 1080949679992782876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194305118368) (lf 8412724216084984234060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (node (lf 3309935) (lf 1071957877793341482) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906486007955484) (lf 122058139484228) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 8043591158634331406380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 981901274113589332) (lf 55531042086981) (lf 55531042086981)) (node (lf 4353927054535982596134) (lf 1103512762401538096) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 774704907479523460) (lf 1117009263874179083) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26391299309580) (lf 900818888634728500) (lf 26391299309580) (lf 26391299309580)) (node (lf 119860593516738) (lf 9150621013826612281444) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129454063665) (lf 7969669054559328321544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 102260353220632) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 1026922976333447226) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 765688909446594572) (lf 1941693) (lf 1941693))) (node (node (lf 10537312397) (lf 7822194192156302082076) (lf 10537312397) (lf 10537312397)) (node (lf 105016045559979) (lf 8855392028460266979400) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1103500666699710496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 6272631663363885400096) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 864790093561856052) (lf 1071975470918910040) (lf 4630585349)) (node (lf 1368103) (lf 918828887755554860) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 1117009263874359380) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273498697) (lf 1130514569895690302) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 123154362876000) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 954862084163272756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 891787497708224520) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 1008916274136809496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466531) (lf 9150666026733141884986) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130514567077117972) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443))) (node (node (lf 14966595743) (lf 8264979100320919928860) (lf 14966595743) (lf 14966595743)) (node (lf 7084401006900703232156) (lf 1008916274808094792) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610177917086) (lf 1130514568150859812) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211591) (lf 972878685588357156) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 1116991671687872523) (lf 1071965570347958342) (lf 581639)) (node (lf 12416508041) (lf 1035922479141011500) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 1117018059967332438) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830449360938) (lf 1130525565549002822) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 2214731785) (lf 1117024657037197323) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 8412724202890844700724) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 134699301863432) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 1035944469373550616) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819308723) (lf 1035933474257289280) (lf 12819308723) (lf 12819308723)) (node (lf 53332287332425) (lf 1103478675795738646) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 828755799856988180) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 918820093004709916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584112) (lf 8486457149184428113996) (lf 4362584112) (lf 4362584112)) (node (lf 1859683) (lf 134701315129382) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 891813892429758502) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1080958476085968940) (lf 58827831894059) (lf 58827831894059)) (node (lf 14497161352) (lf 1035947768177016922) (lf 14497161352) (lf 14497161352)) (node (lf 7449960551) (lf 1103503968992739416) (lf 7449960551) (lf 7449960551))) (node (node (lf 3422740499) (lf 1008900880973791256) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 864793390150582330) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298487312) (lf 1103473177566429196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 14698373279) (lf 1117012562409111576) (lf 14698373279) (lf 14698373279)) (node (lf 12953526453) (lf 8855473088855513284672) (lf 12953526453) (lf 12953526453)) (node (lf 123159866671304) (lf 1130534358420930582) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211553) (lf 909808493958610964) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 981870487788011548) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8486529206778466173004) (lf 1597507) (lf 1597507)) (node (lf 57181383442500) (lf 134701583761450) (lf 57181383442500) (lf 57181383442500)) (node (lf 3219847) (lf 8191264189316566958122) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 1071957878195994672) (lf 155653)) (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1117004865827848268) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 1130507971886301232) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 80999653353768227677749252) (lf 981901276059746388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 9150422829054728552500) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99739700883462732043010058) (lf 9150666044325327929434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 1130534363252768862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237139) (lf 900818886352863256) (lf 1237139) (lf 1237139)) (node (lf 11216124835161333678096) (lf 8855337977568157040698) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 1130500272888872972) (lf 6107603027) (lf 6107603027)) (node (lf 8121024600) (lf 738667309266403340) (lf 8121024600) (lf 8121024600))) (node (node (lf 119859250954386) (lf 1035953265466703896) (lf 119859250954386) (lf 119859250954386)) (node (lf 2039993) (lf 7822338331533634011208) (lf 2039993) (lf 2039993)) (node (lf 52232909905995) (lf 1103478676466827296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227941) (lf 720658410730946582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 1116978477548142599) (lf 108864000032838) (lf 1204359)) (node (lf 15369281699) (lf 7084387488397454164012) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115943860034904068) (lf 1008922871877861460) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941351) (lf 134703731900490) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 136348502523990) (lf 139275) (lf 139275)) (node (lf 130304007577771) (lf 8265060178308352278580) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1117019159479009382) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 720650714149552136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 1080966172666970136) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 981886980462428218) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 7919747134) (lf 101164465651724) (lf 7919747134) (lf 7919747134))) (node (node (lf 846764701413179532) (lf 7379508363183486566428) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9224227824150620029098) (lf 1035937872303800392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338079) (lf 1130534359092019232) (lf 6510338079) (lf 6510338079)) (node (lf 3326257) (lf 972878685319921696) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 1026919677798285319) (lf 108857020432452) (lf 4630683653)) (node (lf 1368227) (lf 9150503889449974857772) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 119853881704534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 1130534361105285182) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433735) (lf 125351439925259) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 1026919677798563892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 1130500272620437512) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 891787498379329544) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 981896874993221656) (lf 1237015) (lf 1237015)) (node (lf 3557179412) (lf 918839884214009920) (lf 3557179412) (lf 3557179412)) (node (lf 1777753) (lf 1130525562193559572) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 828750302298767380) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 8043645193033766928412) (lf 14966579351) (lf 14966579351)) (node (lf 4228341807) (lf 8855464086054305038408) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 1103512761596231716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 90165322743844) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 1026926274868150283) (lf 118754235842640) (lf 1122313)) (node (lf 828759099600830600) (lf 8855419034664868462636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745221) (lf 136347495776342) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 138002265931850) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 85767678558232) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1026919678201331764) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 1130525561388253192) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 7305577262904345001996) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233365) (lf 123151745466392) (lf 48930482233365) (lf 48930482233365)) (node (lf 16577405079) (lf 981890278997311552) (lf 16577405079) (lf 16577405079)) (node (lf 66526426865689) (lf 134700241289238) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178773) (lf 101165002424340) (lf 3178773) (lf 3178773))) (node (node (lf 106113677893777) (lf 954848890023739420) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 1008918473160179788) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459491) (lf 1103512761730449446) (lf 7181459491) (lf 7181459491)) (node (lf 3342687) (lf 101166210678822) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286727) (lf 126450682494987) (lf 8781650074967428808752) (lf 286727)) (node (lf 12013887651) (lf 1035913683316555804) (lf 12013887651) (lf 12013887651)) (node (lf 1017928978064261315) (lf 1026937269984608340) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 1026937272333533268) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266259726498) (lf 864790091615698996) (lf 102266259726498) (lf 102266259726498)) (node (lf 120410416455883) (lf 8855473106447699329120) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436039342) (lf 630578719186059272) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1728659) (lf 1026919677798285336) (lf 1728659) (lf 1728659)) (node (lf 12953460911) (lf 8265096210403906191418) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 134699570298892) (lf 5839151171) (lf 5839151171)) (node (lf 136905573990584) (lf 7453232280287582666764) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2147721236) (lf 1080990361923141656) (lf 2147721236) (lf 2147721236)) (node (lf 16711688377) (lf 9150503904843137646664) (lf 16711688377) (lf 16711688377)) (node (lf 6107578442) (lf 1130507970812559392) (lf 6107578442) (lf 6107578442)) (node (lf 3260711) (lf 8191102048734865047574) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1071967774337515594) (lf 1597587)) (node (lf 11611185285) (lf 7822284272944942678060) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 1026937270387376212) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 134704671424600) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253963) (lf 1035947767908483083) (lf 253963) (lf 253963)) (node (lf 103915460059277) (lf 8855355988668131672116) (lf 103915460059277) (lf 103915460059277)) (node (lf 43985633050636) (lf 1130480481410842632) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175186096) (lf 7453250292487068925960) (lf 16175186096) (lf 16175186096))) (node (node (lf 117108525670547) (lf 1008911876090232856) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 8855464078357723643962) (lf 3557187619) (lf 3557187619)) (node (lf 48384216432660) (lf 134702523645972) (lf 48384216432660) (lf 48384216432660)) (node (lf 3187075) (lf 7453340366678639755276) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 8412526031313100505116) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 8265123239698251857992) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 8191327234213792120864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 1035926877187244043) (lf 972888576092618820) (lf 11074084997)) (node (lf 15503515811) (lf 8412670155297269645356) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 1035951066443415638) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004680) (lf 134704670638148) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695919) (lf 126452897759334) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1116991671688151092) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1130507969201946632) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 74773770665992) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 112157300195352) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 8265096213702441074752) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 1130534358286712852) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765))) (node (node (lf 35736342732825) (lf 7822320292945868685340) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 53332220182560) (lf 134702523793446) (lf 53332220182560) (lf 53332220182560)) (node (lf 3342667) (lf 999889283538616356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143286557491204) (lf 1116998268757737483) (lf 1071975465952804952) (lf 9740205143286557491204)) (node (lf 101166882275464) (lf 9150593961442522431532) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852041) (lf 1008926170412744794) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 1080949679992307736) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 8855473082258443518004) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 1130534357481406472) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 8191020978444014092300) (lf 8121147479) (lf 8121147479))) (node (node (lf 396334361072533512) (lf 131948912230424) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16577454247) (lf 8486511185782886891584) (lf 16577454247) (lf 16577454247)) (node (lf 66526426767385) (lf 134700241387542) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 972878684514615316) (lf 3162391) (lf 3162391))) (node (node (lf 864779649745649808) (lf 1008892084881113116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557105825) (lf 1117004865827684428) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 138001058709546) (lf 15504007363) (lf 15504007363)) (node (lf 3342697) (lf 972878685991010346) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 837755296490422283) (lf 111063023042628) (lf 286739)) (node (lf 55528894275619) (lf 9150666010240467468316) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 1117009263874195540) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 1130525564072607792) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112710479093893) (lf 116555346771979) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 900818887292551220) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263389532354) (lf 9150666047623862812768) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856913489) (lf 7969660047360073564168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 1116991671687872536) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 9150539925943575281722) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 137998105378828) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 7453250294686092181516) (lf 2056381) (lf 2056381))) (node (node (lf 10805813397) (lf 1117024657037197336) (lf 10805813397) (lf 10805813397)) (node (lf 4161232946) (lf 8412670170690432434248) (lf 4161232946) (lf 4161232946)) (node (lf 14698569931) (lf 1130514567882424352) (lf 14698569931) (lf 14698569931)) (node (lf 3195179) (lf 82468741349398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 94565113888779) (lf 130854232637520) (lf 872488965)) (node (lf 15369281669) (lf 900814489246040108) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8855473099850629562452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 134706147819630) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 1117012562409111563) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 8265096207105371308084) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131049612) (lf 1130485978969063432) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 972878683709308936) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 918844280247222296) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 9150620990736868098106) (lf 1482931) (lf 1482931)) (node (lf 134154714497172) (lf 134700107071508) (lf 134154714497172) (lf 134154714497172)) (node (lf 3252619) (lf 909804095912099852) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 9150395794262824747036) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 8855419050058031251528) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373598) (lf 1103486373316771876) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260741) (lf 7453250307880231714852) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 1080962875676033076) (lf 130849266532420) (lf 73735)) (node (lf 11208532105) (lf 9150539918246993887276) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 1035953265466703958) (lf 48933703852103) (lf 48933703852103)) (node (lf 60480320979018) (lf 138001997496390) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 2214731789) (lf 131950455947370) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 981883681927544884) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130512367248523272) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 5903624713299868942348) (lf 2056371) (lf 2056371))) (node (node (lf 86871553228934) (lf 981901273039798296) (lf 86871553228934) (lf 86871553228934)) (node (lf 9002839869819446395028) (lf 981890277923536960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 1103473178237517846) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 738671708118220820) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 9150485866255372320796) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144299262110) (lf 8043735291414593568844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313184) (lf 1103490771497566246) (lf 15101313184) (lf 15101313184)) (node (lf 3260753) (lf 8781442903887011250214) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13490069641) (lf 1117002666804314119) (lf 13490069641) (lf 13490069641)) (node (lf 58827026571307) (lf 1035922479409578028) (lf 58827026571307) (lf 58827026571307)) (node (lf 14497161414) (lf 1026940568922259546) (lf 14497161414) (lf 14497161414)) (node (lf 62129856897071) (lf 16845176912) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 918828887084204056) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 9150666023434607001652) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 1103469879031496716) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 7453160222693544607756) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127507) (lf 1035947767908483096) (lf 14698127507) (lf 14698127507)) (node (lf 1107986675349635222) (lf 1026926275271098432) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136904298930389) (lf 134700241584150) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 909808493555908628) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079184) (lf 1116978477548617756) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305052832) (lf 1008918473831350348) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731139264549) (lf 1130514568553513002) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342703) (lf 909820588183814186) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 1026906483658555403) (lf 12348883012) (lf 1106053)) (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150469) (lf 8855419056655101018196) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526599) (lf 1130534360165761072) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095555379332) (lf 123151745466379) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741830492172) (lf 8855337974269622157364) (lf 24741830492172) (lf 24741830492172)) (node (lf 1679437) (lf 1080989262411546724) (lf 1679437) (lf 1679437)) (node (lf 62129789796432) (lf 8191029983444245594120) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 46731190542357) (lf 981886979388424216) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 1035930175722405946) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1103469879568367636) (lf 14698569875) (lf 14698569875)) (node (lf 137455329968316) (lf 8781415867995595816972) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 12684861589) (lf 8412490002516081475612) (lf 12684861589) (lf 12684861589)) (node (lf 12685107379) (lf 9150539933640156676168) (lf 12685107379) (lf 12685107379)) (node (lf 6510338139) (lf 1130525562998865952) (lf 6510338139) (lf 6510338139)) (node (lf 3211569) (lf 7010501426313609642016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 918833289090400308) (lf 122058139566174) (lf 1409392645)) (node (lf 1324083581831888902) (lf 8043699245025388494892) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 127007083520195) (lf 9150666041026793046100) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642343) (lf 134702925742142) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302673) (lf 123152416636939) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 8855392017465150701620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 64877763379250) (lf 909801896486141960) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 954862087519248530) (lf 1026930672914726936) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466515) (lf 900825484362317888) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 134700107169812) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 1071933684510949388) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 8412553052910864777244) (lf 1302679) (lf 1302679)) (node (lf 1564735) (lf 8855446071655795523656) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 134701180911652) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 999900283352629284) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 1035930175722176523) (lf 8781650087062056714310) (lf 1122439)) (node (lf 12416589989) (lf 94565114232876) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 126450951569494) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 134703462809670) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 774704900767711256) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 8486511179185817124916) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 137997836746760) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056518695862450) (lf 6493920523659648335884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 116555346771992) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819308711) (lf 105560230510656) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 7453250299084138692628) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 9150503880653881835548) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362584096) (lf 954875278302806092) (lf 4362584096) (lf 4362584096)) (node (lf 6913040483) (lf 137999850012710) (lf 6913040483) (lf 6913040483)) (node (lf 3227993) (lf 909828290939273254) (lf 3227993) (lf 3227993)))) (node (node (node (lf 614411) (lf 112157300195339) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1116987273641803820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 8855473103149164445786) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 134704670769240) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 1035922479140667416) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 9150449853951027707962) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 1130494775330652172) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 66528440295513) (lf 7010483400919983849484) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698373267) (lf 1026943867054456856) (lf 14698373267) (lf 14698373267)) (node (lf 1515701) (lf 9150620994035402981440) (lf 1515701) (lf 1515701)) (node (lf 136354476007636) (lf 1103472079396962336) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244321) (lf 972858889278717972) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 8855419025868775440412) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1026932872340865100) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442468) (lf 138000118644778) (lf 57181383442468) (lf 57181383442468)) (node (lf 125353386082315) (lf 909820590197129258) (lf 125353386082315) (lf 125353386082315)))))) (node (node (node (node (node (lf 286725) (lf 116557292929048) (lf 8781541988576371720240) (lf 286725)) (node (lf 12013838499) (lf 8486529180390187106332) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 9150666036628746534988) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370084) (lf 134701986119728) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 81000833945388945089052676) (lf 1008922873824018516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95669055742114) (lf 7822284277342989189172) (lf 95669055742114) (lf 95669055742114)) (node (lf 99740291179273090748661770) (lf 1026943867457142880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 134706147213416) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013723795) (lf 954862082686615576) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 9150485882748046737466) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933443) (lf 138001058463756) (lf 5704933443) (lf 5704933443)) (node (lf 136905708437720) (lf 7453223273088327909388) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119859250970770) (lf 1080989262411497496) (lf 119859250970770) (lf 119859250970770)) (node (lf 12953526453) (lf 8265060189303468556360) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 1130500274231050272) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162407) (lf 738672806824542230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 1071965575314260038) (lf 1335431)) (node (lf 125905692565667) (lf 837764095804915756) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139271) (lf 136347495612427) (lf 139271) (lf 139271)) (node (lf 103915460059301) (lf 8412634130898297126964) (lf 103915460059301) (lf 103915460059301)) (node (lf 43985633099844) (lf 9150666050922397696102) (lf 43985633099844) (lf 43985633099844)) (node (lf 16175186156) (lf 7305649318299359805448) (lf 16175186156) (lf 16175186156))) (node (node (lf 83417800140907063963435012) (lf 1116994970222805016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 9150566947541339553850) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216547396) (lf 1130496974890811412) (lf 48384216547396) (lf 48384216547396)) (node (lf 7919616062) (lf 972878683977744396) (lf 7919616062) (lf 7919616062))) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 109958277021768) (lf 12953559227) (lf 12953559227)) (node (lf 6376087639) (lf 1103473179177041956) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 101165808025632) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 1026919680147488820) (lf 972886377069330500) (lf 4630814725)) (node (lf 1433767) (lf 954857684774584364) (lf 1433767) (lf 1433767)) (node (lf 1035941177416278150) (lf 1080983764853276758) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 134703462531140) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695879) (lf 1080989263955099748) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1035926877187522612) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 134702523547656) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 891787499989942280) (lf 2007219) (lf 2007219))) (node (node (lf 47830836387863) (lf 1008918473160097816) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140413874196) (lf 9150503900445091135552) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287348821) (lf 134700107366420) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 7969714097152671875092) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 8412580074508629049372) (lf 14966841503) (lf 14966841503)) (node (lf 4228341791) (lf 9150611991234194735176) (lf 4228341791) (lf 4228341791)) (node (lf 53332622901328) (lf 1130534359360454692) (lf 53332622901328) (lf 53332622901328)) (node (lf 3195211) (lf 999889283538518052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 1035933474257109003) (lf 122052770775120) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 9150566939844758159404) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166948361) (lf 1117024657037197398) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 1130525565817438282) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 1008892084880637976) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 8855464075059188760628) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 134699302060040) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 125351037157400) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819259559) (lf 8855419045659984740416) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769417) (lf 1103490770423824406) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 891813891221798932) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 8855392004271011168284) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 1026932871938097228) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1130534359494672422) (lf 15504023779) (lf 15504023779)) (node (lf 3211625) (lf 1071957877524906022) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 7113736203) (lf 1071953475720249392) (lf 155659)) (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128323) (lf 1035944469373567060) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616135) (lf 134701986218032) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479126669) (lf 1026937269984591883) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9150449850652492824628) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 9150621011627589025888) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 7453115184498247565320) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 1035926877187244056) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8412670162993851039802) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 137998105182220) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411))) (node (node (lf 2147721228) (lf 1117019159478976536) (lf 2147721228) (lf 2147721228)) (node (lf 1531963) (lf 954873077937373256) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 134700912377888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 972878684648833046) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 118759604551760) (lf 1597603)) (node (lf 15369347237) (lf 8043645201829859950636) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 8855464092651374805076) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071983720075411622) (lf 134705074077790) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385035) (lf 119853881704459) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 9150503893848021368884) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1103463281693196296) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175169712) (lf 101164197117960) (lf 16175169712) (lf 16175169712))) (node (node (lf 117110136283283) (lf 1026926274868150296) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 9150611983537613340730) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 138001058529300) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195139) (lf 909804095509397516) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 8486313007608072929308) (lf 4228112407) (lf 4228112407)) (node (lf 12953559221) (lf 8412697192288196706376) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 1103478676735262756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178821) (lf 828753601907441700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 98965107064884) (lf 118753162035268) (lf 10000375941)) (node (lf 15503581351) (lf 8486457131592242069548) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 123152416637014) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860044872) (lf 16442523716) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 927837191354318982) (lf 126450951569419) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 8265123228703135580212) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 134699301765128) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 972852293282758664) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044749778950) (lf 1080976068271767576) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103915996881045) (lf 8412670166292385923136) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 1103469879702585366) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 738671707312914452) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 8265042150715703230492) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 1080973869248757832) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 138001058676774) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178833) (lf 1071946878650482724) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205143287027277830) (lf 109960223178824) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882259080) (lf 8486529189186280128556) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874249) (lf 8855446081551400173658) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211051) (lf 134704670638160) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456905) (lf 1116978477548142616) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9150620987438333214772) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395921) (lf 1103463281961631756) (lf 53331750395921) (lf 53331750395921)) (node (lf 974951) (lf 666609717644263436) (lf 974951) (lf 974951))) (node (node (lf 12550660253) (lf 136347495612440) (lf 12550660253) (lf 12550660253)) (node (lf 855785096216887446) (lf 1008911876761583680) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103972048137830297584074776) (lf 137998776270870) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211543) (lf 999900282278887444) (lf 3211543) (lf 3211543))) (node (node (lf 1008894837821505680) (lf 1026906483659030556) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115288670369) (lf 981896876067078220) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 1130507971483648042) (lf 15504007331) (lf 15504007331)) (node (lf 3244399) (lf 999900283755282474) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 12348686404) (lf 548883)) (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 8265123246295321624660) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 134701986414640) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 1117009263874179079) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 8043681235024925491252) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593524939) (lf 1035953265735155812) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856913457) (lf 666607518621007880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190509587) (lf 918836583665713176) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686381) (lf 981886979388653626) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 765688907835981836) (lf 2007277) (lf 2007277))) (node (node (lf 10805813389) (lf 6641602571436743295004) (lf 10805813389) (lf 10805813389)) (node (lf 4161232938) (lf 8486457146985404858440) (lf 4161232938) (lf 4161232938)) (node (lf 1126021967331868874) (lf 134700912476192) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 8191246163922941165590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 1080958476085461003) (lf 999917876880851032) (lf 1409359877)) (node (lf 125906229436549) (lf 8043681230626878980140) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 138004682702958) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 1026943867054456843) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 8412670159695316156468) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131049612) (lf 1103469878763061256) (lf 129756131049612) (lf 129756131049612)) (node (lf 811091) (lf 101164197412872) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 954873077803057176) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1080966172667363386) (lf 12550840499) (lf 12550840499)) (node (lf 134154915848340) (lf 1103490770289606676) (lf 134154915848340) (lf 134154915848340)) (node (lf 3260675) (lf 8191264172823892541452) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 837755298369716252) (lf 10805829783) (lf 10805829783)) (node (lf 12685058205) (lf 9150566955237920948296) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926708908190) (lf 1130507971080994852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342661) (lf 765702101975515172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 1080962874132037643) (lf 999907975236288582) (lf 188423)) (node (lf 12416589991) (lf 981879282807259180) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 125351439925334) (lf 57729796874311) (lf 57729796874311)) (node (lf 60480320978986) (lf 1103500669249847366) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 3288473613) (lf 131948912394251) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 8855419039062914973748) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1103492968507588616) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 1008922871206674456) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 1008911876090413120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 1130494776001740822) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 8191093040436098662420) (lf 3326221) (lf 3326221))) (node (node (lf 87045020344130017658339344) (lf 8412634117704157593628) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 8265096220299510841420) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 1130512369261789222) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293521) (lf 855785095410728998) (lf 3293521) (lf 3293521)))) (node (node (node (lf 900799099506311300) (lf 1117002667811340360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58826892337187) (lf 8855473077860397006892) (lf 58826892337187) (lf 58826892337187)) (node (lf 13490503816) (lf 8855464095949909688410) (lf 13490503816) (lf 13490503816)) (node (lf 7584211023) (lf 134706147213392) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 954857684640038936) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 7822284280641524072506) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 1130491476795719692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 675616915288408076) (lf 2040055) (lf 2040055))) (node (node (lf 14698373277) (lf 119853881704472) (lf 14698373277) (lf 14698373277)) (node (lf 1107989974287171734) (lf 9150611986836148224064) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136903762026697) (lf 137998776467478) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326231) (lf 81369229721620) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453062800) (lf 8265123215508996046876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194036617376) (lf 8855446073854818779212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531981545509) (lf 138000118448170) (lf 55531981545509) (lf 55531981545509)) (node (lf 3252619) (lf 972870983906525226) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 130854232637508) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8486313016404165951532) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021381) (lf 9150566961834990714964) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 138001461477438) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828891648401540) (lf 126450683002891) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26391299260428) (lf 9150485879449511854132) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535388921925) (lf 1117018059967381604) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796400) (lf 675614717875765256) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 46732801155093) (lf 1008908577555300376) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 102261695627322) (lf 12953460881) (lf 12953460881)) (node (lf 981901281160872082) (lf 1130491477332590612) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986733119) (lf 7453277316283856453644) (lf 7986733119) (lf 7986733119))) (node (node (lf 88521223348365) (lf 8486276978811053899804) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325107) (lf 981894675970048072) (lf 12819325107) (lf 12819325107)) (node (lf 6510338135) (lf 134700912672800) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 954862086109429812) (lf 1071978769453793374) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 8265060173910305767468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486189767) (lf 1008926169741606998) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 138001460625470) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 9150539922645040398388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 1130494775062216712) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 74772159954952) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 1035937872303685656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482805) (lf 8043681241621995257920) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 137998642053140) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 837755299711893532) (lf 1564831) (lf 1564831)) (node (lf 4362592315) (lf 9150593976835685220424) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 1103500666968145956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 101166076461092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 1116994970222804999) (lf 1071965570348154950) (lf 1237127)) (node (lf 11879620745) (lf 1116987273641639980) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 1080990361923141718) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 138001997692998) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 900805692213133336) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1008905279691817012) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 1103500665089097736) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 1080980466318344216) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819308695) (lf 1080969471202082880) (lf 12819308695) (lf 12819308695)) (node (lf 53332287332377) (lf 134702523662358) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260687) (lf 828759098391920660) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910173) (lf 954848888681562140) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738289045536) (lf 8855392030659290234956) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 101166210482214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155085) (lf 1080976068271767563) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9150666019036560490540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081294923) (lf 9150621008329054142554) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 1103512765085892696) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220755) (lf 94565113888792) (lf 1220755) (lf 1220755)) (node (lf 11215908654132681342992) (lf 7527172404258653405242) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461164236816) (lf 1103475376589717516) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 66528373178456) (lf 7453205258689818394636) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 102265185861778) (lf 1035951066443415576) (lf 102265185861778) (lf 102265185861778)) (node (lf 16711622837) (lf 1080969471202246720) (lf 16711622837) (lf 16711622837)) (node (lf 136354006204616) (lf 1103473178908606496) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 8191327227616722354196) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 9150566931048665137180) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8855464088253328293964) (lf 5033730115) (lf 5033730115)) (node (lf 55531914428452) (lf 1130534359763107882) (lf 55531914428452) (lf 55531914428452)) (node (lf 9060565003) (lf 1071950177185366058) (lf 9060565003) (lf 9060565003)))))))
set_option maxRecDepth 524288 in
private def p38792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447c3cd800d00ae016c3968d591ad21e4c864827f0ca235aa8a4c0e501ba33728a0c2eb0e2a1c440df83d506ba451c1fc5127833e445a891c7f90ed9446e0339109817238ae88d87409bcf0c0434c8e2a9b8f0d746f64da58d2e37f2271c71104160a3218cd109224e371c6f381fb00b2138c14787150e261c4418c80a90166069c8918da522a2387415e82e707aa0f5c8b0513fa1860bfa18cd1271b8e379c0fd8059227e0c6427187112282387417082a31bfe01ec168915d22c60f541f3823d0f161fdc8a4875d019e12ec05c516389c644fc1518dff05a201ec02c81c71d0a445405c875d0e6a1e2c895515d89c6450470e91511b4a036c676915d03861b54364826306e94576170871106260f528a0d12709c61c54389871105e20af488cc2e7223144e61658059227202e2893d13f09c60aa41588dff1c3a01ec1649127034e071c0e181b91d0a35ec6d2911500ae038405c875d0e6a1e2c884912b1bcd44968928786a24f44fc27182b11c3a458c67680dd00aa449c6d282a91bfe0b2418c871122820f540f682eb033e379c6a6912b006e1e1c396874100ce38dc0ac835f1af545068939140a28f065c8a55127a24e458c6765127a2ba0bac6f3913f09c60ac470e82a91bfe07fc1649147224d458e1308e36a2c30bfc861823ca2bf1fe43c3515d839244fc27182b10e2a1c441ea915b87020fe289fc1bf09c639b41708711227e0f5288cc28d00561ce2736c7150e261c4416082c505ce446218cc4e30e2a1c4c38880bd017e0f5418c8e6d05820b1488cc205051939b62718711017a02fc1ea83191c3a0f5c060828f0e2a1c3c04880e901ce125c73c8da507f233b4736912306ba015403e8de7059644628acc1b90e221c3c2dd85b1019a07a41ea515789a616ea8aac7f90f71454e3fd875aa2a306e438882e107d60f52271c4e31c6d453e3bc81d8a27344e43b0514d8e220f5406783d70976075c05c911b0ef1452e388870f0305452636a86c900be01841ba44e3a25e37fc8a48d171b4a138c70e835f06ba35ec6f3805703fe0b4412e8263047a371c67687870072036c0ae91078e5a1d040334d178e2206e41f483d489c744bc6ff91070522371c1498d1700a24524388870f1b4a098467684e30312026c05e818289c706fc164807b0e220f541af835d07ae35ec6f3815d09c51ce60df911089c70384891805903ae1de43be877f0e5a1cd439c87590e8a1e8405c806f060a138c73c5149817e44bc6ff910705c238741488dc70526345c028809b05d6379c0ff82c706be35ec1308ced228e065c6d2514780b208f43c3872d0e820374891914702ba0014033514780b205740a4823d228b1dcc3f8878ca27b0524033913b8eda44963fc8740a20f441c0df913d224a44bc6ff83bd1af644ec8a1c6f10e4945066d283e91c6d44fe1f38e36a27744ec07a9110a27b0e0471b513b80ae1c441ea82c705d605446f3877503fe44e611e91378e7a1e3a89ac5df0ca944ce3c780b90e7a1d82898c7110e1e4482897c711225b0b9c1445125a24636940d380ad01521c443878183032a06240cb8d4d1a2e00f4042874f0e621e748918da5034e02cc0548711224a0f541eb83eb05fe3872891c1a70e221c3c0d49122a25707fc11e5125834e1c3c0669125225316ec7425127a20e35ea892c7110e1e06c4891cd7b224304140c3511f85fe447605c879b22371fe43ac51198e1e039417f879b0e5a1d6405c84bd097e398a88bc04f0135445638784cb098e398e73190c91cd9444e3778724a18f08cc86351118e221c3c0c3510f89ae16ea886c6e90e01442e3748724a2130d7471b510786be38da882c71105de1a44881c0cb07a9440638990ff86421aba298c6e30a6143f627985c6a1f701d423b50f9839e172287bc08f097143d63748726a1d31b9487450f385e20f6a878c5510e0543be2818528a1db1bdc384c6df07061c22875c6f3085a1502874c33506a51c2e37b870aa1cf1b7c38450e583aa1722871c209006143860ea83dca1bf074c1ee470b8dbe0e3438547078dbe1c1a192c1e90bb10c461928311019d4376015802d0be1436e36886c3212543661738284a1af0b9414350d58cc612c2289c5050a26434e210801b0f5e1fe439550d18a92433e2818526a19b08141538284a197135c852509988064262864c4d10806126a863c6e5070e0ebc1a850c58602430e3c390c18ff21e6a85fc0bd018216ca85ec3b10e3942ee06080cb03dd11060318440a17301740768076a16f1efc85ac7f10ee542ce1d4833706a142c606380308413081c10486dca15f018c2688440a15b134c24d50ab81da06dc0f650a98d4e1abc17190a789b6033a28fc1030a3d42960dd85b2a14703b40db81eea14303f409d41f78176030c0f941f183ee02f40f8470d8af21c3284fc6df0e1942763fc87cea1370b8c347509989a2124a2dac6e50466182a2d8c5b5019616c284bc237045200c284ac3b90e39424e1d9871ca123120c2c3508f85d20a22846c20b0509422e36986c50cce1c72844c6db0d9a06f40df8372a10f120c2c650858dda420e2ac8702a10304340c0507fa0fe309c2a58c50a0ff15442ae8c12a0fb145c28c8030a0f70be435150798b3641de2858586a0eb41d42a88555168141d659e856716ad41ce5b08b710a9e2d0a838c2f9053141be27484f317f1) (ReplayFast.packedGroup 6 0x1a5c308898d02ba365468b82e71bea46348c547b984c2084c388870f219246743dc9189045645d45998aed16ff0cac1a147b98e1e43248ce8ca322920b3c3dc8697230609e46fe47b980b223444c6918d0cfa33046f98d591bfa46cc0ac845d1b06349c3dc81b91a2e0fa468080bf1b8d1cb639882fb1a0e1fbc00683190e2a1c4c36886c90d5218b43968dbb1b86328c34b8611057a36b48c691888e5b1b4436087130c0a1c545bf872d19460af468a86970cda37f414891889a2b379c1488df31bfa185c64c85f91be1328e388870f05ce0a34017849b01962dee1c083d48e5b07ec02c82cf0e2a1c4c8d08e6b16f608fc8c486970f0e0af439682e70f36468c18080e11b292dfe38790c91cd61a5c3088c990bf239225bdc28f052244bc6fa47319a0e0c643f7800d0e6246c46ab4731801a1fbc17d86c906321c3c3688da9219218d439887130d522dfa398c00d0d921b4438783190fde0bec68a8d071b42015c6d490c90c6a01ec16781ff22561e24398879504fe1c4c3548b7b235e0be472f8617194536a638986d10d923764354862d235e39aa6d0c7111b5236846fa82e7227306fc1ea4da186321c3c36886c9219218d46d09119819a126c01687389b431c3c864871107aa032c0e3849b005e0a346d08dc89b531c443878d6b1ab20b9c14683d5005e3696065849a9a2b341c0068d149b4337cc6fc86170a7e317268ac38122ed2dfe3878dd91bc6432434b8dd70c1e328a39ac0e101ba32e217dc7ef001a0c646d491ad0e6a194468a80e105f60fa46d042fb9a2a36a439a81ff0632194402c807d0fde0b3c389912b0f121cc43ca827f05ee0bec3548b7e9a2b0c6439a8651223246b46d484c900fa1fbc167800d1b4a069c0d49139052636841f487130da21b24354862d16f60be46518611228e34525bdcb790ce62dea89cc1ff00b209fc3ca87310f1244aa6d0c7130da21b24354862d235e36826d2c1ff22711cd688c91ad1b52016418c84c900fa1fbc16791a5225e46646d28d83035202e43ae87350f1646cc66082611bfa36b430881fb047d46ce02c81a901721d7439a878b0eb21cb43a0815d00ce001c6fe8611047d369618c87ef00fa13246d491ad223246948cc8da5225e003438986d10d9206e468b83e9017e07b48a381951a02349c14b8dad04c21aa43168dfd19821a5c30881591319466689791989b4b44bc6d281a92366360a6d2c059059e369488e51b3a25e06fc88880ff1a4e452c0c48059059e451c680803d010a1d343a7872d0e621e1c3ce82430ce60c028d2d119235a36a402c8319099201f43f782cf0e2a1c4c1478e6d234a0af41308dfd19821a5c06e911d034e06a48a38d82a23336a418c8d070fde003438891b3223235628d9c651236145ae8b58300a3631c4c36886c90d5218b46bb91af8d2e184465151ad801a46ae6839176a353012c85c4da9801a36a46e751a7806e019a6d4c319001a1fbc1de8da91b020fa438986d10d921aa43168de30d2e0f745bd4da9863200343f78d07234a37243288d5700ae132403e82cf0e2603840d486a91bc61a5c88e82911b52098465f815d132146963889118a3471b543648d1706e946866ec86171ca1467e3fd874ea23b4474180519d8c2e184472f4ddd81ca37728cdc0510135465e8cb80b8a33303946fb51978eba1cd43c58242a32b01ec02c81ff1c1a09fc3c491938ff61e528c8c1e907f1463e02c8e0ca31b1c448bf8ca2a317376466c8e0d01ba43128c4ca750cde379a8c3c7590ff21d328c2c0490135460e388866f16611ee601a873d00d608fc3a080190e5a1ee421a473f8f8602e439f87628e7b1e1c3c7872d0e7a1d043e0915ca3031d7405c517d81721d643ae872d0e6a1d043de915da2ba01aa8bdc7f70f7938663c787e30f8138360ff823e9a0f070c89847ef9c1a341c8bd87ef198a036c8a04dc7833e07b23f7c00d0632341c8bd917d1c06372c6f581ff1b8e0b6402c87150e261c4436886c904c21aa43168e19057a184411f878b0e6a1fbc708869514ee1a048bfc279166545ee70681b91b0e038c70851778daa1b241ba4e0d837e341c0068dcb063245ec7069176a2fb1c44173828905520f541c08266a2f71c4403d8deb22220b9c8bcc02b051945de6e382d900b202e43ae87350f160164388823d225607e46f5915985ce0a32706ce0d2283451c6c34e0d835244c46ae4d07801a0c646838e109b8f1c3c26484cd1c1a43247054d079b9639b48978deb03fe0b6402c823d0f161cd43ae8d0500f2036426180b9034e44c40d38d5d035206c48a58d8722b23852006c3190e220bac8a08e6d1b8e00340d383d50702092c7018d0705261c4c3558de722eb1a6434b8e749bcf29dc33d8a7a801b0c646e391411cda44bc17580610e22379c0dc8d1707aa0dac7018d0707ae1c3c00684bb0986133c06781eb0b6e39c26f3c2eb0e2a1c441ae83f907aa0dac0e38e0305aa01ec683829301ae38c46b084cf00ae02e43ac872d0f36379a006c07b0526035c0065173a192396a6e3d1411cda44bc6e351718ee205228b7c067000a05228b0d1610171389e3288e26a2db021417f874f22d71fec3ce5169a2ca02e28b1d1630171459e3fb877096f72dfc33d8b7aa2cb1dc43fb875ca2c71d7c85a8148a2c31d8418187a38e7a1e8a8aec00908690036167870f05fe)) (q (ReplayFast.packedGroup 6 0x1fe43fb87790ee2466c1ec8e3104ae385272dc1c10e1e457473390c91cb612fc738515d8196032426284c91cb63a146c3c6270d2133f601a803719fa39ac6924d7780aa00ec234806896671c3c5994d6385b637fa598c2571b0d1ef61ec830484771e1c0e08d73233a06fc6b1823b1aae43046ac82d3036a354406d81a700aa01ec05c875d0fee1ef43ac87f90e822cc406580c900aa1a44313860d1ad235dc22e915ca34b170c27e513d80aa45bc3f1878f047a0054003913ca2df01543a4877522dd4686267911484771e1c0df86d50d9208ec1bc519b834e0154387871102ba05240eb80f52335441e8838758a33b1c3c26384cb1ad643246b4519b831206128a9c01b0172454c39747998fc61e628ccc1c306e1463607e9188a3170b8c348518980be07140aa47b38fee1eca3e1c7ad0f85461e8c380b8a30b1d6c05c509d817213f484e8758a3070b8c3534e2b82b238aa8bbcd1703ad45ae02a80d322d545d60ac8d2ea2d7021403491318e8a1d42897c50b0b361622893c711037e446617083d484fb01ec13e5105877e0f6a860c7111b61392602a80db0352075c0a48df1a2ce1df268dc7150e1e1c440c1911101fe069403f87871be2346c715c1631aa1387e3ec87ad0ead380e3cc87e30ea936de07582b1233536c610582e5051935866b0811b023e27926b0c95d024a23aa5bcc79900361f8c39d4b318e4235ea3f7c4590f2b02e471580688ec31d8405c47938f0e358a302c7871ac1138e195834484e71c3c38882730c0a1fbc3c38b311c0a358c02b87931b1a03840d487950192032c0e08e4116f237bc14684e3005e374c24d82cb1c7601f4263911d0d261a346d84b7981c201ec1648b791c8a1a3434886930c1a44748ca84cb1ba6189c71c4b79899e2de23cac7871662358c3c98d8d0352015c70287150e1e1c440c38183005600b407f81a51b6e37bc3ca8e031c8a2de425d84c9093638ea5bcc2c900f603845bc4e039b1a358c5bd84db09b238fc72085d51c72170c29f8c4e96f71c4c6f347959c0a37bc164807b01c21c3c066849b1c762dec1768dd3232a07fc306827f0d0e1e54349916a96f738146f782c900f603845bd8e449b6f1e1c6b181a901c2015c387871106620a3404c80cd058e0ba424b8e451c7601f45bdc4c916f32dec88e4793966238143878711036a061c0c19147005603fc0c48d091a6601e406b803d010a1d3c3a687fb0ff21e743c98b79051a0b1c17483011b6339145bdc6991c7d2de668480791c0a37bc164827f03fe07f46e98db704a6387a598c7870e2a1b54364871306f20dcc12384e304a60e0415e8a2696571e4c86082fe94f70cac1cc4a278e22289c1df8a3094eb0e041f847ef8fde181613986d50d921c445418e5f0f0e06fc5bd83d506ea0c4c190824b14f61a247248a7484e71b54364871104e618145958e5f0f0e06fc5bd83d506ea0c841258b3716621a247244b2b9506181257dc25106e12a0e36a86c90f0e0dcc3c386d50d92095c1bc460584e61b0436a86d10d921c4c38887ef0f0e1d9c57d837906fa094c5418db10c0a085c5954afb8ece1c445bc838115f52de6389871105f21abc59b47ef9cbe06fc6e18b7b1c051e36378859f0e4d0cc6388828b051200ac064911084e709cc3c383bd0daa1b241df83310ece1dce12983788ecf1e1c36a86c906e50cc63c386d50d920dcc3c386c10daa1b44364871306f20e041c2824b170218145bc86e916ea18e43804273872a0e5c198832b04e61d9a3b6cdfd07f11d9e3b387ef051e33343c38d632232342407391851cd6065c6998d8d02ae1e1c6b180e7230a065c6c681a91cd634cc02b81490eda1dcc3fc87f10eca1e34882912b0086374c12a8db6a2330a541498db704be38123b3c70f0e221fbc3c38d63223236340da8187228e03fc6848d3301a605643b351198f0e358c06d815d0ecd1e1e0de91308ecf440402a828f00ce1d043a187f90ff61e1c3b3912b1ba644146848295052636dc1288e04a20b1c3c3888e6b1a66049c0c48183030a02f400f809a9cd71c3c3888e6aa2031c3c3888035006e34246998e6b81fe066c0c247ef9cbe1c543878711037e1ce40c18dc316f60f543f7807f034a45447014e5f85de0b8417d47ef837e44c439c87150d821b5436487ef06420c341f3835306ea092c578868915d6392633983188fdf06fc38a87ef1a0a0bbc8a38b7b07f137f607491269be305740ac8d1f228e33c26ebc4ed090639926e1cdc31bae46aa6f3c6af0d19378e36886c90c621a426eec2c9059637226ebc2f105f60bbc6eb824b22021a226ebc24b22092cce26584c71665371e07391848e7303fc39c4dc39b760bbc0df8b7b8e222dea6ddc2f105f536566ca81a91ad536b60d38d83035244c46ac4da98e1e37d48648df29b431fdc3c54d8181ba035c6564d178efa1d163fb87449a2b1c3c66c90c919a9341e02c91a6994705740eb4b339bb243246eb47b980ae02e48b281508e5b1c3c59942fb801a0c6438786d10d921fbc68382fb0e5a37646ab8ddd219218d46eb9177194637243dc8d812232345a599c53f0b76377a3dcc07b099a015c167871303521aa46f186970c1e463488e472d9a0e003436a86c90e5a0dd2398c0e501711cb602c873105f6341c18c87ef059e003438986d10d921cb413086a90c5a1ee46b58cd91cd6) (q (ReplayFast.packedGroup 6 0x1e1c396805507aa468c14683d71a36360c03d80b90eb21d743fc87f70ef21dc40eb81491aa11e3e396823b0daa1b2438882e107aa0f9c3c383748e5b08ec02a870f0e222a0c3968e050f261e1c0c38e51005600b407a80ff0f1e38ec864849b093238e406684bb09aa134c24e9179051a466c7228e4100f606c467e80b88f1f1cb43c9870f0e2208ec0c380ff1a6605645418e51220209cc03e878f1ba643046f78df70ca239143f791a70362390426d91c28fdf12ec2628d871c711e3e03e872d0f261c3c388823b030e03fc6998159229606245418e512202341c3a187fb0e9e1e3c0d48d8d1c7e451c68484a1010d1e3e541872d1c0a1e4c38787110476061c07f8d3302b2394468387410ff21d64165807d00aa02e425d84c723b91cb6541823b0e1e1cb48f390c11bee2ccc3c7870f08fa08ec38887ef1cc6061c016849b09a61c8472a47ef8e1e08ec02a87110f0e061c728802d01ea03fc24d84990976134c24e8e1d0fde33f405c807b00f235646fc8d01228e227267ec0550eb21d743fc87f70f9e1dc467e8d6f1a7e39c267ec45916f71a6427c47ef80aa37fc6bd8d4d1cf201ec01b81590fdd2cce26a91c28f1f455c8f0472d84e61cb48f390c10f0e47bc39691e721821c3c388823b030e03fc5418e510f0e358c02a878f1ad634ec6fa803702b201ec88380b9097646842dd8e668f1f1cb48f390c10e1e1c4411d818701fe2a0c72887871ac6015403e878f017212ec26384c922511e3e13990c10f1e01543ac87f90e822ccc32891e91a4d2cce3ac87f90e8201548f48d4c8f2b0f640eb478fa3da35ea396ca830f2a470c3ca8e5b0f2a08ec38785bb15061e543c3823b1ca21c3c388818701fe2dec17491c100aa1cb46e48cfd1aae34946ef807b02b22ccc88d472d95061e543968787047639443878711030e009407f8b7b05d200b48e08dd91a72112473a81ff00f6015430691ab1c1a131c3c78d731a8a1f8c0ac916e9a7335a47328d389bb3349c7328d588b0b161435e472d8f2a2a0c8e187950f0e396c5418e510e1e1c4411d818701fe47046f182e90e5a376473acd6b1a7639960ac913c9cb708ec38785bb23c1394611d80db01ba45048d8472d898a01f48e0870f0e2208ec0c380ff01ea1e1c02a80b90eb21d743fc87f70e821dc43c58e51236e355c692872d22e5394638787110476061c07f87871a4e35648ef8dc89bc7109c6f14795950608ec02a870f0e22033425d84db09b2343c8f08787030e00ac07f828d1bee1e547288d691a7201f401b815922351e565418711019a1c3c11d818700560a346fb80ff0f0e136c8f091db0c1a1e526fbd19d1cb637aa3cac7951cea37dc7328e1100f645728edc71323b5477e0ac8d069b331c5438787111b31360e6ac8e491b051e5622c80df0976033402a91df23c635ac69d807b006e05643ca51ef835e35ec6b591ed8ca235628f5c59f1885479e36a86c90f0e0de26ccd14b030e009407f91e7019d343e11d80db01a6037c6cc91471a1d34fe29f91731a7d47a601b815900cd479e07580f1034947968aa8740a2f308ec387871122f237ba8f1c23b0e1e1c446fa9179a2f2061a8f0c1af03661e1c6b951df80aa01f439f91b2a3bb16ec7204e558e1e39528dfc4bb237d382e70584d91bcd387670e87211c29470e38991c29b9737741688dcaa3b71abc3444df19be20772244c401091147662cf8c44a3af0b4489547c78ff61f1a8eac2dd019d474e2cf84fca3a3015405c87590ff21d0403580071c55473e18e80cea39b03c40f751cb87de07b28b2c0b922ca052a6f3c71305de379a8e4c70f0935471e03082df019d471623184f69b0f0bb46c351ab80aa46aa8e1c2ed1bcd470616682d71b9546fe38991bd85d2379a8ddc4db0b7546b68d6849a9c8b0c6472251b9806a02228dbc0552255457606e84c522b946ce25e8055080246ca8dac0552367116421a51b181ba034c68251af8f9e13e28d6c029019d46ae3068e2a8ec71d8c05c519b9ac6466a731c70f1cc5466e6f782d51c8945f605c87590ff21d04035517382b2052a244c6510911358e1698d62a2e3170c84e51698e8a1f4a8aec45d226701548be4e4982ba392288ac7590171396e8ce82cd1bdd39568b98e669c5744cc11f4cf780aa33da6f9c2d7227936a63a2879e9b17036c037c05500dd33de01c80669663057406d82cb227908ee36a86c90f0e06fc1bc823b036a070406580c92182396c44e8b31099e130426591150d22189c72a489d80f601f46c18da90a7e17546fb85c311392cc672d90c1047606d40e081bf034e01545988def1b06036c0ae8d8b01721d7467b87f7000a45c26c5d0c11b06032c064871105b637fc34886270baa37dc6f985c30a7e0f1458c4cf7847606d48608d8302ba036c8834b31847606d40df8787034e0154387871122ba45a4715815d1b16363467b8d1f05a600d407f80b9030a1d640c487f90e9a02141498b30a2d3457411d81bf034e01548cd8005220205241699168a34f015488d519d85a60b24702519b9cb608ec13981b5038206fc0d380cb01920154388915d220e02e416982d504f6363472286910c4e175471f8e390b8614fc58c510780aa441a67bccf71cd6347a8aec1b501b6037c6cc4e5ba18208ec0da81c1037e069c02a8e411b3a37e406d807b05a6396c05c87590eba) (ReplayFast.packedGroup 6 0x7626c1c6df0e39360616586110d2e431411f4d7b8a7e05426b9c7eb229d35be3f591ae9ad700ac11c4d698256088c0184d638a4a04a26aece0301092896306844885730ae45124d59841208e26abc74500d535463a0915f047935363098d15231d35161fe84349a7f0bbc15fc4d9019d0aee15f871b057534ee3e784f6856f014407482b71a73068404d4d338056041c1a982389a57198c86d86029a4f1d14033421b84361e143cb4d258596343e06b803f052e343a68fc0fd02a9346e3cb8da11a110dde6d0823c86df0dbc36783769a2b386421a465380b2194a595c2c91655343e03c916c8fdf01e43f7471f80f21c7a289c0591c55144628885128e7b016c39e4cc981be4712598c4c123491ef616687bc891301f424447fb80f245aa3fcd07520e51fde0d48cc88477033411d47f583522cc23f9c4bf23691fc603c91b88fdb0b448ca470d8dbe1c32035c05500d5019e02a806680db0154036406980aa01a211ec0590479022603c8088811701e4045427f80f609fa21ac05b0869021603c8084890f01f4243443380b610ca21cc05b087110de02d843684830164120424380b2090a0a8c05702a1052e02b814a829b015c0a6414f80ae053a0a4c0570291121603e8484810f01e404347338fee1cca3f4c7f70fd11f763fb87dc8f0b1fdc3c247698fee1da23f5c7f922291cae3fc872a8f8b1fe43e247ad8f5a1fd23f2c7ad0fd91f8e3d687e48fb31eb43ec47b78f5a1eda3f0c7e30fe51f7e3f187ea86671fc419947b18fe21f823d3c7f10fbd1dfe3f8877e8e5f1fec39747838ff61ec239dc7fb0f050cce3d3833280371cec00d47378e6e006a399c73300351cbe397801a8e571cac00d4a8381b601545414d0980b2475a1aac6e506a90d5e37283568b2f1c3c2cb444380c6110a03bc05d00ed055602f81548c071b84301460b8dc2182a303c6e10c0d182637086088a6f1b8c29b45338dc614ca29ac6e30a690d4e372835286b31b941ac43518dca0d421d2c711074911160318444888f018c223400d801a3452683c6f50e0d341637290b29a03100c8574ced801a33b2672c00d19c933860068ce099bb003466e4cd9801a336266ac00d19a933460068cd0998b00346624cc1801a330265fc00d197d32e60068cb8996b003465a4cad801a32b2666c00d199933a60068ce896572cac13f4cfd8cc61c72658c16903b12a0e8bb8066944f0ec415e4a25856e1c723e6c66705791eae16680e107b20bfa3d4c6670961112603184488f1706ec2dd47678b9e06ec2dc475fa17616e23adc7e30f551d3e3c587f70f511cc63d687cc8ca744ac13c913e81731d9c54180b9001a336412d91e681731e1c36a86c90172161612d837881731e1c00687150daa1b246668cc50b0a0b341fa80b921820de22c2c07d036a452c0ca8189228e1e1c0068cc5196a36046568cb1059a015c0d7803d0b0a02143a787fb0eb61cc466e4585801a0a3c1498331198102e603e8787001a331439a8cb51972015c0d783d90b0a32c407b81570172070467284c722c502e60068787196a015c03e870f229606240eb877f0fe21d7c05c84bb098e16ec6724585801a330466287150e1e1c4c3888e6b01fe32b416091110526289c51781c1144a194c2c28ce4999303dc0ab814896670034664491d80ae01646ab4917836e033a479c44b09f9227626b86348fdf0a5c06b911e8f2717e464c423f80b208fa11dc4d90da21b2438986af04751e3e1ec911e8ee31d7c05c4731897a1cc23aec059232d1d6628590908e3f461c04445858e3e0e442c2472d861a033a302c30f019d08ee3188688801b1c4411d872d0eba0bac1ea83d7001a18148a8875909a63662302c00d0eba1dc4396400d8e5a370c3ae872d0f1e003411d82eb00c2452c38883d50e2a0d741fc81e5019e136c1b586051aba06c470a478f8e5a1d7411d871105d60dac1ea83d7218245446cc87930eb2136c18c475d8f1e1cb43ae82fa8ed71fc43b547938c0a09cc6d686511b291d76396823b0f0e1c3c38882ef07aa468c1eb91bb0eb31c3c388823b030e03d48a581890f0e18143ac8e49036236723accd51035a35ca302c72d0c0a343c3ac875d0ee32ccc006475d8e5a1814687875904761c44175836b07aa0f5c860870f22a2452c0c387ef1b32062407a84d51b060b5418c46059a1e1cb43c9823b0e220bac1b5835d07aa430438a860522961ce40c4875d001a0fe48a387711b8602bc39682731a5637ac6828e0b1c2200dc0ac827508b245aa3b8cd5d059235623aec70f0e2208ec0c380f522960624396873907aa0f5c139871522a2366468d8d83034a0b5413d82750632247447984db01320c6c2ea8917124a375c48f46058e5a1e4c11d871105d60d741ea806100aa1c54387914b030e1ce407a87ef07f2079406784bb0c0a02e403d807d23c51816396835d00aa1d743fb87710c0a45d40a446058e5a0d7430247ef8e1e1c4411d818701ea452c0c4872d0e720bac1b583d507ae4304030805522a2366468d8d83018212ec03d914d0172347c01b91068f271cb436a86c90eb21e1c728912707ce0dd23acc72d04761c3c36a86c90e221d6416383d507ae1e1c8a5818723460dd40c4802b01ea0f9c1468dcb1b051d663c7872d05f61d6425d872d0f1e379a3acc72d1cbe1c3c388823b030e03d4015914b0312)))) (q (q (ReplayFast.packedGroup 6 0x61a340c4870d021f843e552bf81364af61d6871ca57703a40cb809aa573102c36e52b78b26426295ac7ad0d014ace0298608a56307ac2ea52afa2964502956c4d508161252955c38107e54aa60aa8378a4030e9c900480788fa1952401c803100e23a408f89e0900f046c0928958900724344d6811d156d20064008807024a200a953d2a71026047c40b52a7823a046c41f405f80be033a952c08303254a8e38883a70e394a86321910ca53f15dc298529d88324a6e2ef85faa533105c32385faa52f190c94ac5fd0d621c02949d2890d6e1952948c31905de1a22947c6e90dfd4a362f38602a3ef47dc1a2528b8cde44d2944c59d0b0d4a1e33692858bc21952941c3b90cce0264160528184560aea93fce1d00d549f62b38702a4f73fc47948293200549e608e92649f2b0a5c7874ef789d21a72779cf951dee127c7794f958942128c7ca52778dea439a93ac40122a549ce27685c6a4e3106c2fd526f8cba1c72936c21716fd1206335872488ff11fc2409152a4d7177c2fe52698aba476a933c4830ca94996281854d0a51498e2ef827924c3120c32d525f823e14a292ec50b210d496e2cc8588a4b300d4895c4c52255473e37291cea4af0cac1ca52558b3a1622898c03500d244c43f8489187622242929c5050a5135de6bb9251a2760522927c67b2225493613c8392841b083410786dca49701ec1648760a49301f426387eaa48f03ac151809ea48b06fc1d0817ea48703c4920c1b9019d48fe07881bb019d48f616e82a1247708141425239809a01da91bc6470c862f2a5e2c63d0c8218e45e252358bbe17fa919c4a1093e3b8a918c2f907b548be0748ee8a24f12fc22c9127086d48b6148827ca457014c09f5229a2d213e2913d1310109358e0228d62a44b0b9c067522381ba019a8b2c05722c9488614981ff04f9487e0fe829504f948762f6921b8df21b7290cc0c1017e1a3290bc09105814856266860f0869484e34c8304a3ff13448ff5211866a0edc1a9520f87424362906c0830959482e32b9209877a481e13883a4a40b0ad4901c0eb013d48061e5918786720e92469c0990349234624f85c69173140c2a38528913f17742fe489186260fe2426c22b06a1207e37b90e6828703fc0bf413d8286007c09e480d8cde1c921cbc84d103e01e40c781c9072e23442ec88b8872f01e4426881f031e06441cb880d11710e5e426881f072e234c2ba889f11212346426881f00f220340c7484d872e234c42688cf8dee1c1a456c6d70c05213642688ad00fa233c8f188b8919f0e5c469884d115a01f42ba918691870e341f890e7077a1b9c392485d8a2a14c2426c8c300f60edc1d6884d14f62172461c70f072e234c36f88cf11a2230c38e480d839e20328ffc403088547f632e86aea36f1b4438e489f823a20321cbc397113e22448ef8545236e14ca8fdc59d0b9147e628a8532913f1ba444f8702a3ef1ae42fd51f58a2a14d28d3c07900f6469a8f9c3210d5147c637491ae913f152c44f51cf875e1c728e0c33506a90e5e1cb88ad021e01f403c91510b1a064444886bb239e207a1cbd1c11172043c03c8191103e0e5c0bb885c919f01f403d88cea3df15142e851ed8c861c028f4c54b0a51233e46788678cde19621cbc07b07320e5c19583bd077e2134433837b076e479e0f483f2a38347048ef51e58e361a9a8f1c59d0b1546de03e85010a2a46da8efc6e90e05477619083f8a3b714a43598702a3af07542e651cf826a0d1442651cb826614d28e2c5eb0bd200c28e0c551113d46ee28a8596a3730c2c8e751b78b1a22b28dac6ed0e0546c60f381e1019d46be2a28702a35707242ea51a785f20a6a8d2c1250321468e2a58702a34308cc1a8519d8cd619628cdc5730a61465e1de83dca32b190c37f5187a2a222428bcc205050d45de03e807922d945d603e807b22b945ce18983f0a2db13b4254516b83a6063a461c07d00f6197446188cf22bb177c32d51518a0a16328a7c0590f8245ec89b9181002208fa8a6c07d09921faa8a5c0e9019d451e38d84b0a28312e424b513fa33e1eea895c40108ba44a621a9127a3ca01aa88ac4d7036a41d42c881e70b65444601e805701aa44443fb91230e9944460c58084a20f0b341ec83c8a20300ec06e846900d5436e06b84a300820222862c03b08a610d48f28068a1673cec30b8f32a15f012404e50a7837a04140bf50818cce12da83ac591210141ce34a860f0d0139e636e8209006217a411c4e75835e0522738c0ff036a06540bf4e6b81b2010425280889ccf05fc0c1810d0b2d3996371871c9cc71afc38e4e5b8386055272ac03900d53946016810102061124722c61d0c461b72720c6f10a16150271fc5830b7538ee20384050db938ae1db83509c3b449411f41a183421c72159c2b30346371a701c0f11c0537266e482409c330cd41a84e1588e601da708c4c10fd5383602f81c3019d382e01a8463094a01a489880869c0b1d2c3ec84fc9c0706dc8e54dff8626371a48bc05f122d37e606481ec9bef197c38e4df5837207b26f7c1c71ba537ae2e284f69bcf0ff42194de383b2021c8cf877a9bbf08fc00c84349bb3135c2244dd78596184434b86809ba70bbc8534dcb89ae111a6e4ce19086d370e0e18d1e9b5b345c0ec4d9d89ae11026ccc32b0725365625280869b1b184c79c4d878b8a) (q (ReplayFast.packedGroup 6 0x22247fd8ead1eba065c7d1816300ce1d1c3bf81d90b8612a2444c49d013e008486b828705ba127404f804900a209a2439d365101e18bc417887b093a222406080e7092a00bc01184090806228445e80a3033614d441b936510f61274051865d047221ca444c82f10f612748ce80a1013e0084011804900a23cbc24a80cd09a20a1c41b887390f601ec32e91a710e63ee47db81970baa3e6c2e188b708362222439c47710e621c420a888e90e7085c43951a780fa01e4255519d914220be03c807b105d3ff6797809f014603040bb84969feb01ec53d4f2f8046013c8fa8498917b02fc0608287106300bc24a462f901e4d9403c807b0c5e20be46b882f0cba4dcc462462fa6ca203c03c807b117a469c3178f2f04260a744184f2f80fa01ec0e080791e2a197443d849d1f6a3c7c07592051ffa3fe400e80491fea3ab423185f910e211dc18784d7019d3c7e03d807d233a1ab2317d1a726ca203c45e88a121ae18bc05f8287051208141918e1d8cba1c6c03e80791c3a3c1c1d08eff905203b41344e1d81ce09a2317d365101e228486b91a7117a197400880af00fa01e494b8f0d0c5e3c7c77f820504720a1c79c804d05d23a3c7978f3b2202184470e462f80f201f40e090d71e1a1a9416e8f391e760a1c3088027041e0e5c8ea84d70c5d3bfe0e0826900ba1ab4432c4db05d2033a414c07d00f23cb478f8eff07ea0f644328828a52f435c43d849d013e00840248051050e0b7413451a7a6ca21ec24e84d322ef164c24b48c98bc2196a45ec87b1142127441bc8370cd201f403c807b053a196c10985db0c0d20c645088370cba45d441848a18cca198441ad175119120be46b86611069203e9b288a126da20bc43d807922ee22f440785d9039207a40c7882290e7106c4164869842e4a5a417d36d0b3221ec03e8079105e4dd48bb84ab0b1622f420d88af101e217444a482f90d24db42cc887b00fa01e48d3937722ee12ac2c588bd083620bc416887310b921a69b6886890cb085c43248a1a6ca4db443d88a122ee22f2450d3650ba2203e9b68873112a203c9b788a0a6ef4dd441a5369883612aa439d36d10f615cc03e807926d221ca9bac66511894dae087834890ff15cc2e8487d83d2175243dc07d00f621ec32e866310fa219c43f487ba6d621ec32f88c9118a4db603e807b10cd4dae9ba936d0cce4daa9bac07b00f24dce10b829ca6e30ce41b8536f823e49929b6d17510694dae8ba887ca6d313a425453678de21c8a9b2d36510ae1974428917510914d9603e807b10ce21429b1c6f50e114d862bb85310d9a1c1a9afc3a9074934e60748d38a25344a41204df382ba37ca9aec0dd0e794d6e36d8374a6b344ec034535789aa4d56174868a8e7b44a439e53538c8618f464b5351883648d29a7c6450c7e192464d534d88b241125e4c6730cde2f229a5cc370836300a9a4c6370c8a190c5e64bc5978e2f145e04591821a16426e9c05d01ce374a9a3c1fb05ae08f2857c0e7215d4d1602590a094d329a420d8a4aa68707040a153418bde00c299fc3ff093e121286bc20b21ad4c2602384610bf2108a2dbc4d30b2616da911c3b926111a2601b92228d0f1a1c0668688a67b3d7c749825f1e994cee16680e5213b1a6c84e53398a9a154c2ac8c28a66f42f40f653358dd61c02964c61725914cce3a8878504394cc60cb809ca65f14142934de3807a378a996c7890479492e3c4823ea19b164c0c0439b8736433213ec27d0f32492a786c07900fa3c32995c1b10a7e052a1bbc1fb05964cac1bb8750a6570a5c042532985f20f82822d04508c611a482c532784ba1822541c1a915054bfe0d480db25fd349e693877ca647062c991532580f607fc397532381aa021a990c19903d9378e0c58de2a6071b5c29a504b915a14d2762d04b00c601749818ebb1d8a1184763530380ba4c0c9828ec2a60711442269302a63f118476253198b321752982c45726094bfe0ae8dad00cd412e825846908c64c6497f531d852e0222825d31900c641168259044a6371974946531988ba116422947e38b5a1f8c3bb531783f608f298ac6730c314c4e06e82cb0fd645943a0800500cd4c460ff8512a61f085c1a4518f85a2463a986c73b0f394c2e14b911ca613198438e4ec9804a007437286e3027d3a4676484a31d21412e237904aa60f1ad41a2530588a23afa981c05d1d994b662f38608a0a31b9496c445388a64142980c1a922794bfe03190588c6718cc365862e8187030c05d81f4a5fb1aec35a8540a5f71ba439152f98cce4bde04c84b8a5eb0efc87a52ef818e00a497752f388021212978c2170c014bbe32f8494a25300640039128a5db0e1487352eb8cba180a974c4230f061d0a973c5dd0bf54b963788726a5c7199438e50c587fa4312970cda906014b7e3c18420a5bb1bbc33987229f03055c74c4f459e8a05740b18f3e9e8b3d140ac8f80a28b08fc8a28150903f0e1440f48d38772234a96dc3a90e394b661db871ca54f0e9c1fa4801a54e200296bc6650c154b56031806125a7179c31851078356441a968c2cb0a251cf639e823ea59f06f40aa444f87fa113c21952cd93de154450052cb83f64b2616c823ea58f13dc6abcd570fa54b1602480e700ed1f2625e849f090a10843d987c8a587136422152c1819603040fa47cb818202fc34845918b22) (ReplayFast.packedGroup 6 0x235446681250ce6352a8d3c31b1d15211e42389bb234e484a91bc6732225484e2ea81b503d948164dd85d5036a05fc0158025051a475479d51bd836a033a8d3c70f217a1b1c246884713763e6c35f90a71b620de2423c48d0e1e09c423e83ab0e3a211c4db8091812212e2423c6e1108e4574427519d84260d22644d15d10ce3222893cc8719264a8464850fb824a0d12859c5db0cb5423e2a38c64a11b04941a45075845e182a839d15d10ce30ba463d15d10ce231a452c55d0a8e22927fdc22f05893ee653d89bc9f6f073c4974a81839e24c2410ca7b1671206e40d915d10412236449915d111920064008a809f47074c0c64f3b85d21aa279cc021003e0a34064817e937702fc05e828d005605fa409c0ff0281156e2ad854712711e3e2bd8706855b15444a9420b8062042c1bc41f3862e1aba0bcc4b9091a123c03f82a3055a025c04881790e1e09c423e828f0e3a1b8440c89b71e7207cc53d8b0c83e72064138881303e6049453d89ba83e73e6c10580c9058e0ba4172814303e6352c6918d431a7a34c46948d1d099e01640d980e50f1d082e7cd828d019e00ac10581a7036a05046918d1d1a8634f46988d2900b20b5c07184c10f1d204e7cd88129e732b6c8ae8ade936f0a040bd80ce9033210c40c91a5110d05e615682a3055201fc38781791e76182c138847d136e3df257bca7b10ce2c4a4dbcf9b04e211f44db8fa30d5e3ce453d916b15ed3e8e4f2916b16a13e6e1739245037e009406749b784e20fd40e481b502fe00ac14682e90d563dfc0c789b69eff29ec5884f7d956e457455d4f3b84e211f40be82830062224c8ae860b111905e6154860b02f12a067a38f7d0b863dfa0bcc07f150205e2741c52913831aec1a249b78e3a29ec4e089b70cde167c7414f3994f6219c4e049bf94f626fa540c27108fa2a048d28a7b137e45744de4a8184e211f4140817b019e2a048d2915d10352a068d2882090770ba434648139e660fd20bcc2ad0e1e204c015802502fa04140bc810b244a0a34172883a90ab196c35c85df07322a0241dc71d0d7e0de2409c2ad05463ce438e86ab1e661afc363924507ea204c018820b0506429c1bc48139026213c41d885503a619bc6d14f39854646f279bc55d0abe2452799c1b503dd1a0606f92c6899313243404f2f8e224afa6b4c2311ad134ce07e8d32965701ec5954f2d8c724cd26f1c0d51bc53c7e37793148f930ffc3e44f1d81ca484a658c0db19613c6e06f91269e3313348394e5189b23942788c03f26393c3e02c93249e1b11749824eff8cde4a4a77dc639246d365606c8d949d5b0b849214e8b8cbe1aba705c0d91c152cc60718b308f7b03843de4489898a12223fdc0350ff5363625e933e919307042db48a18382433243dc03d264521ce0db8154906f041496748358c6e227a3fbc0570fed1fc606987f0905f1c3c3888185005a060c065849b037e02e2416c33726bd16460e0859087370b9c1cd482b838241d2414c2e52119203e407807900f60a74416480f905a085c44747f38cc2197c3f980c10142027c0bb802309311fce330865f092e12540bb8023014518be0288238872f203c9b2887b093a20bc1cb88370cca20d21cbc87300f201f4415807b1e2a18bc79b866121ae3c343f980cd05120e8479683970e423cea1cbc07d00f21a0c26c8f39072e184c79947f390e620ac31787f300f221cc03d807d10563c5433090d70cba4d9438d80bf050e0a2410283a11e0e0c8c77f47f380fa01e479b807900fa3cd43f98f330cc201ec78a936510523c1c1028871850e0ba416e86ac9053018c03c807b00fa3c544148f3b0d5a47540df87211e591fce03c807b00fa3c5433090d71e1a19749b280a5002602c405680af084e21c47838205050e08e4174804d21663a3c8a787f290e3109c786807d00f221c4747805d105242cc319839690531974330807900fa01ec78a871b0d4a423c17483a1019e06d44144871814a02c4057807d00f211646c6873c90574d94407882f10f612748ce883726ca203c8ce887310f6127403c807b0cba21c406088bd092a00bc011840304723c447898f031e2e113487d882a90e34d94407919d10e621ec24e807900f621c445088c909aa1344789807900f63c7478b8e8b014a004c001807900f61164035874122aa485478d48c9a6ca21ec24e880f10e24bbc417849702e2033c1878f1e914322840668287051200bc0bb84989143125c24a802f02ee0a2a438c8a126ca21cc407862f00f201ec78c887b093a3c5c438802311921252438c87300f201ec78b9365101e18bc8ce8f1910f6127443888c989aa134478988c91d173a2c7878e1d84c61ab2464c0a500061164464806a90e301e403d865d092e12542ca802f005a08e47888f031e3604e42fc8edb0a6a200a415c871042e20aa464c0a5016201e403d874b0fb213f459885bd21763bea45bc02100460a1c066849491434d94407919d21ae20bc43d849d116e033417484950806228245bd0d710f61274143802f092a135426888a180fa01ec31988c9072d222630b873c90e74d94407862f105e21ec24e8873114220dc44480e90baa03ac41788a100fa01ec32e8e1d1ff63fe47d185c322ea22da70ec0bf21ae0a1c14482051c39222641788a110f6127404f804f009202840c480a5000602b403e807900f6))) (q (ReplayFast.packedGroup 6 0x28865108ae515564f6620d93c3810612aa431c86318214abe1258630a42f084c30551b9824a223a859c6bb0a5541ce17883de9e7719ac3534c89954e2aa4596c67b22692bde68385451d0529d620585f091af1254462c4d50d4d22be8598608914b0f2c53a48958a9627ba447c9c10a55218e2a285510ba23092428c545119d212664f8c57165a2822423c647251d208e281841b0a4d20862ae91de903b1c4419c921c9033167c2e448178806134424a481589aa1a42400c22f057905e61d5809102f2081e19c81f787a60e920bcc179030200b4991849a82f302441d5817b02fa123424787fd104607dc0bc8887102905e61d5817910c6205c424880082f30eac8dc8179103a0af41038821074907de048848d075605ec3fe88230e22360c423801d1026200403f81f71031200618b82c083ef22940fb857d1001208e1d585d526f21b1c1d28823017607b2424c07f22d5211e04883ab091a05ec19c83a5104746e40bc882185de1ab240ed1b90062025c1604815a3720af41608097044200c23fec31b0d5d05e68dc9217019d024697c87fd02f2024423e882104e23cec4118815103a2bda411c86710ad205653d8814903b01e48d247fd82f2208403c827108fa1ff48ae888f234a2072410c07910a2208c8d288948ffb45744244091a0e60242140c8af22a22252048c3ab0e22360c0bc827108fa024442388d7118a4a8446c40918ffa024406382810baa4c8c0da92ae8fff102408690b109351ff683981f326f61ff4138847d10411ff61d58711191205f4247828302f209c423e87fd278600c23fec7fd22ba1ffa9ebc1d3039a25f279cc3b11e714f5683e8530a7a704b401853d182e600c29b2cc83195231945e8936519494f3e3719378a79b169c2c353cb8c86191c54e53c98de2169c39353c78b3a43d27dbcfb7138d4f162b6897ca787025c25c53c189aa1ab29dfc59f188136966d28180a77b190c3228bd0a777008c9d453b98c8a18029dbc02327594ed61c0836ea76703fc09c53b183da17529d7ce710ba54eb69d480ff0a6921de7628876a757043c7d153a9827214d29d3c02b005a0a349d2c0cd09354e8e08784e2a6cb19cc9b253a18056061a9cfc10f06894e760878528a73725dc9ccc6e9272f159438140c78052031a9c9c1c907b94e3e17883e0a70f15446064c778a96312a0bcd2f902f12c9635d8342963f2bd49c38ae09623092c31948c7805a008c09f48558e223222063c0c7093505e60bc88c704e211f49c7885516224e4c8ae886722a230ba588c27108fa4e4c8ae886718ed21564638855164a09c423e8a7b162214142c385a7163d2c960bc88c710aa2c944fd8c1b272b0494271538f8d4e1354174938e90ab05e446388552727083c14680cd09363df620586029e77083c14689b785ba3cea107c20f136d2156138847d1efa21549c8d15115a94e3e146802f09354e362ae856117754e2e2a58c4e977b15742b08bbca59f0ef439248c7a0e6231a8f4c1bd020a0602839c71107563226370871c919b166c2e448c7a6f607cc0bc827108fa231c423c84720e5231e9c5938d119a322495092cf18ea14148f488c6a71b2bcc9508ae4a7172bc461c8c8126a632a428291e918c5465626a868ca24f152c4f84c89990614142c385a718c92086410912720e63224433915d264a31da893d127187223364668c3aa24f449c9c2938b14264654504538b824a4e242ae9253054e31d29c4d32519054e169928c80904320849c253879dfe2b629c2caf315ca2bc456f8abb232b1ba42ae9194a707179c9ba53818b0e169c627537f83a6064a9bec5dd0c6e17ea7fdc3131ff54d962d39364a6f71b7c9bcc3ab0e221c729bbc26d054209aa9bac6f50c554d96216905ca6bf3dcc34c8f6aa6a728440928c38979719bc33d8bcaa67f19bc33d8c34981316742cf8c088ab7157c2ad53358aa2159c5c753258a0a4a22991c4d5263b0c5c35653058b4e3132963d2c719254b3e0928a08a58f167464152bf83a6172294bc0e51add2cb62818b2c9a87135435541799a8605e2949c50323d149a61df87249a8705dc246848f02ea05c404c83b91a860b14934831523a949a601380c50519350e102822d1a85491606481f4a48715448da5205885a18628d3c3bf16413ee633792fa9f370efc5974821a2ba20827bfc3bf0f193ce618982c497932f245e74d43851a03140184b378af21742596c12523d126fe0929268936f081430448cda54230b2423c847119a23562a591b4919b45744338ca0918f319462b92a118c5211e8ae886718b120ee0928528904319643378ae682f302440bc481b9ec63dcc3908f6e854f190c947420b8d720d12048c84701223ce4409870f08fa09c4246920513763e6c41d881b0e3a0a9c2ca848f04162084365847d0c12219c8ae8a7b1659208679c8271118d082e138848d240a082c36586f70df2182441088cd26a64432466ca7b166d082e387847d04e2429c6d8848d240a26ec7cd883b10363ce42ca848f041a0a34062820a918f11f4106828d018a00c408590b30db9223650a81251879206e370888d22ba3ee440d812515ed22364df881b024a3dfa40dcd431a621c846a5409190361754048817b03d9206e38783ab0e3a211c246827108fa4ac44db801d1026469c41d86e1111a018436186bf00c618d437088c71036) (q (ReplayFast.packedGroup 6 0x439a543c66b0d5928b62f0867b24090f7e51683de949f167c6084a2d822e182c0c48897a8261aba407c3e1101e0a7a445c3430d720ca432d865504e219ac431c3a50d5a0ef4879483f8dd249f21efc31107be207c2e8854508fa225c8ef93e718610f7e40f83de901f062c1a4478f949a2cb452743df88fa07cc08b831107be1e3c246847d101e28b441f888b187520fe23e883f10c528b6516940b16a128b6246847d23be222e618889927e22d4a422c32107e120fe41f8217226a19aca0a86ac907f502c5a7480f949a29444228a2c8f1f11f40f9811706220f7c246883f15762adc9f88a8687bf1e3c1ef880f10c630ea407c3df230615140c4880f111630c410b926b246a1194a088b9c91171ba4380888b266a484e61086471725222e3748701136e1a4c225921307ba0f841e083c305e20bdc356866b226a4bec4458c210c96168ca02c7e92301484e0e681d312ad460e52a8a4b0aa2291a1efc49d0d260f7c44bd1df18750f7e8c1880f23be30c444b8c29042e457489a81d30b9249ac91a82750cfa17342d2872108c235bc17b83dea307477c52a478f95762adc55a8abf03a644d43c790738aa22ac23c7c66b0b921c8483986ac86230c440bb86e12546484c3c749cfa3061aba3c7c1f3022e0c440be94050f1e273aa0bc6a72317462c35749cf83e6045c188817702fa5014a0b941d23be15842ae89cea83b11f450989b7251a283a909d2130ba9501638881772809484e909941b81e21abaa0cc6f906e91e3e37b878ea82f045c1888189091a1a9c35782e30d224b64a09cdb70971485e29486bb242e0d1aa02c4b90c06371c36c847700c65012a08c4b91b8e11ea957c6f9255d501637084b90c06182c36b86cb00a239e29f8d1350cd64fc2188d4050622045c0f99411282605dc4d889a1042e3a2ca0ac4b905e201fc14f54138e22327c50483ad1b055046a02831127d2504246fc11f11bd50460bb940ca81f0ef4393540d903e282aa05c3211d1550161889405281347c42e8540582ee477c2a5855d13d94fde19186ac937f03ac3564311822e07cc18893f7137e4ffca029407842e4232a02c81f14f9500e6499401917231929ffc81f193d4ff686b9370937f04944df91db0a8a152c2e88c4ea7f712e403f8192a7ef07cc08b831127ee11f49f3847d27f604941a483450d72196c14a91a4a7f7207c53953f7822e0c4409293f727f30d241a286bb0d6a14ac2fc8700a7ef045c1888c77824a31dc976d1ef23b531de09289bf18ee476a188c48d25da0c449fac81f15e50c464278e8b05e24fd4546817b06214fd64108adf0baa07241f053f182f60c44354460586461812976c47d27ce4bb29f5c54b15854bb623e89b715c61be49f592ed15d14fae37d86e914d22ba44108ada97b315e4383411782ee045c5ec89e5102e11f44db89e327d627847be849509aa28fa9f5c47d13ca26dc4f1881727e92f6646b8bd8a7bf1c0c893910d08ca2e625ecc1f3022e2f645288bdd01062aec616821727be0a7a893c6e90e06151423a4bd991ae045c0f9847d102e2f648934845908a44d2893c47d136e4f9c6188c2b0dbe23149f54bd9a24e1ba44db93f7172b2f6404184ab27e21c0c380854508ca11d45ca4bd997b24fd45ed53f7936e293452793f5a26a4fce3358b10a7e3085c9f7d135053e4fb633593e185e21ab2893caa1156e177c89a866b0cf62ae494c89af9526269e356863304b211da08bc17703e6045c4d389af13b626844ec88d71411276610b841b13b2284c2ff86b70bba149c5068d078a8a341a4ecc5ff0d6e449c29349af91ae07cc0bb8117134e11f49f089af08fa27644248a0b136e1b7c4628a0727d71254204881c93b3205c23e89dd13ae231489a89b7092a19ac4ec840b26e926be23e89aea7c305dc9f08895a7d6212444a91dea7d7275c10b930f23be149491a53e182ee26be9f3899c934f205c23e89971362269c7be849509aa28fc4db89ae934f11f44d889a7135a212620d915d09560a549a8411791ae07cc08b93e108fa2124092881708fa290c9f5808326d212ac20a8bc308ea315c2a290eea7d71c4460286df06721bdc46293e5892a4ae620492b89487290c538841b0a56140c52e48498df604940c493e527d6020c255841b10914fae9878bfca7cb04945218a71083614b42a58a5ca7c311f446b8a20822f235c08b50b3936e29e251fd2d90c6609443564117822e07cc51f90b3024a322423e89b7261e4f666008af717f542ce092847d27ce29cc4db8af714dd28fe51f86e917e6322604191a497e729a409289bf0692085c5f94a3f8dd228fc534d1ef0e0528fe53489bf147d29a609289bf068a29a48594117822e235e7be88d6936f178433d8654822f045c0f9871108fa4f941d38d8315d22abc9ec8a228437086c8ae4117936e205c0f9838f08fa4f849f283a725461b1c1d283bd022e1b0c35f821b0245211633591f28247322489a866b0c55045e03d8aa7143a2114374827504ee020c393818f032212ac2548725035a038c0918117081e130c8a9421b883644d416a84ab26a2020c04081fd0436487a9f2d3e527d311f49f3cf3b22694f965458aa7143a020c9f1d16b031e46ac56d53e1a2ba19645538a1d0cd6020c14d82f10d554f7e17886aea7bb1be49b849b783e6231424a802f136e0a1a9edc0830539) (ReplayFast.packedGroup 6 0x26dc5888bdb224e4a645cb43df87be0464a048c3087bf046408b83df08fa1e3c60f8c2920f230523c7c94508fa43243c791350cd6478c8ef910d0a8a484c356863304b211e24a2cc170fe7477c2b589548f1f3cb461186e90e06154460743df823230c461086e9270e1c0a1cbc50b1829024633080908437197c35341798a0a140c62441238cba0f7a08cc1172192048c33083970fe6197432f84970932033406584bb09aa00bc0168023081608e4143821b128a2cdc9ba813f02aa05e450f878f14e2046410b8a6311fe297408f85a71ef104667a78fb31f8e3f0c7828f871f8a3f2408c811f05aa03640d8853f22c91e3e63a8bfd18ae325c5e184150f1d287e56a8ae515d62b2454d8a710f1f169c216904882f3045c09189450f1e197c24c8023005a125c20584d521924dd4330802f0cba08e41fd80cb072e11f40bc9151136e31ca3c7c65f092e1264864840b09aa4dd423e865f0cc219743c74945822e086c23e894522a2293250bd1df193d251650f81170246198432e865f092e1264017802304720fec01680cb072e432423e8a3d02f30e3c0c08189027e05e44248a17023e45444a24179a2a205e251ec1170246197410d85d10a8a11f48a891df18f1287e23e81170246198432f84990cba1c5c204881d0f1d267620d932e8c03085c7e48fc31f8a3ecc300845705aa485478c87e10f81086e08b81230cbe126424b84d5004600b406580c10fe61c6c10d818103ea04fc0d2478f936e2aa450f4179933a28f2091c1170246290c3888aa70f1d048e08b817914861b7c091847d1482280c99289fa954f4dec5214a71883610645c44a4da812320a521c11702f2290c526850528122bcc2e8854524be264a526d39b1905290e0bc811708fa0d042829325270127e679d87228683320c4108c6c82f305e409181170e220d041ef878f0dbe11f452093e714024c944fc4a418e224af21a0d37b02f305e41a081170baa2314515c49b2282008c95d4341822e0f7c1a04a21936e2b7250ec9b715a5278e12f86ac93af19ec4d7c6ef0e4526a62c385238b4e312a283c24b27b90d0608b847d0a0e4544864847d068226a489a866b0cf62c4463f43418dd226bc2ef93f923be148c35e8525068248d24d7c82118d1141e8a88acf10422b620bcc117012205069918496812305e404881408503047c8ed4141862e4a0a091c11707be0624091847d022e0a04283871113ae26bc462849b005e00b401182390282231424d83fb0df60494864847d0f1e4ffc4f18a17842e3d547a88f4f1eae130402d841f068e1aec197832d0a521cbc29c87bb089d278e5318a6b20f229724d7c12508fa26bc64185052712324c8f78528935f049423e89af25da4c3c4ecca63264a29aa4d7d2ed135d275e23e93908a0f045c0c481790a0d26be63a9325190d048e091812508fa1a9c335820b0ca926a6645932518f11e3e36f88c50f1d267e10b926a933303a404d4207840e06023c7c49b22821c743c785d4912b1afc361862a902b273c40a478f804634e2283c8c5092d048e23e93e7022e11f409183df9efa231424d412395a214142c385a71589045e09181170cbe19840bb83df0a0e2f744f28a51010635840c84507822e05dc09185070cba278423e91350f1e19ec4f1478f8cba278423e89992269142614f93ed0ca9141e28383df022e048c32e847d0a121e3c10b88950cbe207c5f0478f8cba198423e91350f1e266633590f28a13207c618450787be048c08b865f0cba19842838508912b020c9f745078a0e205c23e86e90e0218e45ca45098cc2197432f8507102e11f489a93f30f1d141e40b847d149a1ba44db8b9487bf045c330865f02ee048c50c8aa11352020c32e8ab71576197c550881708fa44d4335867b09562ae420b89ae8247045c32f865d0cc211f40bb812307be28244d889a113b2276a1efc65f0cba19841ef8a21024a4c3c0928a4287bf2ff45728a71010604940c98c57039222e41ef412388fa141c2848849022e197432f81771332048c283940d08fa22524ccc5090246322428348e18fbe1f02284c5070246045c0bb85090cba197c4eb82170692047c47045098246141c08b865f0cba501c092847d136e4f643748bf28a0f048c284850713320e3c23e899d883644d48ae867f26a212ac2538219243e03646ae49998a12141c0918833824a106c4474507822e198432f81770246141c9778717133204940be818d116e28ac0e688f48a13045c33081770246141c32e899d024a31dc57b8a728a0f0e5c330847d142e287428389b7133d141e20d8661071e11f409284ab0102106c89a915d0cfe19ec41993510a56085490f85070a122de21c1c33924020f2c37b838321ae0dc250ec65f0cc22cb45204a178cba19844db8a6e84370c843564123942e086c08b817708fa287442486f90cbe205c32e847d02464ab48794a1d8e2e1984977865f02fa22dc32e8aa7135a020c50e48b78df21c449008595116e083440e8030943b19749f18a8a942f460c10dc177022e198423e838f0cba197c4cb8a1d0436285a93ec59f0e45460e08b865f0cba11f4554847d022e460c23e9284a307197c32e867b15532aa44248ae2a1e7197c40b8b10912f155438143df8baa321a188c3230d5d045e08b831102ee225c305431187be0c4423e817713ca4f9c4f04b4f84ae))))) (q (q (q (ReplayFast.packedGroup 6 0x19849bc4a1f824602440bb89a914262e046498fa3137f046c4c949a98a2a3be24d3cbf514062bac53548c58b0214c2445c5510ace2e9a160c5750ba1048e160809102460e7450f45098b3a4efa1cec6e30cbe29044628b6d09350b060488177024614549db82c1102e125426a839d0dea18cc5a786ac873b02440918177058214549db849509aa290c9d6802114ea2512160c0910a2a1b8c09187110cbe1c741ce847d05821bd436e85db0caa19ac8f242c18122123437187110cbe1c748c591e4841f182c08c93ac824702442848123040f17541038499005a008c2048b5b2751081e5b189a8824714240918207041e2b645578ae10b3a1d64566420f8a12081c091849908161024011802f092e135406390c9012211f444589bf27aa14d410782c104e2269c8ae865b0bc2326a160c661062e0eac0cd82c0911714240918207012226fc24c8409005e293424b80cd050e11f457b92011115269e4d385809abb0964319488b875a1b8c40e8d5d2166085c4454af7980231e4645859d2122142c62d49bf8a122bdc091c1230122197c28480c7137e2ff483e85090122145c24d84d50a0243241268509040e11f42c689b718fd369637c85ef0db926fe32f8ada8247024432f850902464f3c6d2847d226a19ac4df4d61809e03ac04d4a1d8b4e16746294123840e142423e812318f2322c83c8c5a841f198430142078a12081c24c8023005e031c04891f127a9081e2848d6101222d8c10789a90cbe081c23e802f0936135486484b915a214041268a1c9443435c1d24a1d94424a2450e424d8dae09326b0c0910a12081c32f80c715b641f45fec09509712b6e25c8ad1833614d2103c47d01222d8c10785091352048c568915d04e244d43358adb0a3247941034adb9552477a568cad115b641e4562420f8a1202441078b6316812db620493b696c71b8c32f92a296b7065429a420f8a12083c7824b41893228ae2048ef890c71aec944420f841e02442848a2b1352218c374847d21922d042ef90c908fa26dc32a866b16c6269c8788b5a96c71fe4381486388fa44d48ae866b04e23be41d688629683177c37489b716da2d8c6b08b4096c711dc32a866b0c6609643564ad38d7622da515c09123be15146d28530841f0244284820f1353197c3718a411455083e0488509041e11f44d48b6323c62daa4d4c65f107f1ba479d420f8122197c9e78509107e2ff4048820f219211f45698c6913523be2107c6e9075a197c1078f7d09363c2426a88638db6218a79dc8ad1e113cb683e8f0897fb048c5fe420f9efa4e94107424d8d9a093431a4f09a35e14c241fc509107e3c1624c84091df20242515d379145520fe048883f0a1211f489a866b263a11f489a866b031236944dfc65f097214d402789bf0135369628b85191b493be629885350a8a043c5f94bfb9b8e12e241fc509107d2ee60e983e0907f20fc0c48af78932125c01680cb030120fe04886e30cbe4de441f4ad38dd21c0c2a285510ace11d45d149a98a0226a2537c4b91b8e11da41fc1891456432423e8123224e1ba4537883f175e41e45d14a6f97724f143814a2b8cbe17545158a0781962bda45bcad3068d142628480910dc64a8c32f865d25de19840be817708fa29bc5fd86e308fa26dc45b8a0694df142404886e32546197c97786610a2a05f423e88b70dc64a8c4db865f0cba19845378bfba2ba09c49004a6f97f62bac5374d618c8e1c026aec9b716f934e698d8a3c91af17ac11286088a13024446b8508992f064403f84b897e74c1c3814b898122235e28a817717111426284865d11ad142604881770a2a2e242844aa7842e29c628a8c768a1334e42ef809102ee2a9c28a817d02f62fcc64b847d165a29c44ee8a051396268c10b8509246a129429885450b9a07544774a71812214540bb817d02f62cb469c8aa717e6325c5388b4716e228cc04182171ffa14d40f889330272073c6ae4a71812214540bb817d02f62cb469c8aa717e6325c23e8a7114da2fe410b80831ffa14d40f88983027207346aec1191df129c628a8a709a7302440bb8aa70a2a05f40bd8bf3192e282c69c85d50392262408d818c9a732ddc0bb8a0b0a2a322c0e98fa3021e14cc62d85451031325e5118c971a7231ce32f8c730ba934e64da8a8f15c2074c569818c992f26d45478b2d155e2b84644c08322d531de569834898e7506c0f64bfda59a477a5f9c091172f47c442e4b95a7c20f825c4c65f275a14d45bcc04f09712cb657b93bb09292bde06093b095d7020c56ec19115a7043c29a49558a8a2552554c5450a612a9e33093cf012129c60e98fa3021e14cc2a285c90b3e316c89a872107b928f64db8c8e92ab043c8fc43df8a8a4eac8fc41198a2a045e02985348123045c0918a3d0cbe045c4aa811907be30b40488abb1876045c528821721921ba41a186b927be17fa048c091147b045c24c8a3d149b19747be4a3d82320f7c08b8499081610246168a3d128a30ea51ec3df0232045c864910d224e191c5cc43df947a0f7c08b865f12ab23144aa849a948719743534a3d822e0f7c50fc49912ab102420589458dbe1c4419c86f70db9083e10782868f1f129478443df822e048c1ef811702321e3c4a2847d092e135489a867b186e43cc353478f822e04641ef878f128b197c9f4478f8bbe432423e849709aa) (ReplayFast.packedGroup 6 0x219c1388945074927c62d392fa93cb31b44f28c93189e1bc42d3840b0e4d27968ef8ef90a8a1b5c29b8607108f043c8ce483f875a211c41f49558cae0ce4903483f8e2219746c1883f18e1211e06390d5075a2554388865d1b06211c2418bf913b71ba432e8f3a908f1c4432e8d83108e34e24ecc6310c5a136422049d388d6129a423c65d108d255638883ad0cba360c6498847915a3be2063c8c9067e031a40ec5e712a9102e1de880e818f211c063817706720eb4370871108fa1c74331849709320334017840908160a1c40e86dd074a1b9c1de89b70e4e16748f548478122211c06349c18b4e1c8a4a6d39f0a6921a60a082c18dae0b02423c47d02ee211c1d6894d10d125569c1863109aa0bb4346494d88fa203c4a2c3bd023121a6370871108fa1c74331849908123be440e8a3c908f1b8463789b7191a179c38883390df21b7462885012799203e37b833909530eb41d290d702de05cc95443418cc64a3208cc66f0caa1ac439240c78122031c08c83410952203c410881f1299203e5358a03280e321a254cc3914a22794616821709520e0c9508c3a89532d441a3c2f9101d0d060bb847d0122031c2548847068e2764992834110d20e0c5b24869a64a0be41f081d512ed0d1e0bb8346908f05dc43444a988fa05dc42343df8dc2198c520420f85f22ee208cc3df018e024423e8119041e25544a2882108fa12a44e983831381274e4ed84ed13e227262a389a18b3e171a254c81708fa268409288b9139228c42548b449393074c0c98a5d01062faa4e0ca7d095230124d0c9a11392284c4ed82f909da1a843358673270628324a2c94512ab30e45288bdd13ca12a62768083095123fe2a38818841f024406383df0232198c10788ff0e2225541d38d8314260494a0049558232024406383df11fe198c4a2928d12aa22e44f88b5d03a64fea4aac125141a27ec96e494d94260494a014945a6a622e463148ff8cc630e49468c33149e4b72107c663041e157447f8663251e485c31e8125251a283247fd353242d083e1078c388233046404883df018e11f46128c9114d6280c09288ff102e2fd404184a909d22eec23a85450a52140c62748ff8cc605f447f8c930cc622ec370871106721bdc25c86030c16014436b8e7891ff04949c5921690d311f460d90791821218e2f3860687bf05dc08cc091018e21a408c88ff092e1354864847d068e0f7c9c4938310c50f7e61d938307bd23fe434866308fa4a341a3886387be4c944e043df9836287c6194347a70a30e2107c663221a477c31e855d251a30ca08cc3df10d1031e06385150a6a043c431820f068e046447f838312a923fe53e930f193d082690083cb27f90466063851510c6083c1a38177012226845098a1114124a7c9d6821713a604644f884f30411218e1078347018e29ac6498c87042e145494f8bbb02ee05ec0be8535275a04640258c4f1a0205544318fcd1f8e118c754486390c623fc231844d1d4d23fe7c4853f1f95218e7e1853f1f0d083e04880c702ee145410785350a62043c4a28863149a06340e7894d15d623fa526c54513b613b42e389fb8b3e27c24a2c0c7012205dc1a38945041d26a62cf90f8928b14543318535021e218c64b8944934f0a5c1a449458cc614d4509929f275a4a344e992b3141a27c42ed863f085a3c7a431ca11031a073c4c8420f8a2a269c331820e868f26a406342098b3e3f32091c2172771031e0488123128a21a452685350a6215141a38c811906298c63a929f042e31145d989770b3e1bc427987230ce631ec37a80c721f227ea063c6e30e22472c096881d018e00c41048fcc868f1514087847d068e4a7c2ce847d2512142c2e38c6309e62e9a1a3ca7d193e085c4318346949b024423e85170936033406084d5149a32046418a63188a167c1c1832716ca0be4804900d0d2a402a526c50125112516864847d10d2251424b84d523c632046419383138128ae377867324f9287e2ce92dc928b21a4331894519024a344e0cc7b0dde19cc8ec8722928b222c29a810f08fa2704944488b8cc622b2434c47d108f31b4627878f8a164f32300c6010c8619245e14601993a191c5e7412382460f7e86491df224e222a1cec603058314d4331840b093603fc0658adb0301048e0488c91024629ac4348c86840f1bb438041418cc6180a091cb410cc612e40918a2b0935048e33186e30182048c30486d71df1048e0288f2e8123024416082070282048c1608adf08fa0f7c56a4141873a180416081408c030b041ce8499004600bc0918a4d0472211c24b84990812102c50f802f019a0a1c0608023013e0fec26a90c9128a320c53e8c9f180a085c300859d0f1e3f3250fc945192526fe2ce8726908f0e741608f0487bf41e4564439d81220e74160c09107be0b0404886e307be2bdc0bb8123143e4a8c32e887f10ba15144df8af315ca211c54d49bf937e23ae50989f1210a23aa4dfc85d0a8a26fc8ef8a7c937f21742a28b631502020c8ef89bf03212a068ef8c04943f02441ef851502f605f40bb8c73165926c60e7818c87bf207c1ef4955943e3e8c4aa89b0943f287c08d8930943f2a040c649b183a63e8c2e4811b0b3e25aa1efc09102462e241ef85150dc64a8c3308177172e30145098aeb14f90f7e04881770246287c5798a8d13622b7c1ef91de95ef)) (q (ReplayFast.packedGroup 6 0xd4a3f9c8210b3a3ee45b68bde8717274c1c587f315be324c45d8841070629ac1de889910591fce1ef838b103e030c61d8c83211e23421c5c9d3075a1fcc4258acf071631c2425c3df0fe6212c0638bf114ce22cc50d88411909286e19b866f09da2e448638b689097274c5de8aa310962b5c32e89f91581212e33784ed0706286c5c88a888fe70f7c3f9884b018e2fe445f8841075a0cdc4a28c949097030c4e98bbd156a14144254899a1ae1bdc1bf9370910715f423d47f38fe6220c0638337218d220e1c187f387be030c3f980c711062f8444c84831dfe210461e48838fe6031c2ce850515b62f0c420909111052b6e3f9859d1dfe120c56d8b96978714148488c068fe7274c06187f3177b0eb41c5c337071521061d68337046e21049754bbb89a6125a1c5c38b23412e661198606972f2d1c2e481d512a12e4617c86a09713169c2c44b878a92158c4b24b858b4e42425b7c54f0ad2254a11bc131046e0d5a4fcc6f10b3e27e24e9c33f13a52db65068c1c93a7207c4e94b5d9c7618c255dc66d15670be434f4a978ce61a7a51ec11f0689284606085b893a705dc06345cd8cde1c8a2b3d38b0e050bce2698494818f0bcc0638ad901862acc46a8ac0818f030c1798567157e0f7c5578ae10a0a2bcc06390908acf0bcc06185670b9a030c1ef82f30fe729445068aa08b9b208455d456781862ad446a8ac285e70f7c2b387f313a62fc463880c3183e0bcc2a38c4885e7299c641844b075a22d445885f30672102c63f931b190a13b433785cd0b8e1a8434e81ad0b46038417994050c99274e4e98a11147a141454b8adb8a8e2fb42419324952f2fe450e9090947b423c6494a1193a623445288bf90906284451e931b192923469978c93180a4e242ce88d093a7030c4e947f3952e2b6c41080c30fe62b6a140c56505012b6e0618c1711aa30fa54bc3df152e294456d4b1f89421a8256dcadb0a0a421c58f4b5b8cba4b6258fd1df15e3152c5f24adba716477a552c65d0c152a5e5528a97018628348978c10954b2a5c0618aa4955707541f04aa597ba1ba42ce872313ae19bc5ed931b17bd2a5e0618bd7018630942418a11136e309c611865d25b2084c402cb25210d159e1ef856710092a5608f8942900b030c54a880514a22fc45db841521a23122402c0c317f22014638908719252a5660f89d3985230ec5068be090ab1414843456786720f7c06183ad10aa19742b391df0aba15849c68bbd170e25145d64567a21a274c2b391df08ca2e4a548c6e11521274e4e98567a3be159c5c28b91141a2e624e9cbd71726305c61291df0906274a548c5e724352946282925493cb08d43054855875a2152420c5eb0bd24f4241fc66317f9207661d924f186d2016638850518511ffe7628804818b03149e8439d879605bc160c15506dd08a62f0866d0cad031e2cd8acc818705dc1d682290ffe031c19b813506a614d41ab83890a2e146411b90970176030c16040c784521ffc063839d103a4d8441f89050aa62a5241fc5690a9e242240ec22926c208a40638711075a27943ff839d10d216c440e883f21fa210241fc869155620fc2e3481d90d22a4452886f521922072528caad15ae2bc454e848314a12a465568ad715e2282457648698b3e1674560484195222a5456d8a968fff21a486a439d959e2b0c552925d15bd08a60638841026a08a41ce87ff1407242c8ef40c5818a0a1a485c84f12161564561484f8ad61544484484b959e2a948438ade908314dc2c085350a32145c36b839d0452031c3038841212e210e02e806308ed21068f887fe907b2b2c84289128fff2bcc56c8aaf09062c7a114c5b1018e197498d82290c061b5c2f585e90a6a12640968133026a00c485880c5108220f4427884310961a442ce867b0906418a160c09f034908a632e8a03058202443048229046e04d43ff8534969f240c2a98a5e968b25ec2a98c48968315ac2a8856712712cb659685590ada2e82596c93b0aaa2592575ca67225e297a572c021013d2b6e241907895ab0b741434a81846a181a535cc9114d648c45b74a21881a00c2445ca2106f10e76331888b0a6a0e740cd84b6873b198c1ce4a318dc249ba063c177018d283624191e293b7153c2e448c38b3e153c2e3483f89da139c5e7440b8bc219ec9059112818f28c44ed883f1502031c2058a0d0cde230c54dc59f26cd230e506866f075a31245f18a5709da1a8417882f911862d52506cc8317de13b4622859f25ba171c6838c7a881732142058c46818f031c33184b7012a207c4598a0c95030eb4388931b13ca31fc64189558bc219ec92783bd12a928c6518883e8d671c8c35985888817102c3c64a63875a1b84388926e93b720fc4ed8a3114c62a0433792fb0b3e477c546c56b12c52a069218c4694c725dc52ec56b23bd29462739060946316745184a4f8df2092c2f3862c946316244a6c5010d762532504c483136d280e32e8a02912f1bb444b49e58cba360a41fc9e5141220fc637866f146231c461f86f1259e203a518c83f146231ba526c3cb06724aa2518c6e91156443431e8c6b0bce181c11a82251e59283630186d70bd617a49e985349413279441f80c7141228343378a1117ca287e2d39366942319bc24186550d6e421a506cbf709061e3c6284a098cc6280e25b819b13f7198c82549458906) (q (ReplayFast.packedGroup 6 0xe0e1c187090dea1bdc383870d10821ec45d3470d97b2009a383c7b118211bd637b8711075a009c44987090e0e1bd45ec88410f622ea2383c6f70dea2aac0138bd90cde454450f8b3d146a258c5cb85f9265d1bd638883ad11261bd43d88c128deb1c1c37a866f143e291c0618c0e8e0f009c3378a1f148e2e5c32287070af22e3a384c711075a009c449873703d205dc38486e70dea29243868bb3188a320463d8645085a177498a470d901e1c3463e8aeb17691c363868a61146e18dc94e4a498af21762386c66f01862e5c322838d0e1a2ec2407c80f149128be06085ba901f3074061936318311cde38883ad004e224c5a586f7101e0ef40bb8a2f0e6e311437885030e4e149c2cc8419166e2eca39bcb3f14ae2994337914286670ccc39b4b3fa462311c37885030e4e149c2cc8419166e2ed2517cb6716ca28bc3378b970c8a1c1c2bc8b3e96970eb43888893101e0ef40bb8c1d149248c45a54b6d88322e32575c4190c764a6a50bcb6d1891104e9b7897a872f14141cb40c38c6e19b45cb40278186104c0138a17103e322c625855912f9285e0618413004e207c8ef8c8a8827030c40f80270826327c50b855118ad285e013881f0186104c50b4a0d8bc2195a424c5511091104e0bb84130186009c9218c410b3a478c5068fb908fa2f9c5ee8c58909315ac4b344138186207c0138177082631e2410d20907b5030e19c8aeb1042030c52c908511f5030e575884901862fbc8ef4b878bda4d02575c81f104205dc6388849103e20840618a6d042e242c40f8a1d18a622fc254490b8d9a31da45fc6f1281d212e10b8b868187212c061882115d5212e8ef80c29093212c424890b117d212e1d6884b1092208445f8aeb96de302c2ac8956917f477c424c821103e2b84410881f075a030c09a8357117e2f5a410c84917d62084575859d17ea2fde2b5855111f12fd610b888697df15145dec2170692043c29b484f8cde2ef2410c84917d620844274beba3be21225f2c38110892bae0bb8849151a477a526c21718ed22de10b88b70d79212642485830186207c4108a4d0b3a2bac2c48ad3842e14045694a4da25e2b32424c849103e05cc0bb8c831892167c0b7920121ae293437c89d718fd21260bb881f1892167c5b4897b168a4392410cbe3018620844244be3875a212e09a884a951b1544546488b82aa2d849e483bd11152f5e118822317ab41f429a4b51844608c40184a518df2092c2f6843d0c61267e0ca83529093030c5a891de8fcf10fc318441f85de0bac31940c38186207c0138c8b186205dc5288c78882744bc62d40c38672030c0b9881f0826324c1d6840b191e480437c90d702de2932061c81f082629b40618ae1042e2f545b8817718e22f8c424441397aa104c40f817714a2299a209c7e717aa030c40f8177133e207c0c4920104e2107c5eb8412883f294456c4413842e48d420f84130bbe457432b9373053219f406b80870e9a1f1452884848fcf207c0bb8aeb0672207c5ea81770fce267e5288c828fcf0eb440f8bd5018605dc5eb840b0312294456c8b69042e267c91a8419083e1f9c13883a5077a1e3462447e7842e4dcc83882990c9e035c043919f0fcd2f5e5069351042e2b62061cbd517ae030c19b83ad103e05dc6388c9322a211f4241838717f20d4c0cd84b28187207c5eb8a6d17aa2dc40bb8c711092030c1098be3a2a211f44b18c9517bb197c2584bdb8cbe12e25ebc39d17aa05dc40f8bdb14a225ec2af81d517ae17225edc81f14a22da25ebc59f18910e760b9920106f6435c1ce4bd5903e30a40bb8c1f225e30525e7d09118012f0e70f84f6977b190c5cbd26b0d3e0a44442427d859209f25c5c0e50d320b3c88e4b89a7d212c25c3d2350a4a0d22424cc9318e229b44248bf896df15942a5896496db208c5f84b518ad60ab2592c65f14812b7e20d841917152b6e1de93c88f63142c5c445ad8ee21ec42d64ac192c644d2555c645253922de28088b6954716643934a6b80a635aa50dc54710452126241884891a3166c468437f8dee0dfc87349d38abe047c7414977823e0d224b1c47d05f20a7c03f84b2928b0be455548d18aa6172245dc59d0b3e311a459c6f10b9922ae3378884913316742cf89629127197c6c14887964a1622442c5df0cad21e626a92b909350afe03182be90ab085c1a1484188324cba3f9c6af04be11da2b3ce3b08910e2e20a904f209a12847984237809e04fa063cb6f171e154c49b40c5970e2e842a6893a804f05dc01340c386fa3412014c4db0b65009e1ef802707161bec06380c30052210444388791156215445d4029804e0e2c37d80c7075a00a46368c6f0cde1ba419b872508160ef463586f904960df49b84029804e030c1c586e90052159c6124029804e0e2c37d80c7066e030c1d6802917ae25146134029804e030c1c586fb018e0eb401486e9066e1c0c2b28945128d00a6374907f0e05009e1ef838b0df6031c061802700522104410889280530cdc0148c1b17de32042ae84ed018a431c5b240c5a3ae25da014c3370b3a20845ee8c3909da431c5a885cb03aa2572013c0c3075a0e2c37d80c7066e08dc3f98841004e00a4062882d077a4f1c41088848fe7030c1c586fb018e1fcc44c83370cde20845248bd509da2e448638b4a9133208460e47f381861fcc1c5484b86fa) (ReplayFast.packedGroup 6 0xb127c3c3b11ff53c761678f1c91270ebc4494f838cca41d27c0c6630c11374e0e38dd29e23035c7884c25875230927bec0fd10e50dde069837688ff01f423f465380ae458a13dc27b0ca5345630b8d1525913de6231803b00d1269e4d383e09eaf18cc3168f558bda11027a8c22f25b13d3e0258076909b0ed44264249849218b27a3c3b50e393d161958f4182360d1279dc2e3247d2a0637c92d50bce29445408b3e9e633db475a81591f1d3cbe06480cb0d1934968008fbb1e4e34947f047738ee60dca796c25506e91a1618786850d593c7e32e90fe9e1346dc3044f058bce276637c824b13b13bfe073809e9df317a43014eb1876607a48ee4ea981a64962575c65d0d5e19745318321061e2baa753c21316fd2bae305860304a209745754b3d8dd22cf2312c6250db93a8e1d981e903493a862bf85d89d371be43184e958a2a14640c34aeb8db21b2c5754e79817e491272dc1b5030d36560d280ff245534e62f58c7a9a0f0b0c162830b0519327627389a0992f0cd490e436586ca1b72648cfbf1e520a547f84c8d969e29b2643cf451d423e047494c818a2e14d263ec2911b3131ee32e860898eb3fac7ca8fb098e74e841424c639fda40041498f2698af1f2c3564c4fa782126a1cac3bf0729311636689d898830b741444c3f85ba0a12619c7cb0d5130b60208d94984f08141454c25866e0d4a611c1bf030d307613c8a7a949331245248c64982f305c7a38e9502ba3d0260dc0f70295306618d82c4982f305c74d81631f05305e0ab81591d4530465798a2284ff194413f4c09a39202e25fac3751cb60dc25f7ca1d1892167c6384a2f817a28ba59ec6f116792fae177869097cf0efc1ee4be39a86125a5ecc3bf16112f5e37c8b3f0db92d06594859f16452cb65a08b2c97672d4c1df8b1497630dd45d3c1090db92e2605f80bd07a92db68008fbb05223fb2579ca8504f22bca5a5c45708de3ac259fc33b067a00c2592c05926252266604889895d70dc41ba81c307a915b659c867b1669122e245856c955741f4018812d0a65291e04c84b4946f1b6c1b84393877e0e4a44ccc0b0b4e305a2adc89912e2169c4b240c78ab6031a4cfc1c506dd242e37b888a8203040408186dc91170cf41b84851877e48da351c4e90d45213e1d6899e8adb15b45a9448b9216152c485856512550e5e0b98545072e0c94013439782e615140138177072e197c2ec85d1032e122a1cbc02702e6151412683968e130ef4406439782e605dc1cb888b12ba104a1cbc173072e213c47c439782e605dc19c839710a21c243d88a5e872f05cc445839692bb25742a5856512d5213e51b854b0aca213c4b64a37909e304c494c55912bd242e5a4855912510e5e0bb8413067205dc384890b072e15140138a170ada0be41f081c924b6175a485cc3d0dea3052445c85102e5158e485888b0ac615345d54a17987a26542a68c668adb2d842a68932891712d48a0848b215915862b0856c91f3285c2a5856511f1285e523855911ed2576608855912b915b62b68952849b2174126490b982a25842ab8b9c9117250c2a4896e8953295452f854d120505ce4ce91df02e50e0e31c864315d9093629885370a2e17642e8819f215a12ca0b9c24d004e05cc2ec424d870605cc0ca853682e7285c1c186e3004e15d41268b25067205dc2098aab146e05cc48584a882e70e0c3718027049a2c9457583bd0aea05dc20981730baa166429a85011116421c45f8bec91174b946244173875a009c12683830dc62c940b78575142e05dc2098aab146e05cc0e48c77077a1b3419c83dd11152bae1c186e3004e09345928575142e14bc0bb841315d62aaa59ec6ef18c12aae5668ad90b4e2b3456c8759155d1c1e3358884849b1c1c1c18aab0e0e09341c184a9166f1b3429a4707870614bc0138575142e15cc0bb87070825093619c824c8e0f1c1c575cc77146f085c51aca5f0f62299a383caf514461c1c54f424d875a0e0c01386e30e221c74334824d07a605dc29a8195033617548ab84b2849b1c4401383830dc60eb438e866902e615d42b986cd0a2e1454297816f02aa0f4451b81a5258a175404a808f0b76443c858832709b6093451a824506e928d6575835d04d2084c51a4a37804e0e0c2b985750d9a1b5c28a816f07a205cc0aa85cf032e12cc8649195166e0dd41259365004e0e0c2ba8515096611f438486cd06ea092c51b4b3787a24654864847d15d60d743848635146d2bae6418adb18c92b0657a8645153d2aae36d853494cb13548d64a6184da48e41334a35946a49ac5e98a578c76329a445c88b16d1285e50b83829493120c5f64a37936e318437a8ca6946b4d249354a17866e2f8a4cec02712c707a41d683cb2555224e1c391dc8707477c1c1484196a20d42407c41b16d90e0e19c83828e6f19b4902470d94fe085c57a47078c8a19bc5cb45cd8b3217421c1c383103e17340bb8a17133a1ec45f645cd982a05dc1cec7b1183d0e0e1c1839c882731943d88c82873b1734013839d072e496c43e439d82ee307c624839d08262b622e6c5cd18ca1ec40bb8c828b9b173432f8b888b9b17340bb8709072e1c1c3d88c668e0f19bc50f8a5f0e0e2d82384c3ad18923214378866f0e4a0ef41d2827111091c1e56085270bf22e5a2e6cc15187a1bc40bb8c1f0b4e173237ac66f143d)))) (q (q (ReplayFast.packedGroup 6 0x3b7a21ecee90c1a0b2c5eb806505e233c467791d1097e130c2608ee51de23bb403187e11daa03cc6f78ee10fea3b4c0e2843d1a012f5e001801124fd1f8630681bb09ae018c3138ed91dde0b2c3f080cf1dd203b4744846f0c3a3b9c7cd8d008c3b01f425e91d0887b10f430e860d00c6486c8af874100d600cc0aa810917ad3e6e07684d70ece11ea3f0ceef0c4e3b64165860d05d23b6c03d81ff231e144c3c887d90fc23ba478cc4bd1a023b9a3f0c1bb09ae112c2dc85bd1dd21a6c25e84ff1dce1f7e24e88168b43164c24d40099f363c743078457059e1a6407284bf00b6002421a87c122f61f7c3f087d30c96193c78c84fd22ea16848c040098d320b3c072860f08ae12fc02d8013001210dc3e0917b0fbe1f4c8c0864f09fa16861e185a521e900260098699059e039422b84bf00b600243e9918109fa168437883c30e4d002600c80090d320b3c0728f9b06020a3c30784570e8a3684035823f1d123b6412a8ed70522435c76d4f9b8c1e115c34c80e5097e1e7c3d2917b0fb2485421b8b7b09fa0fec200859f093a3b9c1798eec99473b7416780e508b2222476c8ca31e37094c76f4ca39dba3bbc30784590d3212fc0728ed7007201ac78d87490e961f7c3ec864f248613f2610c4bf1dd11e863d583d903561e82525cdef0ba128661a890e900a604ea4cdc5650ad630824cbcf9b16ed23de06d8ca291e3292c85948dd91ba23c44cd811f132d23c608d811d1431237647b88dd024a23c27bbd2331eed3dee9f08f7b09463ba29f0c4a5093e3b9a6abc0df1aae439a9efc3fd24294d2e9a58c9aa7bb12fc2e2845509f94f6607b8652a7a73a1c72e86171bc144c60699130a79f127c87386510fa21f1c24350e7893e439a6eacdd50c22184c7304dd59bca183c6ea53cd9c3e13e29e3c01708653eae0e68faaa78b042c0bf53bfa39e0ecc09e4ec388b2113476153bb864209ba9dcc24b04d94ede1198e18a75b07340c653ab8ae617625f9c11b17e54ea6456919aa74b15cc29b4f878cca3e1a9d0c5730a654e7e1d79062a73709e444253918b321c8a84ac66721294e362508b90a71717849c353898bc219b49c3c2790cad4e1610982baa08b11748225275898a49d2803c25b0c613f567ea8613200d4e0e3f28790a7030a4476e537b9dae17e477147078cbe1c1c3535173876245ca863c6cb0d9e431a9bac3170cc21aba9b9c6611b054dc69818f80a31700b428d918b0b2d4d9e25a847d251542062479080a6cb0b0c075809c844f17ac1138f80a6bb191477b432f865e04541a25353930613b44a85333a6662afa95ec6df0dc61b9457a92bd18794d060769238a66b118c7274ae78dbe1b8c2bf4ae38e2e1aba1c1c38315c618f4573533388362aba997c59321494c9606f80dd1c1d4c8e8e3862c829b03dc0a6531d83f6090298ac6b906854c4e2b28908a60f07ec165823ea5df45543d752ed835e306a974c0df1ef14b9637086df0dc630d2970c63d130d4b5648a821713114b364f4811f136930d66188c3d0c6e30da615c6e10dc630d431e8643185530d637086e3185e18e461a430f861e091c13652cb9e761a9a964c56512cd4af608f8994a5671be41bc52ab836a4732954c38710894a7e1c69172a53b20dc1bc4f9585e23e5294cc6e321291026204858f09354a263718bb186e20dd40e18bb102a94a169a18596a4fb085c94a526f809e028a79dc4db1e751cde31f8736a4bf0cb41a2525b8dc64966387871c9dff012477f52558cde195a7a8c6651ea1492e26d91eaa48b198c3054e1986fa386290ecc61131e153461b521b85ae090a51bc6cd146d485e16590f98c2643e2444c4cd11112c0601d83ff09464ba49094aff84f22bfc2418b00a427034c035520b8356038c3b1520785d20a32902c3810496099a359c59d0d6517ee20b85faa34f469c5af403f807e0a5c9998f10a3d70bbc34647a183b61dfc3d051d9806a02128ebc20d05093d0e0ae8f42a3930a4c16482fe9b5336a417f4d279a4e07721c4c389213d46de20084c5086946be01a8068a35b15d438551a188fa165a8cac0831205462e0e0817ea3071e8c3de4f0f85a23c3a6f8c1a91be205228bec07b05920a4488f516385920c123dbc7b70ead361e0718d86a2af012c09f515181da07d28a0c4d108061122893c61125961e443f2864aa1f3453c21a90f3802600642894deb88aa37aa787cf0f249543c69628264944f198451346778e361aba2d1c6770b461c8a51dc0dd25c201aa47aca4523be28ec40f88f51489439e25e84f886af0ea41ab48f58ab223d2868c2330bce431e1a8871b0c11292e52588fb0aba23da859ca5514da157c4814a4b8ad6159452544a991f212a264bc6e5192d425e31e910ca11f03b40f7508784e2366283fc3cf07ed41861d79060a0c70dec874506186f638627cac5df1f2a17f2826c6612545412e30b861120494126165935ca01b06d40bf4ffd832e06d40bf802522952dee0728b7a9ff701548be4feb81ca0c0427c87d90f493f3624f93089f9706c429d8c1a889f132c2274fc9897e14f42274cb1898a100421945c18b8206b46584fc7820a22826bdc1b11af53f1606e806a9f87043c8fa4fb98f66108a7d9c21304d5345626681fb1a29075e06d81d71a2e01a2752c15902ae3a927d8c6d90d960dd27cac885042609c415e4f89813a) (q (ReplayFast.packedGroup 6 0x28948c75101a2023bba328c6511ddd4c46773860d228122269f088891d114b0e6848edaa267486c7744629899a087474484592266183c77746218c4218a436e4151815e35ec0a481511dda14f42dc8eeb0b9e4c4476a52ada55a34fc76e82cd270142de01692c28c4b054485b8cb08c3f187c31252ad9db20b4476d82c700560a341688edb05ae0e84770524983624fea8e8c105015e05526f5c1ad22e1169630882d9047e1e443ec85a486cb1f0c771921b015e33c46778fcd1dca12fc9ee8fc91bd61a64769849d1de24ab40aa8edf067a04241b24fcd8896171490d8eef0d361f7c27f4789a4363b9c7bd84bd09ed110e26c80af05c6502216ac2cb00263b5407084d90352016423982d50c1a110c8ff8dcb07f63b9c7768ee3249248cc3d793091ddd0b5616581fb047e1e243c184d91a0211047738ee307f63f34777416981b605a4034427f85aa09fa0eeceef1b3a100c7718ee909663dec2308934815f474474480af0896506c0ee8ee4a3a302bc7748f1b88c63b8a150c4731a0102be77480af09825072057c0af281d077606580bd1e3502be774921b054207740578e88a28b11cc78dc4411ceb008c03b40af9e363b64774921b015e069c16b875c9be7057c77540af9dd2486ca0d8ee51e363b64065807d015e3b9c20181bd037e07047698ee11dda451429d844108e63baa0eec1b51daa3ba490d81dd0006003c0de81bf1da63b840ae93591ce907760da8ed51dd2486c1508f1b1db2069c6f991d11dda0b5c16585c31dc2504c03787470efe0f6c0ee521b81be038c9f742a18c1a506c7728ee928423a240098ed5284611cc7778ee31dd6171490d941b1dca45047748f1b1db201640d380c91dce3dec1ff84f70fa61f3c3d987eb1f9a0b441658ed71db63b7410282a1050d508ea0d8ee50196111aa10d4211e363b6416b940ea8431834a0d8ee5034e3b8c01d8ffb243701f490d541ba83606f4769541f889a379aa0dd41b0a7e50760e08eeca837503c77481b51daa12fc0718f1b1db20b5c9ff9144a82b111c77254138372070c76a815d1da5503e0df8ee0841b08341464df39e363b640d381c5038e06ec7698ee11be63b5290dd1411dcd3c6e90d916f1e3605748a853f981c203749f7ced500263a2278dc033037e3b7c1b18eef1da63c6c90d5381a1863b829bdc7770f8610da988c15d22df00cc7444f1b9a7e3c6c7788e8901b63b840d380cb01923b7416683d922de1e8c18286930d193c6e74480db1dc234fc76e86970f7a1e7c78d874519ee3b5a69fc2571dbd194603180cf244a0bac1708edb1db23b7403d81ff1a7e037432892d08b4b0b6425d84d709a23bb47748ee708de037c30e85a509f94c3606f8ffaa587189c894c4d90891449e22e8613225135361da90e88e7703c448b4241897a0ffc243421d84b24f8c76e4013802600ce12d8ede80273bbc0768ed9224e004c775821d1dca11cca0790b924723b6c01180331dae4dec0ff873a843b004c7758d4d1dda3b8c8938ed91dde03b4309845107fa132c21a87c122f644dc3e9918f1db60ba410e8ed3122e13547748ee727de3b74072869b21cd087676c8eef0c26004c7758ee308a20ff46a68eed099610d43e091370f7e42d412080151af5004e77491271dde03b402e80131dca1364a078edb237a449c76c8eef05c63b74072869b216607fc1688ee31dae4dec023829126224c3410e473ba58618348c787890e763b7c10e82632701449e7778ed91de23b8ca0993f91dd611948599126a7f33bc4a098ee31dde3b649fc912708c23ba29fcceef01da48e42398ee927f23b92a09ceef0d2e4fc2893ced726f6449a470c8e10c9d50462348ee2a81f1364076805d05d246f269fc6130c223b9469f8ef0a28b06bc02b914523021ee46d08015047d4516007801122894a5e34c9296a81b50347694ba7820e2e9aa06c36b1dc14496892806aa2e313048b8540980ba03bc067540583560b343f5540380f60b4c8c047e1815602d425f84bd0982130c7728ee71dda3bc48a08f3b0fc23b72a00d1250485454676f83631da5353602e80ed0376173c771915128023b9477483fd097e113477793f909b6033c16382e905da3b6c6a68ed8a80311cc6e593630b014ffe3098eeea7fb00e432553e789863bc2325c0df00d5017e3258434802703b49f0805d097e016c02f801308023b9c9fc93e709aa4ff43098ed905da033c0d381bb03723bb477085bf26764fc29fed3e1097e10dc29e93fb906e3b4a02fc05f27f33bc400493f080bf03b49f084bf27ce10d421986130a7a14e476c8ed31dda0bb40db84db00bd4f9e07693e100ba12fc3e0917b226e1f4c9fc93ef1dba4f9c9f453f9a2f61f4c9f084bf09b63bb42df93e927e33b749f7c2631dbd4fa6072869b09f94f9e2df8eed0376033c16382e905da3b6c76c81ff0c2608fa9f1c0091ddd4f862268ee2a6230a44180464b91c2192a93fc5671dc910262698408a43706d476a50c386ba3b7a7cdc07b2621375e86182429b03039416c845911111eb62c990c88ca318448c787910f5a36043288f9b1dcd36066eb851389863ba2173c6970c22144c03d80111db636041d082e7051e0a22289c2cb00b2144c88e81f903fe0a3c9078edaa167098476f4f9b9dd2002477290c921663e6c77050b38366164c7764f9b8b263bb40d88ed306be) (ReplayFast.packedGroup 6 0xbac8a8853f0c4a32c400287c30e960a3215fc03b08c6355a02ec05d1db90a3622c864a80bb017477741479c0a192a02ed3fb00ba02bc30886131de23b94086c2e3057d017602e80111d12018c772845d00c23b64899810d1dae097476f410da63a02c601c912480bb4fec02e8ef1015e02c48ea8edb2266463c8af874100223a24a0880111d1201ac01d8ee281630b640088e89097644cc0588ee509ae13447748eed1dce1a54237861d0b4a06cc0ff8ee11db60e8491e81fb1dad02c622e873c80bb004474480af05c63ba4067921b0976136426a8ee51dce46cc3e09137225600e476b82511db200448938e8880234fc40088ee880670a340bf4011806602ac0578011028d004e16584bf08ae184c9f487d322f636846ef401185964fe477780131daa06a40088ee5097e115c87c4011887a004c76a81a905960164777869b27f2004402e8eeb08e63c643b087a30f7a3b8476f82e704c23bc416a8ed680bb00440098ed503520b2c02c8eef0d364fe402e846b22e23bb408680750162130c25e8ef11dce37bc7e68ee123061f5a058c2cb00b24272008c2cb1dde01f405880111dce100c26884431dd611ac9f487d31b42289411f444380fa0a84773443d80263b5405785bd0b863bb421e807d0b6e3b9a21ec0131daa06a485980131daa171477585c31dda16f49fc8eef1dae07ec21e8ee509ae11cc220857b080a14d221ec4bf0c264b421b2c4bf089a3512172cedd09a23b9c26b8eed09b23bc4175916f08de0b92175c1b103665032172c05500fa0b3c25d9233252d0b7678d8ee3228200ec7738eef1a7e3b7434d8d56851b0e3c883421d85961d146d0879082a30b2c9fc860d0c3a10f4773414782aa3b4a055c0ab1dca3084774913302a2051c76c80ab1dca041476992ad043a3b540d48364843b02ac77281471db24f84012821d1de2110c7768f3b1dba004c74493ff2091087677480ab1dca051c76c8617226605440828ed3255a0b740d48ed5002622220a8d13301563b940828ed30a7a3bac0a38ed908863bb40128151035206bc76a8ee10026173c3108e891de208747748d811dba48fc1f592c0843b03343b3415181563b940a38ed902a20874778828d27fe4ab40a3875d1db108760a38ed901563b9495686170eba110c776802d00fa3b9c26985a082a3110c776802d019a054403e85a11dcd05460a38ed9020a3b4c02b92ad230236840a88ef105d24b0a0a8c0ab1dca4ab430b8242828f110c776814705ca3b6c1768ef100f64ab416f8edd27f20414769805705d63b840d787630e62054406680af0b7505460558ee50b06164c2448ee6828f110c77681051da64ab407a8025015e44cc0a381511de20a3426d80cf0f7206a40d78ed51dc228bc2dc817d03d60f520a8cee9043a3a240558ee51a7e328a0a3cee908863bb489980ab1dca041476992ad0a7a3bac249814702a23bc410e8e8902ba3b542e785131dce01f43144151820a3b4c249814708863bb489980ab1dca015c95680f5051a136c3b890b502a1124e7749133020a3b4c95680f509263a240098ed503520874778828d0ca50876055821d1dc9124e0828ed31dd244cc95680f50926194c0d793808c43136c3b3451389a64cba249c0ab1dca11642218eed005a02bc03e80031dce01a4269859309261d2c2d9849d0fb216f427b444388863b6428981051da606c40558ee50a7e4ab407a91330f7201ec76d83a11b61144e8998ee101563b9407a81051da635ec8b384431db206c429f8057255a1ee4a018edb05ca0a343908ef0888744cc221428d805a00ac03d807d1db60a347734443820a3b4c0d880ab1dca14fc9568365a7fe0b72146c4d5051a05f424d42dda29e43cc21c403380663b620eec3a11db502ae0828ed300ae4ab401680ab0976135c26884d91dda3b9c7748ef1036201f490d87630fb20774222844b1dc63bbc34a90e683bb02ac26b8eed020a3b4c25d81b11dd2486c07a92ad09a23b9c03e87b900ae1d8c3ec84d91de2030400f843f00ee3a24777846f0d2a474a055c02d01561102086c01303ba057c76a40ab821a42d43a383651d1202ac76c82dd1dba440477142dd85ba144c85b40ab86ca3a2408690b50e8e1dd489b844b255a1e443108edd01560b721b2c10d0eee1f64225801308e63b547748ee31dd617143c483651dba0b7422193e68c43112c956862100d51e467e28621800e08f2086c44b020a3b4c01680af19e233bc9ac8ee11be602a405a81b103523bb476a80130216043474486211db211243c88e45245e19463288ef08f230b7476e92ad005a02bc6788cef0892183472282431de21e4434c87d909fa16f42dc462185d618826f9d3591dc2112c0828ed3255a03d40168025029237cc2248e890c1a057476a8edf1dd2486c3f0911506ba3b629acc44b020a3b4c95680f5005a00940d78149089218346f98e8902ba3b5477487e1243644541258ed8a22b2f5c3ae4df3802611cc6f98ed485bb04147698057255a00b488a82df05c20b7476c8ee11db606bc03d93592266460288ac1051da64ab407a8025015e033ca0480d101e23ba47448ed502ba06a40a48653216a000c3a38f1b00d1188601280af019e0414769802d19e233bc0d881a91dda3b5488a810b0c414fee69f8ed8a16f42dc77853ef81e23b540ae913c8c43188422453599b42))) (q (ReplayFast.packedGroup 6 0xd49094e0582b63f2a227c539089d158e33085628e7f067c39f475b832a1d6a6d2c1bd224134ce36486d10d0e18c426c870f219247ac05c4d079c721c3c86480b8988b19846834b8b89862e2a5a2c51b1889213e19b884e951b2a345a24c19803e34ca2b1c3b1183115562aa8562975b0cec6d24b9f973e167c5d647e38fc6306a6fcc0e9266137ce02990e29bbf217409e4d95852647626c0c0d7261535ee1f1871c9aaf0ba48bc4d518d9a4d6a51fc65d0d0610fc51f4d458d961b6436887309a7f04cc0968b869a2f198494c4cf7804e199c5204cf18ce61a720f2c3b3063e07941fc475f83761d7a564c3b926e524469fa8911159133be1c082dc9947179c7c04c9984964ed263acd95058931ae1df93c89843199c9bc4beb8dc24b8a5efc661217917ee31d85dd0bf52f5e08e9292978b04749524911a10a2442400c66507620c4c4004b9b842e227a5c9cff31e560a4c8024b8f92ae329c33d8ca892af19bc3398ca48c37178433d861a8ac3020c14f455592ae15542b0495792ae15642b28b8e92af24dc2a58938818f4b2c35740c5818e03145c989570aae302a5b7c37d02792d2607881f4964b3e7c7c5815d1d5507fe0ff8f0e95f712fc27c4adf903e297a3dbc04108421edc0434a83a62a17f252bc67b1419288623e91ba8ca7016c329487782a218b200ec01d1bde295c1d983810e7121be56f8b9b082e2f7a39cc31f07f116e6029826a86f704cc510401d94ae0ecc0d290ed038e136c2dc873907660bbc26d8ec9003a0fe4352868c803b007407f87ff06f64eac09f47ff9d8a21dc3ff91df0ab221ba52bc2ef038e136c1ea81770b75289626d8bea93cf06a40ec49e582ba2a0a352c6a50e3926ce0b28d6291ef1b6497545f18b6e17c486e8021027122f60bf81850382165a444cebf09423af23fecef31f251f8603f829318e91f0671d84408f7302fc6fc4791869a48aa3c4c0e90141170623385c11a2e05a23bac07d24e91dc61d8866124b51d9e07f81808eb703fc0da81808e7f03a439ec04f01391cc671d8444801300249a787310c8e190464c4731a69e32842f9934f14ad194e9ef84cd0e7d19468e286068c97145c4ec46298c0627948e246278cc21ff2312c3af20c2014c8314621839a0f721dac3b50456386230ec3af066a41841bd8afb07e1185e36e92b3021205522dbc02d004604e22d2c5a5023a047c4d945a593ce046c55e45a194fe29b42768a4488874ce422185650ad6302a249ca1502362bd2244c71b07e1110e99c8c532672157c60a443d887a419c34b9008887b1a5434c900a86c3310c2cf8c6a86b722ec6374357874e0fca18cc1b5211d0bae29a857c855b0ab44c189610a8e25ba173cf3105ce3cfc0b38e9885cf05840ad8e92855b0ab45b78956855b157415642e58d9a1b6c1b942dd8766479a16cd24b06310b561688f9a85571b947a3423f8e22397c1ea423d838e16e20eec667148d054636c86cb06e102ee26081b30fd502d61779240815f04f464340ad80963852019c0e31c21004633384b880132f1477d934917a5001e01993fb1dbe001c77791d11da6004474480ad1daa057400480d1015e3b5c67b874122be0b5c77080b7018233c4677836106b64c74893860d24fd02be00382cb04ba3b72056c00901e200ce76e8007059a3b8416590c31db1001e00380b523a23b4c00480d100223a240198ed927de001c7748009017600443f080f280673ba46108ee500223a242618ef10c4e0b72003c0071db2430c0194061866e0d5a003c0071dae07ec6a880071dae0044744803923a23b4c00480d100ce057476a8061245d001e8e88ed300120044744800702ba3b5491780ad0e820182056c03319e233bc8af823d1a1207e476d920f07360aac38e40078066474476980111d1202b41eb80070e8e02bc3bf8ed50352064447b4007801203440088e8900ce05440018006815f0fa476f40ad8066002405f80af015a001c0a8874122be0f5468481dc82a300248e88ed303523b5491780d100223a247bc8ee2800f054476e91d11da6002406880c100223a2402a87eb2302446c59287411b42001c037823f089610b43069414815b4744769800901a2004474480ad227905468e88ed3001203440088e8901e24c0476a40339dc200cc77140ab8b9e144a031c149227633da019c063001e000c8e88ed3035e002406880111d1200cc76e80f11dd23b54231815d24a201a2019c06300fa3b9c03d8edb001e474476981af0012004474480ab015e05449178ed502ba0f640a48e490eea06243ad803282a3002406880111d12118c0a887490e961e8c3ec8eef0d3613e4180849d051e22f20a8c011049e3a22031d1d11da606bc00480d100223a2402a87eb0e823ba4030c24f1dc501762a8855d169100260308ee50012017426b92491dd901760308ee500223a2400491d11da606bc7708151015e018c0d88eed1bde1942004cee902a20184772805d00123b6416580111d124fe4771803b08c63fec5eb807d2621093e01d84630c9505467718ee900223a2405a80611dca01740048ed9097a118c773815122810186774805d00123b6416580111d124fe422c84bf27fe1cf2004c00905da3bc402e8ee900223a249f18ee5049e0b72004cee900c2017417880111d1202bc777846f019e0b9477280091de2136c26a8eed1dce) (q (ReplayFast.packedGroup 6 0x18f48428984804b3164949802523e20c920b2c3b303d20e041f983cf079a4aa41fc4025a5264a5c9568025210a2d62012d293252e4ab412586f90dd2009494e83bd24260f6a012c02523be15645628b1b077e0cac1ee816506894ab612586490df2256449e8967125e15cc5288aab15b725cc635892115b64a72555c6e30e1e14548fa8bad02662aaa94bd399252d4aa618f92a9019d4a7619c929ca55310fc43e8def16214a7e2d7887ca52f23544b352939092312a012c6f9076e0cd4012837d04962fd293fc175006131664c3908518b149d61e78154909321248ef524b84960dbc37c83711116294459f815500e6032405e93b904d63bc4193450787960e0428345b98b7204e2924c2cd01752e1e1de82711f312d766828231076a0ea437283390e221be41258375183221045c38b5c9e333cbc78c5233866a4e7c91980fd06e9490674d8e3b13b148fe562832b1e82259a919cb5120c1312e625908512f948be17c9104a44b07ac39c52218462309490dc0ff02753bce779902ea1e30cdc1c3884c952b2a5454f4ba1875e4aa25cfcb9f0b3a169c5d04f39862643c479c52138d2e1c9234fc66f0d3d484601c92fea41f074c952512b8dc6424a814c3b11cc940565bf8b069e4b345c0134f23934e064a790c21702360d222e6cbd3128242145d443158b9a1622184c309062a033a43cc6e310f212c2748c0df22550a0e8128f29207a40cc7c8828320393a3e7928e8f0942127c7904e8fa02a1294791484390863a4424f84a51d1d3c9679290290946405a2cdc59b0b95479e09a8c24a3b3138c54f42c387720b0a8eac26b04ce03bc03b4b0396062c1a325c6d70c9518d636b86db0c69474e9358bd0a3a32f1c8e4c93d210a2e8a8e2c1351f25237e48288dea37b026c259472d863e1cb28d9c1eb0bb12f5607580a08fff1ffc5ea48658ffe21928d8c7ff237914763ff851c8a371ffc28d4df38ffe37ca778c7ff1de134fe3ff8d3e818f1ffc06346058ffe18121bdc7ff06f519463ff8650970f1ffc5c340b58ffe02d2525c7ff149546be3ff91c48e5b1ffc39651918ffe4f5279dc7ff1e7518a63ff8628a3171ffc9e84aab8ffe2aaa59fc7ff167d2d463ff8b50a3071ffc8ea516f8ffe48fa8a8c7ff24493ab63ff8eaca2971ffc8a5514f8ffe46c26f7c7ff1bdd42a63ff90a8819f1ffc06740318ffe00c283ec7ff20f935a63728d68a28f488c0b9493991aa24e2482c125023a241289fc1cd07c144f641b8372a27730841cb4f9b8dca0cd43e04f9584e229ea7c2c47d17b93b5610b8a82960b0c4c8214b039606190c58242c38cce0264161469f9f2a1a7a746c47d228d39ae20d937c901f2e744078bc690831ffc4204e5b9f363e1268dc71b277d311672d81a4974f067c224c139027a040c298406381ba018a0c1c3a103050c7637c84488617346c76a42838a7e39aa030c7ff0cc20264161904306160c7446991bd03ba134c2468283188a0184048428380560a0c72d4889974e0552421c8891d191ffe40f87fe8e6f178439b47ff90861ffa5f9c55917e544de1fe84209a2b0ff468a5133870209b2893c65f1cc944961d99190a24313bc8a9511b82ba055c65751158a9a433a883d15f0e823f12880c1350a6d41661dc82bca0870ee404c866705893b3605480689d8f14d436d83529ad30ea46fb43a38dba0e8c8eb44539ad23b3422990589d872e3c8214d69a69a3b0c763469da0c61a72012c02d004a3e4c6b48e18a1f342bc833c7a91b8d2b3e59d8645160d18063008c9f277a32a2434c86920ce2b3a879c083000d438e2528041089a0ff41b292ef0845052e9bd814a886f133421b4f9987560e9270fc4bd094213dc70f80889deb106c25642ad88860ab228ec70f0dba146e28e851b00613bce81d869920011ff677987fd1dea12947cc50c389861a6427e50b781e20fac19350b38bb206ec2e842d985b202e2773c99516763b9c5c1509d8b02217283ac829225a0dc2494c54b125139ae71c913f1cd50e7e0df839f2789419e2d38ac2a0c7127c32a504994fe48dc53c4b2b85262caa805c5a511da049448950098a2a147409d4fcd89864a5a7e5ca7914fe18dc5394067806e036c0b180669f372cb45df855312853e4e1be92109f0b2cb44b78bab0ad2314a2c8c591268614ca7bcc6cf0db218b27a5c0c1019607b27a3c4d5092907ce38d81f307720eac4e183b1139627d450a83bf0de2203450946358f8218d279fc5190271025e28c80969e6301fc9c24f1b80fe12da777c0d91ddd3c6617783d49e1f19bc34e4efb801240e2778c221045a00c2777c4a1097a1c7a776ceed259a047408d8abe9ddb2584477812512293bae249899495834f2c5604a3d865628f2774cf4b1d4a3e12773c1cd17cd3b9636c86029dc7323c4eb8c92812f025c09c42d785ae0b4c7e84ee18cf64bea4ddc9bb05753b7e1178aa49dbb074c5f34edb877e495a106c6cf0d8e1b5436d820c9db3142c2d385408c371bbc30d4ed783aa2f9a76ac2cb2441170601d85c09da7038c9ee4ec388ae3b0a764c48f23153b1606b91c89d7f0ec494f4ebd81ba01ba5bdc4c316f52d1636b8b44872f17cc1cb41738be605ca126c57304993a6626292f28483127c1204e8988de4ff26a2c6c31a89397e33390749c7312fca0f4c2b98564b9270ac0d3235d289e18d8a269c23) (ReplayFast.packedGroup 6 0x252c48788fd12d2262c10b8b7f124605dc3ac8974935b1c448a3493f8c8e18e44b9856b1232042401286e913222e94841893e93234eac2b990b31e9618149d586ad0f721a424b9c9730dd21c0c4bfc9bd259230324b5c96b181e15644ad49738c7204243748973181e420c4ad497d8e2235a24b9c6e90c721c0c4b5c5650a9625a240ac21b0cbe205425848b78bbe22da4b3d14114dd212633588068ad715ac625856b109125664be855d12b115ae31c810912ce18e408491df0ad615444b4496792fe477c2ac8c4c92a70e9c1e58be49233009448c83210d5a19ac1de910a925f007c04f492d8df60ab48ef4919804a0e041908918925718e4323893f210a2e92291c52318d124967be836e83bf077c1f949198cee0fc2486c5152509241e405837491cf02f450848bf8dc61c3c28a86dc8c3f187c35643d38e361aa21e8c3d107a6033a425c37106ea0f44706461fa3862b8c30f480b866a0d7c0aa80fd06a517b636b85ed0a661e2e09b890c8d0b1b5c69f85328d0718cc31684d71ea9031e32f85d1018e17622a0cdf30a690d56125859925f619ac31984d706a9042608486fb23be15142aa848b8c9614c21aac24b0df23d5a084c02506aa150412581090d0a1a0c24591df0a8a22fc3c586fd8dfa241c2ac8ab08dfb152c989448b804a092c34183550a821a1408486fb0dfa477c2a2848b117e1e2a37ec02506aa15049ba824b0d061a1408491df0a8a22fc3c588f91016212c37e8953181a3c844ef46fd877a009437e8559137a085c5bf891907a6033c24093f69097152c425480b804a0d542a0937523be042412586830d0a151445f878b11f2202c425895313be239608d81cd1e45212e2b2896b1096259a405c02506aa1504084824b0d061a142a288bf0f161ba42a58559101611ec95990ab0bb1202e19c8f791016246245fd14f0bb11e2e43f93ab252e1e2a341c683087e18ca1aac24b0df20e041908627240a4ee402688bf06aa4d044498238917f01341c0824b0df229449198355047115062a080251406042612586f9066a0df45ae837502120dc22a0c541117e24ac52e8b56917f15049219085125915062a0875d965a477a2a0c6fb049629448ef86fd055a15043ae8965117e0ef4472862113d9239624089ac917f259412586f9117e27b40e68be7253a2c6245fc24b0df24a744d68b19101719ac934475d8df60ab42a2856b0eba0ef486f89bf11ca2aac546475d8ad61bec15686f90eba239486f83bf253a246a3aec56b0a8a1be437d929d1556246c54683bf137d15068ef86fb055a1bf42a2833f004a15442ac8541077a202c6ef875c90172944555875d8ab643d22a0c24b08961834349854111ce1d7448f8809867220dc959475d877e0f741df880b1012072c0e8910525ea1c9416784cf22e21d747f4454194a2092c37c929d1556247c2ad92f486ab00ac19d837124ea0dd2084c1c30d0a0f52012c0250c72190c0848c5f210a263218ad1b3019d05962d780ce82131be4012864312e61ba4323824b062a05945d48acb12da04249cb8c1282cb0c5412586f9004a190c32386fb06aa0e040b28941158215649198541125e2ed20b2c315004a190c1aa83810df2092c5289233122615640b2818912e622fc94b854115ad22fe1c086f9049629449198189157a16948774355a10a0d52084c33506fa0dc41ba81c302aa03f408493a086ab0c540b2824b0df2009432189130dca0cd41be83b516ba0dc41ba8901124a070c11f8155111203f42ed835521d22644109827927b6253c746865a862b0594012864313e2141c18a8b2106563d044b6418581fe06122a0c50b0df222fc2d386d90a8127c60b280250c860c545af896d11db046c9d64315804a190c3238a8b004a190c4b98165067e06248ef85451252156494b89790a160c544b9416592e60094321864713e223b44f98165175127c612586f9004a190c47689f312da477c2b28c13135a19ac37489f1259e4a724f8c643234e1c92476c0250c8627c484288ec93e30094321864713e22a2e842894093e3190c52891b50a8a24a42ac8aab135a25e433589f093df136c17180ce93c3450423b49d18db6472c59f45418dd23a6c213854092e70094321897323bd26b612586f90c5a1b5c69f853492e725cc6288559130125ce2b5855112d924f68428c12804b009462c490d825e00c2012c63d004a2b1246ac1eb07020c7c1fb40258df2192401288d5121a27bc5d1824b0702141c5288b1b246648fa1abc3cb06ad243646a86f90c92009494986fb04960e04283890d13a22c0c49e8f4515320cd4919892f117e2eba497c70f168a325a486c90d23be15643d88972921b0e0437c824b14a248cc2839297100624bc4d6890d17ae2ada4d6c9ad137b15642a58958935b141c8ed84e3161d24be4f089ad11d228f44de48d58df2009446a89ef16b2092c4b381cd17ce2c6c8cb929c91ab235432491c8917f169c45f837091ab009494988d524262b6c4e38a8b17e624ba56dc8d504961be48da855915b5484e12586f9066a0df45ae837106ea2e240e181ed07aa03342dd85d490ef1be443b48d5804a4a4c90988d524964a5e2b98ddf9bbe47e2925d08512b1484e12586f9066a0df45ae837524962e240e181ed22320f549dc82ef162211cc2ec487785c20b8c43b4025804a316431e8ac598aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1e1d783350df218741e7824b120d2b163339336958300248204abd84f229521adc4e7180d0d4e62885a706b50d461a8835300a6428255cd0271fce184c8204a8d971e2a3255bd0331d6611a480b4ab58e1e2faa113d3710cc6320425c80510ffe089c04d80c109364352558c87f08ea42cc8874aad804a4432208c41122412aae8d78c7a923f1bb44df455d8aba247a54ed0ad01212a66099812d235d257e2b5813a8b4b402c2d2895e951b1a1c81d48df920a237c4d248f78f72452a43bcf8111ee4dc22a0c54127ae3edc5b542df85be21da545c7111e4901861dc806094df03948614a698de23b6252ec0d31b2906fe38a8d1a830706fc0c14a5b85c242da529c5e902810dee297837a947f12f49e74377806a0dda3bac05b0ee9286619a8a1894030b3c7e647e185e21f824e3c0e1280900ce0d680328f4303843d0496b88de4cd2474c96b24391cde37987368a83271c47481d5140108361c38d4d026e43c4189820d1b621502508c5bb0ba1281e3308e64841b21341158265258a01dc94080bf0419280e486880b892a032c0a1454184561504940461fa17607bc076861f04d918d603c8d808bdb3104133423f8bda08fa0e1c3350df20df4125837106ea070c31a423f866a1be41be824b06e20dd40e18025047e18d61d7880a847f0cd437c837d04960dc41ba81c3047e0ea4405423f866a1be41be824b06e20dd40e1823f0dca44645c483d5019a0bbc501880b0c6a0d3c38286fb0a8a14cc2aa4a0386fa47047a782648bdb009437d85ed066a1be41be824b06e20dd40e1880b075e0ea41db8b8907aa44640f682ef27722c44239903913e715142ec82ac93e30ab42be903893db488468249dfa00e11da2f6c5ed070e1be419a824b273e0dc41ba812f24e917be1c383af0db6146428b88408bdb009438285450df20cd4125837d06e20dd40e1823f251217bc2f649bf804a1c024dec22f062609ba4cdc0ff1d4526463378a9a85630ac4901496d8ae62172494c929182615944b646418cc619024bac99112ea2ad24c8c55d20e5219e23e886692eb15749f54969a3363cfc9d2495b80a614da4acc02104423e221b0c3610b3a4c123e5c7cb27ed24f632f896717b924e64cd8958926f0e7c0df814306a5244e32e86e12125243e19b83a91a0a45e41d2485780a600c2429c6671cc9201e51785d48c7b4114786931f1d75152e5a58eb308ba40822a0d2c504dd149e08d8936872304f4003438b882a2ffa1aec15111110406080813a86ab37642e8415384de0d7413440f9864647f2012c0f9004a47c449081530a610a0633189fb248a04b42a042018ae6466c49081538a2e146449540f984020a040a9802501f218f4324835507160df419a90d1210a303a1c5cab90c2e2a4a1aad399040103e61408153004a03e455e837d066a08cc86890c712e903e601280f906674edc38d85b481f31bec0128153050208042b283330dd22b2c2818aed122219ec2b2880701f10cce37c85e70496293c7a8861725a634cc90c89d91a0215fc26c80231f36050454e8aad013e0e2a100c15306aa08044af863d12b508061aa80250502152c31e890f12d625a41be82332382140c9ce40f9922217844298857155a14a435e86570a4e493c0228391040203e4207833286ab0a040a980250df2092c527861725a634cc26c8f9b06aa2af43248a9286ab00940a986171272054c0128a4f0df2092c96984d91a663e6c4898281850218f41aa893c900f050486a85db100d24f64b591de86ab24f419f8153004a1b8437d86f90bce092c527861725a634cc90c8f2f13b215fc2aa84d91112008c46391eb00ee4ed460b81f506aa174249ec93d050218f44ad864902a6009430b8936927b0a0449c86e9234618f44b4493982a6009449c8617949e092c6998a810c2d24e6324893885030a040a9893d0a950a06140854b82a6257c0a991df0a9625b24bac687157a30e499f837d066a08cc1da8d0514a641d458982791fe525ce1c0893f86264492496c665217924ae11a82250061248e4db85992341185e2f386f90dc24b4c316843f0c2d248630386d70a6123de2f485eb0f1522b641b836e8c2f1be479791eb0c2d1d76a0b84db140d054e012865d0eba22b435786a711ee273c0a986e9282e136c53441538646197431486f916b628fc125825d02a6033a456c02515d61d7432e86af0d4e3c7c19188ad11af032c26d93b0915b1974a0b865d1df23c122a0cef90dc2180c36b86d10d9615020a9c15306e91d76012865d11ae18a400f892d20fa1d7409685348ebb24b4012865d0c52007c46b907d0eba16d445691f10a651d763ae802511ee47c4552847b04c219743018aa508f61b2c79649198aba2bc245bd1290d4d154658585511619017602e8b570a962d32456c0fd0272014c305489785e60242424ceb51eda058c7d24641915a14c22b5d0dd0201042610d865f109212c2012c109123222dc4b980250ad6190443f85992756225c2b981c921661ba4381892102ee16ec26b847492432f9c58d85591241225e5b98ee116e9190608488b70c81009645b856b12e6009448c81091322190637d88970c82474244bcbc1112e315245bc56b12e600940848639127e4714374892b26ea21fc2b98599018e248c3818559158e296c5f48c5d042e2dfc58e81771886424435d88b69247) (ReplayFast.packedGroup 6 0x2ed45128ba08dd71f2c1e88491087646ec23b8def13c5159602e837d004a1bec2b2884f13e64a3a2b2c37d13da01762b2881500b90c8e1918c3280bb477c02e85450dd6088c11891908dd701748ef85450dd61b3429846eb80ba0df48e0812f23be0cd45fa8545048a0df4375405d804a017410986e90dfe2574935897e8aa31c6c3ae436184a219da02ece190e360cd41be8e2b004a159409a87030eba1ba437f893900ba154497a83611132177493889188ebb1d7435347038dd20df419a8e2b1c321c6c2b286fb16b20ab43814b598d4e505c06585af09aa399a49bc02513e124a65ae86a684230cd4715837523320842492d139121f429c1b74565921e08c411191df0aca41f4554490f826a0df419a8d0502a20df48ef85450aca1bae5ac91c08acb08fc3754211866a0dc409a91c11a0a44642b24151848a099c4928c412232054410846eba3be1bec4bf892911d21bac8f6456586ea4d1413241f7866a0ea4682822303ee24dc487455d8ce62aca2a8c5510aca15725e5c1d5039a281250cca19174a07545024bc9993e300464d8a0918f12f1626d85d097832f4433d8bcc976b17548dd8f4b27c92ebe8ff8dcb23752ea60fb8766974b24cc50c89ca974346ec2d786050d5907de064828703ed2e261148c3a96eb2f445c68483176d030e5c080c314652dce4c48b6b9862316c93c8a0a9087020c14d47fd82e2033a0e1c1c3108605643fe4b5f9252285a4a7c9930cde265230fc94f11dd0e261c4861f1d2d2d763f984d9282d2d6609b919096af2cbc13c8a728acf38ec858856690df2fb48778be0871721bc1c54b4da5ce4a6c6524abd98762af458a440d8d9a1b2c2064b4b80723a425a2c0bf01821a3a193c2e3064d2cb63378c3c964300245c7868720a92c6e9b282bc958f00247614419958e10646184b0da46a208a57fcb2f19422ddc4288c9a904730ec602882318c9106620a841918012b1e20b841917c1224e83788929203265491b898e91fb23f491b89009433073c0e68b70942318dc4ca4981a0fa466a4a7c98303a624ca2a0c5411916206462d4647991e167c63046018c0219243238986928f19a492d4925819202f41934529932625ec493898912a2498c481417982f214a23b6c63714f1189653f876d13291426649859f18c90ebe5c7903e870f14241a9422b932625444b09351131104d69cf83af070e04d4912822b02560b740f483cb079e0f3406785d50b5e308a115c135045618923b6cc07187a2f1450a473991d21ce22f7c76d20910e76296839d182908ae08085ef233504d69cf83af070e04d48ee8845079639c209ac22b026a43b42be82ad124a00944a348bb8b6222ea4a3c387158e25068768a8c926f091c160492584560e1c876813513e120b649283f6845724dc1e590610456088c1c3861d04a220b249bc38720c20ebc49b893b06de094473883f692773df41f948bb97de40da416c3f7105a241c1434787883630f23b6cb8f17251ce663f9253186d148e75b8fa702ba3e42284c52306c218dc284452386c218dc291438b871630ba31ec1a90f0e32d21c4cee902c63d0a1accdef0d55070e7bd8f771ee90406080838703860ebc58d835882030e1c0e18101075e04c48d4873900ed070e876876d07120ebc9db8101064a040488085550c7a22ec0e18009164122ee50c88bb08c2118c76748bb9d9611a4832489397a62e342768bbe8edb04048e2857e8c7b04049cf8195112504061c381008c3f3a9474f4203928224d4276893a820304041d7820311760c7c07683f88c3b0f2c456434b929e260427489468407080c830420d961a3aaa101c203075e2e841e589368407040430f820d0a621b3428b86d70da621741d78ec7069604bc09b86e51762187410183cf21622842300c9950c8a2622106c101075e187c763820d0eda08cc2ba83af1d8e16f4372863d1a0212cc33492a3239e496c6138ce919a233746568cc119b21804020846101b22bfc70f463d8b7a0ebc2298b2d0c7a00243438b1d20d2417c82a8f3d1da2129425f80410d012cb612890d707f248047384b0b92de169c4bd476d9b6e1db230fd06102022c2c876858111262e841908907217606e42f786ad0a661a441a5861e961704045a28b2d21da08cc0048b0a968b4ee4128863c8ad315a472d420d841a0402596d0ed0b012c8672d868720da2c765e58bc89617217458e856916152c7672d8b9f0b6241aa4a7c4e709e6253a2b4cb2d0ad12c6e12f934107f12c4e7f081611f152c3e58786110c26409a587cfdb0c1e3f9a586cfdb159711647ef4101875e2b2c0808b0d11260e1c8d48358961b0404565838727752866829904f08de3b02080cacb075e0404130934123b904061c38b0d071215546708acb075e1b945d08321046608c4136939f14324ee41b690dd02012c36876857e95972b2c37d85550afe00941c390389617414c767846320c918969cf862524352c0e01680230275241e05f80c903dd18f61d783350df20dc41e783350df2241a229c63d08a52bc666e8cd1089a335255bcab715e211bc2308eae95e33adc231901c95db316c2d38c78917748e403b813706b1152e2a588ba8ad32bb42b4854f12dd2bb64c1855718a52b6e3318e6491773adc819845920490d4e45d835294ef45fc53b4acb959615141c4855495970e1c876857f151a)) (q (ReplayFast.packedGroup 6 0x5c40978e190e362de490d415182a2084c097817900ba0ed409a80c283ef3a147324151825e05c419a837d076a04d40fb8ec902a21e2a0fbc18502e105ee59e872282f308cc43b4171826a0ed41be805d23820596109823301872e3c0618165167a49a20b2cb35165e20d459d413198c22c8c9c48c64825f207c1be805d02620cdc4268d05046604bc612810f0426479c38883b7026a1b94427817713c605944f9914682cb15940b284a9142e23a417c829904e20e9441a83bd18f24f2462d416582f230dc6188835187904c640f812f238a0edc9db813500ba3864109822b04463e4c098810f02ca110c108851b0f0e2e84411892313ad059609a805d06fa0ed409783b7276e47147c98e190426309c0bd816502e21f2c2ec8f7d08f6095412f836f14961ab20b8c21315fd059609786e5026a01741be83b5066a0edc9db91c51f26043c70c82130446309c0bd812b026215140fb87cb12521c4c108816504aa097c45686ad05de44e20b2c477061e45042b386cd02e205942cb421182f22ecc40e41f7825e01748e283b71c32084c9db813515fd05ee2aa84190afe3fdc4ae8b56826f183c54d412f825e0df46828231184a486c1be812f1a0a04dc19b884d02fa2d440fb817b0422207c375909c842304bc1be81371a0a0ea419b884d0466251a0bdc37d025e341419b884d026e0ea40be81f702f630945a882330462088c388805d026a1b944c082110e222ebc0be8703081a0db424888a10baa18148d4826c84231a1c3348d83171e2b0209bc12f06fa34141118337109a30941d48ba8825f207c1a8834f0e1e0cd4372812f169e04dc1198322826f0174372834f0e1e0df419a8351025e2d3c09b83b5026a3864108871b048a16d41a5810f2012012c1b0855111050d8659e8565171e18945b98725144a0efc5d9926516450d2e387928514ea1b72097c351069e1b341ce8b03025e084c365813706a20d3c3669285073a2e64011802f228211f4373805d076a043c09a898110ba0dd40f886ff0a8a0d2c5e583610a823ea439287270c8e183c44f412f869e0d44366839d025e2c0a1cec80b250904be1a8834f0d9a4a1423e86e700ba0ed4937810f026e04d4097896d140607c437f802f06960a2c5e5836106ea3e747d08efd0e4e0a5432389b714f90dd61ce913886c3265c5ac83bf0ada44d21a8c34f026a0df419a805d21d24704109823323ea2bfc1b08351214e0dd21a8c37d21d2470409a805d042608cc1a791f515fe0d8448786e70d9a0d3c09a83bd22720324066817f005a1254551859686672cf439343238462257a09bc81f00ba04dc2aa857f06661064191810f16061114823852d182a30dc2168b9c864704dc1be83b500ba0ccc20c857f0aaa47041098c27161a2d5c7fb4137869e04d41be83b500ba2ebc1a8926f121a04bc84e8a03005e1244145813704260c8c240824704aa094434886ad08a600248e94481924a0e760648142864730045058a7318b6326c5ab8bc7010610b47894137869e24341be813714061244372870f066a2d3c09783b500ba04d470c91d5048e0db4348832324de00245c78b21158e41a479e84a511ad04be09b812f04662ed49db4351a3ea0d3e40f813506fa0ed42948739046601744078213021e0e742ee834f24de0cd4581835109322cf4437825504be0dbc35683bd090121be23d8e8f0a8a21ba39cc05d0a5204d470c833317921ce42a88bef17422cf44eb8b590e4d1ce609a805d076a203c087852906661ce21ceca2d17920e745a689c10c7611ac5078c03241a29e2294c05d076a203c937810f026a04dc49c8223046614a4554898112312aa602e89390466084c5168bd69273203c09b812f00ba0ed4937810f026a38645548aab0a52154448ccbef0b6207c41a58bcb12723c0448c8083167a235c3934a2d97922cf44e08417180630145f6863b1459270659e8bc11381235e5ec8b4686471c6c19188d723c92d665c083bf16712aa61be880f026e01741da810f066a04d45ac8aa916ba05444c04b5d979249bc5c78687001247547e78f3d21ae3ffc82a82950bee29f4522926714cd2d6670c871b026e04bc5d2480f903e0df48e08233042643a409a805d16ba2d642a88bef17ae4d2c7718b3d0e46275c2b68b811efe319220cc419101d2f5e4ae8bc891af235c3484b5d86fa47041198213026a01745ac8aff96ba2bfa5acc37d238208c411187fe8bbb2bfc5ac85dc8e732bfc2b286250e7221443398637156628a24e0cbab13822eda5dac71b174b46bc3044ba198c230dc6018a1b191d1e1e62d8c311172322a35bc787180d17762ff86b70bba14ac61b4b5d92ba2d669a588351952301c9a88c3c96af2d5c64f4b4f94064ae44864aa98a52030c5e589391232064c0418c0718062c249c48c048a9b153461846258c4a2652512c951131e39ac4b049ed94aa2f8404189e893c730c462d9265131125762ff92350bba329249ccbcb13ea281446889fe9233297c5338a6d0ebb2d3c46646ff8dfe24ca2b2c5651705189650a81cd0c491bfe481895111de483c4c140c397062ddc0618b7c8dd329f494d8a7286970d2c519456596ee2df45a38e6b16a50d2e4e58b47174a4a9202ec3b500b9080e1a5820280bb0ccc02e423f80720a3202ec23f06fa01743748d05044608c4012856520fa2aa437f4703a572) (q (ReplayFast.packedGroup 6 0x3f841e583cd07ae0fac80082cb048636843cf8563258a4d0469245639fc240041658eb504ca037417f828f247618bc63142fb879e0f341d9818907020f5c19091dd03ca400406782fb1d6a4b149a08f271f76158c687875f05923fb217dd0010d2638b41eb80dd05f63fb43af828f0cc20c1c0d08d430f3a4064793902b233e436a3afc3cb22590bee06e818922c61e748cf8a5d051b065c7934285870225fc4228efa81ab43b42b4858107020f5c14692c51e4e1d7c1e683cf0796423c7d280d505f6183437c824b012e3f84142828f0626400416587e2850b0e041eb82851fda463c6d0879f1d8a400412f8fbb20720a54012887e85f716042b4908f1df60c8417d475f870215a42c0897f1df60c843af428da1da15a42c0838107ae265c77d832120021d7c1de83cd079e0a3417dc87721fd0a362c085691d6a42ec223914b20463c9c81782fb006a377c146813d0e923db43d18eed1e3a442a3afd01107ee241c85d875f206e1c84348903a932f0e0437c824b0a0e025c4bf89971fda4ddc86c499792fe0f3c1c0824b1fc2141c75a83d71a1236848af879f0e82265c7d2806702863db24cbd1cd03de03a48008ec51e4d25fe41b8c9892fb151419282ac92cf265c9e4495f9916326c62d8a2b194125769a9899492b30ee463a46038752180a002ce49000a27924a3c27104510cd633283b106260cd4400493b8cca08bc37088011e72430485e49399916316c505822713110d861ab8360924b37bc4cf90a886b30d642ea461790e60b9429a45418682150228dc1e906ae0ecc16e881f0a350dd610086170792449416e81e51a56077c1a8830d06e9185e3708616879315048768351171e0f24633899515ea224e9b78c3c87932cf4776813d07921c941de88d50142001c49288930c364dbc52f808313e9186e30d8902924b249461b4541a1aa198c4b3451b8a822e3c9488ada84eb207c59e83d712722e3c3918725036609d428d8b35183a329228dc63f160e4e245e8427584ea2f3477b8c0284eb09d45e8851b180924e651c8a4514f218fc28d474f903e1a340a88b8f167a198c39185992562445c25c461b92a204f477680a121e623ba1e4caaf17c225449b78bec84eb186c11482750e9e342213ad389045209d41e4492f95c229b44c18c9306a22ca413c8c950cde314c378872326de19642cc8bef144230a2492cabd1711185e37c8a810496179c5278d33176104c630b8351171e249454d813114bd014602889989253153c64e4925994e29fc6548351171e17849c38b3a8d1b179c527824b1d361364492830d0d19249612585e7149e3a6c26c860323d61222491c3392279248608b823881871be4061491992760dba487ca13024a30ea486cc37024a283a47dd0891d2923e652a81251345235e68f81a4917f268c08d8902912724544da927915991db63b68a7e910716dc640487f94da240c0e789a290f32fbc19948778e360fe21d1d1cb0dc60e8c133486f906e3ec2247d1eb09b613542cb817502aa35420b8c3cb22e60d42047c177091e09141b783cd079e0ed40cd808f02e1213e89281df253e1cb20efc3b3079e077a2a0d12505ba079418683cf0a820d82426c6d70db62ec2247d1f50a2a472c0968031091e2b44259484184961be400f807317ea09ac36d8116902b0cf407e881490472bd431b8aee903b2b8479b8abe86b7224c64a835b17a520561259418901f014c11c40c381865062110c2450442099a403c26b23aa012c29a40618426043c03047fd83c641fa3f1cdd705fd0cee06480cb0d21025e015833b048a2fd2008c5310a6e025c00847cba2d201ba3c5c9e109611ce687b8076811f01d404746478c8e40e2382c6c91cc5023e047831f01e50d861b081868e070bc474546ff90fe15cc8cd93a50bb210246fe84b28dfb1f1469d44818ae61202375c0531ad604e234ec3810496326444591888ca7191c3824335a2e648944ac8334854f200c15385a48c8f23e44bf927d0df9189628b85308bbb22fc43c437b825a0dea1d1c05d1ab10cc619883a28b6b114432945af81c637aa2b2c3ff147d15660278ba68aa3069407f8c228a834a7c3fe452d8cde1a72294c78924de02848fa88068a3719cc77b448190ba2ac222ccbd518ae0282221c3b91569103606c8e1e876f033488143b59ce247d21d4c6d7153214d21bac0cf10fa16bc1ba437f8cf64e2a1bec01f16350dd66118361925e0c3a1a8c3cb2402435c456434f836e0dba1a5c23123e90cde3708f08866b0f2c8ac4323911646241b7430f9336061a17dc5b1206e408c8178eb508b22e7a158c31305f508ce07782c4846316dc501422b8ae62482113c5531351088e0d887e2825f04bc646421192f6120c4a84179a4f60a0a0b8c4b3091a033a0b2c051056105468fa8226826b297c0418bec825f2fdc47d855914b1030e07e8bf480bb017419a837d049620dca0c405d86fe0174097897d0185017606183a906fa43a408793b7076a04bc02e8135238a0e5c4f14135825e030c1d48e1904460df487483b5066e2ea4118851b01fe2104247859700ba2e3c34393b7160604d447391bc826b2604560412b8c6e2aca061c12f02a20edc02e8135076a4edc70c82130186197c7c9812b076e386419a837d20a205943648bf482a3054440a812e82cb0944745415180ba04d41da816502a2) (ReplayFast.packedGroup 6 0x3ec41e680cf0c3a01cc06e82211de2464421d837b0922308a06ec14302e20e04028800521da1b8c06a8267026620b41e783cd077a18741d1923b0dce0374247819b155a17ba06ec9bf01b9050e0b8838100a20014099882d079e18740a1417187020144002807502661b8c0398245048e095483e8171077a0f3c1e5836706da0dac06786dd0be20ecc09685671b62075c876838128164774356873f076a136c0bc802510f1075e0c490ed07020f5c343819b03ae08b65568b8e83af40147f98f2b1f820b24687417187020fdc0ca838106320fda099c6e300e61ffc122806f81aa14d2002c05121da112c1c080050df2092c9dc809706260c84135880f047221040eb400580a243b4225838107ae01bc190813302e20ab42be8eb503ae04f40c481eb079e0fac68f8fa5000a3e3a0f5c1bf1231075e156857d1d6a0f5c7b68037115a0fac7d288490f3a075c0c482a71dd905c61c081330c3a01bc190831300a205c40f583cf1a3e08b4096912b011f0b44047866885a30f3c0c3422d8dd609aa0f5c38106de347c07e81df070216e20c2c381115904ce0378321062643b41c08251045a043c09982ad0afa40e47dd80250f0e05be3b68217104504ce116806f048a01440c281eb02de04ca0f5c38103d50616116806f04a209141898051105206141c081df026704cc09680310e5a10ec23b4285879e050a0c2c31f0626445c87683211ce20614556851507020a1449c876d149a208a142cfa7192221fa116c06f04a20c4c8768381045a0ab42be90391f760094141883705cd0a0e96a8902845b0e040b883cb166e248a0f5d2ab06ad05c61c081ea81bb0e040e1406f870201bc13640d58d9a2132037c0d507960144876844b07020f5c1b5822d055a15f475a8f8f00de04f40c48e71000a3e92037ceb5200203747c7817105ce02cc0d8806f206e1d2411e84db0f463bcc182422d81aa0db41b3824500a21b8c1168283026604b42b3847685070e0411680d50dc60db412285b704de203c2b58ef0845b03541c083cb03d723ec29a41c38d0e16c45f783ae81ab0e04136838107ee43b441b80d5055a15f480890011f1e06bc0b88195027905c67c78eb505ce3db434480f724a1035606a83b10702122473240d5870220dc1728245124209ba038c55b10d2047c44c4051870201441e78171049607ac038831f00ee007c01181551f622762038c1eb00a20e040b880d50386092c1e790ed045a50647508381224a298419e8071167e04e4640422d8702224437c809702aa007c11c920483d701441c081710df203540e1824b079e07ac396822d1f621754132c4db113908b61c08171038622441258051079e07ac1f18155003e30648ea41eb87024ee20e1c1710496014406a838103d60fac530417180a20f2c1e780d521da0e040b88891045a4b140e18321063e097c00480771f4e3ca4010801f009643640aa8f71192244447c841c3845a070c1c0889107960fe433b92c5001229847f28267200603045a2839b088e41048198ff124f6412c34c8a770fd908b60e183cb079e0e0413683210e5a002425d8fe504d63adc7d38059247a036c7f8807b1a120b446d09181035220dc7c841c3870222441e583cd07ae0dac41481c3258a096412a8877045a0c441ac422d80123ca47d38ff1050a400c7c88fbf0592015c0d487ee83870e041b585bd03860f5c190825100123e9c75b8f910a463efc06d80390352349a0e1c3cb07022244414836b048a0ef443b81c318660d620e1c00904de148c317927b11f905c602880d5070207ac1f58a6100a203540f581e9079605c403b801f201905e68018fbf1e520a5c141417181aa01441e783cd03d6033c1c090ed07d609140bc8171178a1ab20b8cefb0aaa09bc0b8822d232105e602883cb06d60db41b3824507ca0fac06a81eb03d20f3c1e690ed070215fc2e78ae70e6209946fb8bdf0f120d2c896826f0a961ab411c8a6502f2014c0128b8d0386250a132c00904de40f42a58f91204a084c29f8ba3252a2eaa028c0d500a2176406a838103c6099437c824b1932222c0aa426581aa078c02888d521da0e0413291a900ee007c0aa836f05ca091c12c8533019e12242aa8bc523e63bea132c0d503c601441c0917305ba43b413283211df615541a885910ba109961c0917311aa122417d836f04ca0554186c02b003e08e217dc381048a091c0678bc50d4e05c677d855504de256c11c405181aa43b402881710df21a742ea417187020fdc186832106ae15fc8b988d500123e9c14281712472096451b880682e30e04809817111590a1625d84470d1e4094266904082e306ac1424051a1da15fc37180d511aa0e040f185cf02e2014437c824b06ba32620b8d1a900ee007c30b405181aa078c1c0917321da0144190872d07da002425d9013207a06cc17d817105090bee1b7826b18320552142ceb7206620a41288ff11f7e01ec1698039156e4c32028c0d5070245cc16e88d521da0f5c1f883a70cee0024809900314c209bc81e90331d6e0b3406e882900a206cc26080551fe249ec03d911e81ab43b41c085810ad203540c483b3050a0f3c1e582fb1df6183437c824b012e158c3af92c511ae506419e81a50916455a3afc3811f4a1e747f08eb50ebe036c1898c3f0e5a3fb425d82d48f3b06a441b8f8e8ebf0ecc1fc45638702)))) (q (q (ReplayFast.packedGroup 6 0x23c0508f1f224a0cd41e440a1849643b41c082ad0afa02843138a8c81433c7c050408f8ffe03fc328407b84aa096412590ed07024b147c390d700f615fc2aa903916da00945118a5f12064dbc52a407b87023e1c1a890ed155a01c48928f1f0d0e2e3c5c9874f144609d453f4051805643b4370838100a201ec4de8131027a06fc047802513e207a4427922519fa077c1b0408f870202bc876897d0afa3c7c0474131870226f410080c39e3e2ab4050d0ed070204c4497407b80a200ac876838100f615fc2aa813d064a2bac49b808f8702092c4a0407b955a092c015838100e224ec0508381005601c449d8351105243b4028824b00f60c841288d610e9e08c43438b8f1fe63f047958295146901ee0158051048a0e04137823520fa01ec32e86771cc901ee1c0807112760d442db882921da092c3a78529073a1a1c0474071a1da0e042c085690c823c7c1ad902e80a3092c015838100a226f40388aad070201ec057cf1f06e901ee8768381055a15f478f8a8c80e300ac0288aad23ea080412590ed070201c419081c280e309141c0807a80a300ac876838100a215fc2aa8f6d00e20e040994071a1da15542bf824b07023bb45758a8c80a32ab41c0802b00a224ec125807101433ac428d4071870200ac028893b06a220a41258c81088a0914876807100f709bc11a87fe80e30c8412889fb0a521a1c5c78eb920823f048138f2b1fe6117414a8a3880a343b41c085810ad247e4061402b8702014422590ed000a01c403d861d014204f40f58eb1127e213c89281df03ca0c3c3968237009e21f4896802b01ea20546f784d709a608e40578b8f004a3efc7f2901d1a2a4092057cfe720823f04816901f1fe62c3c1ff804703fd02861c0807b0c3a01c400285bd00a243b41eb80a100ea05bc1e683cf019e05e4189832104be0fac057884f064a21f46d284731bde134c0c38c73162203d40c28b8f004a3dc48198fa71f22038c0ab8df0830b3f9c7b990411f8240b480f8ff3161e010c1ff81fe815f05bc0288005070201c403d80a1079a0f3c03a80cf02f20fac19083130c3a43b46ff80af05e201d406784bb00ca112c7768d2d1eb24cf47b58f71000e03540fd80d9030a183437c843f23ae35747b38f5b1bde372416a85ab1edd06167ac81851eda175c4748def09ae2c3a0c2c4731eca3d9c2fc8613193505e625d83810c3a16f4876844b224a2ab41c083d71dda3d647af8f6b059603940bc828f05fe1e943ec93e91ee105e61c08f5f1ed603947ac83cd07ae371c003826702f248ec0fc8f5b061609ec595416f870201ec45640a1870201ec30e8071000a43b40c283bd079e05bc19083eb0e5a0284427897d10fa369426d84d7190e2c448ef8900814301c403d818502de0fac19083810c3a43b405080af804a06ca050c837015e02820b7d13300f701c400285bd00a20e04122824b00f604f44638189127e213c89281e905ba077c407851f04b20d5c6d2836706da0c3c11b90dd0dba36cc6638d892422357a03dc247048a0e042de90ed08960f5c03d807504b21ff489280cf097605bc1e58179038b2ab477641799ebe3dac7b880e50d364fa43eb87a3060e458c14790d91eb505be1c0807b04b2449412a90ed22e612241f881791b8e1abc1d38eed000e20a47af8f6b1ee21f8434d8a7e81433bb449384e3122901ee123807b07020dac12582450b7a43b41eb816f004a02841f58f711d6e3e448198c871f4e03dc06f8df0814344940d9940b26ea21c47b88459014106ce7b88803254216920b7c36b077a05bc19083eb190e24020b7d1251dda3dac0b786ad0d22136423b416f9dda3d7c1de8f710d36240457a889318cd01ee1c0917300f605bc012864682f300941c091730ca505be1c0917305ba092c12390ed1dda3db4474816f0642094450b8f711e9a18dc14181718a9a316a0b7c3811eda43b43fe84891ebe0c543578f6b178a285c34c8f7280f715148ef807a814349ec46e407b870245cc16e88d5049643b47768e9300f60c841288f711e9a0a0c05080cb03c6426c05781c51035028601c85bd08961cb47b584bb01be3a24340874b093a1f6405084fd000e1a542508f7309aa3da203dc05507023d8c696917311aa091c2de844b0ffa12241fb8f5f019e4a8c2e78f6b097620a47b78f5b036601ec99d8f70828740147f39041204e004c81a407180a200142b98325274a01c403993b2811f2e3c5c98a3480e30014028857308f50016002808f00e2037607f9156818704cc45d407187020144876808f0afa0ab47b6800500e601c406183130642097c7dd9039004a05bc4af4071870243b4156857d00e238b437c8a510496025c59f886f0a39030e1c0805121da023c2be800500ea030c45683cd079e033c06e86ad09b211d206ed0ed055a0e042be80dd0267009481c40dd87020ab42be8a8c80e316c4038903681870e0402890ed011e15f41568f6d1c5a0014039824504aa40e40128eed01860d9c1b688bb02ea159c23a40c383120ab41c0857d1f7640041eb901107ee0b34687828c811f014400280730702023c528824b167e030c099408f8dc60144002838102660374189832104b2187441b836f1af60a14096808e81bb0e040288005026605c430e81430766037473891dc81bb0e04028800500ea04cc0a1812d02e2099c41683cf1a3e) (q (ReplayFast.packedGroup 6 0x43bc89b40eb80020dd407380e91d563e7c0c18d8b1fbe00040338fdb01d23e7c0758fd3097e0dd406880c10e921d2c3d187d9057e13f42de87bd047a3f5a15fc0eb1fa608fc7ef41839f3e0d74755406780ce03ce0c18f0a80cf03047f28fd906ea3f7c06884a501e63f4c07880ef1d56019c13a8fe7057e45047ee90e70d26426a13ac4c304e90afe7ec8fdf094a00041ba80d11b9a373c72284091fba12f427b85bd11cd019e7cf87d30fa21d148cf8067069503ce0008fd91fbe129403f8dcf1b9a03047f2837505e21a6c1d084731d5603cc10285cf214a0afc2618fdd1fce45042c78e448743372c3e081df0c461ab2102c3751fbe03447f28e110d3648a2000c0011fbe3f8c2e18f9f01da03c413640019fc600047ed81831e1608147cf80ed1d5600d47ef84c106ea1a041adc3a31fbd081603c805b1fbe13041ba80d1035a08142d7918106ae3aac077823f1fa508161ad8fdf09820ea475580ef1fa60b341648fd71fa20ebc3e8919f1fbe0e8c7888faf040a0e8490343a99fbe13041ba80d106ae1f4c1d4435780ca07241ba80bd06ad0d6e7f383b51fa603bc75580f11f3e016c1ba8fdf017a0d6c33c8b310fa60d5e3a2835686b73e7c03c8fdf06ea02f4019874106b50ed603c805b1fbe13041ba80d1059e29bc3e787eb03620daa11fc69b1fc9060e07580e704d9000e755823f1f5d00067ef8fe30982000478580e701d63aac7e983af0fa61d141da40019fc63f7c260837500021d443ab87450fb20ebc7e980f101de3e7c7558e1500ce058c7ac40019fc600040018fdd0806060c75580ef01da3f4c7cf82cf05923f9c7e88f47093a3c4443d8faf1eb203fc1028856830702cc7ef84c106ea03441f18fd301e23e7c0c18f5902c6062c6d68e1487c70dd41d787d306b31d14708418380063f747ef84c106ea03446e68dcf00ce1d2c3ec84f709fa127484c867922823f9c2ca8e4480cf01941ba80bd03063852001cfdf09820dd405e80030fa61f443a287c7233e019c7e980eb01e203bc7858f9f1d56128443d83591c29060e68f8b2480cf3f7c16682c91fae3f440338f0b1fb2363461685830312060a033c37501ce03a47558f9f1d7a019c5928dc31eb10ed61278fd880070dd47ef80d109ee128478580eb076a3f4a000cfdf1fc613041ba80011e16039c07580e91fa60ed47558f9f1fbe0dd40688003079320dc592400380aa1f4c3e787450066000c03443af86ea0ed47ef40019fbe3f8c260837501a201e40008f8b00ae06c43f583ae80033f7c7f184c106ea034406080bf00023e7c076873b1d563f4c01a806b0e961f641dad3e91fc9000603c8fdf1fc613041ba80bf076a00cc02a80011d5603bc7e983c91fba10341e6c28f052e0a4c7d791791fa10f2602a8eab00ea34021dac3751fbe03441d7c7cf075313dc1d1c4a51fb10e767f0845f1fb10e6e02b8f8a86f73d641b38fdc86eb3f7c7f284611fb10dbe7ef8fdb08ae3f921b6d18503520dae41b8f8a86cf062407f90cc86c3355c7e8435d964a058c8c68f5886b73aac7cf83579c2a2c940b1835686b32c941abcd1f1eb10d2e43d8f58867b35246a3871c864b02649b3431587021a32182d3630c4e3afc34382b085cf294c495924485cb2c8c60a939515990b5631e8cb8854f0a9c16a937505ca0b9c4868a0f186e0b541828b3521f632945c783290d6a082c5c3872485cb0c1459a871105aa0eac4298ca518060b549ba8ca7060a2cd419c866f05aa318459e925d101a1c8c63f83bd0b323e648dd827110cd0b5616a8b7d14f20c9417c8ca705e23a2c53c805d15de0b545be82e505ce283c6018083062a064a172c2e705c90cd69b587fe864b0b545be82e7141e0f8418ac1cd131d0b9e18a82e718fd0c56182817716690c462418118861f0f741ed81c905e2234c4239042850b2dfc10983db1b320bc4138828486174e8c9c988d2860b0c141534307a20a0bc47539042860b0b5476d8b7c839f046c0e7819285cb0b9450742fb8752181a16ac2a705f60b542718b3485ff0e0444842fb821e4e7c1738c7f0e1e0142173c7b118c10b9608d898e85bb2cf4392420b8416195a16ac05d05a31c4402842a780ba2bba146c28d134a2414549428d91be149c4e6428980ba2442142c66120b109ee4118ae8803b374c00e42758d2a13e2123c5830b6108c602e805080c703dc031422184e222aa0ffc7010dda075a0f5c5a703ad077e40f85cc83af207c5568baa8387405454f41bf96860efc58341b385964c5a0c3c6370845061606e81a482f3009c144416f916e11da0a1c20500ba08e2099c6e119f904c64818279124d035625e849f1991030e2268afa815f039488e8d6f051e127477f40a1a246455429f84cb278e4caa03dc447088a030473a4071a6be3d7a028c02b00a201c40478aad00f5023e1c0893f1cbe0cd203dc381015d01c67c180c280df309c2f64051955a00ac78f838100561b8402880d500e243b403d806f0b7a1a34403923904be03045a28447171e050a03dc57f0aaa0c9409e8eed1ed901c687685810ad23c7c87683810d1a2a32037c3810056014430e90ed00e224ec136826b06420c7c11a868d0a36026c3a7806f0b6e11141188687171e126475c8fe720823cac813902d0c263aa2037c6e100dd01460158381048a092c028825904aa01ec0399245155a) (ReplayFast.packedGroup 6 0x27c2bb80a9093a04fc75580ad1fb63f940bf81db06ca2c3c0c18bdb03da099c15986a483db00042908fdf0a5e3f6404f80a9093a04fc75580ad1fca3f6c0ed8365000615dc0bf81830cbe1fca0edc3fd0f7645ec3c187d326123ebc12f8fd301ca1a6c061418382ce4b844c4417f8cc60a047c18bfa82cf18e4508413f827e000c6e68dcf01be00ec97487430e961e0c3ec9137084210947ed83fb07fe3f747f2914104ea17e47f38faf1ca2188c6f9409f82ce127404f41679fbe3f6409f8521000600047a78eab00764ba43a18783226e10847ed83ff02ab34047ee413f800211342318fdb015a3aaa054cfdf013e02a4001857712a202ce0128fe481533f6400084a51e16066c39e409f9fb23f7c29080030002027c7ed80ad1a023aac7ee846300764ba424f83ff0151027e7ec8fdf089a027a054d2df0e85027e00180011b9e24d42c08203094a3c2c027873d1592027a042c0030b62156c7f1400380063f7a00cc16504d5000e0bf8019010a3e7c0008dcd1b9e060c0ed8eab02aa00040bf80851f3e060c0f68167015202cc1eb8dcf1b9a00640ed813f1fb60a3c99b82b9056a3f4c6d48002830702147cf81b9069d059e0c1817f003202147cf80011b9a373c0f181db1d56059c0aacdfd13323d6400f815902aa3e2a0b3cdcf1b9a00040428f9f003205fc0c181e303b63aac06f83d7027e3f6c25f805b05724cdc7d782af056a059a0edd0af158a371a0c1c17f010a3e7c0008f3282ff006404281971f3d059e7e9917d1fa1056e012864e827f00640428f9f1b9e04fc962847300ba3f842ac8f5902b63e2c0cb805d00a242aa09fc019010a3e7c09f8f590e7e37f4333819f000237346e781b5266d04fe09f8eaa82873ab4136413f82b20daa085c2e309aa245a00cc0191fb1022606c93cd010d006600c804d88c23f9200ccf0b003201341788eab00aa129402080d9010a3e7c08e824f0d021d0c3a587450b7a467c3ec8c2d0fe213e40c4828f0d26473452d81a71fae500c7d98298809b00647558fd31e160d6425287510fa61fc47888b7b051e0a4c7d783611fcd00fe174828680333c2c25280410112007c026804b1f5e3d647f285f9021604fc7e98f11007e1d4400c8fb8827f129402080851f3e047409f81431fb61ecc23984250a4a3f82085cfe50bf2129402080851f3e0004530811d02861e143d99309021610920a1c4a501b202147cf87510fa630b427b81890b7a0c6209fc4a5008202147cf842707fa438c2118b0f0f5e3cec8aa8fe31c7214fc083c8731f150226000807701123c2c12f81071f5d047626184c11fce3cec7f14107810a3e7c00081b5020e12ec26183090c0a1cb41938fe6820f02147cf81b51fca17e4252804101b2041c0748c2d0b7a1d448e687850f66065498484251eb2042e00c811f043d041e0428f9f036a0174000818903de16f44b484f710261f4c7ac87b3023a1092044cfe500ba3c2c252804101b202147cf80011fa6099c34d81b5020e13e43e8919f185a02240c4828f052607bc7e889690286204c8fe85a51eb1041e25f84bd09823f6c7ee80eb8f5a3f8a042c001010a3aac41b8f8b02be055c7f08f59015a012c7ed8fd91fbe0ff4226805d01c603fc09c813f0312066c2908f0b01cf12943db40d19fb63f9c58792150d2a238205ec05d0279021603281c90791019e02e813e8003019c0c48001017a042c19c817e80cf3f7c0338fe3000203440738f0b00f203ac7cf80ed01e23aac7e98055006a041c7c58167030602147eb92490e99060e0788fd301da3aac0008375073e059c0ca87fb02b23d62083c10710e503ae0738f0b1fbe019c7f184c106ea03442e18fd901d312945e18c2c81cf20dc7ef80671fc603a47cf85c301ce03447c58b2513ce1df43a280ea81e7160c6c6406780ce00041cf80010d9e0c8a033c1891fb23f7c0338eab0306382c079406783123f6400080671f3e081436c86cf06ea3f7c06880bd1b9a373c07780e71fa63c2c02084a5185a059c3a987550eae1dfc3d187d916f63f9c00e8fd707b20b340ed830309ca22241cd871e840b06ac0d48fd706d23e2a0c1c06700021b6436780bd1b9a373c4448b2480cf3f6405e80bf0182452c7858fdf094a45bc7e980ed1d5600041ba81670fe244c43a680670f8a173c85f88c90b06060a033c0671fc1059e00086d90d9e1b6c05f8dcd051e0a4c0b341839b1a3f720b3c3311fa103ae75583751b15019e0b38f59067239c2000c0f306b6030400080bf03063e7c8b78fd301d63aac1ba8067079a44c2033c0eb1d56019c7f08b1302ce3d6405e8d1e83073f640758eab00ce3f8401a837502d21d2c3ec8743233e3f7c2e28001017a129461680d510f60dea075c0671fc200041ba8fdf01a202f407380ed1e163e7c2e28fd9094a03ac0c4818b1eb20d9c3b38fdd0b0612f437e8d8c81d7039c7858fdf1fb212940338fe101da3e7c2e280ef1fa60dd40688c2d0eae1f6411f84fe80cf00047ef80d100ce3f6c0758f0b030603bc0768fd31f3e3f6425280411fca1a6c06187d10f8e467c15f8583145d060e0758f0b1fbe019c7ed84bf0002030405f8eab03063e7c8b78fd3040a03ac1ad8f0a83073c2c7558fdf0a8a0dd40e4835703061d4411e8fd8857f034405e887b010e3a641bd423d9c2a1d0c3c1874122aa00d42528e3910f6))) (q (ReplayFast.packedGroup 6 0x10d458784d5016a01ec7eb9123014a3f4c34d82cd1fd60a3c95d40a5800600040858f3b1f164cac7f1407b87fa02147ac80450f5e1f3c98484231f5e18dc12f80c301ca3f4a036c02d1e16012424e8df8805b003c0aa8f8b01563f8c0d880851eb203dc02b80791fb2011400180011fbe036401684c11fb6134468091b1089611cc163910900d900b622684bf265614fc3bb87c31bcd005e0558fe2801f003c7f18017031200b200bcfdf1fc2003c7f18fd9010a3d6400180171f1603dc6b1876522aa3f24019c7ad1fb5005e0078fe30382164c2698001020a36941e882c0801f3f7c00b8f0b1fc202147ac80030b7e01ec05281971f3e06b407181d90efa459c7028f8b037a3f6407185bf000606b40ec87810fb21df43ee87690ef211f40428f590002117c4d98b310016003c09380f30065029603d8fe1010a3d640018fd90a6e1494471407b802e3c2c23e8fdf00f601247f085bf098202147ac8001031242bc24e8fd9008a149422f80a509ee1f4c8bd91670f66113c70284211fb63e2c1fd84d1214e0c7459f884a814b3f7c7f080171e16062423e807b215e3f6422f80851eb2011424e8dc70b7e130400180a7014a038c0728f9f1fa6087c1518db71f163f447d7853b03fa088c288858c80f73aac06f807a802f02147ac801703163e7a00bc47d021a080c7f185931d563f840758fdb08b6134c0698fdf002e06247e390a5047a3e2a075c47d021a080c075410d82963f642688fe11fbe005c2528189043e3e2c07580d9098214ec086414b9fc23f6c7ef84551fb63f840428f5900063f7c00b80d90312087c7c5823d0a263f8c2df814a847b02147ac80030b7a052c7f1802d8b26228401690ac829714f407b84bf036202840a587cf0fb613f484b856e843f3f1c2e890a2840b02147ac818b8316005a101ceab01a601ee03d8fdc824f45542df8fdd0006134426a8fdb1fce14e434a84370c2a1c042b7407b9fc23f7c2df8eab08da000c0428f59006e01a43a387a700f634047ed8aad0a7215ba03dceab1fc23f7c23680851eb2000c01b80690e82448c7028f8b037a1d2c3ec85bf098211e403d8fe4802f3f7c7ec804d1fbe3f6461687510ed2000c7058eab010a3d6401e82051fc2005c29080e7024e080c7ed8473003215ea101cc2d0ea21ecc8bd874d094a01e402d820307fa0d94211872b042a20d2073c0851eb203dc1b54017985a1d443b480d9007a039c00b8128840b30b43a8876901b214946b1801701cd080e25f84a5089a02220f7cf8b02ab0414439410d80f202147ac8003000203dc0d8916518360b1c3b791b1233e21ec7cf40cb81c21e52059c53f06d501ee00084fd27d21a547e9810d1fcd00667ef8fd9016601ec0658019098207047f140199fca000c7ef8eab25d21d2c3ec85bd08c633249f4849d094a3f4c00c8f0a8197032c000914480f702cc7ec85bd1fbe05542e78fe3098207bc75584730afe49dc03d41ef80064ba406a874b1fba1f643ef8cc882ab02cc7ec85bd1fbe000c0008f9f02aa3aac06a8fdd09a2450406781ed85be09b20aac4731a020dac7ec8fdf1fba127c25e807d01c616f40428f590006000402b81a91bc63c2c87c818913ce35cc3bd8781058e1f1c3ec80cf048213ec26c86711fcd040e9628f0a81ab4ba48b480d481673f647f080851eb21494001909f0166258205ecf7d0bb102160428155020614c405e417f9fc204ee2328fe4810b05540bf80850eb639c442e8052810b04ec0aa85d7010904ee0aa817f10564d0c2988053827a04ec0298d04807700ec0b441559fb23f7c1018205000202140bf81ed1d5607bc25e8154840b0004042817f03da3aac7ed8fdf097e07bc7ec4203810a15cc05ec17f017907be0bf80850b7a000c10f92e922d233220f6cf4f0ae602f20bfc2031fb205fc06c8fde830f3d3c2b9806682ff0dac0c4817f0ea630b47ef417f831202142de80030efe279c0ca8f9e829f25d440e40f3858e033a036ceab000601b2062c4db019d02160428fd8815b038c00187ca810b02b47f08fdf018a112c042800301e63f8c2df84c102fe3e7c0a78f8b00ce3aac97485c10e9606243ec821f1991053e0d680e3098216fc29d8003030e087c27b87d322ce053a0c3c189033603a4785417f81e63f8c0568fe11fbe05fc7c5853b0b7e000c4b2417f810a00040db806702fd03ce0568fe1010a00040798f9f0376061c84781f50e1625f20c3c00101e63e7c0dd8fdf02ff3aac0bf81ee81e702b4062808501e63e2c23d806781fa012c03340f381e63aac042805d01b903ce7ef80ad1fc21714071808500064ba43a3877f13ce062405e40d189ae23240e08fdd01e616ca056cfdf018a112c04280030002061c7cf8fd903da3aac0568fdb1fca01741fe813d22ae062407e8f8b040a3f8c2be86fb01a237bc485420581c6170c050877913cd07b610281ec843f000424e84a50e7a3c2a102c0031fb20624705820383363c2a0f6c0850179061e7ef8fd9018a112c042800103da3aac0568fdb1fca01741fe84bf027a06240cf8f0b00821294616808903b61d441b287b3030d07b60008f3302ff000c0c4819f1c163c2a062c17f010a03147f0417f810a15ea09fd067096502a64a489510c72252a04fc5c50b7e3e7c8658fe2810b027c42e8084813f3f7c2908003000237346e7852f1fb2) (q (ReplayFast.packedGroup 6 0x22c2ea40a180ba2a7a04fc65d0d4e47f407c84db05c61a445ad825104ba249204ec67b1221022e32e86af01e2273c04591b10cba1abc1908f4a8117022c32e86af04ba097c59981991461026e02e83ba8117290c32e91fd066e3c7c0788b5b06764c82043c9d50aae27d2042c951232a23ba03dca29077e28ca036cbdd0e1e197c0368593012101b637292da80d3199c192404d8de2167c2818547103243bc4d087230e4e06ac07184c305b64f642a140499dda0e4201ed2c5030900ee370892c80670ef4677402f809e03fc0cd8138805b207c48a4029a3fa097c32e92eb0fe6101c0b7401f9f2a0b0a00bc02f004608e200ac38304f5003e40f8c29004a1c043768c0a801715f41568e7c800702fc171932280033f7c0078fdd1fb20004755800325d203543a087430b7a1f140198d8d0b3a3f8a000c00b1fc23f7c000800f1fba02147ac80031fb201141ff845f093e149421087c90f6a160c3d38fe5004a15c42de809e80173f7c000800f000611cc9628fd91d1e12cc0268934800320dc7ed800b1f3e00046e78f8b002a14fc29e8fe31fc206ec2e7823103e900560148017010a3d647c580f7001e3f747ed8401098a016c0058f9f00fa00b465880150ede1f1c8cf8e99090e160c00f8189032e3c2c01e808701ae022c3978fd3051e07e413b8ad51fa1007e0058f9f036a112c0c0801f217100560078fdd1fb63e2c0168401098a10e40428f5901ee000c000932b25da3f8c7eb8def002900b60428f5900061efc85a814c80533e2c7ed800f1fba02147ac80031d5600dc014820d005a32c2014ceab002e3e2c7ed853f0a7a3f8c7f08acb00163e7c2e781bb010a3d6401b800f1fba3f6c20084c500063f7c06f80690e821d2c8aa87c50fb246dc74c848709f219b42c180291fcd005e00b8fde805b1efc3e190b50e963b3460d4017801e3f7424f8fd880173f641028f0b00163f7c2e1800f1fba131c0d68003093e0354755804d01c613dc3ea877f03b2062487c4015961e3f92005c00f1fba002c25e8fde80173f6400b8fe1027600547f3806d1fae06ac00b8fe11fc6003c7ee807d010a3d64000800b1d5600dc06d802d00f5002e7f180151fce00040368fd70076002c024802d805a0b5a005c0171fc2003c7ee80851eb2015c0058f8b1fbe3f64292849f013901267f180151fce136c0368fd70356005c7f0800f1fba01f400087610f46081478580490142062404d828f0382033c17187ab1fa502860d5800f1fba01f43f587790006361c7ef407b80aa44240b440159fb2005c7f0800f1fba02147ac8525002a015c0058f8b00f6027424f8fde813b003c7ee83ff010a3d64022800308421ebc3da87c50ed612140948583031247a203dc01702fd005600b8fe10276005c7f0806d1fae005401dc0e31fbd00560078fdd00fa06ac16d803b1d560ffc0428f590a4a01140019181230a45343b487b323261de4210849d09463c2c02490af1dfe062414780cb1ac63f4c00a924704fe3f4201dc05508ce036c884803a80db005c7f08fdf00023f8c6f78fe7073a038c0368fdb001e3f742008fe50d2a48548bd87d31da501b60008def1fce071c0078fdd09ae033c8a882e11fa23f4c34c85651fb100663de89c70f35005e00c8fe3002e0dba00ccfe3001e3f7400b8fdb098a10047ec801900da1f4403d843500b601f47ef80e321ce0db4349860d058e19d47f384db0d1500667ec8019001e3f7400b8fdb098a02147ac80030b7a3f7c071849f01aa13dc75587d1233e21ec081407b801e3f7400b8fdb098a1eec8bd87d300da16f47ef80e3093e13da036c00f1fba3f7c019c7c7048e363200cc019010a3d647ec80450896003c7ee80171fb6100426280030b7a15e47ef80e3093e13dc3e9917b0f663f941b284230c1a17cc0b38bdd015100b60e088648033005c7ec800f1fba3f7c24f80e31fb63f940e0801901861f4c3e8917b0f8e0d946c68b0f0b0600a200cc0010d361a547e989ef1fcd005e0078fdd00063f647ef801708e63aac06a92e90b7a1d043e280d0802f021426b8441080a005c29a8018802f372c93b8580801f02147ac80171f3e003c0c58f0a801f02747ef80171f3e00cc7f185c3098201b47ed80e3093a003c0168d0109ee11cc0568eaa806700cc036c07b00da07042c985ba80db02747ef8fd9089a12fc00b8f9f01c612747f185c309ee1f4c8bd806c80f702747ef8fd9089a12fc00b8f9f01c6127400184d3091a3f8c03d81ad0b86076427b81890f9e02848f48f8a813b005c7cf8fd900063f7c071809d0976134426984d51fb63f8c03d8fe7089a06b42e181d9031242bc75590c5015a19cc598409da2ee005c7cf8fdf01c6000c0008fe3035a170c03d81d903120274011849480f73f6400780030efa1d149748eab00f60a847ed407b9fb21df48bd8fe300db02cc71c402d9fb2112c2268d011fb5005e7ec800300023f7c0168eab01be01b400b8fdb09a245047f2807b1f16029406781a71aed029600080031fbe00b400b8fdb09a2450403d8f8b1fb23aac974874501923f7c75580df00aa00040a18fd7035e09b408e918328063f4203dc1ed122d005e0f7800f00da000c7ec802d1d564ba43a091232656005a036c0851eb203d407b8106805b00b47858fd9001e00040248077089611cc7ed8fe507fa12fc03681db01ce) (ReplayFast.packedGroup 6 0x240c4c48085126600b493682d102fd0ace109805d005a080c1598085048224ca159c2af0dc2084c042893300ba00b43328b7f02fe1c4484990291dd90abe10982ab80ba0d2401642a3810a08c44994085810a0a864bd87b112dd088e93681808333060402e8222820b22e44b7408580ba00b4150817f054626540428989033223bc08189030756264c082866705562584776908d111e17e434f42ab820a0a8c150817f00ba00b40428989132a0664477810312061c3c11c4105810a26244c985df0546253c0cc88ef00ba00b44a8883312c225bc378810483330a840bb817e810b0a840bf8177054205fc04283ab13260ce4205811d9ea20a9a042c2a102fe0a8c4ca890305f20f6c1de8339023a021414d8271074a1c6c0be8628823b0a840bf82a3132a017401688ef0672066408e896083331c3c28a8199152225bc09c82a70e6e264a151c2a102fe01b44a882a30116260c1558903055e322447742af8116009a155cedf05470a840bf806d12a21c3c02e802d13120a8c48183ab02ee23bc4198a0712c10a8e150817f00da262402e802d042e25444c9935114e22582150c3bf00ba495c0164299805214da146c29b163e196213fc96f132625444bd8b0b0eb109ee50d896e84ef2abc4da8083144501e6556807880fb07340164079903e09dc436807d104e01e40c781cd102101f613d8177103e01f445a427b903e09fa03ec81f00fa09ea13bd0ed04ed09ee13d858c84ef236413b91751196022c9b688da84f7142c453427784ee09ec87688b500fa41e4453427ba1da230213bd0ed00ba216c13b827b02ee209a13fc05d04ee216a13dc27b00ba216a13dc079234a226c7e1819084ef3fd4430427583aa47ea135c429099109061c08350847f34f469486991a9508f619086af0e260142037d0d700dd08e61d5885283df07bc083412982522a7a11ac9dd168e074c5fc40d381a625ea119caad043d0896962823300ed088e5bf802c843f286430f42118c0204e2106cb83192a4dfc50a420996fe2c52103cd2d1a5e1c72102c8bf144503160dd80c484072dfc0c041ff98b6259c63c41c387621c6c38a929903e2080c2ba81ff0ae608141d88f4b268211041d5854504261c5438d82ab08a6477c0e142058e361c5494c82ab1105080e0ff82030a66145c28c8ef08407043c0e48aad119e06340f941ff8e361c5494c83b10f723d2c1d591b11ffa03c44dd41f980ba05520f7c4e301ed07b602e810682af171c2a2853681cf262408d8a0a80e7060c087805d002a047c03980250012039c0ab81ed274a322a0f6cc5b0306154c8fa88cd18f1055e07382a70c6e00249d28c67192a44bc8fa8c8480e7060c02e8015023e039c087815702c6009400493a5106e14dc00482a703da01cc23987ff23ea09142d883871f2e184c7c641eda3ea16c41c38e9c8307060c4c6898503d7190c153405381fe39c40ca805283b7105c0ecd3150bfd06d608f888e834f069c92186930b3e1bc43938723077e19bc113894f26c624c20d3ca2b0b3e1bc4391866f044e262a0ccc02910b9065e02e818483170b240fe922c81af035c0cb8f4a8303207c0bfc927123e246a0b7c0290b0105a6224853682cf0f6c5bf82f10426421c15e4139903e04e44a140d7836a035a056c0ad112d055641e8af4829b137420841439dce285209ac29726fd04a60868135103e04a419c87110dc2050c97581d702aa05340bb8b1d123e287c5db41558df2092c920414d8c0e089411a8213066a0cfc14683488287207c09485db0bce053458e8143155a4b5c5e882a714722e343778a09176e05dc4ea8083020a46945ce414d867e2bac55282130692043c981828c826b0434094833f0cc604d42f4814d15d62a9405691fd1b6e12da0a6c10d026a198c0a1860a829700e488381b28287179c3438b1d0d96207c09483390e221b84117814302964104802802504a20a9c6a28ab882970974129900f004a0a9c3988fd482871a1c58e81df02860e04556813a82874104104802502772d0c17c8a38826b05040864129903e04d40948139804a07fa094c129160e04e44ea81df16fe084c09d92d9054e214491b8033168504ee583832b067e1c4c3328a3917a201440df924c8273138c08d8942826b04a40ef8aad17a2049e3378127177d04a640f812904262dfc5568b06825319745758edf067e3c7c1dd8336824f2a6c0eb411da11a084c922410d903e4742085c38122e5041e561891f103e2b82082c7230b32288432a4103842e0d1a07cc3130762229207bc0f7004a081c58c40f7903e2ca207ac3bf170503a609a89f481b3036407440eb804a005407380eb054d03ce4818a23023e2952075c11f0305039e0128c3481af065c47b40d5804a0a9a069cf4113fd03464d3937e8187046c502402981864dd48f88577132615dc8f8805d00520a0c2b9896f130603442bb91f100ba00a44c480cb01862f74441847d015a04c48ae40d1805a29c44bd809f20f100a60618aa5263600a2065c57723e225bc2b989830186032c18b8a871535032e2b9857723e2030c02e80b3005a0a0c5bf8a8b124d032602e802d05060d22061d1f10aee15cc4c1899512de26444c940b38cba180a056c06d153902a62bc870a805b02a401640ab9e6245aa054c025040e2422053c3ab12a902960f58bb6813f08444c9408b813e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c5c78e3483bf1afc36382e106e1075e36f8687171e3a1a0dfccc702ba36220d2c70d069104ee66984d919d504e66e0825d1c6504a67398ce7266a0282093c46f1c9504361df81668143207c05040a5859a039414940a1955a028405281df0252049c18c810d17a22dd49454127827227540bb8127160e06fc92b4129867e0a2c05281271686077c09c89d502522c1c1d6810d03ae28e409d821726520d2414f81c9021e01fc0d241d7821a02940ef813913aa049c5a18129160e0c3c1de833917a208847cc41298272275419f812716860efc1858a3916fe085c0944139830202940ef81390cde2f4209ccbd1014a049c5a18b070632043409c8a3907560ce40ef8875110a44d413883a5077a080c394872507ba0bf426386b5039609f410a83428273049c5a180a503be040c18b412797a2040454f8139160e049c60e8a38827304e408081288273040454f80a503be049c51c81d71da9049e09380f9160d049e0808a9f024e275409c811b23b1075e2839348824f2f4405281df03ae049a184cf511002251c15341d782022a7c4b18b0703d22f4401982ff147100ce19580332499029618e895300ba2a7c0eb808b021a0c8c51c8217014a27540bf8348814b0c2405281d7063a0eb41918a390116043402e8a9f0e220c245db8325173a449c5c68bd115a64242192c1d70116043402e8a9f064628e410b8a9506910c8e0eb808b00ba2a7c18e87110756281c5ce832325f210640da802286470c245db81d7063a0eac3888a07173a141402e8a9f13aa0c8c2cc91ef10750c8e18e83ab0e22281c5ce8bd106122edc28290910b0e3e145c641d796860c245db8875177e075c4ea81d30b3a2f4486f85cb07861acc8f183e109060aaa0ebc31d004e19841848bb7177e16740eb847d148e2dd20ebc309176e41dc0eb431d863a4dd451c431d80ba2c1c1458a9f24da0432184c0a1061205dc9ba8a390632043410b901486130c2418cc5f3062f0cfc094430993aa4dd451c810d280e2a9c5ce427f81ca09fa181cb7f16710ba6502818d0187030c08342df965e085c54242db8766154216bc81708e904d609a834885a34b0448b42c7903e0b0e55682a685832ab440f8b5282cb059430542bf81c60ae2104c6630971028e104805d157e084c05142098426017455f8a6304110a2e2f9812880f30a2c996401980f20062026c079009902be03c80ae829b01e40a642bb80f2434a15cc0791ae50ad603c85b4817701e405d42b380f216b2157c0790b5d0aae03c8a00854701e490542a180f2454a14ec0791ff50a6603c8b8a852701e46b7428b80f21cba143c0790ec50a0e03c87ea803701e400d428180f21cca13fc079223909ee03c9160844701e488f4211990e008a101c3db16850666320834101163b7c140893d0b010606271817f8236008a0bccc7117722da20b7ca6724da2c9a0a8c151099e130482d4151a0ae130c82e413182620a5414b8de8826336ac1498dae820b1e443718df281831e441a68a6a817f0094776409f942a19bc509402380460324150816f10b9021698d82a6804701740118eed0192258408289828047008c4c980c9004e04c40c0805d14f600b2011c023010a397c221809e810b0214011847d03b902164c489510192258413d89828047008c05f8995010a189c49940bf817e09c4011899322ba08a408e8988817f021449980230762258406480bf0426289c060898906261f3415d895112ba01fc77a40c1810a24cc4008022817f008c05f8085100224ca05fc0851266008c4c483131326258402e802d26a225441a492831dd9008e064899300ba00b44818023018204c414a80be8183264c02e815101820a0c32d85e110c60a9a060c05d005a0304101415180ba00b40648213017e084c0cc40239206264c011821302a204c414e41518426030602e802d019202fe01380a39dda0d22011c0c91326008c0138131014602fc4a78658817f264c06480270262197c11189028147264c0648023004e04c44b08983010a24cc4a880a3017e030477f8cc122da265448993691311030606480bf1326009c098805d1e060a0c064808512663c7c4ae8f16817f009c0bc828b019a20c2051c9930192008c013813100ba028c7838f1505060a2c69c895d1e69028e4c980c90046009c09880a31f6a032401180a31326009c098805d0506032404289331ff23c7c4ae40a3804e05e414580bf15c9008e481805d1dda04f4024815102fe186c0518bd50182008c24a8f5305223d820bfc05d1dda05fc155415180ba01244818151042212bc111c29d1326017445782828423017409e8eed1ea605fe922828282a3017409e8eed0c36028c05f80c10042008c14384951eb90326064827f0e1e0a8a064c2af010a24cc02e802d01922c14481815113120e5c1114151810a24cc15780c9076604cc33186d10c1103260428933042205fc07c821102fe1c440428933074e04cc0a880c88423054402e84e300590546042893300ba00b40878eed02a22624108818124da240c1d8882f10a508464c9810f00ba3bb40a889890bbe0a643718085126630845b18283042217f2157c08512660ad4157810f05660ae404c8ea2857301740428933056a0ec4159908b055e043c29a8eec85670acc4c48993042648d44a89351082e25844a1802910ba09fa15ac05d0566) (ReplayFast.packedGroup 6 0xb2c03c86df0dca055402080d90dc21afc36086e30d8a0a3c00b830d0112009461e810500464af469e89d3002634dc088864f2706090a088c60d0c2244a46a540898dc21b94147830d002e1b7c0aa82130d7e1c6436086e30e2e1b14044927d185e04144c3811f0679022636f86e502aa1b846508089017e00dc98740898dc21b7c44f8ca080f3000c01c826c808304446578079199e02c401c8cbd0596016466d80d90dc61b94463813d0082338c0898ceb0986022424e849f05e6335a089c0790dc61b7c0898b5f19bd044e06c8cdb007232f402c80b10596333c03c8111195e1b8c372813d0082338c0c48cc700061b8436f871704d215f406085bd0b9e0a3c4ac808d196e1e846f78cca8113331c0888caf00f202c401c8cbd0596336c07280d90dc21b8c7f584f9051e1f4c0608da1036632ea020c18909820abc65b819f195612940208088822301e455692bc80f302c40948cda805b07ec02c86e30dca0444550802d022601e2088c6df01aa047c08882ba82531a6c673412790ca0af206cc0d9199e036466d846119cd03664b58e4b01b239ca075c19f0279037e01c812681af1b8c372813c8163000c7078cc301be02c43a1919f0006035c6948159106e356a06bc0030dc61b9409e818901ae340c6168e0681af1b8c372813d000608dc0cf80fd1b0a05746ad40b18006093c70340638072000c66d8ddb1c1e36f499280b1260d00e612580030dc21b7c37280391c1e39cc00a8025037e06e4031821719420be41c08b7680c7000c09d932504961b8436f80391ce6002422581bf037239543a487a304a6383c38c86e30e2e1b940ef82c502a603ac71e8d3d0f5604f40cf8d968073000c09d824b0e321c5c37281bd037e00e4147838102a60d8c0948e171b82390c6ba8297035e344c01780d7067a0e24031412980061b8436f86e30dca009407581830252356c694815d027a06546c241298dc21b7c37186e50d3632845c1870d1b6a34841ec813d032a35f205bc0031c2e37041488dfa807306fc1c081bf037a000c09d824b0dc21c6436f86e30e2e1b940f5815306c604a400a8c2b004a077c0758183058a02dc34d8039170634846da83d916de067c6be40b780061b8c6948d5b16de067c0ae8d8480733a243a587d9007211bc34d8a3b016e274c9f4412980064c9402a8e171b82390c6ba8039059a06bc14c8e8726ae04a4734844b097a0a720f5c1bd0006092c38c8717057a077c0f5844b025107ae001824b0e321c5c0de82bd03be385c6fd82c90276370401c8a3b0d321a1c74341df8dc21b7c0ebc0251f9506fe0de800304dd06f612582531c661b7c0128202827704ec1298cc68277339c01286df0dc2000c6618cdb0d3604ec65041b99b7a094c71441b78c6e07aa0b0c0251941051e2fc8d7c827732ec2fc8cce8263000c0988d0319f20a4467f41398dbe1b8c2be4127800609a2077cdd527a5036e69b86131a4503365568d9f02c6008a05fc2cb28023f12001c003014202fc06680d9024e333a06cc46908c2336a066c6e3000602fc05086df04c6388423284610afe39ba05fc00301421b7c3718e731c9e117c2bf8e7c80a72dfc07b400388961b7c37186e500a6000c12b825d04c6037c06680d9027a02fc6908d231a3a32bc01c80db02ba01ac110874106be457c9a38d3081b3014c001826301be112c36f86e30e2e06240778cb7106e32cc0af911b19be066c2be8cab097216f4667847719b6175406c92b7097a335a077c0530006037c066825d01de35f409c88371a9e05846cd86df0dc615f437288c708961c5c0cd8cf50972363c2fc8b011b260bcc2ea41399a3a056441b8d4e81df037c0ae816301de20dc68c40ef8006037c0ae80db0312097422588371aa639543a1919f033633cc6b28c2d1ad903366cf80cd106e35d206fc6df01ab2ab4011400380a61b7c719800301aa03c40de81be81ab1b7c71986c30d7e096400080df1c46184c31880d481bf1b7c371847313e638b2001c6df1c66014c001813901be03bc12c800102760a9c0dc81b68277009471941398dbe03c2001c0530dbe38cc00180df01e30094011400380061b0c35f82590fce502206fcd890e321c5c66381bf02c6347c10340538d861afc07881391c6604ec0db80530c1a10fc7118631112a094412c84d51b66331c7148b4b1c49014e07881390dbe04ec7198025036e12ec011844b054e06e4000825104b236cc6638053064207d471485bd1d12037c8b4814680a71b8438c86df0dc61c5c0398053040d06e630986111c46136471a41b7819e471c0ef413b8d7e1b1c0dc81b706e504e612b83ef027203c435f86c7169239e416881b906f104e612b82e10d861afc0f08139000618c421f914e82731b7c55682a704ae0b840f085bd0046098c12e844b02720c5c17181d7197a184c308813b19d6181484d42e39b4e184c3088db905c637120ebc0df1d121d043a5915f0fb2075a18bcddb0c2618447298e7705c70b8c26c869083af051c25d80b70986181484d93171bc9051e36f82a70dc21b9427e86930c6e0054615936f18b504e6225813919ce075c01c86930c0a12ec73980df028d0b861f780f10d7e1b1c7018df506f1002e36f86e300150a2e59d866f167106fe0df8d5e819b05741318ce680071b0c35f80cd0005088636f86e30dca35d405f8d188407)) (q (ReplayFast.packedGroup 6 0x4c00e8e7d00ce38b46a0825b0c5a01ca00ec00b004a098400e40258002002c23988950dc21c6436f86e30e2e38cc0398067040d0076005847308960004012801d1d0d0096000800b08e6225400186e10dbe1b8c039825b00ce03bc11f8d210f2634d200ec00b1cba393c6e0825b1a2a3782009c6df0dc615fc000800b0dc21b0c35f86df0039001e000800b0dc21b0c35f86df0026001c01b801d9cfa0024316825b1c59001e00080030e2e1aa400980011cfe1b7c73e801d000e004c0128d9b0376002c07686df1cfa019437084d7019e010401fc0010d861afc12440258002004c73f80031c2639f434b844b1ae2015c167800b0352393473784c3055612940578d10803b395c44a80248027001c00080030e2e007435488950042112c09c85bd0b9e017c02a803f0d2e004c0228d8e807f000c36f8e09004b009430782a680270154005803f1abe359c6b6825b0026355201fc6df0dc201cc012803f054e183c723405f8002000c7438d751c2e39cc72e8d9f00ae06a41678a6f01ca12fc3ec828680ab000400580031c3639dc6bc8e351b46398407284bf0352096c90b8de4808b002c6cb8d911b1212fc1fe860f04c2051c02f403f80ae1a5c167800b0e321b8c37280e103520ad47298d37098602bc0cb813c8043000444a80030e2e1aa437086df014200247398e5d089a393a00ec00b0dbe1b8c239857e800f001c00e802115cd00b6050800100061c5c35586e10dbe1b8c00491ff1d0e385c7398e4f09621a641c540218002000c005844b08e6391c72e8e091cc2359c72c8e5302a21a5c16780570362039414984a5015e342a00ec0070002000c38b86ab0d8a39fc7098d710ba239ec7378e57059e133c02b81b10d3203941a985971a02112c149849d05ad001e003842700022254005825b01de0b1a003c001000638d46af8e2f1c5238cc7108e01059e06c407282b48003002c00082610042002c00e80030e2e1abc2398001000e2ab437086c30d7e1b7c37186e513be01cc70b8dc1005a03cc05b9357052e12c477f8d12805b0084005801d00061c5c35780070dc21b7c00086c30d7e11cc4ef80731c2e096c6f082cb1cba393c1fe8045155a39cc6e086e30dca3bb42258719057a4be49ab802d093e39a200ec00700422ab400580030dc21c6436f86e30e2e1b9400e803f1b82393c2928abf1862085c1568a5500ea17448598126807f39f400ec007155a007402a80030e2e1abc36f86e30a4a00fc61e8daf0d3636f202ac0030e2e1abc5568e071c961a6c95e403f8dc21b7c37185250bf230c200ec0030e2e1abc37086df1c2636fc7378e4d0d3617e46504007800e0074372800b0dc6037200ec00b0002096c0108aad0d861afc38c86df0e2e0cf46a0847313be036c15340078a8a008400580030e321b7c37187170dca00741628007027a061403a82ad0952078409888650ba1001e38b80030e32007416286df0dc6001c254401d8dbe2ab401186e10dc600fc02a801d1a4217e40b8401d8016151436f86e30dca04f42ac8067003a174c15640558016151438c86e30e2e1b9419e855900ce367c0af8d74807f002c2a286e30dca34d42ac80671b1e057c6b24007800634846948297000d00860108aad0002002c38c86df0dc61b9413092c5007a3bb406b805480432ab4000800b00061c6436f86e30e2e1b940768261235201dc9628021058a0154079803f0261015638b80030e320b1437086df067a34846948d35000e17e414b8a72808301cc0b68182803b000400586bf0d8e00742c240018dbe1b8c000857d1c5a1b7c37182ac800338a400080a11c66118471040019c66000c7008e29006e16f400586e10dbe1a6c02084731c463884009800104aa36cc2fc81608083002c35f86c70bb217440768def018a0bb41b84039955a3052005c00b006f000c57140358d3239ca005c035008202c400580370dbe00e434d80cc80731b7c6cb8e7302c603c201bc00b006a010405880390dc61b9406f80371bb6365c69e922b01fa1fd46b640378e321b8c38b86e50d36367c19e8de1245603f43fa8d74801701e402080d9016200e437186e50016376c01b8d3d027a01540c4819f1b7a0ddc6864037806e002c37086df00e639ca01bc0390016376c03c804101b202c4306806300aa00dc69e405580064c9437086e30dca04f40608189033e0a3c0828d0c801700d402080d9014202c401c80030d861afc38c86e30e2e1b9434d80550c1a18b4318843f001609a46f08037067a04f40f380b5011100de01b80be80ab02c401a86990d3601e40018041264a036401c87190dc61c5c3728de11d0e01543a08e1100d6344c01b80eb06790156165805501f63a0426080bb0506390c0d8835f1ae903ee8af84db1a124d546fd40898d7e1b1c37186e5245603f43b94035800600e413680b100720364020808901f600d2088caad170503ee0a58aad0dbe1b940aa92bd069100d600193251afe00d403587410e92448c3d187bd1ba21b7c372815506be35540d4815d0fee052407d8344806b1b9401b80351a4600bc67d4089800600e4134807900721b8437180891bc2044414780c1004a4af46914111807202246f0800300824c9406c86e30dca009495e8d23027a06240cf8cfb020b00d49138e108113000c020932501b202c41658089060208743cf40898162) (q (ReplayFast.packedGroup 6 0x12c29a87ff0d9a1b4c36b82450bba18b41538b8f135d012e12693610b622fbc02e806325ee01ac0398095021e04b40d1862900623994382805f012e33940328263009610f4742407380c64d845288c810d0e2e3c0d181f680d7018c25c40678002018c9bc86ff26c2019c003805d0e22018c0288027110612e403f806b015a2f72035c21f004601ac039932909260832039ca6d0eba297a035cb6111a22dc2033d36100ba1c44028885d00da15cc013821f00ce288c0838155151e083c4da4067a6c221742b991f5021e145403580671706269c106406b94da28cc7d189a280cf4d84526932916ee4674922406380ba4d8433186670cbe1bfc5568063021e019c011871300a201ac0398a23020e05544a28a8e80e7017402880230a2a043c0398027149a28cc9d689a280e7043c2718b3b01ee2bf44a28a2880d700045748a731942322c5bb820f1416138c67b8b2e80cf199c9b086ff155a198c32f805f155a4d84031810f00ba199c32f806500d6019c003821715be1bd453e4067800e0174033406b800e01741a48067959a1bd44884065834a0552031c66726c21bfc55691f50a6a14045f78589000d017e5f78c9f194222cc62d404b9e5e1a1c0258d1f04b629446998b3f10a64acc8f582ef07aa1354013813e80af4414148839280ab133c15c403f8cde244201ac63f014100761df8284800f207c003401384962022005d1cb1301001e556801d000e4dd46424007800e004c63c803f006a004c63c800b17e217dc2968c82807f004c63c805d15b206dc12586f918921bc401f832b164e4a743848c82807f001c02e801318f217e456c8023036a307c62486f10bea253435e400780162fc40098c7900ba2b640ed805d15b2002c5f8801318f202840038c710692043c1a186b90bfe106c9d28c1e800f320c01f8c8500ba2b640098c7916fe2c9c93580070a0e06da01fc00100ba2b645bf8b27003a320c8268007802631e42de80a100ba2b640058bf1000e2da41a49351021e307c29b854501962fbc872401d803a001c013805d15b2004c0b78c78803b299c00e803f183e299c0098c7900162fc420d805d15b2011610b81d8807f0004003801318f200fc64289ad004612040508557189100fe02e8ad9002631e4533821700162fc401f80a10692010608793a4807f105c0914037882e12040504013802600dc64180a7023900de6418013006e3b7c642403780263d441538b27061221445b4401394ce004c00ecb271906017460e8ad88027004c6428a67000e00744ce923116d10076003899d077a004c6428c830cde001c1d68a6700162fc45b482f906720e941388659271a0a6a009c001000e1974520808514ce0074593400b800e004c642800b15d631e2005c0010026321432f8007006e0ecc38e800b14ce026418d8e6d021500de01b8b2716d20efc003800b14ce0c2c01f400b806e002c5934013990619bc003801318f220fc72f8a670082176c2f485eb23164e1c59340418026050463c4013806e2c9c009800700d2320a01fc05d15b100de000800722760f7c63c402589d20282003c007004a2ab440f80c880231bfc2b98010800f2ab440f805d15b2001c5b488ed13fd00d694d8c82804b207c0038025155a2da2012c025155a31c2012c025006a2ab44ff805d15b2001c76f8a67007e05e201ac05d155a27fc0038c791906437c0bc82cd05e200dc5938ad9006a299c01fc17f026900d602e89ff21be0ef456c85df03a622c4147803504e2195c8ae83c30e42172c7d1916b02423bba01bc05d1db63b744d54025804a207c5568c84804b001c012803f006e2be44e281a716a900fe0128037007e26e47bf89ea807f074c40f8be7164e490c58b4037804a25c402e810713ee046c0f740359f320ca40558342804b2ab4012881f13fd00960128007155a00d45b48037077a2d94003866f0e4a1bc45aa4035955a0ce401a8c710dee00fc0128035077a31b4454866f07ba04641ed872503a2072c17a86f10e52131c159403580822ab40128035000e0ce40e9804521be0ef41e183c11f3209c401b88b1190619bc32b818d02f21ac42f185e50242045417e85a3054100de19c91e90dee00da022c81f14cd0106003805d1512041c5568ad90dee0ce486f83bd007f47a401bc38506e500d6003881f16d2083c6384025800e2d9c63789fd03a62ab46428353188e0094016c9db0141009602e8ad713fa25e408d800703e22d9c63781d306a616c46238f490aa604f42bb8fac804300046104007a1da2ab402e8ad9000e2c9c19580d2800f001c1e58c8300ba2b644ff8953190a0ce47cc82710e2219bc442820b18f204943329029183d001e0038c8512a6001c6428b2700263c7c63c401d86fe320a009ca67001701749368ad8800f299c349805d15b2001c63c8c83062a0a9c9c48b2706720e9c2054007842e20d45bf82a70a0e2c9a001c63f0c920a9a000c013000e151436f86e30dca000409e8475000610fc01f89f3229e0ab2001c0070a8a004c371800108ea1b9446386df06aa0ab2000c00b0026000400186df0dc61c5c355800716be08fc2a282ad0ba242cc03a86e108ea135c067803f00e63a1c01a8e168027004c000800b0d861afc010802d04b618b2009c0a1000e38842328e32800f000400187170d52001c000800b0dc21b0c35f86df0dc6) (ReplayFast.packedGroup 6 0x49a015caad0055017e556805e843f2ab41454017955a005a051caad0145087655682de84232ab4184420d955a09da103caad16810816556820484072ab44f641ff955a084204fcaad013d07ee556823481eb2ab407a40e9955a03a2043caad010d0126556804880f72ab403d41f7955a0b920facaad182107ce556870c83e32ab445f41ef955a23e20f5caad121d079e556888c83cb2ab499941e1955a1ba20efcaad0d6d076e5568bee83972ab455e41bf955a2cb20a1caad028506f65568ace83772ab40f941b9955a3baa0d9caad12ad06c655685a0835f2ab452441a9955a2eca0d2caad15e5068655692c6833f2ab42b6419d955a28720cdcaad10b1065e5568824830b2ab441c4183955a19320c0caad114505fe556886a82f32ab46334175955a2c8a0b8caad18a505be5568acc82db2ab457e4169955a2dc20b1caad17c105865568aae82bf2ab45f6415d955a30120accaad168d054e5568c0682a32ab45fc414b955a22020a4caad13b9051e5568a04827f2ab450a413b955a268a09ccaad151d04d65568a8482632ab455f412d955a2e02094caad1925049e5568c6482472ab452a4121955a29fa08ecaad14d904665568a3282272ab453e4105955a3252080caad167103ee5568b0881e72ab451440f1955a2cea077caad162903b6556885e81d72ab44e540e7955a270a072caad14bd037e5568a2281bb2ab44da40db955a27d206ccaad13d1008e556841301b603e455680d918762ce40118a3d0511036655680db0ee232a406c89731926319428480dd180a49cc2a9802281bb2ab406d89730a12324c3b88ca9002215a487e80a081b32ab406d877119522ce450980dd155a284c59c896d0202036206dcaad00ba244453e80db0056085c120830281b72ab406f808b1952036c1de923701c9036e06f8cef01b5037e5568c651926037c6548a2b01cb0c5415340df955a3194649865d13f1037664981a718c9036e5568a1304822ce402e80d98302244206bcaad072e0f7c01540d38c760282067caad24ae2ce2065caad14fe19bc53e403f807e0552064c175000d031628a8006809f1c4419c804e817f16a415f40b7a3ea001a049c09307b902d602c8d168167165c00340b185021e5a049c3bd002502362858a6921d609ac83b4079882a028202cc0790e260ecc18982bd21820b14049904312e60164112830505fe099c39f86d307d202e417582d680b301e438983b306260af486082c50126410c14783d7198a32fc02c82cb1bf20b541fa87351b7646fc1114079876601e412f825504c20fe41f881e5056208ec05a407996661c3c1d983d700f2333405c90c90626023457880a0811b11f4006805b0e1e0a3c66282cd2292023424b8bbb19ba12ec26a91e104f61a64676408d8e1e1c44008809925064e9c3c88c4480f31c3c3898711051e0f5c1f482db07ce094c1af82d5011a02641548cc5123a37746dd87351bde339403c869317c609ec2638cd880f324741eb91eb0976088a019c549014100ae059802b00f200ca015c02b016102ce03c805f16ed00ae01180bf0056316c03c8b77193e03240038aed004602cc50580c5004d02ce285909118021bc403c8b7724f21c8c618866f016d00ae02e802b193e316c388800715da142c03c8b7700ca2f3a03cc0b100f2282c0598a7311ca2622059cc5b019e001c64f8aed0a1642440598c0080f3033c0038c5b0a162bb406583ad0e22327c8488c0100f21bd465040cb819e001c1eb80ca817f282c08d80be81930174015c0c90056322c5058ae90046046c4d840cd92520282015c0cf16ee035c06c8ae9019a0e9c00080c91416034c600802b23e9034e0c8818d010607241e5920101a629ca06cc5152336040206bc02301922daa069c2a5254d033e0648a0b019e07344c440cf8162032450580cd031900ae064870f047200aa066c0e7019303240bb8b2e819303245bb83bf00ba495c57440c9818a01743878004805729cc505870f0192043c0158b77039a03349528c00819b2f9c597806d26523282065c96718b503161eb803396ee25cc01940c38daa41d46f6403396ee01745398ae9193e26740198b2e818331f45bf40bf89c62cba05bcb63194102ce1eb858301662cbc1d5871100f2328464f86f518b502ce1c781fe8163017457440af955a30f2056c71117d5019e332806681572ab465440658cce019203bc0070e1e01da04bc81f012b2ab45b0401f96fe084c00f400180024962044c00121250216000922280f300046fb40778002425203ac001034101ce0008af680df00045d6406b80022902033c00126f1019600090bc80c70004951404f80021b72025c00119ed00465568010802f2b3408d89f480234d8402e80170022012c2d88bef009e0e047188050809f017400b801126c2012c5f785b10046087c0f8804f0a6e3d242a285c90185013e02e801700224d84025821f00c612e4011804f02d215145f7805d0b920ba2025c06323ea12e402e802e802f4d84126805f00962f6c00b819b23e9005e9b0824d00be012c97c80b300ba2f7403385b117de432423b806500de3fbc81e901b16ae17e47de825f002e313a032cbef04c638749e0866b093629444d782a680bf01741c080510e1e16c45f78e3080970004031804b23ea067492c404b849a4d8403185b117de01ac04a807313a2)))) (q (q (ReplayFast.packedGroup 6 0x46b475181e9258a20dc0ff42778cde054a00bc5a7002d09d631582c284df1bc42d3872304db19bc001426984d2129c05a426b8056177c2ff924d043909a60ec816104cf037c90680dc84c7043c12ec0c50a65034e16180d30055096e0b08ed511e909662cf81eb257d07960b0808b005600dc0f2422b8076037c05980638022018c5b1866302aa00ac488803f02fa2e5a107c22b0261040606f8711016700fc0804091818a02ca03ec03b0122083406e818f00fa0372048c091041e05542ea81c90e060f82107c03b01be02448d59328812303740838259026a096c8b5807f041e07e432f80910969083e08380dd0076083c06f425b81ba041c01d80df1912058212cc0dd1dba041a12bc44b09ed060e225818284ab112c219415b8896056a050c4710141094e21580a084a31134050424f88ae0282126c4eb0141092627a80a0848b1384050424388d6028211fc461014108f622880a0847713cc050422988ca0282110c5570141084621680a083d7153c050417d8c8a0282003c17d000d07763878006834f43b410840c38e22030a051c81f0145066640f819882ef017411e414d883a0532047c6f90d3900ee01d815500e6000601d81550c4e04e409a83bf011e19ac3308177000e00041ed82f107a505de01d81550c4e07ac09c408f80760554313813900e6088409a403b800605dc01d808f026a07740d3880c83bb0ef41df810b027100ee01d86930056000c01f822901420044098913508fa0774117c0dd01aa08ae93c816e84531a4c01f803b0056000c89a847d26ba1ea40b04221877e1c940d3c6f102dd05de00180070dea05ba047c1610d2600ec015803f26ba0284047851502de2a6c8cd8106811f000c01d802b0756177c098816f0a061bc435e8329034100ee01d81551ea2023a01dc0730075023e01d8e5f0586000c0b0816f24ba001c11783ab0cca08a4138862902ee0df201dc08f0e1e04d40d3808b007608840aa41a7826a041c11580dd034e189c76e8138845708ac72f816104762bac0aa423b8262041c27689c902dd08ae72f81610456041c11a862702aa13b40b780d5046f154c4d04235820e04d40338138834f069c0aa422b811e1c3c09a8665011640a40aa8139077e48dc94682c2811f04d40038edf02aa06bc083808f1cbe058409c83bf0622000a110c13910a2088a027c5e70df2013a0f5c3bf03b74f240b741cf802202843228141005504060fa8003039e04d400181db027207d418a810083b749a41df86b52499073e01f8a0d058506ce1a082c2833f022c98d817b840e067c0bd41a7834e05ba0d7c003132205ba0d0d255241220320aec15302af2644001414b91ca0352096c05d01b904a602e8160801308b4343800920bd049e09d81d30231044e20b80a08203221401540d1824603549b780e4819f06ec50340b582c2085c47a40ab89ce0282052c00f0582437c06c4095a536000a036c8c3014101860a581fb02a205640af8a9b0f1a20642cf83e10cfa0f0c2a780a50b95008e545802300c20044050809900da03dc0ba854f1536067c04a80070e1e1454840806f239649fa04ac27501a901b600f810700cf3dfc0b74061816a04e40b68b7f00c2138a011c6611dbe000c01580b50046019c021806d020e3dfc09a406d80063b7c01580b50772198401180670086043407b8a9b0cd62e540ea80d48087177c0bf8159027205a40b686f10b3e2a6c271832b16fe1c9c33f867d021e010c35e8215078e055c287850d09de0a82033c661000602d40118177000e076c2859091225e0542011c3b902de0254086817502ee001c0ed81af0b15000e11b802300ce000a011c06d02ba000c0558023025a0174488830700420402055c8eb019e02ac08040cf80da0574010800281570174488808d9e8a0352036c02b0006008c096805d122201b4475808d0156033c00e8100819f01cc001408d80560174488806d11d6008c09680cf024e02342d380e080db008c09680031db6040403980ab00da03060e680d4811b049c37887270e460ef400981b280db0f741de8013058606dc0c7937d094a33c2001c023025a044c03680ab044223ac001802b02060a22001c22111d602340ae8113004604b403680ab05f207ac0018561041e084c115812880070884475808d02ba044c011812d00da02ac17c80a10ac21a8c1098863000502360898023025a01b405582f9011a4414080408d811a035c475408d8226008c096806d015603540e6932880db07ac0368545011a004405080c70252153c093409b9daa00aa046c289044223ac089806d0a8a057404681290106073c06a406d844223ac011812d022607ac036808d0252074c02e891101a2172408791f9034102360f5808b00562ef4144406d844223ac011812d00da04a40e98819024d01b611088eb004604b408981eb011615cc01580d50142049c036815d0c4217ec06083bd0586004c080406d814208843498023025a127432f808d000e01b404d8000811b1bc42d393c90e460f0404641eb80ba008c11a812d11d624440f593ad01a908860898221000e03040bb81008183008c09683bf07b60174060891084730d040154235846a08de1448023025a033e08083bf019d08d611080e182ee001a02ac6f107b60f74393936f0e4a038417a81ad00a908960e980d084473d4416142218f62) (q (ReplayFast.packedGroup 6 0x174098808b0056000402240538146000402e8053018e072e09a83bf0116072c08680d4818f022c013822e814f49e406a40a380ba04e41608053830e000602e800102720b040538096800301740638241000203bc098801d024603bc0eb865d0146182a000c0c7048201740298135077e000420d81e8800301741208135077e00040f4c02b263607a2000c05d0482000406f8135077e0f6c178828c821b0efc5f38ed70e4e072498c810680a7031c12080530cc20ee497c810d08363b7c015410d821a03ea029c0c704f609041448053051509061d6824080a70a440458052852300ac06a811f261d0a363568e8b000619ac9cd80fa8517030c5bf80f28513031c1098aa50056009c20d821711ea01ec10d866b2286039213dc9d304f609f602680e484f716f403182730426085c552802a84e7274c5bf826b809a05d2063d37504d6031c139827b024e23fc072427b80ba09cc13d822593a60894039427b81ba01f40e985991e6e1722063c26b011600ac20d937500ba03540e2827b011600ac74183490a8a031c05a427b82c2037474581cd271d09ce02e8107028e0474a03908d0056084c552426ba6ea017409180d9029604c2132c8b902e9024e04980f684831c445188026844b0494112423f855a3a0a118ca3d01a908ae18a82c2841f1d6400141fda122000a053d36f01a9024e0e980e680e7013406d404b80e60086010820f0056000c19c805d0cde177c1d5828f071e00ec89a888504e206847cc86b50de20ef41a1809703021ca41ed83dd03fa131c17e804a8043000c05382c30222008409f80d5039a024a111c05d0075083e00180a70445030606083dc8407047c00183ad004e0d141a483290403084c2058863058507fe10b811c83d3000c92782c28323059414a819083c74c3c015834904260d1435a820b04e21c2419c83a50e36182a0edd23500050696138816481ff03fc40588bc813b000c06f81a5013a2212085c05d0215075e936802a82cb059416141cfa7120b0a0e5c03b01be1ad41358002838304c42cc816f0de21c8c0e0849d03ca00fa0e0d11501a906b6073812501dd061e0da80d482e748c40724165800608b4506415d85f205720a7c10702de053c40c410b949a0552013c021004e023c085415d904241c2094c21703b5042e070810b0252030c010802b02e6042c10b815f02ba058c1a4852503b10576061802102e60354110813da74a043c9874133a7da0f82085c02b0006030c08582171009042e06b80f48203017409c40f580ba05ba06bd25d0005030e01080e10006039428580c300560e5c5c288f48187038401080e50006018c04586f5024102b69e480e4811f008406b40638042009a02fc41b03b1012e0d6827c8043000c02e803b009600841de93c901c1012e01083bd01c21c44025808512e6025c0bc8311061e057a010c3ad230e0384388808500be00ac13880030bbe008432b926104ed012e070808f0096018c0a8408f811e018e0318002811f01cc025815d02bd018e24191e30f1e05c202fc3ad0159010607880f500ba04441858154807b005402f403383ea06e40e58279023e03dc2af8e82802f00cc8774015807a0054080804100a2018c06183bd002e0e0412083f70392023a061c1010482018c01e81770185018e01e805d0202037c0bb82410165014601e80410216040406a805d00a205dc06f80b300c6083a028c03d00ba04041c08177026608b43438e3700a104ce120805d002e0d2427180f3062a0872085c03d00ba0374080810b0482039a085c01709c5040601e810b07960ef402e803b0c4e030e00b84e3068a087c35a8724815300fc391408f89c603cc07d92a501cd0226109805d111e218c015841b0169005600a81e307020f3c118871507e5005600a86f9049602241f5872d0baa08c436882648113005418f8017011217542e883ef0462326459981871a5d02260478014809302cc06f40158626017401e80d5002a04f405480c3038205940248133048206e2024c313064200f402e81010112083402441c1a48a12e46958db68267030c01e80d5002a04f40548313038204cc51e824101f507061898165007a0174314899b04060122099c313048204f4061801502ca00f4190805d01520bc400b80030d0e08b4271813301e202241468349052a0122061c03d00ba035400a813d01520b0c189832105e2005c3318003045a178406181b90166138c07780f101f606d483186a08373048c06f8a3d01e502a616183130642017400b8201006a055427180a8827b00f41908687045a0e0482041338da24c9c71b40c386260902054c24101e1005601e831306420bc402e802b0586005c05481d7261e0052054c0a900562e6c54b812081532a5c0aa403d815246b41c6805d018607a41d9803d04f5030e05491ad071a017400b813d1ee23d9411f8f6a802f005c020805d103e0712020c1e90baa01040e089730702449439684d304621b2413982d91c4e030a032c155004a0582020c3b303d20c848ad401782ee0a242ea91ad0512035402e810f00820e040ff81b90a6a0314032828b004a005c8184065821e14d436b86d300ca04cc7c082b7041101968d6810f00820e040ff805d0a6a1b4c032820503721b5c0e7802b1daa08aa145c16102360522144c10f070201040ff882b0a6909ee599823083ff) (ReplayFast.packedGroup 6 0x42a00dc0010022006c128805f00c5006e02c801a80e300f402e8139077e04d2033d13f01a9006e02f801b0056019c0908ed503f1019e02f8f0f0005018e04a802a80bf006c0008011005605f411e805900ba07e40f981d880b300ac10d8bdd0cd611f489a800280370004008802b007a012c00d817d26ea050a02bca83042a0864035832f0541006e01e804b00020044015801b00064a6c12893751e1e03c200dc03d00ba00ec00d8055811a03aa00dc3bf003606ec21380550586000402b80d503863eaa00dc05d003600ea02bc03d0096107c12583d50c664dd47974055807a012c0008011042205d407a8051807a00e676d8096803b00740aa403380da03a4256403182f201b4082401d835e041a00bc161016a076200ac0c518ed001e0038030801f031407f4005823a167c07240018002017400a800502de1bc400b8693020e167c0544005800a003c00e805101ee06b413280ee801f000407c80d1003a001400b80030072003c4c88146801f00cc10982170056005c0078693024a218c0c84039800a003c00e80db024a08fa007c01d002e003c0ab80388067015400e8017000200cc00780391456141c161405580a2007407b80ef000a06b41324051800a0cfc0e284e2806725dc06a4005806600044b9805100b20cfc00240518002005c0d38002808f2034001403380020054019403f858600d4678403380c60cfc00b8693007e011c1099245000603540dc8033183a0594077811f0111013607b84ed01f5011e0318046807f009c01f804781aa25dc5bf80ee807f000400a80270056085c0798123023a28f413e401d802a000200bc00102ee005c00e808f027e02bc0538178804307cc5bf401d815e03c400e810500ba055451e804d02f1007600b80510001005e02e80af002e00ac0ef818702a9005e0018001002e20047a881a4802f0004115812114ae09c413c920101e10006000801703f2007402b8001002e079c271802101e100760008057002e04fc0fc81210296044200dc66702cd005e02f80670002015c02f80170036007402e803e803b014c02b83bf0e52166402e807c8037000c00e866f024a0d2402a83bf078203b487d91b9065e497c10586b9008e19541ff801b0f32487c8d2406b85fa07441f040558e4a1ad487d401d9db6039a00bc05f0002015c010805d002e065c09d809f01b603741128b9100aa4dbc378932907860f0405f8722802f017402f80030002008400e801704ee23d40b0812503c5005e02e80570002008402f8003002e00ac035807102060392038c5030bbe19bc37891350d7a11f419481a10e363c6c8d2401780ba015c02f800300020084136854100ae000400b806b80fa05bc2cc86f10151005e0008021024a005c0f180e480bf00740018163000206fc02f802100721bc4160812300ae036402e81310e46040c2d3802b000e0b9a00ec0010006015c00e81bf00be0084091805d026207140f1405f81de01741608edb0261007600180570cde017c00e80ed01ce017409a90fb035a42348dc832f0d760cb4038820b008e103c14086a10f2e062a00ec0670002000c010801d101a1bc40b9401d80ce000c337805f07860f0402e805700d601f40e0801c80d70004010849d00ae01ac28180e9234a036a035c05700d608945c884f109be4ca40388125023e065c15c40718a560d1435c906280d7015c0c2813b03de46941a4852b065e497c1058081243e103c058406780ae03ac053809680bf015c02f80eb272a040202fc05700060e3c1df880d0de2036c02e81f680af0174001805f00ae030c038807900d6019c01580570186106c06a81b5007606e2035c057018604c407781a924ad019e033805f00ae01aa03cc1611db603ea035c66f00d60efc39286b5072901ae0618f8301e5017e02b80c3058205b402e82310271015e02f805700be019c0b680030cde09e432b86b90731017e033805f004e0eb4051800280bf019c035800100e24ca417c83db07820efc0d480fb00be17cc0c3807901da000c10f8ab31722137c24f82a3250e1f940c14073806a157202fc33f0056087402f406b80020a3c03580710cd2000c38d806700e6028e19c820102b901ce000828f00ba02ca035c06b00ce48bc029407180ba01c4039801f007501ce001807100ce01cc05180a50bbe08e2052c07100ce19bc9c340a3839e000a039c003011e000403d80cb05ba01c4091805d01be0cac1a080e50056140c37885df0d7901c602e808f01de03b40b68001093a019c09a92f901e60be410f8071068200ac10e8ab304e606f499483db0d420f0407181750de21c8c2d480bb0f9e095a038c08f043e05b416186870256444c01583bd1566198c161808f026a00d47728629248a0504365877301fa03543c5811f04be09840384067800207e400080af00ce08c407840678406035202bc003011e056404b925d01c1014e02e81348003017405180530002041c00e824100ce04d200ec10701ba074c0a740018146014c039801d00020cac5bf80a500ae048a052cb7f06560294867805711e1029602b80e480e7014c0008073048203bc07b81b504d501ce0518053000201cc00780d90072074c378859f02661c8a039c1b5237201cc0a3401d8002061c0258053014603bc0d4801d0149014e051805d00a604c4063812300963b6c07740c780a6))) (q (ReplayFast.packedGroup 6 0x3600a800d0032036c020813a8033005402e80190002002400b819d002200ac016804104b20472020c05d003200040048017033a0044005802b042e3b540ec834304524bf2016c0e502e23b540e992bf0486172a00ac00d007a012c00a802d008e01041df80e6808f0efc0ba4041807a012c01680150002002400883bf04b203da016c0010012005c0ce8011001600f404b87f91c81005601e804b001a017400c80170012005400d401780ba00f40008017009600640628009002200ac011802d00722934072403983d62062016c02b0002003400480c5007a005c02580190046293409340238002293408e4019801200340008011007a041c06e813904b205ba00bc009002e00f400680090002004400c80f7040e05b40ba80930059006601e800d00020024008802b24ae0efc1e383c502fe025c075816900061bc419585df00da2dfc27186bd0492091410a8219022a1434150401587ba495c0494009802a006400440158446005200cc03d00b2003400a804b003200f4025801b04de3b6c0ba401f807a012c92b93c902e9002600a800100ba00ec004803d00b20034025802b0122000c23e9135043e023404f401b807a1ec404b4019807a050a004c0090bb200642cc803d002a012c00580010a8a035402e8853007606ec08d84e3068a4bf40ba4019807a0054025800d0002002c0ee801b0032341c6408071067e16da00dc03d076e071c71f400980b200f400a804b0002004400585cf0c4a367400d86c90da2006478c862b0011006e00a80010386214a00cc0b909a6302200ac05d001a00f406a80150276046410293ac802b00f406a800d005600540758f210271005601580030bbe035400680010022002c00c80db01ba021c10b8a69002900660848056801b006400682228033000c013800d005601740fa87070091005e02e803d0469003601e800d002e0cfc0138001002200ac0018019004601a402040198056009c0058001003605d407b81eb14d2006200dc3bf003649b4056401b8002006606288c4801b003400c8017077e075c07286f1220a0bc40018e8b101a0482006c0010032009c008800b01e6006c32f8bfd09622f6c39c847d001a399403a81a30baa102429a401b804e005c0008011005603c40de821f1565006600f8027013200ac5ed8046802f0004008800b007a025c00c80d50442005a00cc027007a05b4195802b10aa046200bca6900ed002e015803d0002016c052800b002e0044058809702d21fe412982110b3e1e3454d85c70b920f14128824f04760a8c94d92b4802f00f400580a5002e009c00c833f000200ac001801b1db6010a00dc03d014a00e400c400b80a2029400c803d000202bc00582c306660efc04b80a70421002e05780a900a2006c01e8017005602c404b81590016083c0ee400b807a00040c480cf00de0444005817d0167044c04a40b1814a3b6c00c40af815201440528017003600f40008189084e140436986d7018a033c0fe815302b2214495782c28153005c97c801a80a3006c00b80010b32029401e8019031200ac02885a703ba0244067847d1db604449458002814f4e8c9d040a5802e009c0008175014a0b0c108817b0ae6029c2cc85a7275e0972053c017004e006c05282c325ba4dd407840a5802e009c0ba801b084e00ac05280a701ee4fcc54d40a781f6000400180a7255e15cc34240a782264dd40de929a814b005c013802b00364dd4023c0f100d2000a00dc02b002e009c00c801b042e011c0528a83047a0762052c00102ea085c213808901ee293454d8a830d9a1b5c335860f04e9022609e8000808f006c0eb8018803700f400b8027003201ec92b80f28033017400b80d502de1bc40138135007a043409c4017802e4dd400b801900ba00ec00d88ed01a9006e01e804b01b604fc07386f1077e011a00cc03d009603ac0b6808d0445005e00d802b007a00040448017003201ac04b80eb0222056402e81391daa085c00a85610d2e287a035c05d077a00ac033813f01ba0efc76a80e7002606da033c0d500af073499488e502a9006601e801701120ef40158001023201ec072812102760f041e1833900d6017406f832f0032092c95980d5040a05140e682270692497c0b5811d04321dd42a280bd0f1e097200cc05b058606dc218842f00ad005e044801b007a00ac00b811907820f0c02e803d027623d408c869300b6037c1978019042a029403388f500b6029c2568269098a18d2053c05b097e09fa052c03d000200dc002811d024e05342e54019807a000407281d9002a00dc3c7811d093e049c2cd40178056000400b80db00ba037410b80150b4e221a00bc01b00560064052805d002d029600d8089007a05641e183c10056000405281c903f64eac02e823d04b50296015803d0002057c0ac83e105ee017412d8161016a0ad450f8014803300ac0008019006e020c0c7803d04650066349808900b600ac05281ab241a4f0c25f80e30802006442182d328060a0c8bd87e90f9e025425f824f04aa056c09b88f2814b020c0c7408980360206031803d0056000403c809701d6056437893c90f1a020c39381690b3200dc048847d095501e601580010182036c9e4805d018a293406e4063807a0464060813a80bf000403181792792017a031c03d000248c404b93c9018a2934080405f818a) (q (ReplayFast.packedGroup 6 0x440058111001a000c1a082c30de6084433685e10c31002e002803d0012001c00a8158800f00f40048097000a12740058aeb0032001a005c003001200f408c800b01d6025c09c925d01c230740b6400b807a044404b80830002002c13780c480172b740004009800a000400480c5002e003c045919b0036002c01280130241002e00b800b000a003c0458001001203148cd801b00ca23d40a98149011a03ec02780730585006e00d8005001e022c00b813b027e09b45c8401b800a003c0458001001203148cd801b01be048404680f3009e00fa00dc005001e022c033400f8012002c00b801b000f0004062800525d62a942f585e92606045c003800e8037007400d82c3000200240028863108e02da00dc009000218343778003045a178432a847d2722024200bc001000a0bec00480e10002001400b8c81021e2bac10983490091005e00480c912560012005c0050412000400480c5005e14d2004c0050016005c004808b15d6091c03e801b00330014045803d0d260064030800280370014575814b01b50066002808b033a287c00c801a8013002c00b8009003e09b400280011722287c0af802509da000c0b880a30e364ea200fc17901ae054a00dc2c31412000a00cc00500061d6498d8276802f039406b88f4801700141a0801700160004072800500220b0c10886410a8a29a200bc005002b0664000400b8012002c047801380ce04fa005c005001a002c1098ca305862aec001400d8002004400280350365002e17c8005053e01fc1044009800a00240ba86f10b4e1c8c0cf821e80130efc635925702dd001600287b100ba002c0048027000a0034015804701ca05d40b7812916fd002600287b1001a004c1e083c3001600ac0028009000206040af80e501b601740b78217065e01142b08343083a00dc17b86bb065a067423f85868027002c002800d279201e4072400b8446001400f803d00960034002804701ae0082002c01326ea0004005800d002a035400c8017025e047400290e4803303149d081952755005e00080c50016005406a8027001a00ac5268017039207549d5805d0031005e0068be700a5005600080c500160024015801527424eac08781c9002e293400d81930259006e02e820c802f002c00093ab0392063409d4015807a003400480810786005408e818501ca00140938a9b0b960a641f04015805600040628a4d00ba0004062800b001a002401580dd003205bc106822726fe00a413140138026005400b801b001200f408e81b1000a049c2e540158026003406a8015002e008c08e8f7f01c9008e00980d5002a005c011922f0019008e0068ed70209005e00080c52336002a00ac027001600ac07980f1002a01740448134802b05d400480f7009a08da009c013001a017476d803a8027004c01e804b00020314005919b01ed004e01e804b002605d410f8a9a802700341df80d521c20032005c023001200b4005878d02bd002e0198015005605f4004800b02a601749ba80b4801700ac00a802302fa002c00b803102e204149e4805d002607fc0834031802e009c01580150bf2008c055803100ba0334256817501ca05bc14a8d98806301740558027004600ac00a817d0016003401d80cd00620a140ba4017805600540be800b005a02ac00b9375006100b6011802b007a002c006800102e21bc49e4805d0e4e03140838edb040e012c00c40238056002c0168023004e00e400b8033023a085c0f64039807a008c013800b0012057c0a881fb007100ce015811303b500b601e804b00470084006804700160efc06680f68043003400483bf01f500560158095004200f4025801500120034015811302be31ac07d402180ba002401580b304b500660118106802f00ac0898009015600ca00ac001018a002c462401383ba0212005c00b26ea004c00a8071005600f403d8009001a0efc01080fa802b004c02e802b000200540b7803b2792000c0fa809d110a0b0c33586f9049618cc3418d010121005600b800b00020054009805d001200ac0ba80fb026a00649e480f3018a293200ac01300ba002c0068015002e03040734015801a00240f281ca8027017401e804b004e00240058693001a00ac00a80dd02de066c0b081e501be01f437882670b324f0c25e824d00f21c8c1de83c30782004c143929b25ce4ad2010c1130089005601580150002026c069864b1499005601e804b004e002401588f500c6044c1de81e10027004c069400b807a002c025802700ba006c06f81f10029006e006802b00d6017a00ac0090056048447a817d022647da005c05d002a002c00680090056037c032815502fa41ea005c015001a002400d800b11ea48bc0a9400b805600840158113001a0354005817d004a41ec07282210141006e004802b01e603ec0de811325e1005600a803a802f3b6c0064015801a00240158edb01f606f4059400d807a0034025816d00ba04e402a803d001a012c0b68001002a002400b805d02720cac2b98159012e000c92e82630689005e01e800d01aa00ac0048159012e002c0898221002e006408880250141006604280d703b9005e015803d001a05f49ba8110802b00f4000809700120034025802b00ba010c001400d80ba00f408c813900560004526800100360312004c00b007a00040088009002e003404b87f914d1) (ReplayFast.packedGroup 0 0x40f80051f060174002803d0002002404b800702b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38792 : (runProg 6 (evenMask 217) (s38792,get4 s38792 0) p38792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h98 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u76 76),(R Z7693 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z828 1),Z5036,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),Z5741,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6494 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,Z4545,Z265,Z265⟩,⟨Z1051,Z5334,Z1051,Z1051⟩,⟨Z1876,(R Z5832 u117 117),Z1876,Z1876⟩,⟨Z2848,(R Z6702 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),(R Z4781 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5524,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6943,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4886 u76 76),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5648 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6300,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3475,(R Z7192 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4106 u117 117),(R (R Z7749 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z5204 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨Z2655,(R (R Z6538 u28 28) u98 98),Z2655,Z2655⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4607 u107 107) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1103,Z5363,Z1103,Z1103⟩,⟨Z1928,Z5860,Z1928,Z1928⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6783 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z457,(R Z4820 u76 76),Z457,Z457⟩,⟨(R u84 Z1226 84),(R Z5556 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R u63 Z3231 63),(R (R Z6993 u28 28) u98 98),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z692,(R Z4933 u117 117),Z692,Z692⟩,⟨(R u77 Z1487 77),(R Z5673 u107 107),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2408,(R Z6344 u116 116),Z2408,Z2408⟩,⟨Z3548,Z7425,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4282,(R (R Z7768 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5263,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1813 u107 107),(R Z5790 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2674,Z6592,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),Z4667,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,(R Z5382 u107 107),Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z5984,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6859 u98 98),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z491,(R Z4846 u76 76),Z491,Z491⟩,⟨Z1296,Z5591,Z1296,Z1296⟩,⟨(R Z2210 u171 171),Z6154,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z4976,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u63 Z1562 63),Z5693,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2461,(R Z6394 u116 116),Z2461,Z2461⟩,⟨Z3649,(R Z7530 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4415,(R Z7834 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5287,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,(R Z5809 u107 107),Z1830,Z1830⟩,⟨(R u126 Z2813 126),Z6650,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4740 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5401,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6016,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,(R Z4866 u76 76),Z555,Z555⟩,⟨(R u91 Z1374 91),(R Z5623 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2256,(R Z6196 u28 28),Z2256,Z2256⟩,⟨Z3388,Z7122,Z3388,Z3388⟩⟩,⟨⟨Z788,Z5015,Z788,Z788⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5715,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R Z6442 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R Z7593 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4021 u76 76),(R Z7724 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5043 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5753 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u98 98),Z6506,(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨Z270,Z4563,Z270,Z270⟩,⟨(R (R Z1073 u69 69) u117 117),Z5344,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,⟨(R (R Z2873 u117 117) u127 127),Z6713,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4790 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5540,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6956,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z652,(R Z4892 u76 76),Z652,Z652⟩,⟨Z1433,(R Z5659 u117 117),Z1433,Z1433⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z6310 u28 28),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7210 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4203,(R (R Z7754 u28 28) u104 104),(R u65 Z27 65)⟩,⟨Z899,Z5233,Z899,Z899⟩,⟨Z1767,Z5772,Z1767,Z1767⟩,⟨Z2659,(R (R Z6550 u28 28) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z4621,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5368,Z1108,Z1108⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5869 u117 117),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6803,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z462,(R Z4828 u76 76),Z462,Z462⟩,⟨Z1235,Z5570,Z1235,Z1235⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6126,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z6999 u28 28) u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z710 7),Z4942,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),(R Z5677 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u63 Z2418 63),Z6352,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3609,Z7454,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4291,(R Z7800 u98 98),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z5269,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1817 u107 107),(R Z5794 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2683,(R Z6608 u98 98),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z330 71),Z4683,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5386 u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5992 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z6869 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4853 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5608 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,(R Z6164 u116 116),Z2244,Z2244⟩,⟨Z3357,Z7079,Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z4987 u117 117),Z758,Z758⟩,⟨(R Z1574 u27 27),(R Z5698 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6404,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3665,(R Z7545 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,(R Z4455 u117 117),(R (R Z7848 u104 104) u116 116),Z163⟩,⟨(R (R u84 Z1019 84) u116 116),Z5292,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1834,Z5817,Z1834,Z1834⟩,⟨(R Z2821 u117 117),(R Z6666 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4745 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5406,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R Z6024 u116 116),Z2042,Z2042⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6896 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z564,(R (R Z4871 u76 76) u107 107),Z564,Z564⟩,⟨(R u91 Z1379 91),Z5630,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2260,Z6208,Z2260,Z2260⟩,⟨Z3415,(R Z7131 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z800,Z5019,Z800,Z800⟩,⟨Z1638,(R Z5720 u107 107),Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z6450,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3795,(R Z7600 u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4043 u76 76),(R Z7737 u28 28),(R u1 Z13 1)⟩,⟨Z859,(R Z5051 u117 117),Z859,Z859⟩,⟨Z1718,(R (R Z5757 u107 107) u117 117),Z1718,Z1718⟩,⟨Z2620,(R Z6516 u104 104),Z2620,Z2620⟩⟩,⟨⟨Z289,Z4571,Z289,Z289⟩,⟨Z1077,Z5352,Z1077,Z1077⟩,⟨Z1908,(R Z5847 u117 117),Z1908,Z1908⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6726 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z443,(R (R Z4795 u76 76) u117 117),Z443,Z443⟩,⟨Z1217,(R Z5547 u117 117),Z1217,Z1217⟩,⟨(R u57 Z2100 57),Z6086,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6974 u98 98),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R Z4898 u76 76) u117 117),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1458,Z5664,Z1458,Z1458⟩,⟨(R u77 Z2334 77),Z6322,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3506,(R (R Z7255 u28 28) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4231,(R (R Z7760 u28 28) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z904 84),(R Z5243 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨(R Z2663 u116 116),(R Z6560 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4641,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5373 u107 107),Z1114,Z1114⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z5960,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R u57 Z2939 57),(R Z6841 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,(R (R Z4834 u76 76) u117 117),Z483,Z483⟩,⟨(R u57 Z1254 57),(R Z5577 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2183 u98 98) u110 110),Z6134,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3320,(R Z7012 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),(R Z4948 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1541 126),Z5682,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6360,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u117 117),(R (R (R Z7810 u98 98) u104 104) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z5273 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,(R Z5799 u107 107),Z1821,Z1821⟩,⟨Z2735,Z6632,Z2735,Z2735⟩⟩,⟨⟨Z334,Z4699,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5391,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z6000 u98 98),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),(R Z6883 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4857 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1336,(R Z5613 u117 117),Z1336,Z1336⟩,⟨Z2248,Z6176,Z2248,Z2248⟩,⟨Z3375,Z7088,Z3375,Z3375⟩⟩,⟨⟨Z772,Z4996,Z772,Z772⟩,⟨(R u91 Z1590 91),(R Z5703 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6414,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3690,(R Z7568 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4491,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨(R Z1839 u164 164),Z5821,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2829,(R Z6680 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),(R Z4768 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5412 u117 117),Z1182,Z1182⟩,⟨Z2046,Z6032,Z2046,Z2046⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6900,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u77 Z629 77),(R Z4876 u76 76),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u91 Z1389 91),Z5636,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2268,Z6218,Z2268,Z2268⟩,⟨Z3425,(R (R Z7135 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5025 u107 107) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1654 u128 128),Z5730,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2556 u117 117),(R Z6464 u98 98),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3823,(R (R Z7650 u28 28) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4094,(R (R Z7744 u28 28) u98 98),(R u1 Z17 1)⟩,⟨Z884,Z5198,Z884,Z884⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨(R Z2634 u179 179),(R Z6528 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z293,Z4582,Z293,Z293⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5357,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5854,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2888,(R Z6754 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z450,(R Z4816 u76 76),Z450,Z450⟩,⟨Z1222,(R Z5552 u107 107),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),Z6979,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u77 Z681 77),Z4926,(R u77 Z681 77),(R u77 Z681 77)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z5668 u117 117),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2401,(R Z6332 u104 104),Z2401,Z2401⟩,⟨Z3524,(R Z7278 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4245,(R (R Z7764 u28 28) u116 116),(R u1 Z38 1)⟩,⟨Z915,Z5256,Z915,Z915⟩,⟨Z1791,(R Z5783 u117 117),Z1791,Z1791⟩,⟨Z2668,Z6576,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z5377,Z1121,Z1121⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z5972,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4840 u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5582 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2194,Z6144,Z2194,Z2194⟩,⟨Z3324,(R Z7025 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z739 71),Z4971,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1546 126),Z5687,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6374,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3642,Z7509,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4305,(R (R Z7825 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5278 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,(R Z5804 u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6642,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4715 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5395,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,(R Z4862 u76 76),Z548,Z548⟩,⟨Z1340,(R Z5619 u107 107),Z1340,Z1340⟩,⟨Z2252,Z6188,Z2252,Z2252⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z780,Z5007,Z780,Z780⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6428,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3696,(R (R Z7589 u28 28) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4526,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5305,Z1032,Z1032⟩,⟨(R (R Z1869 u104 104) u116 116),Z5826,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2834 63),(R Z6688 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4775 u76 76) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1197,Z5513,Z1197,Z1197⟩,⟨Z2053,Z6046,Z2053,Z2053⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6932,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u77 Z638 77),(R Z4880 u76 76),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u91 Z1393 91),(R Z5643 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2285,Z6230,Z2285,Z2285⟩,⟨Z3469,(R Z7149 u98 98),Z3469,Z3469⟩⟩,⟨⟨Z811,Z5030,Z811,Z811⟩,⟨(R Z1658 u128 128),Z5736,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2576,Z6484,Z2576,Z2576⟩,⟨Z3866,(R Z7673 u104 104),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u76 76),(R (R Z7695 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5038 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z6496 u28 28),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩⟩,⟨⟨Z267,Z4546,Z267,Z267⟩,⟨Z1054,(R Z5336 u117 117),Z1054,Z1054⟩,⟨Z1879,(R Z5833 u117 117),Z1879,Z1879⟩,⟨Z2857,Z6706,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),(R Z4782 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,Z5526,Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z6058,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6947,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z4887 u76 76),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u91 Z1427 91),Z5650,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2295,Z6304,Z2295,Z2295⟩,⟨Z3489,Z7198,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4107 u117 117),(R Z7750 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z5206,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,Z5769,Z1735,Z1735⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z298 u69 69),(R Z4613 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1105,Z5365,Z1105,Z1105⟩,⟨Z1931,(R Z5863 u117 117),Z1931,Z1931⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6789,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z458,(R Z4821 u76 76),Z458,Z458⟩,⟨(R u84 Z1227 84),(R Z5557 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6995 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨(R u77 Z1490 77),(R Z5674 u107 107),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u63 Z2409 63),Z6346,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3550,Z7428,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4286,(R Z7796 u116 116),(R u1 Z43 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5264 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1814,(R Z5791 u107 107),Z1814,Z1814⟩,⟨Z2677,(R Z6594 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z4675,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,(R Z5383 u107 107),Z1127,Z1127⟩,⟨(R u7 Z1987 7),Z5986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R (R Z6861 u98 98) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4847 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5596,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2212 u171 171),Z6158,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3352,(R Z7051 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4977,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1563 63),(R Z5694 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,(R Z6396 u116 116),Z2463,Z2463⟩,⟨Z3651,(R Z7539 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4430,Z7841,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5288 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,(R (R Z5811 u107 107) u117 117),Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z6652,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4741 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5403,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z6018,Z2036,Z2036⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6893 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,(R (R Z4868 u76 76) u107 107),Z557,Z557⟩,⟨(R u91 Z1375 91),Z5626,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2257,Z6200,Z2257,Z2257⟩,⟨Z3390,(R Z7128 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z794,Z5016,Z794,Z794⟩,⟨Z1634,(R Z5717 u107 107),Z1634,Z1634⟩,⟨(R u57 Z2524 57),(R Z6444 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,(R Z7594 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4023 u76 76),(R Z7730 u116 116),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z5045,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5754 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u98 98) u116 116),Z6508,(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩⟩,⟨⟨Z272,Z4565,Z272,Z272⟩,⟨(R (R Z1074 u69 69) u117 117),Z5346,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1898,Z5841,Z1898,Z1898⟩,⟨(R Z2874 u117 117),Z6719,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4792 u76 76),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1212,(R Z5542 u107 107),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z663,(R (R Z4894 u76 76) u117 117),Z663,Z663⟩,⟨(R u84 Z1435 84),Z5660,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6312 u28 28),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4207,(R Z7755 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5236,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,Z5774,Z1770,Z1770⟩,⟨(R Z2660 u116 116),(R (R Z6552 u28 28) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4622,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,(R Z5369 u117 117),Z1109,Z1109⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5954,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6808 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4829 u76 76) u107 107),Z472,Z472⟩,⟨(R u57 Z1242 57),(R Z5573 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6128,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3317,(R Z7000 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4944,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),(R Z5678 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2420 63),Z6354,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3611,(R Z7459 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4294,(R (R Z7801 u98 98) u116 116),(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5270,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1818,(R Z5796 u107 107),Z1818,Z1818⟩,⟨(R Z2689 u20 20),(R (R Z6610 u98 98) u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4687,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5387 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5994,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z6874 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,(R Z4854 u76 76),Z515,Z515⟩,⟨Z1322,Z5609,Z1322,Z1322⟩,⟨Z2245,Z6166,Z2245,Z2245⟩,⟨Z3359,(R Z7080 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z761,Z4989,Z761,Z761⟩,⟨(R u91 Z1580 91),Z5699,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6408,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3668,(R Z7547 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4461,(R Z7849 u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5294 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1835,Z5818,Z1835,Z1835⟩,⟨Z2825,(R Z6668 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4747 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5408 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2043,Z6026,Z2043,Z2043⟩,⟨(R u57 Z3020 57),Z6897,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u91 Z1384 91),Z5632,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2261,Z6212,Z2261,Z2261⟩,⟨Z3417,(R (R Z7132 u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z804,(R Z5021 u107 107),Z804,Z804⟩,⟨Z1640,(R (R Z5721 u107 107) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6452,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3799,(R Z7633 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4058,(R (R Z7739 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨Z1720,(R Z5758 u107 107),Z1720,Z1720⟩,⟨Z2623,Z6518,Z2623,Z2623⟩⟩,⟨⟨Z290,(R Z4574 u117 117),Z290,Z290⟩,⟨Z1079,Z5353,Z1079,Z1079⟩,⟨(R Z1919 u69 69),(R Z5848 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2878,(R Z6738 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z444,(R Z4796 u76 76),Z444,Z444⟩,⟨(R u84 Z1219 84),Z5548,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2102 57),(R Z6094 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z6975,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4899 u76 76) u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5665,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u77 Z2336 77),Z6326,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3517,(R Z7266 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z4233,(R (R (R Z7761 u28 28) u104 104) u116 116),Z35⟩,⟨(R u84 Z905 84),Z5245,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,(R Z5779 u117 117),Z1787,Z1787⟩,⟨(R Z2664 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4642,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,Z5374,Z1116,Z1116⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z5962,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R Z4836 u76 76),Z484,Z484⟩,⟨(R Z1256 u27 27),Z5578,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2186 u98 98),Z6136,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),Z4949,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1542 126),(R Z5683 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R Z6362 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3635,(R Z7504 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4301,(R (R Z7813 u98 98) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z5274,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,(R Z5800 u107 107),Z1822,Z1822⟩,⟨Z2738,(R Z6634 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5392,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6002,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6884,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4859 u76 76) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1337,Z5615,Z1337,Z1337⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨Z3376,Z7089,Z3376,Z3376⟩⟩,⟨⟨Z774,(R Z4998 u117 117),Z774,Z774⟩,⟨(R u91 Z1591 91),Z5705,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6416,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3691,(R Z7578 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4499 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨Z1853,Z5823,Z1853,Z1853⟩,⟨(R u63 Z2830 63),(R (R Z6682 u104 104) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4770 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1186,(R Z5413 u117 117),Z1186,Z1186⟩,⟨Z2047,Z6034,Z2047,Z2047⟩,⟨(R u57 Z3032 57),(R Z6909 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u77 Z631 77),(R Z4877 u76 76),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u91 Z1390 91),Z5638,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2279,Z6224,Z2279,Z2279⟩,⟨Z3427,(R Z7136 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z808,(R Z5026 u107 107),Z808,Z808⟩,⟨(R Z1655 u128 128),Z5732,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,⟨Z3824,(R Z7651 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4098,(R (R Z7745 u28 28) u98 98),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z5200,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1729,(R Z5764 u117 117),Z1729,Z1729⟩,⟨(R Z2635 u179 179),Z6530,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R Z294 u69 69),Z4583,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5359 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5855,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2897,Z6760,Z2897,Z2897⟩⟩,⟨⟨Z452,(R (R Z4817 u76 76) u107 107),Z452,Z452⟩,⟨Z1223,(R Z5553 u107 107),Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z6980 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u77 Z683 77),Z4927,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1475,Z5669,Z1475,Z1475⟩,⟨Z2402,Z6334,Z2402,Z2402⟩,⟨Z3545,Z7399,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4262,(R Z7765 u28 28),(R u1 Z39 1)⟩,⟨Z917,(R Z5259 u107 107),Z917,Z917⟩,⟨Z1792,(R Z5784 u117 117),Z1792,Z1792⟩,⟨Z2669,Z6580,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R Z4658 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,(R Z5378 u117 117),Z1123,Z1123⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6856 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4842 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5584,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z6148,Z2196,Z2196⟩,⟨Z3325,Z7026,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z740 71),Z4972,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1547,(R Z5689 u117 117),Z1547,Z1547⟩,⟨(R (R Z2453 u107 107) u127 127),Z6380,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3644,(R Z7527 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4307,(R Z7826 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5280 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1827,(R Z5805 u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6644,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z339 7),Z4723,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5397,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z6010 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,(R Z4863 u76 76),Z550,Z550⟩,⟨(R u91 Z1368 91),(R Z5620 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2253,Z6190,Z2253,Z2253⟩,⟨Z3384,(R Z7108 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z782,(R Z5008 u117 117),Z782,Z782⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5712,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,(R Z6430 u104 104),Z2507,Z2507⟩,⟨Z3725,(R Z7590 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5307 u117 117),Z1038,Z1038⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5828 u117 117),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u63 Z2836 63),Z6690,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4777 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1198,(R Z5517 u117 117),Z1198,Z1198⟩,⟨Z2054,Z6050,Z2054,Z2054⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R u77 Z641 77),(R Z4881 u76 76),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u91 Z1421 91),Z5644,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6232,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3470,(R Z7158 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z5032 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6486 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3868,Z7675,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),(R Z7696 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5748 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6500,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z268,Z4558,Z268,Z268⟩,⟨(R Z1070 u69 69),Z5338,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1893,Z5835,Z1893,Z1893⟩,⟨Z2858,Z6708,Z2858,Z2858⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4787 u76 76),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1207 u20 20),Z5529,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z6060,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6951 u98 98),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z4889 u76 76),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5653,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2306,Z6306,Z2306,Z2306⟩,⟨Z3491,(R Z7200 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4113,(R (R Z7752 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z5222,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1738,(R Z5770 u117 117),Z1738,Z1738⟩,⟨Z2657,(R Z6546 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),(R Z4614 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1106,Z5366,Z1106,Z1106⟩,⟨Z1937,(R Z5864 u117 117),Z1937,Z1937⟩,⟨Z2908,(R Z6791 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z459,(R Z4823 u76 76),Z459,Z459⟩,⟨Z1228,(R Z5562 u117 117),Z1228,Z1228⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z6996 u28 28) u104 104),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z704 u110 110),Z4940,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1495,(R Z5675 u107 107),Z1495,Z1495⟩,⟨(R u63 Z2411 63),Z6348,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3551,(R Z7449 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4289,(R (R Z7798 u98 98) u104 104),(R u1 Z44 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5266,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1815 u107 107),(R (R Z5792 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2678,Z6600,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,(R Z5384 u107 107),Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z5988,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6864 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4851 u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5604 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨Z3353,(R Z7072 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),Z4983,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1568 63),Z5695,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2472,Z6398,Z2472,Z2472⟩,⟨Z3661,(R (R Z7541 u98 98) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z4447,(R (R Z7844 u104 104) u116 116),Z141⟩,⟨(R u84 Z1017 84),Z5289,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1832,(R (R Z5812 u107 107) u117 117),Z1832,Z1832⟩,⟨(R u126 Z2816 126),(R Z6656 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4742 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5404 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z6020,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6894,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z559,(R (R Z4869 u76 76) u107 107),Z559,Z559⟩,⟨(R u91 Z1377 91),(R Z5628 u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2258,(R Z6202 u98 98),Z2258,Z2258⟩,⟨Z3412,(R (R Z7129 u28 28) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z798,(R Z5017 u117 117),Z798,Z798⟩,⟨Z1635,(R Z5718 u107 107),Z1635,Z1635⟩,⟨(R u57 Z2525 57),Z6446,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3757,(R (R Z7595 u28 28) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4031 u76 76),Z7731,(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z5047 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u98 98),(R Z5755 u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩⟩,⟨⟨Z287,Z4566,Z287,Z287⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5348 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1899,Z5844,Z1899,Z1899⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6723 u98 98),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4793 u76 76),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u84 Z1213 84),Z5544,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2097 57),(R Z6082 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6965,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z4895 u76 76),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),Z5661,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6316,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R Z7758 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5237,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R Z5775 u117 117),Z1773,Z1773⟩,⟨(R Z2661 u116 116),(R Z6554 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4631,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1110,Z5370,Z1110,Z1110⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5956,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6823,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4831 u76 76),Z473,Z473⟩,⟨(R u57 Z1244 57),Z5574,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6130 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z7003,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),Z4946,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),Z5680,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3613,Z7483,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4295,(R Z7804 u98 98),(R u65 Z64 65)⟩,⟨(R u91 Z958 91),Z5271,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1819,(R Z5797 u107 107),Z1819,Z1819⟩,⟨(R Z2690 u20 20),(R Z6614 u98 98),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4694 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5388 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5996,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4855 u76 76) u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1328,Z5610,Z1328,Z1328⟩,⟨Z2246,Z6168,Z2246,Z2246⟩,⟨Z3372,(R Z7085 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z770,Z4992,Z770,Z770⟩,⟨(R u91 Z1584 91),Z5700,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6410 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3670,(R Z7558 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4463,(R Z7851 u116 116),(R Z165 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5296,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1836,(R Z5819 u117 117),Z1836,Z1836⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),(R Z4748 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z6028,Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z6898,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4873 u76 76) u107 107),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u91 Z1385 91),Z5633,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2262,(R Z6214 u104 104),Z2262,Z2262⟩,⟨Z3422,(R Z7133 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z805 u76 76),(R Z5022 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1646,(R Z5723 u107 107),Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R Z6456 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3800,(R Z7648 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4067,(R (R Z7742 u28 28) u98 98),(R u1 Z15 1)⟩,⟨Z873,Z5054,Z873,Z873⟩,⟨Z1723,(R Z5759 u107 107),Z1723,Z1723⟩,⟨Z2630,Z6524,Z2630,Z2630⟩⟩,⟨⟨Z291,(R Z4575 u117 117),Z291,Z291⟩,⟨Z1082,(R Z5354 u107 107),Z1082,Z1082⟩,⟨(R (R Z1920 u69 69) u117 117),Z5850,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2884,Z6744,Z2884,Z2884⟩⟩,⟨⟨Z446,(R Z4797 u76 76),Z446,Z446⟩,⟨(R u84 Z1220 84),Z5549,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),(R Z6096 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z6976,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u77 Z679 77),(R Z4901 u76 76),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5666,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u77 Z2339 77),Z6328,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3519,(R (R Z7267 u98 98) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4239 u117 117),(R (R Z7762 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R Z5249 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z5780,Z1788,Z1788⟩,⟨Z2665,(R Z6566 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z4643,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,Z5375,Z1118,Z1118⟩,⟨(R (R Z1974 u104 104) u110 110),Z5964,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),(R Z6844 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,(R Z4838 u76 76),Z485,Z485⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5579,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6138 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3322,(R Z7022 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z4950,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u126 Z1544 126),Z5684,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6366,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3637,Z7506,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4302,(R (R Z7817 u98 98) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z5275,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,(R Z5802 u107 107),Z1823,Z1823⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6636 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4710 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5393 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6004,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z6886,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4860 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1338,(R Z5617 u107 107),Z1338,Z1338⟩,⟨Z2250,Z6182,Z2250,Z2250⟩,⟨Z3378,(R Z7090 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z777,Z5000,Z777,Z777⟩,⟨(R Z1603 u127 127),Z5709,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6422,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3692,Z7587,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4505,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1027,(R Z5303 u117 117),Z1027,Z1027⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5824 u117 117),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2832,(R (R Z6684 u104 104) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z387,(R Z4773 u76 76),Z387,Z387⟩,⟨Z1191,Z5415,Z1191,Z1191⟩,⟨Z2048,Z6042,Z2048,Z2048⟩,⟨(R u121 Z3046 121),Z6911,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u77 Z632 77),(R Z4878 u76 76),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u91 Z1391 91),(R Z5639 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2280,(R Z6226 u116 116),Z2280,Z2280⟩,⟨Z3428,(R Z7146 u98 98),Z3428,Z3428⟩⟩,⟨⟨(R Z809 u76 76),(R Z5027 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1656 u128 128),(R Z5734 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2564,Z6472,Z2564,Z2564⟩,⟨Z3825,(R Z7661 u98 98),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1731,Z5765,Z1731,Z1731⟩,⟨Z2651,Z6532,Z2651,Z2651⟩⟩,⟨⟨(R Z295 u69 69),(R Z4595 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5360,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1924,(R Z5857 u117 117),Z1924,Z1924⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6761,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z453,(R Z4818 u76 76),Z453,Z453⟩,⟨Z1224,(R Z5554 u107 107),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6981,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u77 Z684 77),Z4931,(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R u77 Z1479 77),Z5670,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u63 Z2404 63),Z6340,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3546,Z7402,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4270,(R (R Z7766 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5260,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1794,Z5786,Z1794,Z1794⟩,⟨Z2671,(R Z6582 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z320 71),(R Z4659 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,Z5379,Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6857 u98 98),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4843 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5589 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z6150 u104 104),Z2198,Z2198⟩,⟨Z3326,(R Z7036 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z4973,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1553,Z5690,Z1553,Z1553⟩,⟨Z2454,(R Z6382 u104 104),Z2454,Z2454⟩,⟨Z3645,(R Z7528 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4403,Z7831,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5281 u107 107) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,(R (R Z5807 u107 107) u117 117),Z1828,Z1828⟩,⟨(R u126 Z2809 126),(R Z6646 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4734 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,(R Z6012 u104 104),Z2032,Z2032⟩,⟨(R u121 Z2964 121),Z6890,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z551,(R (R Z4864 u76 76) u117 117),Z551,Z551⟩,⟨(R u91 Z1372 91),(R (R Z5621 u107 107) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3385,Z7112,Z3385,Z3385⟩⟩,⟨⟨Z783,Z5010,Z783,Z783⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5713 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R Z6432 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3727,(R Z7591 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5308 u117 117),Z1044,Z1044⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨(R u63 Z2839 63),(R Z6694 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4779 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,Z5519,Z1202,Z1202⟩,⟨Z2055,Z6052,Z2055,Z2055⟩,⟨Z3079,Z6937,Z3079,Z3079⟩⟩,⟨⟨(R u77 Z644 77),(R Z4883 u76 76),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5645,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6294,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3471,(R Z7163 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),Z5033,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5739 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6488 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3951,(R Z7676 u116 116),Z3951,Z3951⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u76 76),Z7717,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5042,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2610 u98 98) u116 116),(R Z6502 u98 98),(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩⟩,⟨⟨Z269,Z4562,Z269,Z269⟩,⟨(R (R Z1072 u69 69) u117 117),Z5342,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1894,(R Z5839 u117 117),Z1894,Z1894⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6710 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4789 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),Z5530,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2091 57),(R Z6064 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6953,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z4891 u76 76),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u84 Z1431 84),Z5656,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6308,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7207 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R Z5231 u117 117),Z897,Z897⟩,⟨Z1765,Z5771,Z1765,Z1765⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z303 7),(R Z4615 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1107,Z5367,Z1107,Z1107⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5866,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6799,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z461,(R Z4824 u76 76),Z461,Z461⟩,⟨Z1232,Z5564,Z1232,Z1232⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6124,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6997 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z705,Z4941,Z705,Z705⟩,⟨(R u126 Z1530 126),(R (R Z5676 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2413 63),Z6350,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3559,(R (R Z7451 u28 28) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4290,(R Z7799 u98 98),(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5268 u107 107),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1816 u107 107),(R Z5793 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2680,(R Z6602 u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z329 71),Z4682,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5385 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z5990 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z6867 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z500,(R Z4852 u76 76),Z500,Z500⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5606,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2243,(R Z6162 u116 116),Z2243,Z2243⟩,⟨Z3355,Z7078,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),Z4985,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1569 63),Z5696,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6400,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3663,(R Z7543 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4451,(R (R Z7846 u104 104) u116 116),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5290,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1833,(R Z5814 u107 107),Z1833,Z1833⟩,⟨(R u126 Z2818 126),Z6664,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4744 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5405,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z6022 u116 116),Z2041,Z2041⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨Z561,(R (R Z4870 u76 76) u107 107),Z561,Z561⟩,⟨(R u91 Z1378 91),Z5629,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2259,Z6206,Z2259,Z2259⟩,⟨Z3413,(R Z7130 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z799,Z5018,Z799,Z799⟩,⟨Z1637,(R Z5719 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6448,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3794,(R Z7596 u28 28),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4035 u76 76) u117 117),(R Z7732 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1717,(R Z5756 u107 107),Z1717,Z1717⟩,⟨Z2619,(R Z6514 u104 104),Z2619,Z2619⟩⟩,⟨⟨Z288,Z4567,Z288,Z288⟩,⟨Z1076,Z5350,Z1076,Z1076⟩,⟨Z1902,Z5845,Z1902,Z1902⟩,⟨(R Z2876 u127 127),Z6725,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,(R Z4794 u76 76),Z440,Z440⟩,⟨(R u84 Z1215 84),Z5545,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2099 57),(R Z6084 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z4896 u76 76),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5663 u107 107),Z1447,Z1447⟩,⟨Z2332,(R Z6318 u98 98),Z2332,Z2332⟩,⟨Z3505,(R Z7253 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R (R Z7759 u28 28) u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5239,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,Z5776,Z1779,Z1779⟩,⟨(R Z2662 u116 116),(R Z6558 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4635 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,Z5371,Z1112,Z1112⟩,⟨Z1960,Z5958,Z1960,Z1960⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6840 u28 28) u98 98),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z476,(R Z4832 u76 76),Z476,Z476⟩,⟨(R u57 Z1245 57),Z5575,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2166,(R Z6132 u28 28),Z2166,Z2166⟩,⟨Z3319,(R Z7010 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4947,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1539 126),Z5681,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,Z6358,Z2429,Z2429⟩,⟨Z3632,(R Z7491 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4298 u117 117),(R (R Z7808 u98 98) u104 104),(R u65 Z66 65)⟩,⟨(R u91 Z961 91),Z5272,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1820,(R (R Z5798 u107 107) u117 117),Z1820,Z1820⟩,⟨(R Z2691 u20 20),(R (R Z6622 u98 98) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4695 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),Z5390,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z5998 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z6879 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4856 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1331,Z5611,Z1331,Z1331⟩,⟨Z2247,Z6174,Z2247,Z2247⟩,⟨Z3373,(R Z7087 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z771,Z4995,Z771,Z771⟩,⟨(R u91 Z1585 91),(R Z5702 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2487,(R Z6412 u28 28),Z2487,Z2487⟩,⟨Z3689,(R Z7566 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4478 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5298,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1837,Z5820,Z1837,Z1837⟩,⟨(R u63 Z2827 63),(R Z6674 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4749 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5410,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2045,Z6030,Z2045,Z2045⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6899 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z4874 u76 76) u107 107),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u91 Z1388 91),(R Z5634 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2267,(R Z6216 u104 104),Z2267,Z2267⟩,⟨Z3424,(R Z7134 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z806 u76 76),(R Z5023 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1649,(R Z5728 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6460,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3821,(R Z7649 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R (R (R Z7743 u28 28) u98 98) u104 104),(R u1 Z16 1)⟩,⟨Z882,Z5197,Z882,Z882⟩,⟨Z1724,Z5761,Z1724,Z1724⟩,⟨Z2632,(R Z6526 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z292,Z4581,Z292,Z292⟩,⟨Z1088,Z5355,Z1088,Z1088⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5853 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2885,(R Z6746 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z447,(R Z4815 u76 76),Z447,Z447⟩,⟨(R u84 Z1221 84),(R Z5551 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),(R Z6977 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u77 Z680 77),Z4921,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5667,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u110 110),(R Z6330 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3521,Z7275,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4243,(R Z7763 u28 28),(R u1 Z37 1)⟩,⟨Z910,Z5250,Z910,Z910⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨Z2667,(R Z6568 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),Z4651,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,Z5376,Z1119,Z1119⟩,⟨(R (R Z1975 u98 98) u110 110),Z5970,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2945 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,(R Z4839 u76 76),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5581 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6142,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),(R Z4970 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1545 126),Z5685,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2451 u127 127),Z6368,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3641,(R Z7507 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4303,(R Z7824 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5277 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,(R (R Z5803 u107 107) u117 117),Z1824,Z1824⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6638,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4711 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5394,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6006,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,(R Z4861 u76 76),Z547,Z547⟩,⟨Z1339,(R Z5618 u107 107),Z1339,Z1339⟩,⟨Z2251,Z6184,Z2251,Z2251⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩,⟨⟨Z779,Z5006,Z779,Z779⟩,⟨Z1606,Z5710,Z1606,Z1606⟩,⟨(R (R Z2505 u104 104) u128 128),Z6424,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3694,(R Z7588 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4506,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1030,Z5304,Z1030,Z1030⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5825,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u63 Z2833 63),(R Z6686 u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4774 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,Z5511,Z1196,Z1196⟩,⟨Z2052,Z6044,Z2052,Z2052⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6912 u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z4879 u76 76) u117 117),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u91 Z1392 91),Z5641,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2282,(R Z6228 u116 116),Z2282,Z2282⟩,⟨Z3430,(R (R Z7147 u98 98) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z810 u76 76),Z5029,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1657 u128 128),Z5735,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2570,(R Z6476 u104 104),Z2570,Z2570⟩,⟨Z3854,(R Z7663 u98 98),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R (R Z7747 u28 28) u98 98),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z5203,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1732,Z5766,Z1732,Z1732⟩,⟨Z2652,(R Z6536 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z296 u69 69),(R Z4603 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5361,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1925,(R Z5858 u117 117),Z1925,Z1925⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6762 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z456,(R Z4819 u76 76),Z456,Z456⟩,⟨(R u84 Z1225 84),(R (R Z5555 u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2131 u107 107),Z6112,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 Z3230 63),Z6986,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z689,Z4932,Z689,Z689⟩,⟨(R u77 Z1485 77),(R Z5672 u107 107),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u63 Z2407 63),(R Z6342 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4274,(R Z7767 u28 28),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5261,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1797,(R Z5789 u107 107),Z1797,Z1797⟩,⟨Z2672,(R Z6584 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z5380,Z1125,Z1125⟩,⟨(R u7 Z1984 7),Z5980,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R (R Z6858 u98 98) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4844 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1288,Z5590,Z1288,Z1288⟩,⟨Z2207,(R Z6152 u104 104),Z2207,Z2207⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z4975 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u63 Z1557 63),Z5691,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,Z6386,Z2459,Z2459⟩,⟨Z3647,(R (R Z7529 u28 28) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4413,(R Z7832 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5283 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1829,(R Z5808 u107 107),Z1829,Z1829⟩,⟨(R u126 Z2812 126),(R Z6648 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4739 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5399 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,Z6014,Z2033,Z2033⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,(R Z4865 u76 76),Z553,Z553⟩,⟨(R u91 Z1373 91),(R Z5622 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2255,(R Z6194 u28 28),Z2255,Z2255⟩,⟨Z3386,(R Z7118 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z787,(R Z5012 u107 107),Z787,Z787⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5714,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,(R (R Z7592 u28 28) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z247,Z4543,Z247,Z247⟩,⟨Z1046,Z5310,Z1046,Z1046⟩,⟨Z1873,Z5830,Z1873,Z1873⟩,⟨(R u63 Z2840 63),Z6698,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4780 u76 76) u117 117),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1203 u20 20),Z5521,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2056,Z6054,Z2056,Z2056⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6940,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4884 u76 76),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u91 Z1424 91),(R Z5647 u117 117),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6298,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3472,Z7167,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),Z5034,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5740,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6492,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z3959 u117 117),(R Z7687 u116 116),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38792 ok38792)
