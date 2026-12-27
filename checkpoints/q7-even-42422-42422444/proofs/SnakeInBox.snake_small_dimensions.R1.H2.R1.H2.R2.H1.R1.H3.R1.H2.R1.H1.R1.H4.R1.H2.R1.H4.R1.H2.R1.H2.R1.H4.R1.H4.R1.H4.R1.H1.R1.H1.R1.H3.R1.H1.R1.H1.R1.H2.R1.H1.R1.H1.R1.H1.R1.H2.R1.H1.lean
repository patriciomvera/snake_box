import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s41519 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 891820485338775620) (lf 155653)) (node (lf 123705863954589) (lf 9150539925943575281722) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576148527) (lf 1130512368053829652) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397716005191840) (lf 7231790286609372577804) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 81000834017446539126980612) (lf 85769021243420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503646887) (lf 1026932871938097228) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 1103489671851704356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929871) (lf 891794095449096212) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29139004465171) (lf 8855473077860397006892) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 1117018059967332438) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 134704671424600) (lf 121509793849541) (lf 121509793849541)) (node (lf 136356019617974) (lf 891800692518862880) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 85231410240267290920763402) (lf 7084387493895012302902) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1130488177992351752) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 828743704423596040) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 999900284157935664) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 126450951569419) (lf 999907975907491910) (lf 1335431)) (node (lf 2885984291) (lf 1035930175990972474) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 1130512368188047382) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139018789) (lf 828752500785184780) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647175) (lf 1116978477548781596) (lf 647175) (lf 647175)) (node (lf 101166211170440) (lf 126457528238156) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035941177349128326) (lf 1130507971215212582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 909828289865531414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925125) (lf 8486367063997741006900) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446929) (lf 1117018059967332442) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 1130512371275055172) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 101166076461092) (lf 2105565) (lf 2105565))) (node (node (lf 18143888187405) (lf 9150503894947532996662) (lf 18143888187405) (lf 18143888187405)) (node (lf 135801968320663) (lf 1130512367248523272) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 720650714149552136) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 1071961177267748926) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 819740900128636956) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 954868681233039424) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231119008) (lf 1130507970409906202) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 65428391780423) (lf 891789697402585100) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1140957193) (lf 8412553061706957799468) (lf 1140957193) (lf 1140957193)) (node (lf 102266259734699) (lf 14227816532) (lf 102266259734699) (lf 102266259734699)) (node (lf 7046995977) (lf 1103489672254357546) (lf 7046995977) (lf 7046995977)) (node (lf 811059) (lf 828750302701420570) (lf 811059) (lf 811059))) (node (node (lf 819742003734659206) (lf 8855392017465150701620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460881) (lf 8855473106447699329120) (lf 12953460881) (lf 12953460881)) (node (lf 7583965261) (lf 1130534361642156102) (lf 7583965261) (lf 7583965261)) (node (lf 3260675) (lf 101166210678822) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 8412724203990356328502) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 1130491476795719692) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 7231979435594699227144) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 111063023288394) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 9150503880653881835548) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 8855473088855513284672) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 1130507970812559392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161895) (lf 7969714097152671875092) (lf 7584161895) (lf 7584161895))) (node (node (lf 792721505079361672) (lf 1026915279752052780) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 96768634470564) (lf 14227947604) (lf 96768634470564) (lf 96768634470564)) (node (lf 99740291233317385788735498) (lf 1130514568956166192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 891797395594592282) (lf 1728691) (lf 1728691))) (node (node (lf 14564139157) (lf 8486511179185817124916) (lf 14564139157) (lf 14564139157)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (node (lf 46734747664404) (lf 138003205652568) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162383) (lf 972878685991010346) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 131953610063926) (lf 14966579355) (lf 14966579355)) (node (lf 32438948806682) (lf 1103500665357533196) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690018337) (lf 8191264170624869285896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342703) (lf 7969885257028256448574) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548871) (lf 126452897726550) (lf 972885277557784644) (lf 548871)) (node (lf 12953329821) (lf 1116994970223034426) (lf 12953329821) (lf 12953329821)) (node (lf 11732412989545260630046) (lf 1130525562193559572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683))) (node (node (lf 95118293049477) (lf 8486511165991677591580) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508069) (lf 1117004865827717196) (lf 12416508069) (lf 12416508069)) (node (lf 5839052867) (lf 1130514568150859812) (lf 5839052867) (lf 5839052867)) (node (lf 13503521126143398363182) (lf 972858890352525332) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801187861) (lf 11543593004) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 1117019159478976598) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027460) (lf 16845832296) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121139288) (lf 87967910199328) (lf 8121139288) (lf 8121139288))) (node (node (lf 87421711769747) (lf 8486340043499488362550) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 1103473177297993736) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 7305586267904576503816) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 891809488611885104) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 1117024657037197319) (lf 999917870841004112) (lf 1597603)) (node (lf 11208532131) (lf 1116994970223198266) (lf 11208532131) (lf 11208532131)) (node (lf 4362584112) (lf 1130522263792844822) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 7305676342096147333132) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1187975) (lf 9150395803058917769260) (lf 1187975) (lf 1187975)) (node (lf 32438747504683) (lf 131955086458956) (lf 32438747504683) (lf 32438747504683)) (node (lf 4765294601) (lf 137999850012710) (lf 4765294601) (lf 4765294601)) (node (lf 62129789599792) (lf 101165136936982) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 117108525670533) (lf 918833285802065972) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333678096) (lf 15435874394) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 972867685371740196) (lf 17249018081) (lf 17249018081))) (node (node (lf 17594132365324) (lf 8486457137089800208438) (lf 17594132365324) (lf 17594132365324)) (node (lf 9076626847213796245654) (lf 137997836746760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 7305658325498614562824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 972885284000301124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 7527109337371195686940) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1116998268757917760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 137999044706330) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 972854492306014220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 9150449846254446313516) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 9150593983432754987092) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047159817) (lf 1130514568553513002) (lf 7047159817) (lf 7047159817)) (node (lf 2056437) (lf 8191075029336124031002) (lf 2056437) (lf 2056437))) (node (node (lf 14563860629) (lf 1008905279020646452) (lf 14563860629) (lf 14563860629)) (node (lf 8855301943827497320592) (lf 15033253984) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728595) (lf 134703731245130) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 8781505954281794551846) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 1103475376589717516) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 7305793433487435923464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260747) (lf 130854232637520) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188959098322862084) (lf 8486457122796149047324) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 9150666030031676768320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6778691653) (lf 1103500666699710496) (lf 6778691653) (lf 6778691653)) (node (lf 8121032805) (lf 828759098391920660) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812127763) (lf 1008900880974168108) (lf 1812127763) (lf 1812127763)) (node (lf 96768634421388) (lf 123151745499222) (lf 96768634421388) (lf 96768634421388)) (node (lf 13826097355) (lf 1130525564072607792) (lf 13826097355) (lf 13826097355)) (node (lf 2007253) (lf 828753601639006240) (lf 2007253) (lf 2007253))) (node (node (lf 14564139145) (lf 8486529193584326639668) (lf 14564139145) (lf 14564139145)) (node (lf 1482805) (lf 9150666050922397696102) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1130534363252768862) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 855777393057972266) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 8855301948771138011194) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 1130534357749841932) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622901280) (lf 74773770665992) (lf 53332622901280) (lf 53332622901280)) (node (lf 123154362793995) (lf 909831583702794302) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548883) (lf 7114276871) (lf 972885278631592004) (lf 548883)) (node (lf 123708011454621) (lf 102261695660090) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691372703) (lf 1130491477466808342) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181459523) (lf 828747003226963980) (lf 7181459523) (lf 7181459523))) (node (node (lf 774704907479523460) (lf 8486529180390187106332) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416508041) (lf 123158993305676) (lf 12416508041) (lf 12416508041)) (node (lf 56630687883331) (lf 1130525563267301412) (lf 56630687883331) (lf 56630687883331)) (node (lf 131957436235982) (lf 828750302432985110) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12147925139) (lf 7822239241346715402292) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 868438) (lf 16040452263) (lf 16040452263)) (node (lf 990904631520952460) (lf 1130512370872401982) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058410315284664) (lf 828753601907441700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86871888846994) (lf 8265006136212335362102) (lf 86871888846994) (lf 86871888846994)) (node (lf 101717107957927) (lf 1103478674856214536) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 828747002958528520) (lf 6510288983) (lf 6510288983)) (node (lf 3244321) (lf 972874283515314224) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 999917871512141912) (lf 1409359877)) (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 1130534358420930582) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 101164465651724) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302663) (lf 8486322023603420708908) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 116555346788436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047159879) (lf 134701315325990) (lf 7047159879) (lf 7047159879)) (node (lf 140753663541424) (lf 8191210135125922136086) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1237015) (lf 9150503893848021368884) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 16107044954) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 1130534361507938372) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 828759099599880230) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 100061598629942) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639157) (lf 137997836943368) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083866) (lf 7305703361494888349704) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211569) (lf 108863999836230) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 9150422815860589019164) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 12885639232) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 137999044902938) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 6051252713483388846100) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 8265096202707324796972) (lf 5436088337) (lf 5436088337)) (node (lf 26391299309604) (lf 8855464092651374805076) (lf 26391299309604) (lf 26391299309604)) (node (lf 50032947060803) (lf 1130522265135022122) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 891813891624452122) (lf 2023651) (lf 2023651))) (node (node (lf 12416376969) (lf 1116991671688151092) (lf 12416376969) (lf 12416376969)) (node (lf 3557187603) (lf 1035953265735155812) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 138003608223824) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 999890383050244134) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (node (lf 16711688377) (lf 138001058463756) (lf 16711688377) (lf 16711688377)) (node (lf 15034212558) (lf 8191237149027105013768) (lf 15034212558) (lf 15034212558)) (node (lf 3260753) (lf 122058139566174) (lf 3260753) (lf 3260753)))) (node (node (node (lf 221195) (lf 116558702215196) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 8265096220299510841420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 1130534359092019232) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 101165002522644) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 8486511174787770613804) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1026943867054456918) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 1130534360165761072) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878684649324680) (lf 8855473082258443518004) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 3557064724) (lf 16107044970) (lf 3557064724) (lf 3557064724)) (node (lf 9002984002601856041108) (lf 5682227753418909384712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 8781505956480817807402) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732817) (lf 918836584336949306) (lf 35736342732817) (lf 35736342732817)) (node (lf 1126002723126591642) (lf 1103472078591655956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (node (lf 12080701492) (lf 8191327250706466537534) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1204357) (lf 15033171975) (lf 108858631127110) (lf 1204357)) (node (lf 123708011454609) (lf 9150593969139103825978) (lf 123708011454609) (lf 123708011454609)) (node (lf 864796144299327662) (lf 1130500273559961622) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007363) (lf 7969687071156861091852) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589961) (lf 9150611993433217990732) (lf 12416589961) (lf 12416589961)) (node (lf 113263053914246) (lf 1130496976098770982) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407076245678) (lf 7969732112650693017622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 123152416637018) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 1130525565012131902) (lf 5436465223) (lf 5436465223)) (node (lf 2056379) (lf 7969786163542802956324) (lf 2056379) (lf 2056379))) (node (node (lf 1286173) (lf 918834385313693750) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 1103486371437723656) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 693629116385280008) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309861) (lf 104465953325118) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 810733701947621404) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 112163071557696) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 1130494776270176282) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 7231979437793722482700) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 7084387488397454164012) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 1008922871206723668) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047094341) (lf 1103478677137915946) (lf 7047094341) (lf 7047094341)) (node (lf 974947) (lf 972859988790345750) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 8265096207105371308084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 8855464099248444571744) (lf 16174686381) (lf 16174686381)) (node (lf 6510223439) (lf 1130525565549002822) (lf 6510223439) (lf 6510223439)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 12214517814) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526455) (lf 1130485979237498892) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 101164197216264) (lf 15101304989) (lf 15101304989)) (node (lf 3244351) (lf 1071965575314260038) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 105563585773596) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 8855464081656258527296) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 1130494776672829472) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7010483405318030360596) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456909) (lf 9150539918246993887276) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 8855473099850629562452) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979607107) (lf 1130534359763107882) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 882790194729222170) (lf 2056403) (lf 2056403))) (node (node (lf 12416458901) (lf 98963160776756) (lf 12416458901) (lf 12416458901)) (node (lf 12148170915) (lf 1080989262411546724) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 138004682096720) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (node (lf 34638576050203) (lf 1130512367516958732) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 7969885227341442498568) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162479) (lf 882809985938522174) (lf 3162479) (lf 3162479)))) (node (node (node (lf 42333143965709) (lf 1080949679992782876) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282290339) (lf 9150539935839179931724) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182341) (lf 1103478676735262756) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320782378) (lf 1071957876316946452) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12013756563) (lf 8486529189186280128556) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 15033172054) (lf 7449468971) (lf 7449468971)) (node (lf 43985633099844) (lf 138001998348358) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986667575) (lf 1071957877122252832) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 12080463924) (lf 50029725442067) (lf 50029725442067)) (node (lf 1098979476296319124) (lf 1130480481410842632) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775720983) (lf 630578719991365640) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 1071950177185366058) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 9150503897146556252218) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244527) (lf 1103478675661520916) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890961569) (lf 6272559594774731063308) (lf 123709890961569) (lf 123709890961569)) (node (lf 1008906381149601846) (lf 7453376426261984362564) (lf 1008906381149601846) (lf 1008906381149601846)))))) (node (node (node (node (node (lf 286725) (lf 13691314252) (lf 909834882237677636) (lf 286725)) (node (lf 12953329823) (lf 116560715481146) (lf 12953329823) (lf 12953329823)) (node (lf 96111964126363120197550110) (lf 1130514567077117972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564941984) (lf 7305577262904345001996) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000834017453136398098442) (lf 1116978477548650524) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875298467) (lf 1080976068271849548) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 1130511269615927332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929839) (lf 891794097059708948) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801122323) (lf 9150620983040286703660) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 15301640278) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 138003206307928) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 7969885240535582031904) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 7527109351664846848054) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307680295) (lf 1130491476527284232) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 7305577260705321746440) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195163) (lf 101166881767472) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 15435874311) (lf 8781650087062056714310) (lf 1597575)) (node (lf 2886000675) (lf 8855473085556978401338) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1130514567211335702) (lf 1581121) (lf 1581121)) (node (lf 57181383442500) (lf 738667310071709708) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 385055) (lf 10469851164) (lf 385055) (lf 385055)) (node (lf 101166882275464) (lf 1117004865827848268) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436399685) (lf 1103490771497566246) (lf 5436399685) (lf 5436399685)) (node (lf 62129454063665) (lf 101165136740374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408773) (lf 9150449850652492824628) (lf 14295408773) (lf 14295408773)) (node (lf 11215908654132681342992) (lf 15301640282) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1130514570298343492) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 7231979450987862016036) (lf 2007261) (lf 2007261))) (node (node (lf 17594132414484) (lf 112162400469046) (lf 17594132414484) (lf 17594132414484)) (node (lf 7010591510958326464662) (lf 1103492968507588616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 828752500516749320) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 891820490707484740) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 8486322014807327686684) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 9150539929242110165056) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231053472) (lf 1130511268944838682) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 65428391780391) (lf 972854491232206860) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 2214731789) (lf 9150422824656682041388) (lf 2214731789) (lf 2214731789)) (node (lf 102266125508770) (lf 8412724220483030745172) (lf 102266125508770) (lf 102266125508770)) (node (lf 7047159889) (lf 1130511270018580522) (lf 7047159889) (lf 7047159889)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 10805764245) (lf 9150539922645040398388) (lf 10805764245) (lf 10805764245)) (node (lf 16174817457) (lf 126458870415456) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 138002265931850) (lf 62128917192781) (lf 62128917192781)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 8486511180285328752694) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 1103472078054785036) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 7305766411889671651336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 118759604551760) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 112160655638556) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 126456722931776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1130512368859136032) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 8191075026037589147668) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 1080958476085805100) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 9150666041026793046100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813212455107) (lf 134701986218032) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 972862187813601306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458889) (lf 1008905279691817012) (lf 12416458889) (lf 12416458889)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (node (lf 48384216432660) (lf 1103512765085892696) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211535) (lf 999900283755282474) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 136351656640566) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276715) (lf 1130525561656688652) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 909801898499457032) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 8191246185913173721150) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 126450683002891) (lf 999906875724660804) (lf 286731)) (node (lf 15100813469) (lf 12482953274) (lf 15100813469) (lf 15100813469)) (node (lf 106115691405495) (lf 134700107366420) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 666609717644263436) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 1008892085552283676) (lf 112710479093893) (lf 112710479093893)) (node (lf 11208532105) (lf 13690945612) (lf 11208532105) (lf 11208532105)) (node (lf 6912794691) (lf 134701180911652) (lf 6912794691) (lf 6912794691)) (node (lf 13503516619794991923246) (lf 5903651740395191353366) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182836931262867980292) (lf 9150666019036560490540) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 15435874390) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 134706147819630) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121024600) (lf 8191327234213792120864) (lf 8121024600) (lf 8121024600))) (node (node (lf 102815008792731) (lf 837769593363054646) (lf 102815008792731) (lf 102815008792731)) (node (lf 65425170161703) (lf 1130494775062216712) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 675614716265152520) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326235) (lf 972874282441506864) (lf 3326235) (lf 3326235)))) (node (node (node (lf 873787397950718084) (lf 16643981319) (lf 118754235842640) (lf 873787397950718084)) (node (lf 11476967587) (lf 12483117114) (lf 11476967587) (lf 11476967587)) (node (lf 4362584096) (lf 1130525562327777302) (lf 4362584096) (lf 4362584096)) (node (lf 125909316706469) (lf 828759097855049740) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (node (lf 58827026571307) (lf 136353133035596) (lf 58827026571307) (lf 58827026571307)) (node (lf 5973352519) (lf 1103500667102363686) (lf 5973352519) (lf 5973352519)) (node (lf 62129386946608) (lf 1071957876451164182) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 117110136348821) (lf 918833286070501428) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 131948912394330) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 1130522266879852612) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 90166933454884) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397525) (lf 954863183674900534) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651826838) (lf 1130522262853320712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 747672310303211528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 999906881764573252) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 837755298638151708) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 12885606464) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 1103500666297057306) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 828747003763834900) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 468422745127436356) (lf 134701583564842) (lf 468422745127436356) (lf 468422745127436356)) (node (lf 2007267) (lf 7969732114849716273178) (lf 2007267) (lf 2007267))) (node (node (lf 10805764233) (lf 1026919677798563892) (lf 10805764233) (lf 10805764233)) (node (lf 1466419) (lf 9150666047623862812768) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 138002266128458) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 891803991053746214) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 1130496974353940492) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 7453367386077380771848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 999917876880851032) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122437) (lf 954848890023739420) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1130525562998865952) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098345) (lf 855785094202769428) (lf 8121098345) (lf 8121098345))) (node (node (lf 10134659219) (lf 94565114265644) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 125351037190230) (lf 1433647) (lf 1433647)) (node (lf 13691871426) (lf 134701986414640) (lf 13691871426) (lf 13691871426)) (node (lf 2007221) (lf 828759099197227040) (lf 2007221) (lf 2007221))) (node (node (lf 828750302433935496) (lf 8855464075059188760628) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3557179428) (lf 131956831289446) (lf 3557179428) (lf 3557179428)) (node (lf 121510330671253) (lf 134706147213416) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 7969849217236121141290) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 9150449853951027707962) (lf 1318945) (lf 1318945)) (node (lf 1126004372998078634) (lf 1130485979774369812) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332622835744) (lf 972852293282758664) (lf 53332622835744) (lf 53332622835744)) (node (lf 94564040146951) (lf 909831585313407038) (lf 94564040146951) (lf 94564040146951))))) (node (node (node (node (lf 548899) (lf 1106010) (lf 999906876395864132) (lf 548899)) (node (lf 12953329809) (lf 1080966172667232314) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309487) (lf 1130493676490096662) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 7231817308207136849932) (lf 15504023779) (lf 15504023779))) (node (node (lf 918820095555379332) (lf 1026906484061798428) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416589989) (lf 8486529206778466173004) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 134701181108260) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957436235950) (lf 7010483406417541988374) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295408787) (lf 8264961099116549947444) (lf 14295408787) (lf 14295408787)) (node (lf 16040583343) (lf 16107044950) (lf 16040583343) (lf 16040583343)) (node (lf 120960037978252) (lf 1130514569895690302) (lf 120960037978252) (lf 120960037978252)) (node (lf 9445854497302812229816) (lf 828755800930730020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102265185861787) (lf 8412580088802280210486) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015777091751) (lf 1130500272620437512) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 7231817306008113594376) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 882809992917844030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 7527082315773431414812) (lf 8781650096957661364312) (lf 2483101701)) (node (lf 12013854883) (lf 7822338327135587500096) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 1103469879971020826) (lf 106115691389089) (lf 106115691389089)) (node (lf 134155788124324) (lf 972878683977744396) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1433735) (lf 819749697295401004) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 1080980466318360660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973270537) (lf 137999850209318) (lf 5973270537) (lf 5973270537)) (node (lf 16175186096) (lf 891795194960723990) (lf 16175186096) (lf 16175186096))) (node (node (lf 10256632915856606773254) (lf 112162266251316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607919) (lf 16643981402) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (node (lf 1157561459784024256) (lf 855785095410728998) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223348365) (lf 1008906378532274230) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416639157) (lf 1103512759717183496) (lf 12416639157) (lf 12416639157)) (node (lf 50033282596890) (lf 882806691161735176) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244337) (lf 972886383511928902) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 8486511185782886891584) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1130534358689366042) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 6272613642368306118676) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436219409) (lf 8412670155297269645356) (lf 5436219409) (lf 5436219409)) (node (lf 26391299309580) (lf 9150611997831264501844) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979623499) (lf 1130525563669954602) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 101165405175834) (lf 2023635) (lf 2023635))) (node (node (lf 14563860617) (lf 12080300084) (lf 14563860617) (lf 14563860617)) (node (lf 3959873587) (lf 8855473108646722584676) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 16442523728) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 91266445082662) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1035927976967716918) (lf 6375858207) (lf 6375858207)) (node (lf 2039993) (lf 1130507969470382092) (lf 2039993) (lf 2039993)) (node (lf 123160269275294) (lf 882780300735184904) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342673) (lf 1071978769453793374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 1008892084881113116) (lf 352267) (lf 352267)) (node (lf 10847144912192639614982) (lf 8486457149184428113996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 972878684514615316) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 1008900881645305900) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 123152416637014) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 138001461477438) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 101165807829024) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320429704) (lf 9150620987438333214772) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 99517816152213) (lf 16643981418) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 5903588682303826657288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293461) (lf 891806190077001770) (lf 3293461) (lf 3293461))) (node (node (lf 53330676293661) (lf 918836584605384762) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227823600260169882) (lf 1130493676355878932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490649) (lf 5903624713299868942348) (lf 141302345490649) (lf 141302345490649)) (node (lf 864791188308672523) (lf 972881980096708670) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 8191327255104513048646) (lf 1335429)) (node (lf 8265006124671624773776) (lf 123157785346106) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 864796144299327646) (lf 138001058545686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007331) (lf 828750301761896460) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 1035913683316555804) (lf 253969) (lf 253969)) (node (lf 828759099600830600) (lf 125358016593996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 1130500274633703462) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 828753600967917590) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 7084387492795500675124) (lf 10537312389) (lf 10537312389)) (node (lf 35737416605713) (lf 1117015860944044122) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 138001460822078) (lf 6376005711) (lf 6376005711)) (node (lf 2105595) (lf 855785095276511268) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236565) (lf 918834385582129206) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 1130507969201946632) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 828750301493461000) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 972881985465417790) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 9150395794262824747036) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 954868679890862144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197630113) (lf 1130496975293464602) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 8191210129628363997196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 7527109346167288709164) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 1026937269984641108) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436383241) (lf 1130500274902138922) (lf 5436383241) (lf 5436383241)) (node (lf 974931) (lf 82470352060438) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 8412670159695316156468) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 9150612004428334268512) (lf 106114751766673) (lf 106114751766673)) (node (lf 7583965263) (lf 134703462809670) (lf 7583965263) (lf 7583965263)) (node (lf 3219847) (lf 101166210482214) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1035927976699183158) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 136902151184567) (lf 1103466580496564236) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 972878683709308936) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 111063023091786) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 7822338307344378200092) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 9150611986836148224064) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 1130496975696117792) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7231844334202947633172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 9150621005030519259220) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 138001058758704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 7969876230037792391194) (lf 2056371) (lf 2056371))) (node (node (lf 14563942549) (lf 1116991671688183860) (lf 14563942549) (lf 14563942549)) (node (lf 12148170899) (lf 1117018059967381604) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1103503968992739416) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 7305703380186586021930) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 1116992771199942710) (lf 14966595743) (lf 14966595743)) (node (lf 32439015923739) (lf 1130514566540247052) (lf 32439015923739) (lf 32439015923739)) (node (lf 14966964382) (lf 8191246156226359771144) (lf 14966964382) (lf 14966964382)) (node (lf 3244399) (lf 7969876249829001691198) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217805837) (lf 1116978477548617756) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 116561923440716) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964839618) (lf 1130500274499485732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 58830449360938) (lf 8191210134026410508308) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14161240211) (lf 9150611975841031946284) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 1035953265466703958) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099788) (lf 138002266783818) (lf 43985633099788) (lf 43985633099788)) (node (lf 16712130791) (lf 882793493264105504) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 9150666023434607001652) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 1130484879457419272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 630578721601978376) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 891813893100847152) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 112162668904506) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244511) (lf 1130500273425743892) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345441441) (lf 6493920523659648335884) (lf 141302345441441) (lf 141302345441441)) (node (lf 12214255627) (lf 891820483728162884) (lf 12214255627) (lf 12214255627)))))) (node (node (node (node (node (lf 548869) (lf 123154362794070) (lf 7969903274725300846660) (lf 548869)) (node (lf 15100813471) (lf 1008908577555529786) (lf 15100813471) (lf 15100813471)) (node (lf 11732417495893935505438) (lf 137998642053140) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1153045214564909216) (lf 7453151215494289850380) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 112710479126669) (lf 10469720092) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 1117004865827684428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839556) (lf 1103490771363348516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076833871) (lf 999880487445594132) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29139004465157) (lf 126455380754476) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819243183) (lf 126450951569494) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 138003608961118) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528373178456) (lf 891800694129475616) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 85232590957989897477251082) (lf 837769592020877366) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638307680279) (lf 1103472077786349576) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 666607517010395144) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 1071957878195994672) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 15436144742) (lf 111057654382666) (lf 1335443)) (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (node (lf 35738356162593) (lf 137998776270870) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442468) (lf 828753600296828940) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 647215) (lf 131951865233436) (lf 647215) (lf 647215)) (node (lf 101166882259080) (lf 13691076684) (lf 101166882259080) (lf 101166882259080)) (node (lf 5973270597) (lf 1130512369261789222) (lf 5973270597) (lf 5973270597)) (node (lf 62129789796432) (lf 972878684648833046) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14295670933) (lf 105565196386356) (lf 14295670933) (lf 14295670933)) (node (lf 11216124826914795126800) (lf 126450951569498) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 134703328395332) (lf 6375989319) (lf 6375989319)) (node (lf 140754267570396) (lf 891802891542118436) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 17594132414476) (lf 8265096208204882935862) (lf 17594132414476) (lf 17594132414476)) (node (lf 9076653869361651925158) (lf 1130514566271811592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007636) (lf 7231862342004387381256) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326247) (lf 909834889216999492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 9150404801462079504412) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 116561118134336) (lf 55528894275589) (lf 55528894275589)) (node (lf 1153027619828400288) (lf 1130512368456482842) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029808136231) (lf 999876089399083020) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (node (lf 102266259726498) (lf 8486511196778003169364) (lf 102266259726498) (lf 102266259726498)) (node (lf 5973352457) (lf 1103490771766001706) (lf 5973352457) (lf 5973352457)) (node (lf 64877763379250) (lf 7231844337501482516506) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10134659209) (lf 116560312827956) (lf 10134659209) (lf 10134659209)) (node (lf 16174686353) (lf 1080987063388291168) (lf 16174686353) (lf 16174686353)) (node (lf 7584096337) (lf 1103500669518282826) (lf 7584096337) (lf 7584096337)) (node (lf 3293443) (lf 7305766428382346068006) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 1008906379203444790) (lf 4228128799) (lf 4228128799)) (node (lf 12953526453) (lf 1130493675819008012) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 855758701360300040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342663) (lf 122058139484240) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 954848888681562140) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 1080969471202246720) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704884293) (lf 1130514567882424352) (lf 5704884293) (lf 5704884293)) (node (lf 66528037642341) (lf 828753600833699860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 1116987273641639980) (lf 1543675923) (lf 1543675923)) (node (lf 96768634470540) (lf 131955623329876) (lf 96768634470540) (lf 96768634470540)) (node (lf 113263389532354) (lf 138000521101360) (lf 113263389532354) (lf 113263389532354)) (node (lf 2040053) (lf 84669375315994) (lf 2040053) (lf 2040053))) (node (node (lf 14563942537) (lf 9150593965840568942644) (lf 14563942537) (lf 14563942537)) (node (lf 12550824083) (lf 1080990361923174502) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1130534362850115672) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 101166479114282) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 864793389076840506) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276699) (lf 134699570495500) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 972852292208951304) (lf 53332287299617) (lf 53332287299617)) (node (lf 3187075) (lf 891817186803892286) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 136348502523990) (lf 107759119499332) (lf 548875)) (node (lf 106113677893777) (lf 1008908577555562554) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405471) (lf 1130534358286712852) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 9150593952646429409308) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589991) (lf 8486511192379956658252) (lf 12416589991) (lf 12416589991)) (node (lf 5839118407) (lf 137999715794980) (lf 5839118407) (lf 5839118407)) (node (lf 132507192058063) (lf 828747003898052630) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981046450943836164) (lf 131952938975276) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 131948912394326) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 138004682702958) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905775325369) (lf 972865487422292000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102814874558611) (lf 8855274924974350483510) (lf 102814874558611) (lf 102814874558611)) (node (lf 65425170161687) (lf 1103475376321282056) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973401685) (lf 675614717875765256) (lf 5973401685) (lf 5973401685)) (node (lf 3178785) (lf 96764003221552) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 16644104312) (lf 1071975465952673872) (lf 1089541)) (node (lf 12013838499) (lf 9150666026733141884986) (lf 12013838499) (lf 12013838499)) (node (lf 35738289045536) (lf 134700241584150) (lf 35738289045536) (lf 35738289045536)) (node (lf 134155788370116) (lf 882806691430170636) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1433745) (lf 819749695953223724) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 1008922871206690900) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047094343) (lf 1130522264866586662) (lf 7047094343) (lf 7047094343)) (node (lf 141303419363505) (lf 7305766419586253045782) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117110136283269) (lf 8265060178308352278580) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 136347495776346) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972619) (lf 1130525565414785092) (lf 14966972619) (lf 14966972619)) (node (lf 17248952545) (lf 8781623046772594769956) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223397517) (lf 9150539923744552026166) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 1130525561388253192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 747672311913824264) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 107764488405060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 8264979100320919928860) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 1008911876090445888) (lf 12148056227) (lf 12148056227)) (node (lf 6644392003) (lf 1130522264061280282) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846534) (lf 7231817312605183361044) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957257) (lf 112161729380396) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 8486529211176512684116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 138000118448170) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 828753601236353050) (lf 2007219) (lf 2007219))) (node (node (lf 12416458903) (lf 98963160743988) (lf 12416458903) (lf 12416458903)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1130534361910591562) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 7969885243834116915238) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 8855464076158700388406) (lf 6375596059) (lf 6375596059)) (node (lf 1581241) (lf 1103478675124649996) (lf 1581241) (lf 1581241)) (node (lf 12913153249393756454942) (lf 882780299124572168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178833) (lf 118759604682840) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187977) (lf 8855392004271011168284) (lf 1187977) (lf 1187977)) (node (lf 30239724199971) (lf 136352327729216) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 134700912672800) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076801099) (lf 891813891221798932) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403094675) (lf 1116987273641672748) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 136347495645270) (lf 3288719403) (lf 3288719403)) (node (lf 13826089154) (lf 138000521297968) (lf 13826089154) (lf 13826089154)) (node (lf 2023543) (lf 7305703374689027883040) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 9150611980239078457396) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557179412) (lf 136354877866086) (lf 3557179412) (lf 3557179412)) (node (lf 9003002018649834406084) (lf 138004682096744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 8191210146121038413866) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749213) (lf 105565599039546) (lf 35736342749213) (lf 35736342749213)) (node (lf 1126004372998078618) (lf 1130488178797658132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332220182560) (lf 999873891047030792) (lf 53332220182560) (lf 53332220182560)) (node (lf 11543085063) (lf 972881979022901310) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 737291) (lf 972886377069412422) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 12482986042) (lf 15100813457) (lf 15100813457)) (node (lf 105015911309471) (lf 1130494776001740822) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635))) (node (node (lf 918828891648401540) (lf 8855464061865049227292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879620745) (lf 1026932872340865100) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 137999715991588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436039342) (lf 8191075027137100775446) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 99516339626131) (lf 8486322028001467220020) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 16643981398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 138001460625470) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 7010528450110397169700) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102265051635858) (lf 105565330604086) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015777091735) (lf 134702523547656) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 7305604282303086018568) (lf 8120901719) (lf 8120901719)) (node (lf 3326241) (lf 891817192172601406) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630585349) (lf 8412526031313100505116) (lf 1071975465952804952) (lf 4630585349)) (node (lf 15235080355) (lf 8265060184905422045248) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 1130491477735243802) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 101164465848332) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 9150404810258172526636) (lf 1695879) (lf 1695879)) (node (lf 90068884532267570048622602) (lf 1117009263874195540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7047012361) (lf 1103512761730449446) (lf 7047012361) (lf 7047012361)) (node (lf 140753663541424) (lf 891795196571336726) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10256777031044682629126) (lf 954862082821095476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953460909) (lf 8486529217773582450784) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 134703462613062) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 882806693175001126) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1026920777310191670) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 136901614297269) (lf 1130534357481406472) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 891813890416492552) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 999907981276201030) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 864776896402423836) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 9150593972437638709312) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1103472079396962336) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 6493974571253223391252) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940489) (lf 8486457131592242069548) (lf 9731940489) (lf 9731940489)) (node (lf 24741830492172) (lf 125358553464916) (lf 24741830492172) (lf 24741830492172)) (node (lf 58829174300739) (lf 134701583761450) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023603) (lf 972878684917268506) (lf 2023603) (lf 2023603))) (node (node (lf 14564139159) (lf 1008905279020679220) (lf 14564139159) (lf 14564139159)) (node (lf 12282405043) (lf 9150621013826612281444) (lf 12282405043) (lf 12282405043)) (node (lf 116562394103954) (lf 16845176912) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293449) (lf 999890383721447462) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 8855473083357955145782) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 1103489670241091596) (lf 1531963) (lf 1531963)) (node (lf 15034212510) (lf 7453376393276635529224) (lf 15034212510) (lf 15034212510)) (node (lf 3277151) (lf 130854232637544) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 1026906483659030556) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 954875278302806092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 1103475378200330276) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320979018) (lf 999900282278887444) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 12013723795) (lf 9150593961442522431532) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 1080987063388209238) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 134703329247300) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 972878685319921696) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878685320413320) (lf 126455917625396) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101716973625493) (lf 136355548954736) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 828739306377019400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 93465468338218) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808796176) (lf 8265060181606887161914) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 6051198665889813790732) (lf 123710025179297) (lf 123710025179297)) (node (lf 100064618528822) (lf 8781623061066245931070) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 1597573) (lf 1117018060974129252) (lf 972886378143219782) (lf 1597573)) (node (lf 1335331) (lf 9150611983537613340730) (lf 1335331) (lf 1335331)) (node (lf 864796144299262110) (lf 1130507970141470742) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 8855473069064303984668) (lf 253963) (lf 253963)) (node (lf 101166882275492) (lf 1035940071595622476) (lf 101166882275492) (lf 101166882275492)) (node (lf 126457193447558) (lf 134702523793446) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913489) (lf 7305658333195195957270) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147990677) (lf 8412553066105004310580) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446957) (lf 15033172058) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 1130534361105285182) (lf 7449747535) (lf 7449747535)) (node (lf 2056413) (lf 101166076264484) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236557) (lf 8265060179407863906358) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 1103489669972656136) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 7305631303900850290696) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 7527091322972686172188) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 8412670166292385923136) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 1130500273828397082) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 882782498147827724) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 927837191354318982) (lf 837764094731173932) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 116555346821204) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7047159877) (lf 138001058709546) (lf 7047159877) (lf 7047159877)) (node (lf 974899) (lf 972859989864153110) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 8486457135990288580660) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 125359358771296) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 138001997692998) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227907) (lf 972878685722574886) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 1116992771199811638) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1515703) (lf 1130488178260787212) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 999900281473581064) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 972888582535184458) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 918820091662532636) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 125357211287616) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 1130500274231050272) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 7305631310497920057364) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879456905) (lf 94564040491052) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1130507971886301232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 882790196339834906) (lf 1859795) (lf 1859795))) (node (node (lf 12416360585) (lf 12080332852) (lf 12416360585) (lf 12416360585)) (node (lf 12550856883) (lf 15301689444) (lf 12550856883) (lf 12550856883)) (node (lf 48384216547396) (lf 1130525566756962392) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260685) (lf 855785095679164458) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 12214681654) (lf 10671579287) (lf 10671579287)) (node (lf 34088820293674) (lf 134699570298892) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843297) (lf 891787499989942280) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 882809987549134910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 80999653353768227677749252) (lf 10469687324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 112156226535500) (lf 12282355879) (lf 12282355879)) (node (lf 954875284410613892) (lf 138001058660388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 882786896194338836) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 125351439925334) (lf 7449468967) (lf 7449468967)) (node (lf 42336164282380) (lf 16443179088) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130743) (lf 7969876233336327274528) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098977826827436180) (lf 1103464381204840456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641470487) (lf 5682263782215928414216) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293463) (lf 101166881570864) (lf 3293463) (lf 3293463))) (node (node (lf 10805829789) (lf 8412670162993851039802) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211759) (lf 138001058529300) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564942040) (lf 828743704692031500) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1116994971229945914) (lf 7969885260326791331908) (lf 1116994971229945914) (lf 1116994971229945914)))))) (node (node (node (node (node (lf 286727) (lf 123151745466379) (lf 909834883848290372) (lf 286727)) (node (lf 10805813393) (lf 1026922976333447226) (lf 10805813393) (lf 10805813393)) (node (lf 11732417495893667069982) (lf 1103500665894404116) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1153045214430691488) (lf 666609716033650700) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 112711552868493) (lf 8412724189696705167388) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637157) (lf 13690912844) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 1130512369127571492) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 81370840432660) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509573) (lf 1116987273641803820) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040468655) (lf 1080990361923141718) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 16443179112) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121139304) (lf 972865486348484640) (lf 8121139304) (lf 8121139304))) (node (node (lf 85232590957989897410068490) (lf 837769592289312822) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 30239992635415) (lf 1130493675550572552) (lf 30239992635415) (lf 30239992635415)) (node (lf 4353854988144777773126) (lf 666607518621007880) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3277083) (lf 7305766433879904206896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 131948912394247) (lf 972888577166475338) (lf 1597587)) (node (lf 6644097059) (lf 1080966172667363386) (lf 6644097059) (lf 6644097059)) (node (lf 35738289045536) (lf 1103500666028621846) (lf 35738289045536) (lf 35738289045536)) (node (lf 55531914428452) (lf 828755799320117260) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81605370723245044590002182) (lf 136349911810076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 9150666036628746534988) (lf 1400875) (lf 1400875)) (node (lf 7047012421) (lf 1130514568285077542) (lf 7047012421) (lf 7047012421)) (node (lf 62129789796400) (lf 999900282413105174) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 99516339626117) (lf 7822338320538517733428) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645491191824) (lf 1080990361923141722) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449731143) (lf 138001863278660) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 7969903257133114802212) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944663597068) (lf 8412670160794827784246) (lf 15944663597068) (lf 15944663597068)) (node (lf 9076653869361651925142) (lf 134699301863432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 828753600028393480) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 107764488208452) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1008911876090413120) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 1130514567479771162) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 76972793921548) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 864785692495446060) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 1008922871877861460) (lf 1417261) (lf 1417261)) (node (lf 7047094281) (lf 1130512369530224682) (lf 7047094281) (lf 7047094281)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669))) (node (node (lf 12416376981) (lf 98962087002164) (lf 12416376981) (lf 12416376981)) (node (lf 132504104607889) (lf 1117015860944126048) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487312) (lf 1130525565817438282) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 855775195645329446) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 9150593966940080570422) (lf 6375612447) (lf 6375612447)) (node (lf 1515701) (lf 1130494775330652172) (lf 1515701) (lf 1515701)) (node (lf 53332690001951) (lf 855758702970912776) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195211) (lf 12348883024) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 8412670146501176623132) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 12885770304) (lf 125906229436549) (lf 125906229436549)) (node (lf 6778626117) (lf 137999447359520) (lf 6778626117) (lf 6778626117)) (node (lf 7584161893) (lf 828755799856988180) (lf 7584161893) (lf 7584161893))) (node (node (lf 1812111379) (lf 11543429164) (lf 1812111379) (lf 1812111379)) (node (lf 95119165653132) (lf 136353669906516) (lf 95119165653132) (lf 95119165653132)) (node (lf 113263389532354) (lf 1103500667773452336) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007269) (lf 972862188887408666) (lf 2007269) (lf 2007269))) (node (node (lf 14564139169) (lf 123157382692916) (lf 14564139169) (lf 14564139169)) (node (lf 6863008549520194945170) (lf 15435907174) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510599237829) (lf 138003608305758) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 7231979454286396899370) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 864793390150582330) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 137998105378828) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332622901328) (lf 999873890375827464) (lf 53332622901328) (lf 53332622901328)) (node (lf 3219847) (lf 8781541996272953114686) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 704523) (lf 8191327254005001420868) (lf 286739)) (node (lf 123705863938193) (lf 1026922976333479994) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691372719) (lf 1130488178931875862) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 828744804203675660) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879637129) (lf 9150593979034708475980) (lf 11879637129) (lf 11879637129)) (node (lf 6912925767) (lf 1103500666968145956) (lf 6912925767) (lf 6912925767)) (node (lf 132507192058031) (lf 7010456384819777716246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312403) (lf 136350985551916) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 136347495776342) (lf 12819226791) (lf 12819226791)) (node (lf 120960038027404) (lf 1130511271360757822) (lf 120960038027404) (lf 120960038027404)) (node (lf 1153058410315284696) (lf 999887085186564128) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 837756402579759250) (lf 102266795671606) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 531454995955236886) (lf 1130496974085505032) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 66526426882133) (lf 5903651732698609958920) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 8191327243009885143088) (lf 3211553) (lf 3211553)))) (node (node (node (lf 872488965) (lf 9150359765465805717532) (lf 122052770775120) (lf 872488965)) (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (node (lf 4362469408) (lf 137998776467478) (lf 4362469408) (lf 4362469408)) (node (lf 134155788370084) (lf 909828289194442764) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1695889) (lf 8264961094718503436332) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 1026937269984608340) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436399625) (lf 1130525563401519142) (lf 5436399625) (lf 5436399625)) (node (lf 17181843694) (lf 7969849206241004863510) (lf 17181843694) (lf 17181843694))) (node (node (lf 7822230220957683957892) (lf 918833287144243252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 868442) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 134703328591940) (lf 16040714443) (lf 16040714443)) (node (lf 17248952513) (lf 828755801064947750) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682651) (lf 116560447045686) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288719541) (lf 134699302060040) (lf 106115288719541) (lf 106115288719541)) (node (lf 51683154083914) (lf 7305676339897124077576) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178801) (lf 909835988728627270) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 8412553052910864777244) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 105560230543424) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 7305604288900155785236) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 954857684774584364) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 1026937270387376212) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1103500667370799146) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 882806692369694746) (lf 2056439) (lf 2056439))) (node (node (lf 14563942551) (lf 1080962874132316212) (lf 14563942551) (lf 14563942551)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 134704670638160) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 8191246172719034187814) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 9150611981338590085174) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 1130500272888872972) (lf 16711688377) (lf 16711688377)) (node (lf 12913148743045081579550) (lf 7969876220142187741192) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244369) (lf 1071975470918910040) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 9150539909450900865052) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 954875276960628812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 137999447556128) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801067) (lf 909828289731313684) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 12013707411) (lf 11543461932) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 737366) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 1103512762401538096) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 882806692772347936) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320429716) (lf 125356405981236) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 29140413874196) (lf 1117024657037197418) (lf 29140413874196) (lf 29140413874196)) (node (lf 9003002018649834406036) (lf 5460866824533992112136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 855777394668585002) (lf 3195157) (lf 3195157))) (node (node (lf 53328528793629) (lf 7822338323837052616762) (lf 53328528793629) (lf 53328528793629)) (node (lf 1126004372998013082) (lf 1130491477332590612) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025212121) (lf 5534689831825006821388) (lf 123710025212121) (lf 123710025212121)) (node (lf 954862086109429812) (lf 104460584615998) (lf 954862086109429812) (lf 954862086109429812))))) (node (node (node (node (lf 1106053) (lf 1117015861950873696) (lf 999907975236288582) (lf 1106053)) (node (lf 15101075617) (lf 8412724206189379584058) (lf 15101075617) (lf 15101075617)) (node (lf 7084410014100092207262) (lf 1130496975025029142) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789603) (lf 693631313797922828) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828892453732493) (lf 9150611967044938924060) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416491657) (lf 8855464088253328293964) (lf 12416491657) (lf 12416491657)) (node (lf 127007486173379) (lf 1130534359360454692) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080995317645164718) (lf 828752501456273430) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670547) (lf 819754095341912116) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 1026943867054456922) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 1103500668712976446) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410180837560) (lf 828759099465662500) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102265185853586) (lf 7822338321638029361206) (lf 102265185853586) (lf 102265185853586)) (node (lf 101717107859607) (lf 138001058430984) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 693629114774667272) (lf 6510288981) (lf 6510288981)) (node (lf 3178789) (lf 909831590682116158) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 8486313007608072929308) (lf 1071978764487688286) (lf 1409392645)) (node (lf 12013887651) (lf 9150503900445091135552) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744817) (lf 1130493676758532122) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 1071957875780075532) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (node (lf 90068884532267569981440010) (lf 14227783764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973352517) (lf 1130534359494672422) (lf 5973352517) (lf 5973352517)) (node (lf 17181843632) (lf 8781541974282720559126) (lf 17181843632) (lf 17181843632))) (node (node (lf 10256777044239291965446) (lf 954862083089530932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879686289) (lf 1026943867457142880) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770998051014) (lf 138001997496390) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 1116992771199778870) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526455) (lf 1130484879725854732) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 909828288926007304) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 108864000032838) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 9150449837458353291292) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 123158187999296) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 1130493677161185312) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 828750302298767380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 954857686116761644) (lf 10805715085) (lf 10805715085)) (node (lf 26391299260428) (lf 1035944469642133588) (lf 26391299260428) (lf 26391299260428)) (node (lf 58829979639883) (lf 138000118644778) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 8191210137324945391642) (lf 2056419) (lf 2056419))) (node (node (lf 10805747849) (lf 1026919677798596660) (lf 10805747849) (lf 10805747849)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 134706147213392) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 8781650069469870669862) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 9150620988537844842550) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 1103490769752735756) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 891787498379329544) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 7305793463174249873470) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 85769021210652) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 8855392030659290234956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 1130496975964553252) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320978986) (lf 101165002719252) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 1117015860944044118) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 134703463465030) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 999900283084193824) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1116991671688314932) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319140) (lf 1103458883646619656) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775721031) (lf 7305541231908302716936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 972870984980430890) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884652048) (lf 8412634134196832010298) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356244535) (lf 1130496974890811412) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490593) (lf 6124985642184786214924) (lf 141302345490593) (lf 141302345490593)) (node (lf 100064618561590) (lf 1071961172301643838) (lf 100064618561590) (lf 100064618561590))))) (node (node (node (node (lf 1204359) (lf 15301640199) (lf 8781623065464292442182) (lf 1204359)) (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 864796144030826654) (lf 1130511268676403222) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731139264581) (lf 7305631306099873546252) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385035) (lf 126454307012636) (lf 385035) (lf 385035)) (node (lf 96768164659336) (lf 8855473095452583051340) (lf 96768164659336) (lf 96768164659336)) (node (lf 126457663250566) (lf 138001058676774) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856913457) (lf 891813891356016662) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295474325) (lf 837768493851426868) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672337) (lf 125351439925338) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302214727) (lf 1103490773510832196) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 972878685588357156) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 8486421108292781178934) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 1103490769484300296) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 720650712538939400) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 104465953521726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 819740899860201500) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 8486457142587358347328) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231119024) (lf 138001058578458) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808365607) (lf 882782499758440460) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187857) (lf 8264979109117012951084) (lf 1187857) (lf 1187857)) (node (lf 95669055742114) (lf 1117009263874228308) (lf 95669055742114) (lf 95669055742114)) (node (lf 5973254153) (lf 1130507971483648042) (lf 5973254153) (lf 5973254153)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 954862084163272756) (lf 12282224791) (lf 12282224791)) (node (lf 132503030833297) (lf 1035951066711900256) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510223437) (lf 1103512763877933126) (lf 6510223437) (lf 6510223437)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 12214550582) (lf 1302559) (lf 1302559)) (node (lf 16711622839) (lf 1103469879031496716) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 101164197412872) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 999910180299456586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 918820093004709916) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 1035933474525855808) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 138001058627616) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 720657309608706068) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 1008900880974135340) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1117009263874359380) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385855918090) (lf 1130512369932877872) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 891797393983979546) (lf 1859763) (lf 1859763))) (node (node (lf 14563844233) (lf 8412724202890844700724) (lf 14563844233) (lf 14563844233)) (node (lf 12282388643) (lf 9150666049822886068324) (lf 12282388643) (lf 12282388643)) (node (lf 48384216547348) (lf 134704670769240) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293453) (lf 101166478917674) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 9150666024534118629430) (lf 12819095707) (lf 12819095707)) (node (lf 34088820293658) (lf 137998105182220) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690018385) (lf 909801896888844296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309935) (lf 891817185193279550) (lf 3309935) (lf 3309935)))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483659063324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 1008918473160179788) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 1130507971080994852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929895) (lf 882786897804951572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 1035922479409578028) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1080989262411497558) (lf 7449600047) (lf 7449600047)) (node (lf 43985633050636) (lf 16845832272) (lf 43985633050636) (lf 43985633050636)) (node (lf 16577781943) (lf 8191237162221244547104) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098979476296204436) (lf 1130485978969063432) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 47834326425623) (lf 5903624711100845686792) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 972878686393663536) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 8486457139288823463994) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356211743) (lf 1130507970007253012) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764448) (lf 7010429357724455305228) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 105560230330375) (lf 8191246189211708604484) (lf 105560230330375) (lf 105560230330375)))))))
set_option maxRecDepth 524288 in
private def p41519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c2768d691862353407485ab0305452e04e912922931c6417282e9061645128a1c09d0e3202ac056841d0676450c172914785d2451611582c4a287027438c80ab015a107419d8cf1084643a405782c70e36021c06b80d509d235646388445176a3534883839300ae01d465b82ef21ed45060ec87190bb6174405d8211083944fe84685031a8234c42518d58a27b14b42ed47c98f061d0e3f387628013060c3c187870e761d0c3b187c9014e002426d42ab83b21c6418284350839027604e8d0c8553016403987192262029c15482ab145544ee3c681f6a26303a402c9130a2731c6420e80bd0846145489bc1f5014e43e43c651358e32064a875c421060a111286dc6db0d9e018403183a921d502768888cd90e32436c8918c71013a33c4218841907020e541c98c31196e016411182f505260a641378c97176a1e6c01980c9225f1cdc3a68068a2471c640ec8433083902768888cd9013a0b2464b82cb17d2012c17690db0e3231c48838297176a44bc0cc8091015643a40c98381072a0e4c6298c31196e03a41119122a25f015c067910705da01cc89781e703c6077c6b48c3118a643bc899c0e9014e44c63b087630eca1cdc39d873f0f1a1e0c3bc81f70306170c09a512f85da01cc38c8421083a0e4c2119127196d44ae0ef90e0a1b702748888cd900e61c6405682eb061e0c1465b8cf105920b2c64b8be9009602440cc90db0832108c2198c71224f033c883805b03ea1e343c987370e861d843da80a7065214ec6ac50db815a444466c809d060a33c41648c9705962fa40258091061e32dc11182eb07020e546188297176a449463881ad0366436a892c05b04de1e6c39b874d0196441c891800100d1448e02d8133223f09bc87ac77b0fba1e8286dcc5301d2072402d8c0d052e2ed401880cb11bb04cc03487750fca1d323f5c78f0edf1f9c3b7409d8e32448c04e911f0832436c891809d223e1c64895409d8fd602748888cd90156079c0f181df03b235a46188c5301d243d46a6908d11b9447e211911119b21c6489188bd11d60abc3f5809d00e6447c182912491bb35042c088dca247449c891512d88663432891c7190832436c38c91232257107418784190db61b3c1de83a8a247079c0f181df1ad230c462985ab1a9a42348918d40a24f449c894c4311a19449e211911119b21c644628909055e1fb4039809d224b440467851238b02239a888c7192221448605d85daa23b4474872c0e301d2439288fc71908420edc686511d80b21c6420c841d07020bac1878139196e446e3be822304de44663a387a2a22f183433a51158f46029c3a38768a2271c64882511186160b0204ed10718e2027462981c918623434884c719072a10cc20c409da20e31c40df809d01361c640c981ab033206b46068be9006e01f43ac873b0f62441c63881bf0146026c38c9109083a108c21a832319e1441e0df87190382070c883510f844609ba884c1bf01764424886c5db1ad1442e86d8c30a2131c640e881cd220f30c4629910581e6065a881c423220343dc6ac50ff864643f605390fb8f5e43e63f28760a1ef034c19187af0e6e1d8405385170a3243b287acc5318e243cc87780710e3216ac47588bd055e060c3c1873b0ec6029c0688d58a1e706640cd819d181a2fa4878c049012143be292852121db35048468d4ca1d71c6405880b3084143a638c80ab015a1082873c445083943968708c52a1c7097478350e18e32065a86fc5310bb543761c98d0ca1b70e54686441b8dae1b3c3274419883602dc20c50d98e320c4c34c90d78172107286ac71b21a70d0c35b50d18b3a433e3358704846b08cc11a86e29d6f3adc74e86391d6902160428512a19b1bbc3318704a18b1bac86250cb862e10a2864c5930e11431e2a5855ea18b0d541bc50c383ce42e420e50c18dca1c9c388470f8dca1c9c38750bf8dca0f0438a50bd845e00aa85dc11d216d42e605d85d8a16f1b941ab83cb06f142ce10390b2a16b07ac859c11f036d42c62a785b0a15f07cc21550ad878e42ae3748357024a0de2854c0f90dc5429e372870ea14b084430350a38e320fb41f78363057d0cce1a383330179428618582bca13f0c2415f509d8b7611cc284509b8dce18b284cc58d212f152c2ae50958032009c23e422d845a08ac1f8509387da0fc4848c22b211f0c2c15f508d8a56115c2764f078dd60f0c1bb4f03a11a3c0c2568f06a11b130c2588f00a117422c6f284ad1bb11c5e3948716a11742146f484b11bad422619290878f361f943d743f18e320fc2842c4c309563772841c065093142063ee877aa0ff0d5c1bb507d816a00aa117c22d045e1b8a83dc52d09d941e635786b7060e41de29a80bca0eb16dc28750738e561c5a838c6fb0e2941be28b8546a0db009c2298455025e0dcc371506b8b6e144a834c6e50e2d419e05b821aa0cb1c64515506381be0d22830cba50b562eb22eac6eb04ba18ca2e8c5d50172174282fc26704a600aa82ec5bf0e49416e26985aea0b316dc39250578dc21b4c0ee81df074d415626985b2a0a703c407d81b6a0a303ec0c8504f8de61c22826c5510aa600aa825c70920931af41b550478d021a0c0535045863a1aaa821c35307ee0f72820c23106120a1281fc5c30a9e16ba523c5950b3a291a81ec5950b3a26ca81dc31d05a140e62a08545151d) (q (ReplayFast.packedGroup 6 0xb2c06280068143028429185290a4e44948b8d08d1a7132560ac914922220c3c04e8719197a0e4c64a8420a2df1de4099516d8a3a33328b5cc45211a311a8a1c069000204ca193c327014d1ec603e83230c5b1d64154c7e70f610566154828905520c3c0ac809d0e361c6431681bf03ce078c0ef81d9088a10641c0828b1836450c66d5169a2ca029a8a1d15522851f663ec80a6a2cf1f8c3bc51658ef2458e3f18764a2872e5c02c82f3019630fc8a180e90fb31d9c36cd081026518b618790e705520564031809d0e361c6420e8421017a108c222839d22ae18b416386d8864f1da419387478e8e1eda36cc5150e361c6436c809b014645648ad83230f5e1cdc3ec91610a6214b435a91630392309461186a10ce2289c0be8b2aa2c731246238c450d4219c4343863718a145868af8c4f03a2303a8afc1c9039a30aa36cccdb22aa1454003828b0db1001e179832321fe1ebc003805900ba1cdc60b8c210f4e4234159915d8ce2308a8aac07100e630ea36cc0d301962ea2316c22900961b6c36c86d70d9202540d9837901fa09a483e846f0c590aa6187815900c6027438d871905521074210842307260e748738445017a455c8aa8cbd1836336c61f82f9039201c428a805921fe034c67f515b987a072460c51599876072460b515599b6452e8a58c7c836706cc878514b859232f25f9c7e50ee90aa6187815905c2027405581bf03ce078c0ef81d9192a01cc17c82a918f6304c61b8c571922033c29491330332066c048804917e50aa604e830f02b2325417c807303b2078c0f381bf0552317460c8ce90a5244b48a58b92a2670164899514b8522336a896c0590066032487cc069014e43e43a642a9813a0c3c0ac82a9192a088417c807303b2078c0f381bf00c61c6436b86cf0592452c896839308320a1421183230c9a1ebc84687370f4e0acc3388c2300b24492896d12d2297033c0698c66a25b0be4039912d0f5e1cdc3b091439836341402c8529014d44b617c9129864a440e3508cfe992b07640ef81e303ce06fc65d8c3b182e334c62d82f300e2016429480cf014e1d8439b87af197a0bcc38c83930832108c19488eb8d3e335a3c3c7dd0f0d0aa6012912b0052006c187815905c2027438d871904f2106487484210846025404880b9037e079c0f181d909de0664276844505221ac488182a91832304c6078c2318560b2433885ab11d50aa602c91250ce22424338852305520b2461b8c91192a16ac34f8b2a8553317461e8b9319d203241545103a206305a873c71b0e3202ac06b90e69907320c5c384a9190d449617c807319c232246328d470592033c29490fea207316c65d8c3b19a6332406782f300e203a429485ab0011056638c9128813b1c6404e815922060c3c89282e1225308c41625125a206441c686511d8c6a1252883c71908620e4c20c510382b2325c65b821f00b6027416387192206026c05181bf220e31c41558cf105c20c2c210841d22170e042119152a207056464b8cb7043e016c8a59143013a1c648818cf1060a0b6c66c807305ea442c88e8421083a0e04218826f0f3e1f8c86d8765017a1454053511d813a452c16d8cd905ea01cc02d871903ce35a487780a70eca1cfc3cf910f07024492885c09d220633c41558c710e3203245da910b03c64474892d1290831447636d86cf05320ea2885c3050e320cd420e510382b2325c65b821f013a0b1c38c831705c20c2c16280252256314c03891031aca033c63891231a19440e38c830b058a00848a1851521de02f40f38d689acb0bbc02d8719014e43fc3b284230e7e10643cf838104dd05668a5809d058e1c6416e82df19b233c403982ed02b206fc0f381e303b235a46188c7121de016406780a70eca1cfc3cf8d65196e43fc872d10f21bb108c1c084189acb05640df914b013a0b7466c807305be33c417681e71ad243bc0f18c3100b2076463880cf014e1d8439b87af058e0c8c38c842321ba10620acd14b013a0b7c67882dd19b20bb403982c70e3205640cc913518a635941878421083a0e742118c3100b207248804d6582b2066489a8c532296027416e8cd91a1a439463891230866442405d8c3102ce072488e8d650af24432872d14b013a0b7c6789155176a0b7466c8cb700b60bb403982c70e32441c8859103083105668a5912518e2455c629912d070245545da8057013a0b7c67882dd19b20bb40ac87370eea1e6c8878cb7073a30c4872914f839204ca0acd12d2296027416f8cf122aa2ed40658057224a31c416e8cd905da0b1c38c86db0d9e1d343d78069229e0c8c0188423181a10740ac830f0751455e0d69134a25b44946388719225a10628a7c0570286449e0348031181944968929155176944968a5809d05ba33648a7830f196e0b7c67882ed00e61c6488584190846449a885d14b013a0b7c67882dd19b2088c1768381224a442a8aac2971a19454e191908704dd45463f2879aa29f07ac8a5809d05be1c6c38c8421083a0edc222514b97d202748a482ab18e2030c037914b19b20b9c8a781e703c6077c6b48c3118a6067402c90ef220e44c405382f5050e32da8a7c09d22920c1438c9129083945363f38782a2972fa404e9149055631c40619107060a01bc163871905b20b1464b8025005200e48958c53033a01f43ab87370f02452c20e80b903ce) (ReplayFast.packedGroup 6 0x5641258c1500b2148c03a82f30e32033c0e180a70ec21cdc3d78cb30d3e0ca421191a7877a10621edc7190db61b3c0ec912307521082125c0a104960f6a408cca70c8a34ca1edc81101420f6c8d391b1194d46ce3f38758a1fb43f419251b18142027484691af994a18dc65951a7813a20441ed8639234e42346a551a7813a460632286391a7943a6111805b0e322cac51391a702fa1cdc05387af0eca0ca439f84230f3e1064320c381221d0f6e0f191131022028404e83db187218e462843db813a43a40f18811014246bc1ed463d81a632a21edc671230232bc86f8ca50c8218f433883daa35f027487486711022190c31f83db965e16b436283db20c9469e3b087a7014e05f415b519f9a6e437c6a851818b562cba874c1e322264554408809d02b20bcc0508719193230ec02d8645198e423486f90e91992334c29181cd0b56029c3b087630eca1cdc39d873f0f5e1f1c3cf918104de0e0420c8423065219fc59751818c8a331c8468cc90a461c6c00984e10cfe1ad4598482780960242408c1e3222602740ac82f30142467c84690df1022092c64c8cd318763324294807521d2016c0f190df19a61c640e68827014e43fc3b284230e7e10643cf838104e943a606780cb18b6052c5c7482783c6437c66985ab039a01d402d9113058e209c05380bf019603145c78bcb23224652413c2c700ea016c3b187650e761cfc3c187c70f3e09d41388381001e004c874818309b60664277807b012e2f2a125c1e30e320c2c16082c50842092c8c0481183c6467c86f9113013a056417980a11022209c33891ad1872469c65751ad80e6016c111910905661e748d4c7e70f51469e04e80a102b2467c0f18811104e19c436b86cf0b56193c592482780e6078c86f908d2226311c6538d47039a088c2948d65019e032c632814b1749204603990df211a444c17988270d421a7c18f8811188e329c6a381cd00b644242949114a2c7458c3cf48118ce235448d3805b235220428d3c5230ce2469c39f879f221232ca8d5c2110889469e3ed868a904f437c88982f3234e148c33886870fb61cfc3cf8827195e016c88448278e361ac44138b2b221246a62d58c38a34f01cc86f908d22260bcc6238ca71a8e016c8848529039a1e7c39f8765014e034c6a151a588ce18a28d1d193055a2d9a8d0c71922fe2d928cfc0a10d9e1b5c32b809d02b21c6c35a912916d546760e0819d014e01fc8cdc7610fca1d5a8ccc04d0129465e06282cf064946560208090a3271c64512489d8e322c9c511817b1139464638e814b231f05140db518d8a46149c699474b814e1d2c3b5518b8eca029a8c4c7e30f8146161858cbca3030e5414e517d80b60174652517384e2456e10e82c4a213088c13841598142456c0ac910919ca03440a58c5ca2132e4c0648c5d22120a8a0acd15b0136056404e80a119360bf402d8c1922fa460465d8223230a2e4c0648c5d22ae45cc61e918784de03a436cc6d90f414616050809d02b245f48c08cdb193632ec1118c9505fa016c38d87190dae1b3c14b86b10c9e33b4170863904e21e7c39f87db19ca1a74480868722ff0ab4511517da2b6076462e80d119c945e638d87190db61b3c1d48445083145d622585810929456e04e8c950142326c17e805b0e32456c05b81bf03be30f403880a70eca1cfc3cf8ced0c7209c410e8223058a32ea8adc1590142326c04e917f230232ec8c280bb22f2456c8ba517984460bf402d9179222630f464a82fd00b61e7c39f876522fa029a8c2c0a1193602740ac91811976088c8bf8c9505fa016c38c86db0dae1b3c20e8421076e0e0486d90e7075209bc05e91130f3e30f439f8765014e073467485310a5a195c66f8ce10c8a19c4510817d1649460638c830b05820b7420e8421076e0a728bfc71900e201cc61e8cbb21c20c2c8bdc025058945d664a82fd00b61c6405387650e7e1e7c8ba838108420c2c65d822322f145d602d871904de443c10e8cbb06160b128b9c719070245cc20c515ba302456c8a0d15718b9056604e8c950142326c17e805b0e3245245e7911100de32ec0ac841922ea45ec8a080a7084202ec8c08c5d22fe30648ad81d1226a33a48c1c2110bad46060e081c3187a444c60c517fa22630f48bec1cd0bb633a28bdc22305fa016c3b2873f0f3e45e613891778c7233b28bac1590e3210645e780c318ba45ce2198cda82b302840ac809ca28301bc0df81d9014e030c62e415982b2339264ac5230a4e2436670908d19bd056664d9149222232ec11182fd00b60e04137879f0e7e1d945e7806f018e147405381bf02b2444c61e81cd19d2016c037851d05fa1e7c39f8765018e029c0df879d0e761f1c2ed852d0a62338466f867109e6112c26e4159837e30648ad81c303a244d462e914119d1028604e8719061e05648a48c95014206fc20e8421076e336c5e882cb0e361ad448691298d421a7c6aa40a1813a32540ac914922220c3c031871901420764891841d08420e7466d8bd10846449428a851d0a5202f410c85d71aa10286187871b0e3202842228419083a0e740f38cdb05f201cc5e882cb018a341460d852900b2029c3b087370f5e44a2050c2f900e64524888830f0e320a241c982910832108421181e703c602848b9912517822ee45e2912d16f145ce62e8c7b172644b460c512580e6))) (q (ReplayFast.packedGroup 6 0x311a8e7c54d0d8941868308b80a39b1c6c29a91cb8d6e1a528e0d1a7062e1c6c38c81590626470420c91c98842076422251c1a34e470418b815906261b6c367871b0e320ea40f1841d088a052c15151c78dae1b3c8e2c6530d31470e17682ef1931470618b815906261c6c38c90d9088a076421090d58502435434951bf8896005286cc71908320a0486c51bd8a4a148418d43958e32078c1ca8420a37703548ca512b81da44aa878c0ab21e12ede8dd91bd176e066c5de51bd834206745f651bb97de30d40cf8bc08fb71c643ed51b998ca070c61151b5869e0daa8d8d1bf181e070460851a3837e316c0e081c31876444c60b51a18566029c3a187a88f4f1f943d34a23944646e45e55183805e01a28acccc9211a331a6b2c30b0e320b0416282c7043a35928a4d163221d30a63f1879e964f04cc60b4a5f819603145bc4a23859e0b2c63b48218f221cfe3f187508e77016c8db47378a46149c18dcca7211a3292125c059014e459409c41598142027438c86d70d9e0564179824b0636297c6538c150c7a423402c8657194a149c39b8821193201cc39d84190702288c62c81d9224602ec2768027225630e40e480e9014e1d9439f877902722c162c085db195d288e039852700b20bcc38d81c30d6232cc34f8637234243f239dca5f01420c6c653809d02b2092c39b8821193201cc8468ca50a4e1b3c36b86570c7a305439d871b0e32108c2198c590386001c3588cb3055a1a7c31b8a228e6f42346528527182a016431e82f30e321b6c36783a922f210640ec83db084602ec18591b5193201cc053876119521cdc35087af0651297e125809d02b202848d3917907b602ec1858a5f211a13b4013845122562c146108c1f095212945bf816518512c168aa908d00b60bcc65e8cf9187e088c2938645039209c43cf873f0eca33fc532c0d3014d297e8d3831b19f5208638c830b058a00a427680b90fb710741db84208e77092c04e815901421cec8dd8c148e7702840ac831b0d9e027436b8821211a195c39d871b0d62299239dc0a10d9e1b5c04e815906361c6459384190702092c3ed80591042423432b807305e6088c887879d0e761ea4159871b0d62299c8c1831d1a7a19145b248218e361b5c3678ca70d62193c8c18d4a8fb7027438c91490fb63324653830b05820b141ed841d058e087463281bf03ce077c0678d47188e14a40388d648fb7016438c84190702027417986d70d9e423432b8b0501760c2c2768c99198e009c29386452256297c410827522b21e7c39f87650fb6029c1908686960b423438c841d0172079c2768029058a2c1464c51498e32308c60b830b058a107401490e9817213b2593c31b0496028438c8b2721d2308c8d18c16a1d32c9c18d824b02b2028404e87190dae1b3c874908d0cae452464c91a386160b141ed802922f213b41db9185817210828a4c6db0d9e469c1d49185211a1c6421080b903ce13b401482c5160b331c66986450b022c12874c7191992329c18582c1058a0f6c1638025043a45e4632912b076e033c0e18c47084201c40f38d650a52351a593c31b164e33ec0508b27013a056464f86cf0dae423432b82f319f219148d191ac964f01cc18d824b02b2028404e871b0dae1b3c21986b10c9e29948dd91832292070c6a580cf164e42342938d3ca1cb423469b4a65994e32cc846869f194a18dc5b2489d819e032c5c1431b82b2028404e91b121d2227433890e5019e0c6c2199148863743948d8889d04460274338805b00ea0564179871b0e3210641c0910f0f3a1cec3d482b306360c7c3588a64a1cb027444e8671237a43a48d8852300ea056417980a1164e06fc0e181c921ca0b2c8a484330e361b5c36786b10c9e299c18e8b650c722f9c8ab8c50a1cb088c02d871905661e9c3d487370e761ebc3ce90e50645469e38c83cd234d452638d86d70d9e1ac4327918318dd2c9e111805b05e61c646b280a705921d9439f879f221e0e041c3841907860dac4bc489da37a43a48d8805b013a148c03a815905e622748888b272292316c0e180a70eca1cfc3cf91c1171e0a5c66b8c770c72087c13851c180b6070c05387650e7e1e7c3b087370e9a01a40018cd70c7209c28a4d0e90e3210cc8d34b27a222033c0658c5b02c62e3a44ed1bd21d246c402d809d0a4601d4125815905e60b1c8a4889d05c20a5c66b8b8f0d3e032c87e81bf038645648ab8c5a913b452416391bd23620274291807504960564050871b0e321b5c367830b058a0f6c012821d225646fc6b280cf186a1ac43278c6f0d3e18e4593889d16ca134c0478a9ea37f070c0e48c34a37b46c404e852300ea092c0ac80a10e3246f460b830b05820b141ed82c7004a0874608912b019e303c0e08d64a37b19c48dd42a98f520aa419251bb8e361b5c36786b10c9e30bc8c1c69f0c722d92874c24b18360284125917907b602ec0ec87190d9e1b6c1d4841921d207240e88c3f23063412874c0a1049645e41ed830b0e321b3c36d83a90832108c0ec809d0a46056465e912517a2455c61f809d0142092c8bc83db061632f433891b10a4601d40ac82f30e361ad467f80d30d4243a28dcc2c9178946c605091b1193d46de0188068a36b07240e88c39195e460e8c19134a3630274050815907ea46c462c84330e361ac4659869f085629aa8d8c09d0142) (q (ReplayFast.packedGroup 6 0x1cc93f8c7ea4f3486c65e838102ee436405c80b701621c6c1148285050e49e467d86712396497293fc05705ee317c93ec0c9014d49ee2128328a4f302e405b86d70d9e42348ff864ca4e31c6c35b515ba2b649c4641828919f6423493bcd09096a33e2641c0b900ce322484684ed08a2320a93ad21b197a0a2463b52718ea6015c0ef838122b6447490d927122b249ce25a8cd6a23b02e405b80b11a2642342768d110052111c2c0911d050949c6039915b0ea607540df82f7225a3194846926f98de12d4631515ba4361d4c0bb90d903aa077c0df807522b619c465f8c5b05fe32f41449253a25a31da8adc3810ea6015c8ad92530c6a45d492e8649190e0a2467c525d992e0a246865253817202dc05882850d3208a464b515b80ea486c3a981d503be06fc05c80b724a61a6403a921b00ae18d48ba86491a22318c8ad8cc6a4a734746388cd922b70bdc89647538db205dc86c9113182a486c60b8c1f184619c43a98c30983f02e484684ed184211442548c1e8ea702e405b86990c92308425a8c2e8db307540f081df222606fc05b805724a61b646088c1d1856032417d92590ea6497405387650fc61e7c3f9c0b70e32443c137915b182d1d4e88981df0db2307417d81d51822032492986db0d9e09ac1d6817721b2015c38d8443183210943f992608db3075403386d90ea6032444e8c5c8ea7494c0df875324db0bec46e526b816e1c64887826f24cf456c62d48dd80ae1d543eb87a304de003c00188dc8db3494c0f081bf016e015c38c875305f61b6493387550fae1e8c887826f2287456c669475580ae1d543be91428db31d4c17d925303aa06fc05b8057019203045e091db24822fbc62d80e50db2443a933c75305f6494c0df80b9016e015c93387dd0ece1e841378275001618d4053869924d314a487752678ea60bec929911303be1b6c367826b075a05dc86c81d5037e02e405b805724ce04dc3fd926906721a544f08c710cfe411c8b1d16304e949a638c898f23b222dc1568c5aa4cf494c88981df0db61b3c13583ad137d1d4e929911303be1b6c367826b075a07540f0805723ba318468c80c900d21d4c3ee8137137d4996632908d18c504de3c9877b037e015c38c8133026e038c2e18195033207da931c0a7080e1d9c3ee87baa4bf316c9198c56a4af06fc02b8719026607d40719256a4a7494c0bb90d903aa077c88980570e36304460e80c905f6497c221924f084a2004930d11303aa30440ef8c1d084a07846159259037e1c6487f82c723b2305c15689eca4bf444c92f8bb9005e0784615925903be307417d81d5182203240df8057016e497487c512fa25e1d8292fd11303c230ac92c81df183a0bec0ea8c11019206fc02b80b724ba029c3b087e50e9a476c8db8beaa4bb01cc0378c1724b749045dc52598a421494611908d1841494e0ea81df016e015c38c838923ba318406480690e9a1d3c3f287e70ec21dd43ac9253013e0bbc17a8cdd197e476492082c5058e2f4c012807d24af06640ca525383be075463080c903c234640df805724a62ffc07281350b0234448468d1300ea495629080a6a4a7077c0ea8c610192078468c81bf00ae476c5e9806f014e4946290851b0a4a47a2927ccdd07123062926c719060a478a925d1670f0949268f789e68e87005405387430e711eb63eb87aca48f1c6463d9145197549161838698a487490c6295233845648ca921c3d919b11f163de87c4a4831c6416d82c0a47f466c053523d8ec6029a3e4c3d9014e1f240c0523b860e1aba8efc0c9018231648ef8bc6a473039c0728c392226305291bccbb07b2337291ac199033a0b7c5e852338e320b641615231904207d28f6c6d70d9e47b2917c3d9030148b639f875aa45703a4099522987b20ac2913c54f0b8616c2912c71903be488e182841ca44301cc158521fa1c203b40de521d86020b1290dc7190611486688986db0d9e05ac89583a6a42f015c06481c303ea04cc8b38790a42b1eb4909c7d70ebd0b7e06c82df104d48461558c3c8e971d2c3e9430984620c24162520f8952310a906c7d70e89051e38d814702861102905c71908621062904c769014d481e62091131839481660d9203a22630fa900c34f06d947f68fe8d1ca3ff1c6c8e551fd8d3e346a8fdc2c5197d47be21191ef20c947de38c91f6a3f31a8451351f7a3de279a8fac3bd074947ce02d8719221e09bc8ad8c3aa3e310c461f51ef93ba0fdc53351ed8c9e194c2998694a1b3436483251eb99e60a241468c7f059233728f4d0e51a25479e68985231a39476638c91d8a3cb1c648eb91e383be10828f0c3cd087d476616182c1004a02dc87050d9a1b247648f089dd077a30fa8f0d1d907ee299c1e68c3ea3b30fd48ec83f714ce1c6c38c83cd23c1476688983f523b1478622081d50412064a8efc1d522ad476636486db0dae1b3c4ee83a7075a0efc144828116e618bc5b386ef16ba196c38350d98d921b6c36783df06a60d3c4ee897907620de41bb90d92256444c1d350d98db61b3c38c8c4123ae476420e81e30752436414380a0a227077488951db8e32476a8eec719005e00c45e98bff23b703b40d88194a3b330fc1db83c3122d475e18991d5860a056286ac1df22261b6c3678719062e056418987db0842107486a83a88367035c0d951d3869e0f7a8e8cc3b0ce2) (ReplayFast.packedGroup 6 0x32c19382c705960b245e3882718e50dd61398c59016e04c41ed8ca1026e30e438c837519320f6410189ec86eb09cc62c81db195e02dc09883db19420bfc8de8137187201c40df80b900ae1c6416282c100520b1c2768ca70b56294464f84391936032c87f42738db20dd413987510eea0e049058c9e8eeb1b641ba827303ce32bc09b8c39019206fc02b922b0eea1f943c681fb0bc632a23a8c37503d604c48d3917884e71c6c38c8273070210640f58751234e11123a8c2730702079c06481bf2416341448d8c7d0f6a1d443f1879103f6178c67f491b826e30fc03880c9037e015c9199235197a44c417a80a70a36148429290e519f51ed602b916886eb495c0df83750f6a032493647b586ea07ac098813703d21b6406481bf016e015c61c8ca101d248ac94092170ef22f1c0cc819b0fc62fd43dc90f10f6a326417b840187b2100a1bac1eb026204dc0f486d9019206fc05b805724f230e4650807101d20e1464f9281178e10040cc819b17ea43c416387b519320bdc1ec837505be31cc0b08221195a0ac43d587a90fc61f9c3bc878f026a16440fd4375826e30e46508c9907b22fd464f871b0e32110c170837506da246a3dac2c700ae490416e8c9b18e60bc4019832300d21cfc3d94401a5022f1c09b8c390db203240df80b70e3207d439b879308020f643ee8c990f6a0b0492082c70646326a940c137187201c436c80c9037e02dc38c819d03ea1cdc3c983d90fba32643ae82c1058e00bc03e473781d201c48ef81808db31c6421186d90702106493c8736a3f702dc38c821d044647ea93cc38924af345405c80b1095e12ec6888d0f2473113c24c51df8f061f9c3c787bf83ee17742e8473788461c6436c8381083203240f58137037e015c38e8c39194201c407483f7193e1cdc0cc81b70302047c0b087850f06280c65687e30fce1de43c781350b1607da39bc137187207ac38e871b0e32214c0cd81f317ea286c0b086068db303240988137037e015c36c8273187201c491587750ef61f943ee874d0ece1cdc05387bf230731cc8b4c03300d11efe06480ab00ae01a4016802f178e0b7c0488c9b05ba470a3a9c02f23bd1cde05c80b70db61b5c3678737237a32dc657869903ce0eb465089bf23de135c653908d0ca509ce0648137037e48e43a98c3d04e630dc91987bf187509ce0648137037e02e405b8057043e23743aa82fd0fae314c3d182728ea706fc91c87530192015c91587750fca1d348b49183179d48e606482ef11b945a602b81bf24561dec3ee87a10eea1f943a680c9017202dc8b488dd00d20bf4001803322de09ce13986350d31477e0ce807ca2df33649198c96a2d306fc06487bf85ea237236cc6d90e3a07ac09b81b90ea7015c0df875324561dd43f2874d0ef61f743d080c9037e02e405b805711ba01a417782f505fa000c019924704e6490431a869919b11d4e0648137037e02dc46e82ef05ea30f49208c3a8db304dc0cc80c9026206fc02b8c3900e203a4915877b0ef21f743f187670f0a06040c186d9194e423465284af19511b6603881bf0db61b3c2d58caf03ce0eb465091ef07f2135c0534137837e02e405b86db0d9e1c6488981df03c2075436c87530f7e45a41d691df194232bc62c927d250232648ec82c5058e0094014819509da0664653807522de10944df8c9b026e49043ee8bc70eba01f28b7d27d23be07d490b879324721f745fa875d23b601f45e351698ea607540f080b9016e486c92b880724f245a2403c71d0e3601cc03a8c5b22b216043018ccd0bc6201a8b4d25724361efc3a981d503c2077c0df805722d232fc62d80c9252e029c3b2928f0fc600048b75297a436316c05c80b70e3a1c6c17f8cd90d3219243018ccd198e178c2c08af8a51f075490d8c5b01924a4a8b4d28f0f7e1d4c0ef81bf00ae4a5c00091dd02660bdc8b4529b80ae43e294cc2f705da337294bd2570ea605dc86c81d503c2077c0df80b9016e015c38e871b0e324a3c94980a705ee0be41578c611a3a1a6432486031a2a344494ac5e30b022812949c057225d4a465e091db17dd4a3e0ea928d81924a2e0668c66a4af486c3df875303aa07840ef81bf00ae34646358cd3019201cc17b928b014e1d843b287e50fc61e343bc9257084a34141468ce8a51707849438d47211a34e428c8d508f7f1d4c36c81d503c2077c0df80b90f7e32bc68c8c6b2436334c682807305ee0a24648912d250e4a266a3908d1a5b13b469c8451095234b2943c0b9016e147c2918d391ad24a163248698a50719c46a347bf8db207540ef81bf017202dc02b87190f7e477c6508c59237a49f49408c9923b20b141638025005206542768199194e01d494187e70eb201f45e392411936109417890fea5071d8c3c780a707fa07d2940c6d924fa46f40ef8ca123be06fc02b807305ee43e293ec02f00622f1c8ed8bf48f7f02e405b87bf24f314a428d852521de456e34c86491a6d1efe0ea81df00ae456c3df87e50e9a49e4019927d2502318293ed2790066456c3df87e50e9a486c0ea805724fa316c940c0c900d149fe17f8cd8a4fb456c3e087e30eca07540df805700ce01cc17b927f014e032444e828d18b949e68ad87c10fc61d940ea81df037e015c93c828924ea31fc62b807305ee49f293cd15b0f821f8c3b2921b03aa077c0df8cbd24f2)))) (q (q (ReplayFast.packedGroup 6 0x344a413c71907b228542048a2b0b5616a43378ca707170e2c3f9c3830d89101e38c840718c11dd63388a108db309cc0eb928c880f31941ec86710b562842139c32704e604dc0df80b700ae1c646078c15185601c420392590db2305c16280290eea30c417e87f30f72032c060925b18311fce05c80b10c6a19142508c208eeb09cc09b8c0f064e30ac05c8719016e1b6460b8c15058249642038071037e015c34c86950c6a1dd43dc82ef067230623dcd11504e11b6613983271856496460a8407026e303c03881bf017202dc02b82f50db230c434c863504e21e8c3eb8769014e1dd60668c248db309cc1938c2b026e303c60f8c230d0b16ac213c671165d100e61886d70d9e1c6415b8a210f52195c3f3908d0ec6308c29180a6864f09cc0f28c15080e04dc607807103ce307417d81db1822032436d86cf075a06fc05c80b700ae1b5c19391ef06ea100c61886990c6a09c43298c250f4642343eb8c230ed2145c0534403880e04dc607807105f603240df805708061e8c3eb8769014e135c28e852721ca308a201c2fb04e218e4617432784e6079460a8407026e303c03881e7183a0bec0ed8c1101921b6c36783ad037e02e405b8057064e09c431a84270d3230646188645184242346118523014e1d843b187e50fce1d5c3d48403182e0f6433882b6884f101c09b8c0f00e230440648c1d037e015c38d8317088647dc9338c310d0a4492203c0b70e32087411182c5182d0c9e02b827303ca079c60e8137181e30540ed8c1101920c9c03882fb0db61b3c1d681bf017202dc38d87a30f361f5c3f287690f5e101c9278443065247dc34d90470d2a30c2203c1e504e604dc6078c1503ce307417d81bf0f461f5c3cf87e30f721d7c2018c1707b21012201c13703ca303c03881db1822032405b871905824904163875317710c9e03882fb037e02e405b87190fe61e8c3cf87d70fc61da43dc80a708060f6460b82c5005213b46118517184909ce36d86cf026209cc19384270eea0fd41c483ad104e231c8c380c122f20fd4098813703d20e2417d80b700ae1c6436c83d9080e09bc10e821f058a491c63b8bcb05be07fc4ca4407837e101a8c3c1bf071249b2527c5230a4e4992463c273064e109c3ba838902621b6c36783f5075a209c17d80570196231c5279179230e35a28bcc38922f2209a8c3c07105f61c648c38cd307b2263a8c3c1bf017202dc38c82c5058200a416384ed21fe148c6a34a4f80ae0bec1c480cb118e209c0388137037e02dc36c8a4f0a52498a527c7192202490c48dc2c70581231e05c80b70d321a5431a869b123609d2413c2fb026e06fc05b91f3080f1e7c3f187b9080d1dd609b8775188209cc630832723f604c405b920b234e109c02b918719e6209c9098d1d118e493c0659266918f02e405b86950d321b5c36787190ca6423468985ab13ca293c19c82c1118e0ab465f5213826e310403891fb026206fc05b805705fa14a4892924f242609c43d187d70ed21f0c05392790182344c5e985ab2482293c3388cbea24b0bf402b80cb014e1d843b287e50fc61ebc3cf832904e219fc5334827826e310403891fb037e02ac05b80570e3207fc21c924f01960bbc9338d1d0a5243fc16382c1197e44941648bd3104e31fa933c2ef017202dc34c86950c6a1a6c138891ba10e0ca23bac0b7026209cc2138327026e02e41ed8c3512361dd417782f505fa317462d8c7122220cf434a4775817202dc02b871918be10c462e80cb0eea31c434c86950c6a1a6c19487b30fc61e7c138910924cd48d61628c5a8eeb19f40ac442784e604c409b80b70eea482c2138c4107b630d2905c1db03ce3182213c0b7026209cc3ba91a708460c9c05c87191236461c21382ef05ea0bf4905924e884f47ec02b923504e21e8c3eb87c324f2344c2908426a4f302e484684ed1a22111c2c08525092948d605c80b70c6a1a6468e92138c72346a213c071037e015c3b480a70196109a8c3d1fb037e015c8c380b9016e1c6417782f505fa3374905ccbf1a3a482c160491b864e09cc09880b9016e1c641ed84190702246c17782f505fa317462d8c712222482e19c86949237015c0df891aa34f34641ed8c6a8eeb0c9c1398131026e06fc36d86cf07ea0bec1c483ad137e1dd43fd9179234e33a406588dca34f0e2438c898f00e20bec05b80570e320f640bd8cd3058a0b04920821d058e2f8c13780c1005e01f490987a2a2f30e2417d81bf00ae076c48dc91b245544c611183d917eb0b1c158491b8ef61f743d0926a8ff7313c0ed8c348eeb0e244df82fb0eea04dc0df80b700ae1fec4dc85c91236029c3b287e30f3e47ca48dc137019a31223bac3f5026204dc2e081e9137e1b640bd8847040227242e189b88db31c644c7432784e604c409b80b9016e1b6c3678719187231641ed81db075a3284657832706ea16ac653908d09da32940148581058a32641ec8a0a86eb1c644df83f714290c9e1398c5903b632bc8de80b702620f6c6508137187201c40df80b900ae1c641ba8cb70d2a1a6c36c8c99058a0b0401482c709da329c2d58a51067a326c06582f1064d1b661398c59016e04c41ed8ca1026e30e438c83d913da02dc098827318b20f6c65082f701720dd465b86950d36076c65791bd03fe1b6464d87518872327a36cc137187201c40df80ab00ae) (q (ReplayFast.packedGroup 6 0x231e3388a2a8d0b0bdc1ec80110026061c26c82b6871b001c09cc4b519d9001e05c80b70e36472c475813704e6486c8aa805701420c9c342813904e6486c050832711d604dc38d8719071a173c0038c3518b6110c1ec89ec8b9f148c2e74007826e09cc90d915501420c9c0df8057014e1d9c3ee87bb027210143b087e50e9a075c475838d000e45a493a4007826e09cc90d9155037e0f6486c82ad000d0e3609b8273243645540df805718e233640ed8d6921de029c3b087e50f5e49741648322827309cc90d80a1064e23ac09b9155037e02e402b911d0272314c638924303ae076c6188d6901d243bc05387630fce1e0c46381868273015c09b827311d6028490d8327223a02e48f581390ce219bc2e7838d230e311a2e7ca4f0a5247a21c6c3d90e322854475813704e6486c8aa81bf00ae029c3b387dd0f7610242e781d7071a0e142a78a0a8b9f486c38c8c5f0512315c17082c911890e3660f8c22870b0e341c286c4827345540df871918b630ec8b681d703b6029c60b8cd30ec61d943b380e90fce1f8c3ee87830ef21f542be91590b0204e41fb8a0a8afb03a42d5866d030e173c1eb85830afa1b128f5d155037e43648f7838123d6316c8b681d703b6305c66980e90496160459785ab22b147ae1ec9064a3d3149c0ed8bc4a31b42346a3511da4364554342d20b18c2310468e8cbf1a32075c60e80e90d0a06fc92880a70eca1f8c3e08d13223a42341c08d112203160412548eb84e602e405b92710d2a02848c688eb084a47f2475d27104e602e405b869501421c6c0f58443231a23ac90d8327026e45540df8057220204dc139921b22aa06fc02b90ff0d02299a475c0b9016e1a548fe831d14ce0c7438c89ed017202dc34a813704e6486c92182ad11d5463638d81eb04e602e405b92710d2a0284221918d14d6486c21291eb197d4636139921b017202dc938869501420c9c38d81eb088629ac2128d1d231a1474291852723d1463609b8273243645540df805721f945c68c68d410a3e35328a1c2c9197d22e63b080a68db310941ec88b8864f4a641788cbe84e709cc65984c7195109ce8b880b9016e1b6434c863504e6075c193813700ae491c6278c6b00e203248a1925f817202dc34c86d70d9e194c6a8908d0a2e351a8a1c1bf014e1d943f1879f016e1c643dc91092285491e8b880b9016e1b6434c863504e6075c09b81bf00ae1c649238c35019245ac92d82c50052087427687b900ea311a92dd1551876496611187b8a2d71484292916aa48f45c405c80b70db21a6431a827303ae06fc02b8071248e48d494587b90a4214949325235816e1c6410e82232469491e0389171017202dc36c86990c6a06fc02b86d70d9e1c640648653090e4234923821d0006088c16291590a4243e2923c7b90a36484e2908d42a3f7029c21290fba1f60ca28b8c0b9016e1b6434a827303c61c648b882fb05de0bd465f904719b945c605c80b70db21a5413981e30e32328417b82f11932326c823c33905811b6613981e30db21d4e3a982fd05fe32823a9ccb705f6347236cc6d904e6075c0f18327026e06fc05b80570e321d4c65b8c5318e234746b490ef00e2029c3b087e50f2e411c66c82c50582087411582c7192e00cc3dc82490cba35b2823c13718a601c40df805721de029c3b187e70f521e0c05c80ab07b2088c15882c721e60614463c5ab1a9a42342768d4108a220062548d308ea71b6413981e3064e04dc3a98caf1a32313c4008cd307b2231c2918527178b45c46a348c79002334c1118137189e01c40df80b900ae029c3b187e70f520adc3389288900304dc6278071037e02e405b80b100ae1c641628029043a13b46a385230f7218d4322849b1a711d4e36c827303ae078c38d87530886231c4009047178a31646508ca7224a326a8d3c42514a12f165e2871b03c6075c22180b70e32087410f91fb058a491c62d8cc9224b10942d58a50978b14a40df805700e2029c3b287e30f3e1c6c0f181d708861ee413786450702469c5e2912518ca16ac1ba51a78c6a02e405b80b10e32344465f82c5005212825e2d125084a2f141ba512580e214a45289125178b16ac67048018e3609cc0f181d7088614a409b81bf016e1c6461c8c41186a30f461d8425058a200410e9124918f1c6c13981e303ae1d4c2218529026e06fc03988c71872310461a8c3d0446109489247538a521b6409b80b90ea6436461c8bc523a2461e84684ed188a11449074bc5826e06fc05c80b70162015c38c82c5248200a410e8bbd00de1ee431a8645093631123a9c5290db209cc0eb81bf00ae01c405387610fca1d3446387530f6a497a3a9c5290db206fc02b8071014e231c82387670fba1f543b087e50e9a1d5c05b8719178a16ac66482c124820b1c3a98bda978b1b6413981d7037e17342f18ccd026e02dc38e9241246606e4442819d0f6a2f128bcccc90b562ca2823c0b9016e1c6426684ed005211441628cc309524562463c5290db206fc02b8071014e1d9c3ee87bb04e6078c36b86cf118e423432b9046a22b1914884504784e6078c0eb8529037e015c03880a70ece1f743dd88c7211a49bc193827303ae1c6c38e860303c614a40df805700e2029c3b387dd0f76231c846871918ee0f645128a1b0bc643943228ca898ef3454617c4af1a21231e0df88270d0a) (ReplayFast.packedGroup 6 0x4a3c05b80b904e60e340a381e722ba079415a8007026e486c8aa81bf0156015c05387630fce1e0c3d487c70ed61b248468bf501d2061c1ec925697eb3074611868509c11b2668883d917e9126694780b7017209cc1c6814703ce45740f2921b080e1b220a3c2732436051c94780b701720e348ae809d05f2001c8838cbc828f4a3c1398007071a4a1c15a8137243645540df8057014e051c883809d24ee477c846813704e6486c8aa81bf00ae029c3b187e70f8e0ad424c84e119f5126605c80b10931477e139921b1979051e3b387dd0faa1d8c3f387c70f521e0c8aa81bf03d2051c0c281830022477c1ec8d111a3a42342708d12a3bf1d9c3ee87d518b6334c2e685e31999051e0df80ab0332051c3b5916d1a223184846819b033a344c5ff8bd30ce2012426f84ef012545b638c906587b228523b5cc711a3a43cc1ec82c7030e003c158414798b649b466985cd03e6051c52844058ed6029a15ac38d000e04dc139921b22aa06fc05c80b700ae0ad40eb81d903b64a2c8ae9289250e029c3b387dd0f764a3c202908d0b9e1cdc1ec87bf1a8e16a4832926508111efe1ec8719118d1cde61585ab1845173e6b485ab21d910161468cf8856b0e3413981bf017202dc20281e703ca0ad48ae87bf22da43c4846928523ce0f648ef87370b9d477e6188523184543c60f281e7071a04dc139921b22aa06fc63191df21e145b690d8cc7250a101a8aed15d05ee0be468892851a39457690d8cbf198e4a1460f47bf856a10140f281e7071a04dc139921b22aa06fc05c80b700ae029c3b187e70f061ea4878908d250a45a43df8181001e03a415b915d18611efe20282b522d21d843f2878d03ce06fc1ec87bf18c145a63b287e30ef21d843f2878d03ce09cc90d8cbf22d2316a878cc21198e3444074922e856b0ad494790f10b9f173c63850f184e6486c1c68407014a05e40bd8199000e04dc8aa80b90162015c0cd819d22da147429190e518062f6c69982df21e23224163803304420ac43d587e30e7a005424cc447093145b687691338a2e356286ec7e30e79101e8ac852319b10ad620281e503ce09cc90d8407056a320e60f9280856b10140f381e5080e05ec0cc838d000e04dc139921b22aa06fc0558057014e1d843b187650fca1f9c3f1878d0f061ea43e387790d922fd48468c8318e2482c63286850ce2137415a84ef00f60b1c04b8bc0990705e40bd819903ca079c1c68007026e09cc90d9155037e015c0cd819d19064974915854f070217442ee81fb21ba44cc3378671070a344a899d1ef24ad43761c08d1d21da47bc339838499072fac5dc82df24c52fd60cc8c63033606746008bd905be43c45fa8c868d9304dc139921b22aa06fc02b80a70eca1f8c3bc87610fca1e341c68007197e456462d8c1722da0b7c929440783320e34003813704e6486c8aa81bf017202dc9428c631842331c688819d05ee2f6416f912d190d10161c6813704e6486c8aa81bf00ae1c649449287080a07a4203809d05f2029c3b087650fca1f8c3c687790d92320c61590dd18d5320e364827324360e349448137080a07a4203809d05f24a1c8aa81bf0b56320c8468c652266308a641c38d026e09cc90d9155037e318c8998c208d9304dc139921b22aa0e3494381bf00ae4a2420281e9080e027417c80a70ec61f9c3d4819902f61b2494b8d388d9305ec0cc813704e6486c8aa8007071a4a1c0df8057251210140f48407013a0be405387650fc61de43b187e70f5216ac364908d18ca066c0ce8c0317b60b7c64190f08d9305e40bd81bf0e3a1c6c38c8c2124ba170c3018a1a880f001c139813703d2441c1c680b9016e4a1467c440584e60e34943921b251204dc8aa81bf00ae078c94583d905ee029c20387630fce1e0c3d4928f0302003c15882b7058e101469c8d69211a4a0a202c13704e6486c8aa81bf00ae029c3b487d70fbe1d9c3ee87bb071a001c05580b70d921b5c38c85ab21da10142118349050e47f434d862f0d12197450f5287817202dc94e92691a724a1c8c6529da50a34e428d8d36880f0664139921b071a4a240f1928b05ee0f6409b9155037e015c05387630ece1f9c3ee87a90f764a3c2038d391ad24a5e635908d033606746a38c0917c619c487882c70569101e94582f707b216ac8768405252e318c8468406a52f1c7438d8719033607cc50d860102aa05245fe528f871a09cc05c80b71a7b4a1469e84c71a6d4a2e6888d19211a16ac6895289a2b216ac6695281997e0be468e4cc38952330a86ec1f521ba48aa93fc4a908a2343a93cc58115dd320e1638c82a4eb02e4055871d0122025c00e804d09da1422641c13704e6486c8aa82b1056a088464b8671190549be0268090a4db316c0cd8bf6a4cf486c93952658cde0e12931cc171772304c8788bf584422fd292ec0570269491e2f18a1aa3fb0a3468451eb8e32285450585ab0b02308a8f4c273243604dc8c3d0d923a2314a270c67109c145a609b8273243630ec0df805722d145b6139921b18b604dc61d81bf00ae1c745e581b9033a43bc669916983ca305c9158737223b0fdc0fa50ef8b56221260fc2f724fd23ae25a8d54871b12d42578d54800f09cc05c80b7000e0e3466e80a1250a33b425a8cde871b09cc90d8007197604dc61e83d9017202dc38c838d19be4234670928519e2))) (q (ReplayFast.packedGroup 6 0x20c90d92672511209e06580c1019a3334672924117bd020e0bf83f50ea61b3c139908d0dae195c93481cd00e2015c38d8719014e1d843f28757104e43c416082c5058e00a427584ef010605ec5158a250cfe28bc35a9241224644fe0178080810713bc1638057014e1d843f287570d9e1b5c32b871b0106448c920808f0d6a44be45288a30cfe227a891cbdf095e2f62878d2732511209e038871919b20b0416282c7005208ac2758c9709de44fc019808117d119be0a68cfa8b531c6451586d70d9e28bc33f83d78c9a28921c5cd4d0dae1b3c38c83d684e705fc2d585a924d2073403880571a86033413982eb014e1d9c3ee87bb0716332433791d71a2519be2d58d431a9a1c6c38c83d9104e0c0c33748278b56209c6a643d78cae2044512438ba4d201c40e68d43019a015c17580a70ed21f5c3ef8d4d0e361c64185921b0602344c65386b519c21a84517868907ae0d1e321863f0d8909ce2d58d43019a05fc6a685a924d20734038800700ae1c641398d2d19920be405387630eca1d9c3f387e30fba1ea43bc879f0f760e2c03190f11a2610841c08346a1e3350c6a6871b0e320f6405e840901be19be35a8ce10d4228ba204cd430e3a1c6c38c8603248e31921c5c2f9000e1c64653838b1a2610841c090f08717329c11182f9039a01c41ec82b7081219bc1c54d2d80ae1c6490d82c5194e0084014821d05fa1ee431a849b102109ce2d58d43019a05fc6a69269039a01c400380570e3214dc243827319920be405387650fc61e7c696928b08420e048788ca7072633ea878c057221d34b62d58d4d1a861c6c1ec86af0e3228bc34e8d4a904f073417c882684e705fc2d58d4d24d2073403880570e32486c1628ca704560bf464480a7006644ba0bfc27302fe42342978d2c8f571cfc3d5417f84e6351c2d6817f00e2015c6a880cd0a2e43c4175831106260c346578d1919a6088c0e580a70ec61d943f387e30f521e7c15b910f0ce60e2a878c2731aa2033400380570e3243c434a869b2246334c8df80a30396457c0e08d1918d6108420e82ab07020e742118ce9195e421e1949087221d46fe34c863504e6351c28b80cd00e2015c2578d39250a32bc17a9258a2471a54003871b0e320b041628021017a0cfc35b50f184e6354429984af1a71439e2188d04868f0e749158736856b032c0608bce84e70ad418991fd056a0c4417580bb0b5216ac0e6817f00e209cc1a3908d09da114487384af09763482873cd371a4f12a4693434780ae350c65380cd0a36088c05387b90ec61d943f387e30f521e7c15b826f0c1e0e2a139c2b5061a16ac13942b5800e1c74873834721ce1a5415a85ab000e1c64689841d24e2436e199843121b5439e0bf82b50b5614cc2978d3323d247aa15ac0070e3a0ad4297834789d213b401190f0856b0ad417b90e70b56073403880570e6e350c066851b014e1d943f1879f068e1a6431a84af1a664a146538389044609da36cc2cb0db1439e03080070e3a0ad417b90e70a5e13a427690f1817a11448df8512a1cf16ac0e6807100ae350c066851b014e1d943f1879f21ce1a6431a84af1a664a148848ca6a1cf16ac1a3cd430a6612bc69942b58b56073403882b523be09ce1399158856b1c64664921b058a04dc10e90f082ff05f40bd817f068e0ad4891831321ce3462891cc2b000e1c648738d19084210741c08423242e31ac8918d04872b1a6c19442b5856a0e5418991fd9a2a12bc9454395872a14bc274871d09da1144289802323f946fe06c91fe872b0ad42d5834702fe05ec00387190e6e344c1898421083a0e04211921718ca448c67d434782fe05f41a390e71a320c4c1ca8d04a1cf01c438c83d919a6486c18691df058a32bc6a3821d04560bec64880331aa2015c06685170f72029c31a87630d321f9c2998739237e34e21a3c71900c20ad4905928b0626001c20e83950b561c748f4852f09d213b405e869508a20d1c8738512a4170ad49058313095e3452905c5ab23d214bc274871d09da1144289806123fb001c38d8695017a036435b51e99a260c4c1ca8cfa856b16ac0be80710e320f6415a928924360c34162821d21e2477e38c9169861a0b14014852f09d943c602b8d331a86329c29980cd0a360bec5fac6990ed718d43dc42b587b209ce2d58719026e14bc2768029095e33340a3c30d058904de2578d42800f04dc00380cd18920ad438c8a15028e076400380cd04e60f6468a427384e6001c0668499a436333215ac2b5000e03348728d43028e16ac00380cd03b63542203cd690b0230c215ac007019a23aa0a3d28d000f09cc09b80b9016e0e340038c45211a4a148f44007871a04dc139921b22aa06fc05c80b700ae0ad400381d703b2076c8ae9287014e1d8c3b387e70fba1e0c3d487c70faa101c9428407211a12640a38bf501d2061c1ec86c9884e344a0a3cc31028e347224cccbf22b2305c6698cd90afa2cba203cc21198e34440a3c0e907b2061a003c2b5071a04dc139921b22aa06fc05c80b700ae1c640a381e703ca4574947800721e2423420384990f061f9c3b1876b014d12660c1818501d20f6460e4407816e02e4139838d03ce457409b921b22aa06fc02b840722d2029a003d28f028e079c15a838d0e32066424c80070d9242343b5d06523cd1b266a091710a3a4392003c1990932) (q (ReplayFast.packedGroup 6 0x1d8c3f287e70eae1e0c3d487c71a42136c00286852263331c0bf82c117b20b1c0404d2185f602bc03884ef09e213cc6908bd902fe01346639131012949de64c817f178d49ce32b92718c8a2ca2936c63b1a35499e5e9817f197d32b660a814f1959499605a86db0d9e49940a08155074949960e580bb00e21c6401280e301d60b140c3818307b249b28e5c0a722ca04d205fc71b0626472a041c083000e02fc2ed526382ee1c640e091b118c20e7421051bf81b2496205fc0bf010614c429a92631a22056400380bb0e3202fc0418531237e498e05f80830a6a12bc68a8159000e02ec38c80bf095e345492bc41d086233fa09bc6a121f902fe0418007026e033405f8d2aa48319c44c54d2b8b82467a2fac5311a6d02fe0418137019203040668bdf0196339492983d9017e001c92085d724b2495c2748c670a0617d4695525980c60c0c05e5241810614b49205257890e4484321cd431ab219c4321525397be05fc666524799b205fc5f451218dae1b3c8905241826e033406080cb0106321c6a18ce517be05fc3df8ccc8c87121c36b86cf0e32190c6544d278a5a13b42288d269a5712cc2548d2a826f020c003913d026d48be2768451004613a418180bd01b241aa8fec31125090d1e21289e6848f1b5c36783070d32437c3294137848e020c003813723fa1efc1a351fd826e020c00391eb9a3a176a8e6c311239a34f61818d3ca3d3015c3b54cc3839601c46614bf580ae2fd268ec5310a6a350209bc2471a3a1efc09b51c5902249628c1c3112395448618391c49a3b020c25780070bb6321e29a8d58848f020c12380072279091e0418007222a47a40418007048e486c93391ea8f2f001c2ed42479a3a020c00391fd2306091c1a3d0df1a65091e04181cb00e20d1c2d68246868f001c86f8ca4848f0bfc02b80a7000e4484003871905820b14163821d0456437c3b287e30f3e1d843f2879705fe015c6438033048e09c4137834d068d460e17f81cb00e2015c0538007245e44843b087e50e9a015c38c82c50456460a917c057000e1c6432285db01760b14905c21d0f7147f6003927323d7437c6634d1d8106445468e51e9a1be45c268ec0071a3a437c6a051df8ec21f943a687b522dd23761c488dca3ab475469985171a6d475628f85191a8545ce17882fb1935457e38d830d2395448e02b8719194a331c1869172a22b001c873c5350bb5330e07483890495318e1118a2f8c8a1ee20bcc71b0e321a8435a8a2e8107020c0bc908d1a7212bc6a84179810605e40668d508fe718dc51046438cae18fe3228a2082ff0c0492041798106351c0bc8d1902fe020c0ac83d7800e1c6418290e7083905e60bf80831ad205e490d87bf19a505e60bf80831ad2148c03881cb00ae0bfc05387630fce1ea4657817919a619c41ec8223056d05e60418caf02fe35a429180710396015c17f80a70b5a05e467481f983f21a7c6b342738df21b120fcc2ff014e1d943f1879f0e3243f416382c3043a1ee413786430c7e1fca0bcc7630fce1ce43b087e50eae020c03880570e320c0492082c1058a2f8c163821d005e44fc03e84d102f20052041c17f04e6020c66183d703f203240668d15224602820fcc08302fe09cc66183d703f202848fe41f982fe49a4041827319860f5c40081f9222a423438e871b0e32318a0fcc071039a0be40bd81f9222b34542d4d10719fd07e61818057014e1d843f2878d211a07e21ebc1cd00e20f6484685a9019a35641eb80cd211a34dc31b8d5487af1b5c367871907ad16a617b85a8a1e31a8c6b645a9a4d2015c05387690fae1f7c846871b0e3243c451585a90cfe1abc51745a98d121a6c2d450f1a11a350468ec4af1ab1330e0bf8273010643c468e80bb09da11448ea8cc32515347684682a707ea0f6418a86cf0dae195c38c8d1d144a28ac33f8331145d347636786d70cae347465b50f1a1e2445406480cb019a345467291238556319a88ac08302fe43c4139908d2246457c9348071039a200417c8057014e1d943f1879f222a0564650515f82b23442891c17f24d201c40e6808321e2200417c8057014e1d943f1879f04e6423438e871b0e32448c8af8c63895e34441558c630c06491a8afc071039a0be402b80a702f6457a8dfcd11083a10c467c5123a24634da8afc7610fca1e340fcc007095e34440fc82ab0bc6318a891c2f9000e015c38c8ca91a2a088c3228421070209da0fcc7191a221074155842303f2318a878c17f04e6020c1ec912321e144be22880d90a25448e38c8a2b0d9e423436b8657144a19fc517871b0d5d43c665b86cf211a1b5c32b908d1a3b350438c8a25104f18ec6b6408382fe001c38c8083104e486c9448cbf061e108420e80a107020e7421182ab182e316c0748581242e05ec5054827810609cc878882701760c2c276927f2515330e2548d0e904f43c40bf8083100209cc0038719104e330c3a982f305fa107464d8431193d330e38c82c5005213ac27782c1058e1b3c84686d70cae49a40e6807100ae029c3b087e50eae44fc8918503248244ba400c09d1a39020e1398083017613b422888012436330c944480184e6020c05d84ed00521c648788301058605fc3678273211a1b5c32b84ed08a213a4400912f8e3a1c6c38c85130d6a023c897817b1456289433f8a2e900320046a04083904e) (ReplayFast.packedGroup 6 0x14cc8774011895e48ac00391231a7a12bc915912307ae020c038805700223444650908d22be0bbc6898cbf014e088c3b191e90fce1a6434887830f8e02b434d90fd058e0b2c1648bd318fe012c04a809109de066426f82ad030900461eb871b0d6e01c402b84af24560bc405387630fce1f1c3c1912301061c64348925707b2061c5098011001e15048f484db0635495e257922b22461a54186922f898e335a891c08300e2015c38c80bb0a6a14cc5fa8ca51a220bec05387610eca1f943f187af0f3e448c31a86930d3643f419482c706ea0b041c0910f198d448e65280572212448a915c3d700e21c6c66e8cdf039614cc8af91fd1976326c8b9822323d21adc34851838e36460a8e6cd130ce22caa8e1c719246e28528aec6a11661456e6748581183134ae8e182f51935109e31a86b70d250f5e00383d724360c0c213851522ba48ac8ad92691a56200429191cc9a5749a404180071a561dd2915d15d0a2a147c29291cd9aa2350c91785d6a2bb145428c851d0a2e111c87685d723fa48bc69950db9ab216a62998d36884f109c1eb85a921b5441e29a8d50a1b7109c68a80830e324194213849907ad1b2638c8d1520ca3332213c3d70606001c21386c90396498c1558d3d8bb62fd2364c6c907ae001c181871908420e741c0841d220e0fd4213921b245620043b5d0db0d291b2621383d7000e12bc364876b1a7a346486f8d109a7b486c04180070bb61dd638c8d3919a635a484683d90eea351a3b5d1fd239a34e2364c07100ae109c1eb8303095e4574053921b010634f43b586c89a7b109c69e83d68ed7109c1eb830300c6001c3b587670fba1f541eb921b01061c6450a85cd07b2178c62d442787ae0c0c90d80070e32109c1fa82ab0842441c9318381073a12bc909809d245701c402b8cbd05f2029c3b287e30ef248ac60d52138a6633e28efc719142946362c081348d9332fc6888801211a1b222bed21b00e21c6450a8b2f0b9a0f642f185df22b215f462d8cd1029e305a877cd1120ca331a5fac1cb039a3462213c42707ae486c65e8cf311d7020c8b64427851a0f5e003842707ae14545fa90ef2242437c47550ef813a49a4293919e97eb145428c85db088d0f5e8778bf5084e001c2ed83d697eb2fd4877c4270e320c14003925697eb2fd42138719060a001c20e843107ae437c67c43d7a2c60aac38e871b0c0643bc1eb5163800e0c1438c841d08620aac62f50ef810635562f18b1c97eb109c00383050e32107421882ab17ea070462f4bf597ea109c04e8719060a001c20e8431193e001c21383050e3210841c0807100ae0bf43228d2c97eb001c21383050e3210742188bf519fd34b68b180a697eb109c2998719060a001c20e8431095e33e22fac2f5221d109e21385f51a292f9e4008ca10dae1b3c24392728beb109c04180070bea14542ed851511d649a46b485270a4646345f348eb8a2a448484692131aa117d647584270f2e020c36b86cf0a6214d464385f524e632a2475c4271952072c0388057084e23ac5fa8753014e020c38c8d551ab241948468487039601c46a890ef22b20c0469650ef80ca001c87780bd06023332877c1770e3a036406f925318ce06e40ce90ee9aab020c00386d70d9e195c5f392711aa92fd60039121060e1a54032927f1952333417d822317e923ae0e58427010601c402b871911d61d4c05387610fca1d3450a83d9199a48cc3da8c8c9aab020c38c906523bd23ae213853311d634da270c63b1aa9109e2708427000e176c2988c2ea2631f9c3e344e1884e001c27085150a32147428b824721d91386213800709c2176a690c3010179138621385310a6a1d4c27084af1949138603881cb00ae029c3b187e70f8e1ea43b087e50eae14b429880bb01061c642578d1d1a66348426f84db0ce200148984427895e111c21384c71a35111e28d85171789109e0e58427095e020c038800700ae1c642708753014e1d9c3ee87d517ce01942238caf142a17341ec85e319323164180876b81be02f2223d08d00e2072c02b80a701061c6422390650ece1f743ea87630fce1f1c0e5808300e24a12223c06500e2072c02b844700261dac24d4be78dae1b3c38c8d410cae2ca450a8b2f102619fc1ec8b31198e0c0493f44e18106001c38c9121060e1a5434c8065211a18d493f84e117ce419464c4be78396020c038800700ae0bec05387630fce1f1c2638d4b09b613cc5f380d90179138627084c7196549fe38c82c1195b0cfc05e44e18026072c038805705f61ee2213c4af010601c402b80bb0a2a32b468c8d11039a42342998d130ea6200405387610ec61f943f387570f8e1384002927f084e32fa93fc71902fe0b045e982c709e60202270c4e109b632fc279817f17a532b628a84af010601c402b8719039649fc3a980a70ec61d9c3f387dd0f8e1f54940908d195a4194942c71d250a173429f84db151645640bf850ea50b351c66984db02fe13cc5f14cad895e015c041927f0a2a01c40e58753014e4a043b187e70f061d9c3ee87d5211a32b43b287e30f3e02d42238013093a18d41384cad839614540388caf194e32dc59785cd0bc6177c2be8cad18b14a0e0268092a50302ec04186d70d9e1c646a08657142a2cbc59483d90cfe331c8238b30a4ff072c28a80bb00e21c6429785331a66329417d80a70ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x32da593c5150176015c6468c99182e01d41c480a722ca2c9a019c0cd0a2a02ec00890d900ae1c646228c53211a4744623923302fe0b0403a8c37177a0b1c053803309e6466c0405115839e30c461191018ce2305a877c3890265421e1998c229a7b31c48ab8be889c333643228c98888f326460b833387122762123c011000e1c7438c830709c20c1c00880070e3a1c6469e90871a7a001c88083332242091c86f844686670c1c8778694848f0c1c69e86950d3218d41238bdf0022001c02b86db0d9e448403290df24fe0ccc04185cd075a444c61c82fb24b544061838695090e4484877c007068a496269ec247002234f42578c49220e444c93c8c249a7b004429a80830a6614545ef830700ae349c03982f7014e1d843f2874d1a7934c636d86cf050a0a341d34c2f85f63262123c3070022001c38e8719048e13866208d15226a065c00f80ed09c214cc617424797be0c1c00880070e3a1c646988247210f312464ad135032e007c07684e1992a02f2123cbdf1a620044003871d0e3212bc12391fd188a44d40cb925901da3252123cbdf1a6244848468065095e0c1c34a84e105ee01cc008800700ae091c05e8083088e037c05387610fca1f3484384c71a95421e34d8bdf00224364269906f098e359c2f18c6e97bf004400380c9018203346338bdf22ae3122698c0110a6a020c299851509c20bdc039800700ae1c6405387610eca1f943f1874d0ef234f42578c49220e444c0cb8d31184934f6008800700ae1c64622819701da46dc6004d3181c64632592c389220113861838011000e1c7438c84e12436333461d9135032e03b45929259192b036406f81bc964b14cc2578d268f830044003871918822c9465f44e1860e001c27091210d2a019493f922f199913863e08307002214bc29a8533192a349c646808305f613823e0c0c1019a494a270c0750a2a004402b80a70eca1f8c3e084af1892441c270911322ea3092693c011000e1c646228b25198d325600880070e3230e45928c98991b00440038719188e3324592d17b032d020e0e781d31856444c62740118022032c0668ce50106004406491629427328440086d70d9e195c68886451649209e65b88271a81020e041801101960304066871919ca3454832925291d7015c84347c7884a27921cac5db1a3100461ca8011000e1f1c69b908d1a8614848cf47c7872a004428f85251a86349c6a845cd86ea29422d4cd37211a350a24ccc9519e10f5e28a915e872b0f5c1ca8159072a173400883d7000e1c64189842109320bb43e3838100e232a41ce9183184a16a488380e9039244023e3c5cd09320bb400383950e320c4c2108381083a108c008807100ae443c3d1879b0fae1f943b487af014e0ca40e6869b220e1a5224cc3950626173400880070e3210841c0841d0846015c666921b22220b1465482c7043a0bbc8a943958022345447584990b9a0f5c1ca921b01061c6c66c86b119ae137e34f8b3089330044509807100ae17341eb839524360c9c05387630fce1ea43c184991a2a00441eb808300e20f640c38185001e039c0cc82b1058e0b2c1648c0517be32348c1804f015e02421cac011142601c402b83950ea6029c3b087630fca1f9c3a6878309be34540088a1300e2020c1ec818700021dd602b806889bf004468a839507ae020c38d84df0eea32da26fc011142601c402b83950ea617341eb80830e36333435a8d5909be029c3b087e50f5e1c6469687b9070208741ba82c3058e0c8a3cbc2c3058e43f21cac011142601c402b83d70f2e4a6405387650fc61e7c3b087e50f5e1f1c2d485cd010632a468a8223221e47a41c0869106ea0e52509c1cb1a291f1e3cb83d72532004403880571952345411181cb09c21ee23cbc5cd00221c646548ccd1a2a0bec18682c50582072c10e82c721dd1dd63588b2f0dae1b3c598867f0d0b193c59445cd80220f5c67240118022146428e8517088e4454876457d87b20e244c3401187ae00440ac80110b9a0f5c38d86b5010645740088083095e0f5c38d86b50b9a1e5c032857d097648e4698457d8b9a0f5c38d80110d6a12bc0418d3d2436320c34281cb0af91a164008d11197e1a8484691cc8afb01c402b80a70ece1f743ea87630fce1f1c3d4878324360f5c38d80110d6a12bc04181770e32284c29887750afa1a12509c7191a82331c35083d9142534f62e683d70e36004435a84af01061e5c2988bf5010612bc00883d70e361ad42e68797211a1d4c05d807100ae1c6469e88011a261a8459590fd0ce20b1c891c2c1197d34f6041801107ae1c6c35a80bb0e3234f416282c1043a0b1c877915d196d43be0388057014e1d943f1879f010643fc137838106e934f60388057014e1d8c3f387c70f521e0c1eb871b00221ad4257808302ee1c648ae8685a1da336492186851426150426d4797a2ba35022e6c3d70e36004435a808319ba33c48e18d3d0f2e33a426f81cb00e2015c17f80a70ed21f5c3ef87670fba1f5404185cd0a8a1a2269ec3d72436326c17f81cb010601c402b871901760b1410e87b909bf2cbc33f8b30802312bc1eb80070e320044189842109be460c1c9921289bf0f5c18d80bf000e1c641898421070201c402b85350a66329469c82ef039a35940539149198d0c6e66f8533017d004625783d701061c64008921b2306) (q (ReplayFast.packedGroup 6 0x29c28a92690bb6351a1bac337005a486c2d48719000e065c0768033056a307c02b807506ea029c28a85210a4644321bac01121b2486c02b87610fca1d341ba8671236e2fda1bac7610fca1d3402b9126805b0e0c19b80330022001c3a9802d22260dd40e7808321be30821bac033066e0e0c3a9802d056a444c68e83370ea600cc1c1802d22261b6c36783ad071a0dd4291913286eb476403a8719000e065c07182b52226015c05387610eca1f943f1874d0ef245242d3837524fa01a21bac07500ae029c3b287e30f3e1d843f287af0eae0b1c00890d9064a43fc33f83750f7209d42698003043e0e240408c1305ba2ee22d3c057183243bc64d438d8e32001c0cb80e3222634f43d0402d8022001c62985a9187a311c6228c3900ea148c01690df010500b6065801121b2015c38c80a70ec21d943f287e30e9a1e7c0168c0f071234b4137867f043a1e5a016c0cb002200b4075873b17d900b6032801100ae1ed40348c37005a00d4115802b089e310a1c1c3370066004486c838d243616a488982b5222a307c2d380070706176a2d3c5a90e32001c0cb80e32226121c8b8801121b2015c2d38075014e1d943f187790eaa202c33884070269202e02b918d19a51d568808c308b4f015c6648c231a8e01cc2c091ca888f338465d867119e10e36008838d01060e0c600438d80660cdc3a9838d0e32001c0cb80e3004a444c15a85a70bb60cdc3a98033071a444c15a8719000e065c01280e30b4e121c8b880571016029c3b287e30ef22c1419b80330ea60e34889880b0e32001c0cb80e30db61b3c1d682b5090e45c4223875523b20b1c593480b8d9e121c36b865700ea35346118d47102216044054b27890e1b3c36b865700ae34c487f864523260fdc696475599c2493c60c915b00ea092a223c38d22260ad438c8007032e009407185a7090e45c402b8beb088e349c03991c48b4f1c6405d82c5164d0e3624386cf0dae195c008871b18a630f461c86450d6a31243508b6a870712bc8a9433780660cdc8c1833718020cdc00385db00660cdc1c182b523fe0c348b98057071a326493e8caf00e646f487c438d80660cdc1c683832226001c15a8719032e007c8ff830d004e45cc2d38a15094231dc111807300ae18d48f491090a421e8c61587d707121d5250ac8dd1841169e46e8c16870745cc0088007188e30e42ed801122be30ec11190d90ce601d461e80cb00ae1c640418c4f22d61ee405391e90eca1a443f1869b0f3e43f488782ad0dee0e0c50a85a70d890e3619b803323060cdc3bd9113180200cc15a9173071a0c345f58d1d994e31de46e8c229803004400385db01050ad600380c90196450415a4beb8896147c03a91730e32001c0cb80e32226015c05387610ec61d943f287e70fc61d3439c87790f3e30045f58b05982a2c1409a4beb8e32001c0cb80ed01c6444c02b8223002a00c45f58389221d300638c8007032e03b45fb873b19311dee00884b518a10e3624391c6866f00cc008800700ae1c6405d85150a6a14cc5ef8083066e065c01280ed058a0c9c1c68d33180201d401890f8864f4a641938cba866f0044123c533189212bc622403380224364123803310020cdc3388d13211a31da19bc0330f820c0465f4033848e001c38e8033066e486c1818c950b5213a4276912f24b10cde0198011000e1c6468e8337211a13b46228027032d0cde68e82470ea600cc00386db0d9e0cdc8898c95075a176c3bd47a180ae30c466c8cb7039e0e2488d91488ef70c0438c8007032e038c889801121b2015c0418d271a7a45646538c2304460e244c78133055a1dec45b87dd065a1e844f0867f04ed34f638c8007032e038c889801121b2015c03a85230ce2326460b838902661dec3ee8767014e03240608c5b22ae2f2a693c01101061c64003819701c6444c02b8cd91ad2452403992690ef61f743b38d27014d0cde00880070e3231142d4806506020b0419b80bc9a3b00cc00385db006600440038d1d09da009c22890e1241d347636782470dae121c32b87530066004486c80070db645c425790e5222632541d68301088e01cc69886711022351c68e8c229a631c64003819701c6444c00880831862101c65b83890496349e06480c11a79325638e8719192916a600891868067004486c80331a4e486c69890db199a19c42d44d31817602d412390e522261c640038197004a34c436b86cf090e19328b1cc17242e316a872c0111891349e008803322a6020c05d8247000e1c643a98d271892444c0cb802501c60b148728bdf164d454e05d801121b2001c38c8c870a5a31246a181970ce200941628ccc9a4f1b3c12386d7090e195c01980111ab231246548d510c8a444c6128d1d8b022c2a223c6cf0dae121c32b84e1088d00ce05d80b5048e004400386d70d9e1c642578d1d0106349c90d8c1f0066444c0cb80251a62454c846864ca2a718d490d8c1f0022020c066851521b2015c9178073014e1da43eb87df22a619c46a5869d0d11454e2638d6c9a4f00442578d1d0106091c3a991529a3b02ec00890d9000e347486f852d1a4e19c46995153819a145405d800700ae1c640199113032e009407182c5164e13348469159194a308403983890fb12c9e28a801121b2015c5938073014e1d943f18779229219c465390ef1845452602b8c3121de) (ReplayFast.packedGroup 6 0x418486f86570c7e2e82008c061060e004406f80bd0022001c157814b17010abe29a8011000e19bc157814b17590abe00882af048d169e329869287b70a641d242af829616ac003871920ca2e6a008c30700c200b400382af1702312461a80dd01a2004405e42af848e0abc1ed9120886303443dc43dba1be0c1c030800707b60e3483043db860e018400391df07b22e6c1c6c0dd01790abe123802d0a6a00441578383066e31ac06891068707350c0688c64866f0f6418dc5ab23bd0abe68a80d118c10aae0038b8301a22ea2123c007171e0a6465e41398dae1b3c663865709c245e2019c0dd23220cac8ca402d805a0bdc17a8ca0805b30bc65f40118a6645f429a851522aa001c0538011006600b409c815997020a6461f41398a2a14cc8be80a70eca1f8c3cf8535017e3284688926d221102fe1c080070b9a418414c8cfb013716ac682402d8a2a14cc8be80a70eca1f8c3cf8307005a47cc61c402d8a2a14cc8be80a70eca1f8c3cf85350db61b3c01683a5221e32846538caf0b561732016c5150a6645f405387650fc61e7c3b187e70f0614d4003802d07b2026c14c826f1715026e0078223030e329c2d58cae80670c1c1a191ed0d2500b60038299173500463b387dd0faa1d8c3f387830a2a32fc6648c3b198e33346698c5b0b56178c2e5857724ca3342003c719000e00b405f8033061e1074210842307020e74008809b055646c4123852d1929026e09c8011805a026c86a8033005a0044050800701360c3c03191350e32107438d84210726111410680bd0a6a0e7405f8c1903a233a2008c09b005a00cc0038719061e10841ce8381083a108c90d82ab192a004412385350139026e0168033000e1c641878421073a486c05f91b122c216a4155877a80670abc04d8033005a0c6c0ac4011817e004486c91a30ce246e218dc02d000e444c38c8313083a10841ed84230702439c123c719000e065c07191350332444c05f8247242e074463542479822071c615409b806602fc04d80a3005a004400380570e3230e461e824722220c2c16282c7083a108410e910a848f004405f809b014600b400387190b5230ec189841d0842108c1c088eb0d36091c34a42b58a6a448205fc02d017e0c6c15a85a701410ad601680bf17be0c6c0038719061e10841ce8381083a108c90d82ab056a44d40cb838d192a0664071852f22c60be404e42b5800e00b415a831b817e0abe0198139805a0cdc0ac40bf97be00b405f80070e320c3c210839d0726486c1c182af0862028486a802d02720c6a218c719055e001c016842100ce0aac90c42af8e3200b4003841d002243642d48c3b05da0abc61e82ab0ed6312461a8c0f0e3a1c6c38c85350a66313c301929518890e0e01680bf000e1c6418784210726107403180570e360e0c89a819701c60e34222820d017a145421880a700e601d46464431805a001c38c830f08420e0402b87650fc61de4099802d000e1c64187842107260044902438d8e32001c0cb80e3226a0664016912b061e10841ce8381083a108c90d806300ae0aac64a9163015e14540399139014e2fbc0189292870700b405f8007056b1c6418784210726004461f40bf805a1b6c36780bf0706444c15a9225249a10c41d44383819603240168011242230d205fc02d000e1b6c3678719017e0bac20e842108460e041c19113226a065c1ed83a9033200940718431058a34ac8b143838e3200b400382eb083a004461c82ef23e230f205fc033005a05641c18515005a00cc05f4383805a0e0c8eb8719000e065c0718025226a0664889802d00ae107421083db058a108c1c0916300e6029c3b087650fca1f8c3c6877903ea04cc60843838066004461e8c4718720e0c28b8c48870700446238075005a001c02b8719014e35943b285a918761f8c189879f0c821082019c02d0022001c36d86cf0e320c1420e84210862480c1d4402d8022001c02b8719006600b462092072226065c15a8025004e038c1c18d13211a13b468880bb0a2a14bc29687c1058a320c68c807303a21e840534383802200b49038c4100660ad48ee90d900ea0e0c650921b197e0c9c3388801071a4a6c0e88d190ef714d48c1438d8a2a147c8fe8d10870701d4008802d240e310438c8007032e03b45ff9135033200cc15a91dd0e761d3c3f387590706070c6308d1522ae2f4c279807e870700cc0168cdd0022310438c8007032e03b45ff82b50e761d343f2876105de01d402b80a70a2a14841ca402d80660044003802d0706486c19385a7071a42342668011000e015c38d87190ef643b44868c4522b2032c0cb8073004e13b427585150a5a13bc0538d370d6a2f143b086a122ba1f9458987cd0b86151a3bdc00700ae1c643cb877b032e0ad401380e309da145429687a1014e01cc0378c1719a62f2c8ab88068f43015c3b287e30ef212bc612918d1aa11e5e889877a8b4f14bc8c14383805a00440038383071b44f40414383806645cc016908d099a00441c1890d188a3294065911314290e0e01680070db61b3c38c877b2226065c1d6802709da12bc2968c25195235441c483758b0226e219bd08d0022001c29784ed004e11448708c4309523112016c01121b20cdc016921b0b52444c88a8337005a486c2d48719000e065c0768033056a307c02b83751806332401880732526))) (q (ReplayFast.packedGroup 6 0x1c64123815987b2490209cc7510b9900ce09c8cd2802300440038158802300cc38d83331002004424390df251634543578d1b0d3a2cc2008c011054e0ccc933923318fe00e4650805b0066479c68980710ea61c6418082c5043a34442258375183a03a40e480150e721f9c3b180a7018e34521bac0071736004438c8301072a0b12199c07100661c64008830105820b1c0bf9233054e1b6c367871b03960ccc24390df06ea0e0c1d6841b0d5e16a46a58ca71a9a350c3d0c69d0f2f18e45b545a98e361abc38e850f0d9216a43cb84e107122cc4654869d19651e5e3d089dd0cfe27822d4ccb70712356492385cf09e6266a1bac00706ea2e921c1c0110666437c0bf871d0db61b3c38d8299074a05140a581bb08822edc05f884686eb001c5da85231716016c1ba4333839601c40198753002205fc38e86db0dae1b3c8b8865707060eb419985c10a1e16a46538c231a9a20446a18bdb071226ec4e9899f018e330c2a7905a8b531c740bf850f24660c0438c82c1058e0b1403881cb0b521b3c36b865722fa087415387970f82201c14c8c9e900f1c742878389184a2ee461084f30c8a2a823e0c17f054e1e8440392770f8232a23d0c7a11375201e3228d3717b21f0627989a28f43274c269899e8f2f01c46188d59248e45bc6a080e90f2d0cce36d86cf00e2072c1c183ad00661b5c32b87a1194e308c6a6881106651e8638c801106020b04019807103961b3c1c186db075a101e20384e10f81101e36786d70cae101c65b8ca5195e32cc2d586371375101e3d089bb136246042038d408f4316ac6b4918113b116a68b8917d0b510e0e367803322e245f438c801106020b14012802105820b1c0bf92330db60e0c2d442b58d9e1b5c32b800717162ed45d0906124e100ce38c801106020b140bf80070e3a1b6c367850f056a14d42998033189e31146208c47170230e46248bbd072a13cc1d68c0f071216044cc403380220ad429985350e3a05fc287871906020b14153800700662e6c6898d1524ce3464688839509e616ac60e858114f90ad638c8301058a008493f8694806701c4019801106021c6416082c7058a05fc919917d056a47542d483950f42329c6118d331a862f6c6a382fb071203a43eac581018e092a3d0c2b50d9e1b6c1d6917d00e205fc38c8301058a087416082c724661b2407487a10b561f0619a85cc8f43354469c8c9117c61e5e225803909e6031c04080150ed743743ad46c98e3a143c39b8c25177219be2798a8a8b53001c1ba8ba4872b009401086db0d9e0e0e14c83a502810dd60038b8b17522e1c5bc82fb007213cc063817da47e0202008c6d70d9e1c640088033230e072c5fa8d13194232fc40090df0ce2195c6888a130c8a05f4510403386ea3104019808286eb2fd4019d0df0569004600380110066461c1ba8383071a1b6c36783ad0e320f641ca8ca718460e244c7439587b2121c36d86cf075a1c641ca85a90cde28443aa8671071232da337c487072a176c270463f8532306a2d4c5310afb45b4270c5ab0e6e0e24657439587b21c644c3898b0b5619c48f58d688707001c1c1838d872a2e6a1c1c6cf00661b5c32b8375230e1b6c00883ad0e320f641c18ca718463534408838913110e0e1ba8033230e1b6c3678011075a00b48aa83d9071a0e0c36786d70cae1c642048cb70ce247bc64f843913cd102638c8389184230c43aa863e871b0f641c1838d08071efc65b438da2fa088c1c48c211822309461887550c8a034420143838d9e1b5c32b871913162624338882686eb00cc8c386db0d9e00441d68cbf1932305c1c48247090e437c157d289137d091e36b86cf198e195c27089d880671b6c3678011075a001c183803318822e0402f80dd048e30e46078389056a31141ba8c4e80670044019838300ca14cc86f8307071a0aba1c1c6db0d9e0eb40169155056a0abc1c18395853233ca1c1c2b522421c641ec838323be1cdc1ca8ca71a66351c1c4858113090e5638c87370b5632bc69c8389130a15ec0b28d5c870714548be91df0e6e0e540748ca71a66351c1c18b24872b14542d58737195e31ac88380e9071203443ec42af8db61b3c1d680070e322e2c5bf8b9b20c215f2019c3070db61b3c1d68007171e32fc6648c99182e017c06e83890066091e29980bc8067305c15a8cc719a616042d589b08023091c0089187055e052c1238011230e16a41ca90df090e0abc06e80610812344c630928b100219c405e9191006622040ce8bd28813437c243918707b219bc3df8409178919be1ec90df090e0374030871918e2173c05e91910066212c0ce8be88b970cbc05e43958b96344c6888be70b560e522e5c6cf0dae195c1ec85cb194e34cc6a686452325190619880bc8b97176c19bc3d90e32231c19b8d688b53004412382af0296091c0088515005a45542d490df22fa172c6538d330706318c6a645cb8d9e004436b9155048e0abc2d490df0cae170401687190b96328468888010c8a19c45098a2102f6464444d45cb87b2172c321919e8b970f648be87bf0a2a02bc65b8c710446034405387630fce1e0c3d482b1058e43cc0c080e7028a30322d4c5a91a26351c1ec84088b531c6c38e86030b5234643df8d688b5316ac364916d18c220042f1867116310abe00386d70d9e1c645c58b9b174a2ed41ec86711422) (q (ReplayFast.packedGroup 6 0x1c5c58b83113a016c21290fe87b71c7438d8c5d19d216ac3018d5519c900ce01980b9016e0f6c34a440798b21b645e343db8e36004435b41398e360044221813880670044019838b000e0e565d2816319f50e2e66483d919c21c6c2218c65084a1c644f643838ece029a1bac6db0d9e33a40ffc5ab066617340a883ac83671c7438c82e5037206cc1ec81ff06ea16ac63586d917c50dd638c89e5117a10941658bc083ff1c6462e8bcf19d206742d5884a836732ec5e58c5b19a6067421285ab10a9026e0038719171e2e4c5c1906107b21f1a019c0110066026c64c83d903660dd429a85d7070607fc1708297193d0e0e64d8c9919521c7438c82e50a1e2f1c27982cb11750dd664c831b87b20c6c65741b3813632641ec801119361c6c38c844318b210944f285ab21ce32ba04dc0110066026c87381b2866f145c53241ff81b6082c8ca41b380b645cc0e581ff066e0f64111831b1aa2145c06d807119d2034c05387630fce1e0c3d482b1058e46540d981991812039c0c0433799a60ad62d58163066507fe38e871905ca143c0ff83d9066e0ad46728d51059616ac45e433785ca1c645e78be30b5622f4511829706671b6c367871b074a10fc2e642b58e3213cc45d89f3059616ac67441ff9796334c66685ab0cdd026e008803322e61c6c221809b21ce061606a805b039601c409c83d904460abc3b187e70f061ea415882c7232a07fc0cc8185030203a439b42af848e33946338d51019e4952123c517014e034c0688c5c83ff035438e918f232904e638d871d0c0632ec62d8cd3199a02fe21285ab0bc6293204dc71b0022110c38e850f0372439c172871d0e361c64301809b07b20e0c2d5884b13e628344f288bd00f607cc5e0409b8e361c743018cbb1796316c6698ccd09e610942f18a34806745cc0e58071000e2e2c5d48b8f1726016c069851707b2088c05387630fce1e0c3d482b1058e0b2c1648b79170e012c01981b301ae2dec04880e703320602019c3d921ce0cca008c0070db61b3c38c8011016e06fc0198c41188e2e0461c807500b60bec04d918718a648cc0bf82c10a4630dc5de82c7007202fc0be80c30ff630d40eb8165075a303c62683890af226e205fc4f31891026e61c82fb00b6311c03a81bf017202dc38c8699189218d428b809b02fe0b145de821d017d026e6238c490a2e02dc05c86990c6a30e40df809b018e03445de8c3503fa04e204dc2fb00b6496a019c033013504e605c80b7080e1a5205fc0c70f7100ce0198007174a0a6467d40338e32004405b80bf058a00a43678139006602e405886d70c9e126a05fc01103fe1b6c36780bf075a04e43a98719048e0f6446386d70d9e193c38d86af0e3232dc6188d6d07122624330898c848f336464c83750c72335a0ffc6db0d9e02fc1d681390066121c0ff82a702fe121c36b86cf0c9e16a20ffc24707b215f40ff42479932305c1c482ae83ff1c644c589870ce2173a05fc01103ca075c09c8033090e1c7438d8247056a0cdc0bf850f03720a6422080bf03fd0cde19b838a856b1b6c36783da848f1c6c38e8603000e41845d68ba91aaa2e0a09cc033002204e46a58d43017202c425c92391a4504e600880b9016e1a5438c9047027107fe2e682b502f6211a09cc6db0d9e091c1d68011016e02e434c86350d2a00cc03881bf005a04e40ed81ff06ea0f641ca8c151952316402c80e90a2e034405387630fce1e0c0c08199080f0ce493a4395800e0e541c4863f16fd0e5605c80b10e3a0e521bac1db00e206fc6668c5b1932305c28b80d100b60e2469641ff8e3a1c6428781b903fe0f6415a8407071232a462c8375178d101e38c8c11184a0dd45dc41ff999a316c64c8bcb182e13cc0ce8389107904e636d86cf048e0eb40198487002202e4058871d03d204e40ff85cd251213841ec8395856a48e428441ff817202dc34a81ff067a49d209cc71d0d92143c1ca83d9056a13841c48138872b333464c8bcb251213cc1c4899a848f004405c80b70d2a1c64823801103ca075c019848700e200b4123838b07b20ccc2038caf04460e52203c1d70e3616ac2e6829908810e5602d81e503ae02dc05c86990c6a06fc92f8c6b086235421c5c71b0e3a180c6668c5b2512355466943838e322f8c6358d5106eb0674279884886671c6c38e8603000e1c648308bad17522e0c2f18a0c856b1c644c5898709a6260a123c01103ca1b6c36783a50532001c830916d171d00ce019809b800e0e32019c6cf002202e489086d70cae1b6c0198ca71a9a20441ba80b92242353440886cf0dae195c38e81d707162ca41ec817b1992227c0bf81b88067004405c91210ea61b3c36b865722e245f403881bf016e1c7436d871901360eb401981db056a091c153923302fe0b0416281b9058e08741998383194a305462c927718e6112c074819d0072030c00a876b00f90e0e1c48c2118222ee432280c30f710cce19991af23020cce38c8989137605ec42142478d9e1b5c32b8719048e0ccc6528c9919660f6433887f2856b1b3c36b86570e3a1c6465b8c311a820e246b6863b131226ec921817b02fe06e442140338db61b3c04d83ad002202e489080b70e320cdc01984070581026e36780110172448436d871b03ae079415a8299074a110404d85cc86eb0eb48434333871210241ec8c16848f) (ReplayFast.packedGroup 6 0x336c68285ab117a0b2463e40bf856e0f6415a80112436001c0d98315017e0a245cb40bf800e2e4c38c8b8705c202fa18ac0070ef641820d9c00717262e9438d8bb50d6a06ca15bc0112436001c5c7829119790ad6008828f000e0a345cb41ff97360a446794137827a03f204dc0cf01862f3a019c53323f900460088033000e2e040b18c3e802300cc61c805b188e01d40088c4122e630f486c871b0e32110c61a81c5084a033c04d8137230e314c29180a70ec21f943d790ff24f60b1c33f920b058504de6208c3921b204dc09cc4d7234d04de03a8139019e071402d91fa813700440198c410e36110c61c9173187a30d40678c4700ea071402d8c4f22d6029c3b087e50f9a10946278c35019e311c86c871d0e36312430185e3149a134c83786a318a100ce0198137013507e610f80d30a2e0bbc02d83370f721d8431a87e50d221a643d7869b061a450c192413799e6001c0b18b9a813700cc0088d130136200466e8ca10dae1b3c38d86b10c9e07fc68d409b99e6337463080cf19420bbc02d800717361c6404d8535052e31fc10f81370d36176c05b86990c6a09c43cd87e50f5e0c9416382c9224505661868698826f14d409b41398a6a1a6c09bc695016e176a04dcc611a3216ac38d871d1a2a180c6aa4033800e026c1ca803300221c6c04d81370d6a076c2e081eb22e6072c03886db0d9e04e40ac81f9056a0e9419982b723de327c67f84d300b6034c35083370ec21f943e6906f0bba17a42eb84ab0a6233e215bd10314d50ad604d8007056a058c5c542b5802200cc04d81370e361ad40ed815903f21b5c367864f22520ad20acc1591a1904e638d86b503b645cc0e580710dae1b3c211843f027207e43279129056e18f465483290f6e1f5c3b48315066d0ade0ed82b596d6437c8c042b1814e1a8487d41f98e361ad436b86cf1936339432787a119d906ce0038719171e2ea41ec867123f104e621181db000e2ed46788cb71ab2036c14b851701a6325c09c82b717d20b1c164919519b208440fc85d6826f00cc00881371a9a338465386d70d9e1c6c18d4137813600cc00882b5026e06cc65786d70d9e1c6c358864f056106ce36b86cf0e3606ca15ac007176a0ad46b4431b8d62193c0ff8d4a83671ac432781b28563359c0ffc69f0f2d06ce2d58b31165e19fc5944159800e058c5da4139992e031416782b6826f33a42d58cf119361b5c36791770d0902fe16488bc813700cc00891730db61b3c38d8443017e026c6538ce118ca016c21280cf026e351c0f283ad03fe308a04dc0bf016e1c6c008844300661b6c3678719013617040f283ad0b9a04e41608185036631646088389132a47bc269815883670b1c36d86cf075a17342d69173039601c40d98425019e47dc26b82b70cda0ac460a838513290ade65b82b180b643fa0d9c6db0d9e0eb42e685ad0e32326c927899523de416c0acc98f0b9a05ec423808f134504e636d86cf075a1c6c22191730e3204e40d98c5918b631c4608838902b106ce2e681cb00e2109406791f709ae1d5402c80a70ece1f743dd81b30ce232640ffc389132906ce0e58cb719b20e2420041398e32111c91b924881371c6c0088443000e026c09c8375172502fe38d8011088600cc8b981cb00e202fc6538ce118ca016c21280cf071604dc6a385db0a2a0ada09bcc65039601c438c9269014e29444f6876102f61f943c681f4817f1c6c0088443006645cc0e58071017e07fc09c81b318b231c42ed805b149e1c6405d82c118ce0b1c0698136836745cc21282b103650c5686f917c836732dc38d86b5036632a2158c0cf084a072c03882b10a46176c15bc05b0e3202ec16082c721fd0ac621281cb00e2176c0fcc05b0e3202ec64382c1058e43da09cc71b0022110c01982b1056e07e409c8cae856f1c6c6388c6b0b561ac426f8c6e83f31c6c2218425056e2944067871b088604e42d6852300b6072c03881f8856f44946b442b1800e2e0c83091a683ff1c6c2219173039601c40038b9319361264678813919d207fc2ed42af80b609c20ffc05b18ba1c6405d8531058a339466f821d01a228ba0c2c719228e0b0209cc6db0d9e07fa05fc71b0022110c0199173039601c418a80bf013604e402f818501aa02f429886b522fa0ac41ec82af066e1d8c3f387a9056e088c20142b78e320adc3388c71084a43c44f442b199b2316c666842503671a845354185802200cc38d8443017e1c7438c82e503720614203801100661c6c22180bf0e3a06e40c2809b0bb6088c02d83d922e6072c038853103661f9c3b18247055f190c69b41b387b201c43d487bf05620b2c5f4418598b62f2c212819d10b104e60038719176a2e3c5c1867107b20d1a04dc0110e36110c09c81b3013645cc0c2831a817f1c642239237145500ce008871900660c3416082c5004208ac17480bf01ae0f5c0088033061a0aba1ebc0bd0a661b5c367871b0d6e169a05fc0330e320c3416082c7002245cc0e58071017e329c6708c6500b6109406783d721fd02fe0088033061a02fc157c0b923fd02fe186871905820b1411582e9043a00841639173039601c400383d7017e14d405e80d508122e4a05fc71b088645cc0e580710e3a0f6c20480d5017a14cc301917d055e32a462c80bf195d0abe03881cb22e60abc3b287e30f3e1c6c21382708813)))) (q (q (ReplayFast.packedGroup 6 0x1cf400a44478e720052218c735002901a6064805700d1109e02d85f4883703a402c914e881316f485941b3838206ca203c6e50e2d100e372907088031b9483943f38dce18ba1bdc6eb06f50df6375837c850b018c14243ed8e320fb21f7c6e90add0506030814087d71b9c31943db8dce18c21ebc6e90ae90eb63748570872b1ba42b6438d8dd215ca1bcc6eb06f10dfe375837e86ef1bac1bb438b8dca1c421c2c6e50e290dd63728712868f1c641f943378e320fba194c71907d50c9e032849c8647019424f431b8df61c3a15bc6eb20fd0ad6031904084ef001c5d54271800e2e82123c007172507fe0038b8a83f3001c5cd4069a46201a20d9c07101ce066c0c041ab81961cea0c2c72d0d6d05fe17880cf084a0c8a0bec065094105e60ed85d882731c8421f40a79e720e24750409b8f7a1f2a041c757005b1f943c04011813633ec008809b19e50046041801103aa44d40d5915700ea05dc36d86cf2226026c1d390d90e3600b421f82b70b9a135c26980a724360c9c60d8059039e04e41458a2318fa2ff45e8803d018a05f209cc02d0136336a053c01102ee1b6c367911301360e9c86c871b005a10fc04181d522ae1c740d9850f03fd020e04d8cf3002200b404d82ab00ea05dc36d86cf22260e9c86c871b087e173426b808324360a2c19380a7064e336c62f81cf00b2033c212914b21fd029e03a91131822306412384250569020e00881770db61b3c889809b074e436438d802d087e173426b80750e3205e40d9917304ee020c09c80b7037e05fc66d818518be451438c80cf084a43fc05389810eca0ab43f18bf70ef202fa0c2c0110e3a476c287417fa226304460c80cf24c104e6889817721b245cc0d981790b9a135c38c819701c6306c0e7813322ca05fa04dc02d0022444c003809b174a344c6708c2305220a5c8b98059194e32241c4821f04de1e8c3eb875f027207548ab913517b6066403780c5059e00e403e4139802200b404d8007174a0a4465382971912087c68991732226308c02c838904de1e6c3f287af0db61b3c1d68ce102ee436438d871908863194067842513020c8c15682c723b2332204dc13905220a5c0b1911302f201d40bb8083240e32846308cdd1a3631fc0e182ef019e087c04d90e1016e02e40f08d1924a21ee431a86390d32200204dc21f05de01d40bb90d901c603b45ff803d01361ee413884d50665026e03a86390c762004688853303f23452041c71b0886444c0bc86db0d9e0eb409c807502ee43648b985cd09ae13642698247039e0ca405b80ab0136317462c8c57071248d493587a30fae1da43a280a7018a4a4407280828137073c8b9911302f2026c8ed831b019e109405390ff0ec20b1c3f291950f1a06640fa409b8136061419b8425144643fa19bcbcf18f632ec166803902f90ca6889817922e6091c38c819701c603b41948c5918ae2fbc1c4821f007a09bc199c015241a1e8a194c719032e03b489a8199039e45cc88981790636033c2129136863705e464d8bfb18f6493c10f911f017d091e8898c111832304c0e280cf084a43fc16382c923b2305a09cc07502ee436488980070e362e6c5c98b7f056e0bc402c81cf088622745c18247084a4764163813921fd0ade03a81d5226a06ac0cc91572226001c5c98b7f14be2de45bd82f100b2073c01b82b700fa1d643f38763066e2ea215bc007058e0b2c8ec8b8e856b486c02e87ff184200cc3aa424780ea444c0038b93113a2dfc5c18059039e10941238b7b01ca0ad40f08bad0a42029c3b087650fca1f8c3c6877903f604cc09a83810b86173215ac00722262dfc02c8075226a06640fa87930fba1d9c05385150a42176c5d64247800e2e3c5c991db16f20b9416588ca82ff01d412380a719ca033c63340bf81ca04ca016c007005a0a341478b96810700f400a402d8022444c00386db0d9e1c641d680bf03aa065c01282b5005a0e3438c81d5032e009415a80df22ae05dc86c911302fe06cc18d80830e3a143c15b431b83aa082489a417f88720a640bf42b58e324872041c719032e038c00f817721b2444c38e8307017a143c28a85350a66020c0ff8cc91846350c5ed8d471a6601cc3ea41ff83fe17320d9c1b318350aae0038b9682ff1734003871d17162e945bf838909a6143c4d140bf800e0e34008817722261b6c36783ad21b21c6c05f829908820ad40bf871d0a1e0aaa13bc2770b990ad600891130db61b3c1d680bf05320ad218ac0ed00550ade67d85cd0eaa134c4d18389193219c465b42b58e36110400891130db61b3c1d6802d19f61734889817902ee436438e807509ae134c65e8c1b039e06cc4d1850f23b6327c88787a30fae1da43be80a7026603945f780d118090aae2e68cfb04ef134c60d81b3134507fe26989a283670e2464f417980b2016c60a40bf82ee4364889800717162e945c18b7f00b60bec03a81c5071202fc5da85230ce22e3c8ec923302fe0b1c5c38b79018600e40be84d3137d02fe03a805b000e1c641838ba90556145c05387650fc61e7c05f8277043a088c1628b8e817f0c1c00386350d3214cc5d8863b174100460038011017e2e041488c3e817f004400381ff0022486c38d82b5056e0f6405f829105160b8467d81b30d6e1dec18a8d0d02f233fa18ac71919da111c6788ce50d3a289a0d9c3d90e32) (q (ReplayFast.packedGroup 6 0x1eb43ae85cd000601f2648c09120ba02520c3c5ab030d2ed61768bb4991b01640e892089913035c0d680908f4b117c371471386060b6c11882be8d0f03dc0a04575839203a40cd8712863f191403a8671044618cc15785750f4a0c7c2708686843308643014c8783721ef40768196990714bc22f84e6841f083c62f4c7f8772110263ec17b0b6131ee03d81a898ef1c643924c738e621c92638c55108fd31be1df837498d71afc3134c678d820dba632c46918c718343114c618d76157a62fc5b90c0531761d990c498b7119c62cc6690c45315e31286b90e0d2eb60ec8bac813b027418986928ab31afc2ac862698a7184c84d4c518cba313e3058622989b0fcc84d8053130d31261ad811906f9311e015904d02260fba622c67f0c1e19d2621c08f05c931060268098987f3cbc79c86711e8530f637d8c20987709541bf4c398e5616841ba4c378b46288a61ac24305a130c637b860f0d8930be1678e2698571bec1c54c2588961d0a611c3cd18431cac1c54c1f8b460dd260ec2170889306e10b8440983311ac2ae4c1789a640fa60ac5bf0a1d304e12e83f29823395c725819d1bf9303e08f81ba981b03fc5fe4c09869a0db2602c0ff0375300e34484d52411134612191b4899f133c2688742980318343124bff8dbe0df25fec599104d2fee269867497ef03fc1b64bf589a619ea5f7c07b1c2d0f7e1a983de97db0a5422243df82f60f7a5f5c599209d2fa62cc8be78a9a157a1eec2ad07b908de11b82390dc52f8e02d821f08612f7e17d81d323152f6e090837e97b32f642ef85e51dfd2f6680785e31df92f4e06c82db01292f460ef83e7031d2f3e0ec80bc83b7037c0ed80bc979714cc1914bc786020b6411582bc978b15342d84bc18cca18a25dec60d0c4d2ee618e842885531a8433882a8976f00bc279807e976b0b2c03e921524412ec632482849707031c350803917052eb618580bc9757111c3a74ba980b2472a5d2c1c90302492c09a47ab8f5648825d0c22324412e6e029802a972f08841669220972718645c7c6ff0dc52e2e05780ad0d292e1e04382e4970713cc16780810c5a0c925c0c1dd01e605024d8c52b13612dfe0ef83e70616105a5bdc3e721412de603d84fe964f0fd41538328964b102c1ae8328960b16fc04781bc94fb0c142104a6b89e2179a532c5a3080d297e10b85b50c0d293e2a5858b0abd293630586c4946b182c3124a2f866a1112513c3c906f1288e1e7840094430f2c50ac11d06f1284e12a8376941b04941e2837893e716d439249ed8b6a0e524f4c0ed031d279e36e909a93cb0c2c20f46978a6a1a5a4d8c45702f9266e3938724931f090c16a44858d82189a23dc47b003a12124c6cd610e4926260268503130f114423e4985a14e1b441f949838dbe0f6a4c0c26306f9243639783430d6123ae2cc8708918f1cb439248bd8dba0fcc84d805308a611f245dc35506f522e623983da913b16242fe48558b1e157a425c2110881212630b802a907b1cbc1a18444904f157c410c6bb0e11204635c8622901704a41c648078c2e18540154801865a32b23ffc6f10e11083e107820101791fee2cf85fc8fe7162438447e782560df23f2c5890fc7047c1f742d3863a0b4a3f0c109034d1f7e23184fc8fbb0d3c1f047d784560afa3eac3c306fd1f4e3768708834b07cc0d247cd8c1a19ea3e5c54d0b651f2618583e723c51f0e02d87c3231244643e3d18b00160aba3e0c4e909da114483547bf806e016406187bf017e2fcc3ab47bf834201f23dec5b90379181602080928bff181439085fe8f7703e41ab818e8f731004203821a845f1b8c117802b0c2a09a23dbc3bd02811ec60e7838902650aa6164822105511ebe2de87248f5306dc2df80948f470c141a447a188b61164371479f80e60bdc3e4479b8b6e1422213c38901ca109c87a8132814f029c7cb47998cda11f23cbc43b0e491e4e2df81b68f070d541bb47818a3615b23bdc06103c602f23bcc77108391d0606087408ee3107c3b5c35d07e11da68a6878f03e91d7e0f3875e8ecf03ac0a0476580a611f23b1c1f700fe46cc3c747618cda12023afc31320ed1d6629883228eab15bc3ad4753904207da3a8c44f0e9314c4841474589ee01fa3a0c02f0ee91cf609a908109351cee1a783dc8e73113c8414737889e11f239ac2ef0c721a7c84482ae8e2f15b489d471586261a5a389c1352496060a388c1e70ba50ace299844f02f90aa617682a905651c3e189841c8db3109c87a841a8d9301f4342c75b0e7e1dd2337c44f090119b622a84530dc5190e189841e8c7f0d341b5463d8e4e41a21d5c0c500720b3c31e43a387461b541d5400980ea002231ec06f0f6118ce02d87b88c63016c696462f818646722fac05120d9173e0e1912c8b9b01cc91445ad85e249ea2d4c719212502fe0e180be8b4f070c92e457d80de44fa2bac2f5235915ce2629084830301c40c0426f80b609ba040c06f01010ace03982b2830701c40c1418780e2061a03ec06f00f9137603a84dc892b017424a427580b609d209ac059026904ce02c813289b701d426d407f80de01fa2b8c54309f112663f184988adf1f8c3b8456d8fca22e2218c7e5086113863de87e089bf1ef43e944d58fae1f7a250c7d70f31127e3ee8792888f1f9c22340158e92005224ec7450029126e3a080148933) (ReplayFast.packedGroup 6 0x12bc25a80a900c6005c7a98f090be606640d08e4713120244149902505b63cac03a851f0a723dd22f9c1c3019200c43a94007819612d42578031000e03943ba874d17e60c946a9902f0a7717cc3924499806e01bc07281c31a2a030c3ad875722ce12642b6826d026512860548023002e11fc04a853b0c3a0b1c3b98249894209223f4c023002e141c3f448dd9fa63efc3388f62864b07442c081348027004c0328d13064a348c009453b8152008c00b809308fa066429d432582ce0c9203ec2cf00f920b60e881328f57344425d84c120311e9e14983f28efb130468f45cf8aae11f2192c013064a01947808065098e3c1229dc55702190c962e783830026131c29d8cc9019200c4192877c870717741c1477d80ca018475a45cf8a76004c66480651f6201840328eb30386039406480311a361dd43a9874f0bba1dbc08685571a6114ee0098cc9019202c4054806500c6018400f8017033206840cd853b1e963acc7208edf038602440c782c707aa173c16f82db1e4a3dcc3da821f05ea1eaa2e7c01f0162063c1ea806100ca3acc0318f4b1f12173c0d588dd0e9a3f7c3d38bd117423dca29dccc90332004c263877d0a751fa62b3847c8efb02c400f81908b9f019400f82ef05f60bd47c38bd11eb514ee0cd80651dc114e617a85ce864b070c3a9401380ca017c6648db5002620b46ce83251bae177402f806500c236240e180e5026a459c3c880b1003e03440fb8199033606446ca432580be01940308d89199236d4009882d1b3a070c072813522ce1e446eb80d1070607dc0cc81a1064a35da1c1c5e319750c96068805f00ca01846c481c301ca04d43be87472102018c6d480a900aa005c04882c70a7236bc19282db0a8a14ec6d887e905de0e0a29cc0d100be01940308d890386039409a91670f221ddc8d480631b5202c400f807305ea088c5d492210a720f540fb818f03363652192c0a9002e0244163806300ca017c6d482db1b620bbc06783249a2b068468a4d4b80e6088c2234d43806e3456061807e905b019402f882d02ce3762416c06500be15cc6eb4785835a05b2009c05f00ca375c00985731bb1160e01b819f021915be2b787848107008c00b85b51a29004e02f80651bae004c66480b5016202a4011801f002e167c2c18d430bde16dc2dc8ddb032211f427280931b2a37246ea8d77007f00fc041458380be019400980611b12168c2c485f31bb6160c384882c9a8f06843b14d4380ca017c5cf82710e491d5601b80c30ea9336e36e838c8ff316ec23987c393ce0e32009c05f00ca375c6da80611b12004c6ec81671b3a336c2f1806300ca017c6d480611b1236d405980b1077a0f3420f87f90712370a009c5790b2216544048816801b18ec17780cf0f861254006801319313506032805f1a8635046e44d4399e6374c2518de89a83375c25c8ddc99e712b467947538ea61dd269ec2cf010134466888ffa9a73059c0de474b8e96151a69bc2ad208534ce334870a9a630f4c2d24d198e162032666c05f1a62333468c8db8999b34c42578ccc9a63017c0328d2b9b6a344e6898fb09a4f07cc2f64d059a0a3ff426490009a0b12fc68244b3895212d425990109a37019402f8d1b0ae6349c6918dd69a4f12c42598de89a37346c6958d229a37019402f908b1bd5332668d8cc91a4d34b612183709a5712d4257902a9a4f3474691c06519f1347625784b5096640aa68dccc900ca017c8458ddd00ca017c8458deb00ca017c84584ab1bd134562db847c9a1b37646e784a71bd533a601180170dd21b9c2404cc9999234546868ce900be05846df4ce980be12b46744d0d9a2a34346644d15999201940b08d151f62346625a8fc69a2b01942578d13898e3eda688c4c720013436032805f02c236d2682c4bb202933ee35e836c99f333e426284c7203933e680a84c920313326032805f1992360c74084c71d05332666484af096a3a1a112c227044a1b12664c05f19923612679c4a71b9933c630983f299db1bac82e4ce982c236e2317c0710c5d19563978c768ca31954368865099cb04342ab85a499c300c43ba475583421d5266fccdf1d8e067c70f4cdf8342066c70a4cdd8d861af42c34cdb80be019465b8dda99b3023c2894cd78a9a1572669ccd31afe35bc0ce8d7c99a7334c6b9819f1b1d334e0d0819b1ae1334612186288eab01fc3aa810c999b019402f8db5095a36fa664c06500be361c2568d82998f0194030805f1b1a12b46c44cc380ca017c6d084ad1b3932fe1a68c309013202465dccb7197532f637e83bb184132ee032805f194a40842638dda994b12bc2568dec904b1bf41da8ca490130f4c4128cb700c201940318fcb1f6a3a9c79f857b070a1bec404863b1fa132de05a80b10bb132ce6598f551e9e18dc7ab4cb39966408431c9022996718ec3229036904b0f4c65d80b1016a17642c48cb3104a123c65b4cbb816a02cc03280630df60e2c32a87270d2932de2f38804996701947da4caf869a152c1394cad81ca2ea2654c263194f260c1bb4ca580c601841aa83a8994301940318c9b8c26194a526c6f5149932661778632992f0b143a2c35d07d9020e06381cd033e16ac3a280830b99325600e8023005241341d64bb58a6605f23d6c0af015a1a622e6c0e7033e060a000c3d9059617340c08001001e2ed22e6c7890f0e))) (q (ReplayFast.packedGroup 6 0x158a2d3c5a702e536c657286791b5f19fc56e4dad8de243226d5c7cd155d36a63e68b6116ae368633f86789b3f08ac1ed4d9d8de2254a6c7c469213136360848a4e97fb04245fe4d8b84560fca6c4cd7b1b0a361e2c787fe9b0b1f345b14855821221526bfcd7f0212228a6bfcb1110aa2dca6becd7b149e042444c4d7b8f9a2c0a6bcc1090b2e157a6b9c0530a2535c60848c089adb1f3456a8beb96c62cf45f589d09ad335945704d678212157a6b2cb7316922fac4ee4d6192f235763e6896e9ab309941ed4d558d7e15726a8c1d50179353619e83829a9711dc2894d47847a0dc26a1c7cd167935063e6867b1586221c360810906d92cd63318b349a7b426c304867a9a6304241b84d2384b20f6a68ec25907d5346e3e68a5c9a3311a45de4d1584b20fca688c33508793416162830d0d6533e6003802a99e7199c6324ce983e633962a285ec834707cc0d14cd98a8a1aaa666c7cd15a933262c88ab0998f152c0414cc3861a1ac265dc10903e6395a65bc10903e63982648c6e70e49321e076812e987304242b14be383aa086a5efc3390d6d24ee49d87cd127d2f662af8bd18d860db25d8c30d0d292e962c48ba50bbe17945ec855b1cc52e965d2900b0bc23bea48cc6f312310f8633d86c10c1a0f8448e4baba09e24625d4c59912fd2e962ad8e850bc2397a18fc2ed063d2e862dc8c8680030bc40004b558e323242463c1e502811e7e0e5879e813f196c04f4013819e004a00bc0c3002d205e2338c509013016c5ef4427839e109a2c1c0e70b05201601c8d3c8fdf016c6a547e9896a33ca259c4b31a09061e0e681868fb703a45d245ad819e16b211ac1e10469028e06c80a28f8f16fc66c47c587a230e22bec311176102fe02c80be818303042be47b58e3206540138193017213b40ef80108f3b0d5c194443183c210c23bfc11d18b91dce02582688edf1afc2d9476d8c1e19ea3b3c11f07191d4e37887048e9f0d741d246c987a641a2349c3d307151a4637d8c228c0b1b7c32945f38dc20ea22e9c35707d9169e3b381748b0b14d438845759f823f543388f648ae711ac5de453b8b6a0fba29cc6670cc219ac5aa44e5895e1eaa245c48b211512861f882d90b5112562458de90ae637aa245cd1d19f109b6017826c886303ec0cb43cb843e0bec13743a181aa18121c3c61b00550e0e39786b4846308c484f426d81821b2211ac52d0bad089e39381ab87960e2a0b3c5b9118d042e03083a1073608d4371845f0055041e0f1841e814b1a4405d869281470b6c937409f8dde1c1a041c34d0d8901f62df81bc8027068403e400780c2017c0038013198e362a009c013000e018425784b51d7501562dd838c802f00dc6a340158f3a0aba003c0131992333468d80070146042c05284ad00c6017c6d68cc90026333468d80070146042c05281671986028c68d83831992004c66680070216029404185a30bba12b42508ce90b12017c68c848f0b0216142bf8015002e015403a853b1bc1015606881c30a32039402a87d9070e326411386c4802f33240098ccd1a36001c051810b014a03440e184ad0a32039402a801700ea06ac3ec81fb071210a200bc05f1bc500560098cc901ca346c2c48ccd000e028c08580a5095a0e0c2d18023002e167c23e8d19091203440e185dd00aa027c17782fd08621dfc3ca80bf03ee09b400a8107020a0f1c3f744318026034427785dd095a146426f86a70a8d0e0e0098cc9199a346c00380a3021602940b38cc31992004c6668d1b000e028c08580a5070620142c08585002633246668d1b000e028c08580a5095a16241c188090e0a205a052c16701ca018c02f80550046005c24a806f006e377c6d58d9f0a3e112c0e181a101860294277847d0aae167c2d0810d09161db45f9843104da02fa052c03700de03940e180c3014a345224ac16701ca018c02f8ddf1b56367c6bc851f0896070c27281350efe1f1424a863b1bd1139602f84a10b02379c65b87e919d214ea085c0b50046139c68d80a3000e33340b38cc901ca004c031805f00aa13bc281853909ca15d46d58d9f038606840618d43014b1d6c8d99167021604d40528489093115d66648037000e346c6668167018e330c0e183831a8d1396003801300be139229cc05f00de13966bc84ad1af5128605980b10fb60042085c777021648f2245c0e50ada1db467241ab8f221e348b3856d0217123409a40a39a82001e0098cc90062346c6668167000e122c06480a302161dd4257806301ca02d4058874d17e60c942e98f508217042c06484b5095e12a401880e500aa40347958775043e1d343a784a117e6140c2d39025091201d4223410b80aa042c25784b505263e32085c1c3019203940d582ef0e9a1cfc5f991510b4e123c24687c6814712bc25a80a31c8e12d425780631ea608f406480310215028e06484b5095e00c4072806300aa13947a980a31e55139606484af016a02c471187b50e9a2fcc19285d91c89042e3ba81a10062039402a874d0e9e2fcc3b780bf02160e1c1b540a380de028a245c4af096a3c22051c21f01461ed42448baa8147087c03780c10f6a1d345f9915117c604d424580a3055d001e25784a902ce02d40588023003e001c2db80830b7217bc0c884e51df6402c76c90030b0216ac2ba40078b3e177425484af096a059c0038f8d201a) (q (ReplayFast.packedGroup 6 0x86c0c880af004e13b2586c5bb0dd21c943968b0d168b13343e68b2b967a2c0c81f8b22963f0aec2dd8473071a03b405ac0b500552c362dd86e90e4a1cb46a04881803200743cbd0e9032105561f381770b761ba438c82a7099a385c0aa8d8b01720644076838d08e6140c3cb876f11011e5e05c819101da0e3423186e90e320f9c595879705d22c3411e8ccd163d2cae1e68d10963f2c7c57e903f166d2c365a28b2b207e2c326c5c5bb09da009c2288191072a0e340ea81610a260b6c21e4cbb8b76219c27680b919760642666c6670c51219e2288866901716ec23a880a997703b455dc5a107dd28ae2cf860092bf16742ca8af292af164c827491d8b3a413a433c5a10729042e15384cd021616fc0478abb10ce32ec0cb81b90416255c4af891d1999257e266895e92af255c51582a7099a247404785bf1b1532ee0128027058a2e8605d84ec9457219c0478a2b174245a4184908d1975391e1048b0490cf02dc05c8866945745a48468b2f1a8224745b9854d061216fc6d586cf0dae195c5154e27861629360ef841c945728ac5ae8b6716220d3c5264d41965e13346a04de181fe48025d0c20b174136c62cc870a92af24744ab4cbb9692166438486ef0ca22d9a55dc10b1b6232ec55d808f0b7e0a9c2668d8b910219ec360876f02ee362a661c6c30b6532ee15d8023099a2cbc65d8b4904162c1408d810f198600aa6d8c2bb142102d622f909a8047008c05a4dab8dca1ca43924da98b162c026c5cbf7037535b60bb87ca9acb0ce41744d6183fa02f2661c4510f8d2aee15d89571423023c3e3846f142202d605a84ec942316fc2378477005625660c6810f0375255e15384cd1ac124ee39686ae87c3118c3e3410b82160a9c26683e1127624743e68abb0ede05ec50f493b854e133448e88818f9a2c8a1f0c10b07c2220445182a7123e28aa440c10b11020f8248fc17b0fb922065088881157a0424900476f8ede19ea1f0c10b07c2247611c82c5017613b441cc45f1ac920d61808cc2847308e46c543e1854e133449d88390f9a0f8448e895702f620d241cc91f12b220e40bd87ca90cf0b1401484ec82ab16dc639410b82aa042c15384cd10ce2b945738ae10cf61ae465bc66b0e0d219e6d4810b196e0a9c2668d6d10ce19ec30486bf0b3636826b6c2a7099a2dcc33d88a70c121afc36081091ad936a64a284cd054e0554085897f12f225f433d86b90b36433a6d0c55d1b13118c84d4d7d83ba03cc0c84d79821219ec30486bf0d8235b61b78561047a118c1ed4d6588a2426a65bc10b054e133465b8d89199932de4bc886715c1325e297869495771f3444c48eb8f9a19ec44b86b911d5257e5638abd207e2ac23b6c6650e15140667d87068217055484682a7021614bc2808729196e350c64b84cd12be2aec3b68db09abb40fc5894c9792f21ca464b4d438c262c5a65bc7290e561c8415384cd196e144c03b8d651aba350c66687cd1af935964bc8ae114ce228c5a48109035307cc0d44cb7899a118c65b8d5d199a1f3444c8d7f164532de4bc8ae108c632da68dc60b0cb2188a65bcb2f1afe228a280c6e502aa1c6426687250b6e140465b8d1d1a351db63b6867b0a9a183c6bc889e9a370a9c6b28ccd1a861f3468d8b611ada22626bfc1090a9a15826b6c1f30b2e33926b2cb2f1a832d2465dd03f16211db63b68b28996f0aec15c8cbd0d220a1419a83cf163210040b284448217055465b872109da11442898087211a2ec4276845f05721174013801d05ba0b6c58b8023017a1b9438c83d3053a0ad4085835d0dfa10541d34cb789da114422f815517621b9438c908d054e133439285b721362c5c6d48979192f2d244518ae11b1a2c4258cc2a305b20a8258bc6fb0c992aee5a68da1168529067be8eeb0bc63e024afc76d12e9055643f8154929b0ce435a485590aa2b2a4a5d03f156d222e2cb858d129121fe297849586721aca245c48b0929215658e8b4f15f22154447487796662db458a848f0b86406a435c95d207e254a433cb2f0a9a35fa0aac33909da114422f909b02aa0b744af415589da387c4338023054e13341748077010e14146f0815503d621ac43b87cd10fe2c5c561487f8f9a21fc55d903f1b5521de570887711162c645a3885515e521de713887690d7252c4a64155899a385c276802308a2009c00e812f10ce387c17485050572021c05e8de1054e05541fa84151ada299c4358d65158d21ae6b290af10d5264e0f985e882ab0aec15c82a7192e07a46b08d6913261f3459e8ad5174a32ec0aa8cb71131264e6a08a41174a1f344c9904f14b5378638c872d1c821c945d68de0962f2c5c4438b3b15e221562a6885490ff1f34713887f207e21d2713c109035121de440903f10ed25364ac8963207e253265dccbb1131219e19c88669483389c520486790ce257a722c54b10a9389e3e68a3c9c3f1c9c35b495f89da114470f494b8f9a255c4af903f1295266e372899a9c3f144c39086b690cf13b4013819103aa0fa40bb845108be117470b8719054e133403b82dd0a0a0f6c70f8e411c4e1f3452e8e45158606944334e458fc21f2c43f4e418e5a180a713c6b70e3e1c9c5338e2710d606945634e278d6605645c98d649c471b1c3924e1f854e358270bc72f067a1ada6f0c6cd07d90e0e29783829bb30c2c1074dd58b32) (ReplayFast.packedGroup 6 0x1414070889d0e5e086484f8109099a243433e91170cea2d8c35f860f0abe3d5c5ab421983320864397909f17d1086639785b70432195472080bb01720e0c366843521460ca40c88025057d2fa6266810917d2302469689d1164635b47754be991de2fa447b489d899a2274864883909da3b7c6d4872d1ba9432644e85050e3213348648f8916c643643729058a1b7090c60050d9899a2caa864c72d0e4e37565a78b331af340fc58a489d8a0a424c08486c31af214bc2768839219222726bcd093021214140cc80e10d86133486c883909da02ec05780b91b521c843968109033235e4153877100320d9404883f10a2605dc23187cb1baa2c7286cd0c90d5d3c061ae83f11ad2064244ec1091e02209c2db889ca1931cb4780450589d213ac05d852f0052009c28282bf121a02e405d81990ee11416275802709d214bc05c80bb212606646a68771054e141435784cd0e4e35e46c24505833213a42978d4d09d6009c05c80bb0ee224ec15384cd1af21c0c15387cd0332141210cc4ed003a16dc3e082190121424e84990c8a1ab1b1c365864ca19f41c419650c9899a43244b791170cfa1abc393897ea19320e42768edf12fd42ce2db85fca14f35b41f8509f907236a42765093899a424c3e69117054e19f484f50a18daa1b7c326509f92ba1f2c35781770e5a0fc41ae8f8c8ee306443b8509392de20e42768da90e5a0cf23b8c771066d0eee1ae8b2508161bf41dd82310749422e2ca8708a11330244e750878cfa1aca83fc42f20fe0b5a424c3eb07e611dc424508586d61b041a5867b0cea0a9c33e908186521acc1fa90caa0ff06841b85077868610fa839c72f21a541c691d86b6a0df001c05e506da48a1ada832c6df0b5141861ae90478dfe0ea2820c23d07e53a1e37f8e86a06f090c69850238e4e3e1a361c37106da1b0c35e85610c421c1a7dfc1eb085d245682789148c830d143204f8d92ce16645d54f89899a3bf27c3c6fd077e0e2a7c0c28123e93dd63348c629ee7090c1b54f65809602627b1c07b0486445c16b867d1eb70c5c3594f578b120c6a7aac2430c7d3d4e2ad8bbc9ea311ac3e684fd059a15ca7a7cda917fa1cb45a447a588ba1e927a5ccf11e571944792c2870d653c1611e8cf09e032ff459e4eff8e421aba77ed1170cfa1aba77dc7270d5d3bae1ae840b07d93b8637f874e906b20d415f4edf8e4e36a2763c34d17a13aee19c82e09d6b16648664eb39812271a743c2810ca53a163968bde9d0708f41f547e186721f82740c1f307e20ca40bb83f5034a10b403b831705c9398e08488929cc31bc45254e4588be31326d4c52f0d5d36362ce90cc9a471c9c5ef4bd1847a0daa475c2a507420ba2449cbd10ac1141644982a711d6141460ccda91675224e5ad8afd1c8a224a475c2a711d62fac59d8d8d160123ae475888697d704244134b878a7e13e242ac54b183114162cc858f15e61f34578432d8a5e1a62070c0e1065a02e4276845f0a091f8612c82e08a0b114469140e1821603842828d7a8ee306443b840e18216008c070872d1c8231dc3f086cd065232ec5c340e1899a038442a8aca974b0d34435c54f0d8921564a58ac081c3042c19687e1017213b42288027003a04bc38c899b099a0cf443580e110a91f860ea81d9066d038638c899b1ad2144c5d280770fc2077c1f8834b01c22faa72fc54b15d503863068e5f0a9a40fc36280e11629397e4df904f16651f866b4833702ee1f82420ca51207e292a3f0c855174a1f843e58841209e220a435c10b10d635a61ae8415065121ae38c899b1ad10cf6266886b12cd0cb6085833d1cbe0cdc1f8835d0c86107c19686b29cbf0644013887f09d90cf638c872f067a0b941c185050e4a13b4366802707e20ca46c5c1df032135ee19c82e4970f20045c383130d692e1e4008b87017932ee297894c968b02bc2764b1f877a0a72586c0b50b76008c04682bb011e1f4c19d904d0ecd1f4e826839507de11441f1c11700550cee2288569005606340dd42b98e0a055637880e18de626e205ac2bb0046023482685bb01c211cc1c68113016903862dd871905760a9c26680e102aa36ac58f85891619055607082a71689038615d80e10b3e2c7a070c0e10b761ba438c87251af61ccc6bd8cbb01c2055415d8023011a16ec37487190e4a0ae419d843716920f8c15d8023011a413438c85bb16e6362c0158113071a118c28182e9047a1f4c5ae4d8b8dd2117c37186ed21a22dc219dd04d0b760fb41b2802b08a2138c1c6815b029205840f4843d067602f26bdc5a119770aec58fc023011a41342dd8395163e0fba5e0c6fd217d038615d8023011a413407047d397822dc2070c08d0e3216ec4cd81550576008c65d8b7301c2056c0a7838d08a200ac1b280fc81c30ae415d8e17011a008c07084ed005602e41b2811307da03f409e841e81c3162415c87190b761ba422f845109c60e340a4815f01c207a41f187d30dc5038605e8801010e0382046c5bb08ea02342894d118172107a666c52f0d6532ee01185bb072a0fbc23a8b1f88a2044c01541558576008c440904d02a92c366c287ff1af505562dd86e90e321c940aa8b1f16190c561ca83ef08a20c5258fc1d5199a06442fd80ed07dd2c360aa8cbb161a16ec37487190e4a1ccc2cf85fe961b220438c8023054e2c7c5864ccd83aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11742288766867b0a3c32843158486363205ac08d010213ac41c84cd16c62aac4878f63114d0236040808d12ca256c266903f12a1023618a833d011e027c04685bb004602d43e3433d862a027c040833d161a1b842a484cd068e284650887cc961b1b842a4809f010213345b1847306760fc40bb83478b662cca19ec5bb161a0cf45b1860d068e3c046c64347869a278a19ec33d06c60d1a586c5bb099a0d741a38b630c1a1f34153890f07e2090c0bb8d8d19862cca4dec6ff0c361b8a1a3c5bb08e60cec1c6851303620fc218ac09f062a16ec0408e45137a2c341a38d7b071a144c07f80771dc126f618a84cd0f9a0a9c4de85510aa6375427649bd98b23d3c2dd84cd071a03fc4de8d791d6526f660489bc98b313343e682a718b23d3e2318bbd1e03090c4874c598b7631641c64efd809203640484e458102027c7228b0d068e35ec2dd838d01fe31643f090889dc3229c5a781a914d9391604f83150102133486c8b21167640fc5804081810213a4297890d010213a42978495010213ac228845d004e00a427480bb013e0afc6ea87678b7a1d9a6eac0b901761dc267dc617213531661ae8f0101da0fc25d0c5bb101600ac228851303620e3232ac3f1211e0fb219ec3150b76008c239883906760cf428984ed06ba022c770433d8b7611cc41c833b0a2613b41f8808b031a41f2040c081013e437419e4081813e19540404b2ba09e274232acf89062b1ba42dd86548103020418a45058a7e179a18ac4eb08a21174274852f013e3bfc67d40819656027c04083151742391430685bb099a445c3e6867d054e141467d846318b114163709080816b02d415d85049b170a3c35948818de22bba18ac09f0b760c545868d7b19f60d1e3708553068e362c1f8431590b213343e682a7222e19f404f85bb004637542c48f4f07ea0d1c19b832911020d8c18a4b2b813e43745954d9f823e1f0a3e9c6ef0fa52e8658685049657027c2668b2b0b7611cc77e87d313cf1bbc3788b0a8fa7279c864433b90722e846cf40b586761f4a040c4cd033202d4306808109d213ac05d80b9004e34f63b882a70cf521062c487048103027c86e809f016a133488b867d092a02023cbc3f5066d02062668d3d10821334306867b054e16ec277819907aa42bc1fa8347010205dc19b43478dc215442a98797068d33ee1ca838d0b1203fc67d4d3d899a295c47b8243210902d604f80b509d213ac69e87fb8b6a1fea69ec199017202ec013877108a2133459582a7099a34f205ac199013e1ba426685bb21ca31dc39680b50fc22caa7fdc4c3097a12c47fd4d7b8a0635ea872c09f0332437426690d91655437e2ca8af0a1bb16ec3fd50d98b7611cc41c851309da02ec05780b91b3e024400c87709b1b0dbc6c68626a1931fcc1ca50a78cd2119c6314d278c2e093c1f94cfb99f61c225cbc7090dde2d0a0d2c61704a20fca082d08d0ca1020688b87cd05f206940d180ff020a0fbc1c6858908c6349c5de80c704862e5c90a8080a13f090c2338bbca1270ef40814e45919619a486d4dd5a096090c41847fb8e5a1fea6c6c46301fe0e3204fc09f15c236346ea8e449f1b1b9438c835d0dfa1b8a6cfcd9f057d3e26274852f12193d6e2a788ce9e9f3d6c2144d8d9c8a3634396909e9b1b027c7228d8d15cd3bf684686131e96426c297846f09d9363604f908d159620e4276852f1e96363456e4eb5907213aa722ceb50e5a3e247224eb5813e2b042668eb49dc302ec05c84e30056107c1b283289d6b252c5654e45813e2b526ecc54f156932fe233862295db153443fc54b15d902162df80848933016c24c4219934632fc550410b8c1a020c457409f813e21fc10c87270dca228c65d810a90ff086404f887f0e5a228c62fc20b18bd21fe04f887f211a376441c84ed0a5e3d2c7224d9f8c2e367a722cb7316923ad45b34dd99b522d72242c48506d536a64bc890916e63e345a4409f813e08646d48dd590723b7c2764da98e4e1b942668b5519763bf444c4cbb8e3241725aac72702150386234855c813f038404f872d197616dc7208b550a5e24ea5aac02309da1f0400e80d716aa322404886cd07e237641f64cbb813e1cb4085cda909d1038604f872d0216253429787c1011e03823bcc0530901042e3968cbb09d1027e04f810b107213b4297890d0ef128460bb82a707e11de641c84ed211a14bc7a580b9017613345088b3316da183c33d82a70f9605dc3bc4a118b36133450887090d721bbc379867b1baa2762508d0cd1651042e04f810b1c8a13aa3c4c4650d87165c66b410b81c22844085808f04a20b9a081c2811dc1027e43f8219099a3d3c849809f16c6243c6c28243054e18fc3e589e302ee1daa04fc54d0d360f5485391170f9a1b0c17c81030b5e1f2c29481cd03021e2426a809f0d11429e59e85990e121ae437987cb0cf627440bb82a70ed5424e58e8b33164623bc7c6c5991eaf090c8254f4f92de25744bf87cd1f1a3756153835d214d1de63bc90a290ff375443f84e89bab038408585049adb163c57c4c438b862c0a282c3391885086610c8505107213b42978efb12f23d3c5b94be9817600a415f4505843214144bc810916ba34b4484450583320384275845f189a066407082190a0922760cf84fc8a0b2cbc5ae8979154a1534084838388d6158210cd0930332) (q (ReplayFast.packedGroup 6 0x5dc0d8849b16921f6c410ca9122022c723edcab914e241542a78aac8937039c38c85bf1336126c5a68d4b0b7e05dc52b881b11ee2c7418e85230f9613343ed48199942314a3fdc589217d1f6e28783f300ee1fea3e1d0891d651bbe4888957126918466a6836c844b119484c40e781ce08944ad81b1126e361c4a342258362039c1128943210224c44b2854d12ee3e0482d422581ce06c411289450b3218441ae8baa8c2306c484080e7220e2512112c1b11272361c4a440e7a102039c1128b32871f09ec329422596e62d3c6bc8aaa81cf039c112838f0b3220842cc855d08c61c2435e86ef1652184c3e1438f83622b02112c1b11572361c57440e7a10218440738599044a413c1c789dd09a640fc4dc438f8b32413c4d142258b3208941ae854d19ae118c6a18177244e4154588422586ba166466b84631a8605dc9138a8681cf2d24887899d0a9a4154038819907aa44342c787db103227241a686f3071e0dac1b68225007a039a886d04f139126764ce910d209d443e1ae8b490a9a2a4482a8177125d44362c78a7e92970f340ba46118c22126c0d88ae109a6252a885d227156118460d88a7a893706c456540e7a0b61b1482a81cd0c22039c24d510996661e2455550f1a1e22d3a24dc1810f0e126a883d10719ae05dc2318d43a1ca350a883c7cb1266134c4bc5103a1ca16a432a801b005211f41ed40d7836e06ec06b8094920b198c48251018a9a415287dc01b005211f287cc047053d1dbe269876ea1ef19ac57250f38e121aec2ae4b8f8dce184c5c750f1963a42142cd8cd6a1df097c1f5508588ca2a42291c6170c2a3aca18fcfbd1f9e148c18f4ca188de3282116d0e521360fcc237822d1d653286650908507e543b62ce8ac49a9716fc0458d4aa1d3165c4e350e58dbe185c32a50dd87da0cdc1b18ee0a1b343644b28597128543662ce859b127136362cd89a4925736342cb859d12553c368158f0d0bc640c25acc0250aaa2d6285acdd50651363685a859b1b19432611c8ee19dc23aca85acaad0b2a2b22845d0830ca142261278848a103008c0039080a10b093c759508188ee11bc6938eb29b1b163457b431f9f963f3c7528fb31e7a3dfc7b08fbd03a20c7a04fc09f0a1124ae2c88ab48fe31bcc37789d88047008c30a909a804716fc28485bf0a26022c0118cfb1d6506c649590bb0fe211cc38c85bd1256266c0d8896712fa3d3c2a285bd023e168483f85eb03d606f48cc80d51b1a05d41e08b8092571fc423c847112560d5c095837d04a6001c759492b8fe211cc0d88967125605dc83fc5bd023e10248cc81ba925f195411c83f0925741947a78505125624a42a7892ea0cb16742c889509f13183c33f86769f03170c4a84f638ca6193413f86949e9f25742e189529dc302cc15f492f925e3b844954f0183b206da770d22720aa24a23f8c1b10b7a426c36e86170c2a0e3408b812902561fc40154edf9baa0fb2759cdd50056063432a4dd586c60d940154d8d840e06f406a816c8fd71bc437989b2821b04343f581f696b31b9c38c83630c2e1b8a0d8c1b10b7a3754231847316b22a2c29f8aef09fe164403b8d8d0bd92d665ac8edf08c616447594edf8b222c425acc46316b23914759cb8708e62a1a5acc473154a14fc5ac47678b7a1d9a722c5bd0b86489c2f48177216935e62698d789bab16f46cf4b8789a62e1a5accb590bcd36360f5811f0379361637f82810c26193a6bdc58907ad06c62de871916922c740d8846308e62a4426984f90a822d344cd87d3969e2be419dc6f1211506c65a48b1d067616f438c87d3169e2be42a7899b169a06c454884d30b6631140bb8b430c260f6c11e85a906960daa6aec6ff1f01350e2d483da8fa716f462987d316851f0e5e883da836316f42888d4103621f0a6a0d09b20ca0faa65bc0ff1a8d2c96329864f0baf14cc841433b867614b411a85d7016e079c851433b86d20cea586c6e719750cee592908d1a820204266833b161a13a42978cb6867702046a08b25067613346a1903f1666255c4df4d438b7a2c34275845d08a20e3407f8c0913711e5e153879686774234266833b011a104c64b8cb79a862fa46228b29207e2c2a5f4cd5d16610cee19d85bd1af52c960408d411b0a0cec2668b250d222d346228b42964b2d3c5a689c90de632da19dcb25067613a45f484ea961b0b6436e8b0c867711cc19d8b249b0b13345a68c45211a16f46bd8b430c261bec6a186530a5e0c4434a4d7b8dce1c643998724811b1bf41ae832904620232602c47318a51d9e2d0876686df0c7483f42d586de0b5403b8c049a9b03fc69ec1eb036d330e2ad870a8d530c743544c678c260f6a62cc5a116e52e86167837096b3170c5884b558cd619a45ac4b0d8b7611cc1c680230dbe185c22f865509da03b405c8ba1032127162c4870a90cf1bc438347fb847a0b5a040c09f0ff602023b8cf55138902060408d408ecf047c1eb474f8b42288a1a3c53f16f10b66239909a816b1a643594081813e02045aa85bb1dbe13b422e8866811b0f043a74081813e1fec040897f011a13ac228845d013e1d9c04684e90a5e02d46a684eb004e02e405d8081099a1dc41538d85011a13a429780b51a9a02e4275802701761dc4228845f08ba027c26683db047a0b6435a8721071a03fc6338d3c816b023404f80b509d6) (ReplayFast.packedGroup 6 0x1f20d9cf5513490236011808d07760f4485d83d50332108c5818b2316ba25bc4e8854f0b860d346188b57244e1bec0d987c515a90f462b8808d07a216f426b43d18776108c0cc871907aa0f4412085b10c1a161c3088c450a9a19cc0d9905b150d19ce2e185ab11ce3d4454343d1884606641e885b1965e2c4457092270b8606ca1e8c72b0846066430685b10b0e0f441048445062e18442a68bc520b605dc0d988e7150e090c2df89108367162c52785e90bce06cc0e080d10ed1184655b87fb135d09ce1a682728b6318342c385c3156e33cc589458795de26fc6578ac08ae3023485d895312f225747a7854f20b624cc91385bf0412222c285c177036d135e3e286d3100510b62e18586848316fc4cd408d804602341208b2315362d7460b8b028483023412090bb085a142c26b857112f22dc412187270c7e3e1c4ee457189a640fc84f89528a171b944998a87154a233412192270c7e2ef40bb89a308c60d7437e87670fb510b685d808d165e23bc4ae909f1515102607f823d06f9090604690bb0812090421688cd09af242460b88e6885b0c7421684d712f22c44121922705a218fc0bb82a70ed6277226bc4d3207e15c47a884630ece2ada216c933150e090c913903b0c7e05dc153876b1345090685d824111dd102651c8a4b14a2305c53342d5899a0c7416b8077177a118c285424185aa2572046c241004602340bb8b03244e2c8a169c4630c4d090604681770e3216fc4cd840905a60902204c8e7244e23ba169d0bb05a62574913895285a70b5491382d316210b5659782d38cce436a120cb31244e2c4a046c2d5004642ec38c85bf133613bc3728a5d12de2d845ae88fd103e2c0c591831d0b86153c2d885af09ae09044e8835d0dfa02343ed83f5023e34f42164241863a1be4041863f177210bc339824107fa18bc16942d5a1761c642df899b0f2e10241fa808d07da0cdc1a582a70c22090c16a4803823e2aea308c8b711ce23bc2a786f90106183448444098e3216fc4cd86e50c220d7437e83c1011a0fc42d487db082608c408f840906920ea40db814b053518464018925069a1844215492593c222dc18e8243085a07ac488c2d700ee06e2401c99514a2292c4018a6691571834362479792fa24944558953063a222c0dd81b700ee07ac16987970859222e07f811f149e2512412c5e31f31208630686769033162c84b48138cba28d2401c60d0ff70d342a782728fb71c6432a83f1004a1f6a3fbc7a102f91f6e0148555046d1e762358cd68f1311ac63145238b52148a361c54b15d11aa62d4811d06f9148e606837c89370d5c116c3c7142906be29684e881cf09741ed4023804606bc073800706ae24bc0c6849b0a46426c1f9846f20bd086626681b188c614220d7c1b1035e2b2c0d7802321e106be0d8802301ce06bc573859d209e1dfc4d741af8046039c0d78b330b3a413c3bf89be835f008c07383570936165c3c488030a46362466b4023835e08b410c8d4b004611bc3548967045a08646a5802308de1aa40d781b1128a08b410c8d4b004611bc3548463035e1b0c4ae46a9a1920d5c3ce83f103be06343ed82b710920ed401086a88fb7094c3ed905e843308640d790bb126508660d781b1217608623edc8250d5300ac77080b3083e1e7224dc12704ce0df210cc21912cd08b60d781b10e562c3485d822d125a24e44aa84651116335a116c933043308643c48944843324dc2329099128d06be10c81b106d2039c116849b035e1cac58687db02ee1aa23edcab922162af20d7c1b106d2039c116872b161a1aa41b480e7045a1c643ed899b035e0f3c41e47db82ee06c41b480e7045a1cac58682190f861a4455647c3a2022f4210cc1b106d2039c116872b161a2a943958b0d0d2232f453d8a8b0a9a0862354d0e51042440a2a1c04d037508b624d8b59122208b430988190fb6150c4ab89be8a87184c2a186a909a615c481f846307b608f431f89b88d53255c4d145439552134c5f4422d92222d6424d80e7036208b43548aad0a8615343e18aa113b244040bb90e512ad1f0e3fb834d0f851fde61887c393c229c44d146a9836225240bb8c450a872a2c5988b2911de29442a1867f0d5108b6488849b0ff606c46a5822d0046118c409846f031a062c3e186df1baa0fcc76387f68f87352c8648329083e02cc3e148138d862b7452288db133a2b923fdc91116b2039c01184631a9606c43fd8ac11026148c65047fb92ca335c37e87fa92cb2b74572866112c9328637e909b1f1a118c2a487fb0ab9244607381b10e32266c39385bf12221bec6298cf10716014c309847d089e0a2432949118e32039c4cd85bf16b2126c0d89023122205dc6228b29158226fc577860f0dee331a622d227150e440455b4bd188ca42645774b5996b2126a3edc0e70df61f6a40cc0e70df61f6c3098f8d036222f23edc6131a962062116cd41045a11bc3ed499d8cc226725acc91102ee2cbc9138b1095731e245974aad94f62b0456e8ae514e3134c622496592ca236a4f2c3f113ca0fb24cec5452089259656e8a4515ca19fc353c31d0d4d126e24d90e512ae27241ae892e92af410431f494986ba1bf432a802916b12446872892f10430fcc1a58bd08fb702c4059841f21b908b66a084770459126e07381b102ee126c3958b0d16921f6c0bb88208937))) (q (ReplayFast.packedGroup 6 0x352c0114b0d9baa2c3243bc7f110ed263e5d2898e961b16f48268b0d005536ae07881ba9b531b7c3688a349b1b1ab47a54a41948229b2607c1d903692f1e5e38d0497a31cb410581670f7a06e4607810f17a202e4274c4e900213626015818d1dbd35e60cb80b1005510c608f820b0b3e18040da843107dd35860ec89e497270d545c94d4d86960de2496c59b1259091e8e082469a971c640b34d438cc625d26a0c48f162934f616484289a7311c42a8838c985f3d646178f12999b3d847bf82cb1c651eb63d686b2998f079c1f64caf831a04540dd4839907233342764ca186020b02607c725243e06e2273c83909cd26ae4d58c0e98ff1eb43584c4580a6426a4aac01902362552607cae719ae2cca606c35706f12fa615682d097a3077c0cb4bb588a200aa5d4cae722122d3a09ac0e5026926ae4d58aaa974b16746c6449b8156126a5b4c3130d312ab6556890e948328c41fb89e2904b3c2c7f884251f1d02d65208425104902ce83e802b016602d25accbb50d6521fe04f887f157d21de2e88876961b277408b8ae9831a03f40a781b6957b1bfc53386e2814f278c5b98aab1666134c0534abb889e29c255cc3a9156303dc3714aad96e60ab45184aa9a04232948174aa5895a131c6da4a8b87e61b7c1bb4905920a243a53dc115005529c61ac835b00551fc63f8870894cf0d7c533494980c602cc4a4494791ea165c46c430d861a1a6405c907d027a251a186c0b306260c340154a6786c200aa1eccf771fe60f647734a3b8a6a1aca29bca3b0ba214da51ac3a5146a0ea251dc02b017a07f40c481b6946b078c20e4a1198920df41ac802a93c32a442698b1c8d87157466b86c2861b04f41d14239861a08e416249dd8b7a4134015811707dd26f60de81bb03fa065a43bc877169d26ae2328ae6934b28c43ee897e933b023c60a426d9b7609b47194995823a0dfa4c7d0e9135925de53690cd14c5259629f8aa881df03bc07886e292c716f469c83ee92af081c6b04955832e06d249cc53f1271252603080b1128f10741d1493f93ce1c1a49cc4650b2e402249bc92f16e5239e46d858f11cd24d64338ab6926741d43e084e320f524be2cd8595156124b62ca8a3a924b16e439890a4920f1c2437989e08cb7196c332897091e71a843a548ed815a02ac20f48e98a12025246bc20b0c0d233e2278326916b19745b448b3852e05b242ad04f137d164e01187310422164a3f2c3c310791f6e3788a868ee30c1420f45878b0e1c123b6c5b106ed1bbe485824312f51aa658788551545164e2058c7e8a47152c070449b815e176a1ddc0230b721c646d542d58c1a020a10cc54d1eb5027e2a68dd8811b08f46004023813e008c0468b3c8367183c33b408d811a027c011810b9b5a2c0a046c023013e02345b1409f8432027c1ab810b12c623cc1ae87708217027c370810b0b7a1f941dd86a88217164c291849b0432027c1ae81b311a222bc47486f30a9a042a0d9c2d50365164e24d860d0432027c1ae83570696244c49c86f3239e2552291c49b0777086404f835d2219086604f86e10a4616f43f2809f04320eec2c9835d06960dac12188b28b270eec10c808d120e148c2de809f0dc21db21ddc219013e0d5c04683bb12ed148e10c809f06ba0d5c24d85230b3224fc4d58f5511ad148e04f835d0936086420443bb86ba0eea18ac46309f1086637785230b7a1aa4306809f06ba0d2c37083150432164c47346ef8d52027c1ae8357011a41945d545238a461aa404f835d06963dcc3ed82188a471aa404f835d06ae023446785230ddd1aa604686a90c1a027c1ae8925116a239437c8ba511d92496354849b0b7a183404f834b0dc20c52354c09f06ae1aa248bc6dd0aa22c9204fc917013e2be437886690e0d0e1e30c8386922f023404f8b4e871f186c1c74911937a00aa308c46d0719027e308859d013d22ce82788b29213137c3ca409f813e18447ab87ff11cd1e762859226813f027c116808d20c9027e3ce822d013e39144a948fd8e5e41da467c593175224d2445c3f51ab91f6e2c98599119d1e7630887979b5a2bba3b6c24305a70dc41b580ff0d820b4c1c64611811a1844116897f09361db40bb808d244e2c523b6c5bd07e2243c153898f00ee303a354c08d12fd18460468b328b63093412d802a8433413c45b409f893602343548599043236a4308854d0b62335c3ce8463126616fc04f876d12f9027e04f85090b8213342d7461191de18444ae45239756413c30888b684331aa43bf85990432102682789dc8433166429181770812413c4df89a319ae1f2c2df82188ed70c4c18786508d53236c35489450486412c3b4c593156d1aa656086a902ee489c55b449b811a008c24d8b628d730f3441e449b811a243c0468b73011a1ae424d897f0486346235cc08d15cd19ce3ff89b48c23090c6968f53209516c62cc904b19ae188438545878d721892204c46b0ae610242b1457184b60df22adc0d30d42135e17990fc87a30a9c33e86768777413c48b42d584862ef42ad8370811b0b54046802316790b560468b49011a0b541dd83d085ab023416a857106ba2c7457c8a910a9e134c26b4571811a0f4685d83d085ab023485d85bf07a20d7438c899b14ae2c7447b8af905aa153c26bca110b650f4647b89c91eaa259a16ac967169a090c16a407d8116) (q (ReplayFast.packedGroup 6 0x14c0158471188d0bd62cf860685630bcc158401585ea0052686c029004e0d9c33647ef80e60bb416490fe8d1714a434540158fde0052666c12506fd313610486b8988f014c1344c1f8d1a193a60ac3c9182709745454bd18dbe0fca5d4c3c717512f1e538802b02220de25d5c27f0841161e33285869753097469385d507e60dec22a8051022200aa5c9c6eb17251046101841108792e86135829c961b0d0c39791e0875f0ebc8624a5f875e1e0a51ac053176903ce0308edf01e600aa4d5c6450c723eda4a4c06100be25224d2cf3d07123e6a4bbc3f90851258e1de83a28fc716f43f149498412047c0b548b382f6489a43bc4a9201905ce1e6817290731b7c36883a88797336c1ed4333843e0ccc1e54013806e004a401c5bd1005201606288048fb31bf439483c1183d133e03a84ce8f3f01643ec47858e62297a09ac1c302691c0602290bc8c572e8421744b394e22882213c25919e10d16028847c865b05041ad8378863f167c29d41db860e076a186d06d0d5d06263098c12827702dc05c8694803f007c059c25d078e2a2a00fc01f0166023c12c8d648167007c2df80b30312001c09d41898e5a41c43578c53065a142209dc01f0b7e02cc0538d2708de00ac39686b7068a41c4357820b021e390483c8535031204ec380869919e2184c1438b24829b12cc68640b3803e16fc05984731b3d02ce00380b32136185436f86dd1a4e007c053802b021e24ac18680fd027a426c30a8c5302990c3608785bf0a260fac07981ad0b4a22ca059c92b016508e609e83a88167007c059862b08de212408786130dbe1b7411c80fd027a053211cc01f016618ac23788490c261b4436f802320e603cc0a683bd07520e9c13e8a4c829b169419388768167007c0538d2708de00ac08783f300460b0c83985bf0b4a24ac2e880b3029a0ef409e856502e20c9c1458295061a0c7a0a6c5d1021e038c2df8199083208e40db8427029a052c6dd8f9b1ec23f2c7de8ed51f86015c06685210f3d109e20c878502e23e6c7b08ea51ce60a2c2138f3c8f0b0a4c14b86b30bae122a380c6d30daa03f211cc10f01e608e40b781ad182908e614b8785182902ce0878989107206ec14a829301e605c2053c47721dd007e69386e7014e096419c87e119e20fac1f982e90dae1b7c3688615009a1e64059801f161a08e435946ed8c26159637f8281164914de06a809489cf1854238909a866305940de42bd962a1634573426d818a0002117c3eb07e6185423e40a7845e09b46298471020a349c05382ab800e2772053cdd9045e0af434684e70d1e314c13685690aca16240538e4508e2041469386130b7a1b9c06b8177149a00446bc80f905561b8a15ec0a70d6508be69386e704da16f405380070d6e1c6c082904d057a0fac84d838d0dbe1b4408b822e857b09b4003810508e22774053826d08e2376437385bd0d6e1c6c08282bd0b1215942b480d7037a05dc0b2896305460a94031862b13560aae376870912ed041623c90ee814f0cc4678829505260aac143824f18a609b423c84710c2637641a185bd0dce1c943568d8d0c9e422c08280650dda1bfc83e89dd022e162406b80f30e12106405344318c2e093c13c835f04750cc61a28dd906860cc43808949233209b42de84310a6d25261f5909b050e0a4c6d445378e023764136811f08f211c46508331068a0d0c1de83271292299c29b8617049e09e411d45378b7a11e48cc81bd08e21b9c623816505563ad439286ad0a6d10c639684308e0309b42de8d9f0dce09b44d2825f049e0a5414982ab000e11c43158701135741fc015904d2151269619883f30c2e0a1436e834507d6466413685bd023e0fbc4b181bd02ca0a8215ec7ad012909b613689a51bb21adc37388bd19f643bc1f5909b0c2a0af436b8e450da21b7c1de89491356043c01549ab877a252439080d7045e04f40c483a9074e09f420e42bd847a061415e48b3916605ba4d2c26d07d60a4c14383310686426c36886df1bb228d413690ef068a02541f58293052a0cc484d8615047a33ec62982bd0e5a2694087907d0d321aba15ecba90579269610581b5120b2e040b5426d84da1cb448286b692ef2ab44d249059bb209b41a291990b721b9c5e842bd9356412c5d5426d857a255413687ad057a25541368dd9233225dc1278bc7077a24ac2d28ccd120a3f324bbc6b70e361b9c1f986df0da21e6402383bd054909b615e8dd9068a4664650826c92ab33c430982811c66097c39b426d92aa066437383f30dae1b7c3688799008e09b215ed095117a376437382bd1c8a1064759862b049e31341b380110dc61bb449589769d671b9c67883f30dae1b7c36886170f32011c14f828506221aca722c72f0d6d0af615e823d04be0a541498ba908fa113c2d28fcd1f6612d46dd42bd9bb20af41a29199212a1b9c1f986d70dbe1b443cc805113790af639086b7057a255612f829512a938ce37f865292ab11f422785a509150af61a29199066225546ec871d0dce0fcc36f86d10c2e1e6415e8047033209b62d283bd125638cc1368f61059a3c7a4aac7210d6e376438e90950dce255423e80290c2a0d9c1f98799047a1bb44bb8ba9a1b218fc4c749778e122ea24aac34523320cc418b8dd91c8a097c6788eff0d3202e44aa81eb125610bc4bb4e458e42434a6ecc6e7174b) (ReplayFast.packedGroup 6 0x29da45ac3410889228e0e181f690c71ab439248238e4e253240fc065157500ee03b82cb185d00be0178039007636923f6c7a121051f6e012802921f62124240479780a21d8235dc689119a0b3c1658f148d1313dc27a8fe88ceb39647288e531caa0b2445b4049837201240db45c580ea30920c0c3c70b6a04941f786e10aa2154c0c0415982b22da4194456b86aa2e4c4884567900e098c1ed437d81da064203cc07906fa168458a437d80f216ec1be85a115550ed61da90c489c31e84193437d86fa01e42da84050b42305c59944058b422d3a1becc5900f301e42b3858916221d4c334866316ba314c5b340798b7601e41be87db0fe50df626985b50b761e5c4f040798ad601e42dd85670b120df454d866913890df62dd837d0fb61c121bec6632136184c55040798ace16241be8079214e2c8c8668c5316510df62da837d1a662cf21bec5b518a62e5a0f7c26306f901e62b385890a7e40fc35d80790cd2182484d8b0280f314fc35d86630cd6316c27d806f00f601e42f6867b03de179c33a85c505f21a2427084050fda208c213881e8d7713ec43186bb0e09218e2f6819d20a915ae45185bb10c6221426985b5111e40fc43e437d8ad6260c1be45398a7222d4334866316a522d629c8b5f0c3a14e445a4df380520b0a6f8c45f09d53596396905893e71cb44f945ad824e16b212bc2571ac935be2a88564982329c41be4c0f88ea01525e7c355076604841bd4b9b809e01140b84a6384aa38722d6c2610b5928962e18b1290971cc44254a118a621c422b5c47108f215ac508491b8cfe198435247a98e32475c20e478b8f5206d23c3c6690c511e06130812d06f91d76390850889b71b7c36883a487570c4c5e7417d819e05f2199ce8d033a383a13ac1a10755060e07283890665026e1c480bf21ea09d2002c51b018e13cc2d581830f161e1c04d875d09b6001403f47478e4206f239ac1df181d18ce06887808b5b0d5c1be400b8016382a05ec0650179002e0058b9b1add05f6179918a801718cc703891b144a382c00584ad1c05002e39a8df303860bbc02d8e0b0d4637c45318c1124121d1c2d68dff1bfa002c14b8e0d02fa37d2125c80f049503ee07c80fb1bdd246e48d8df6830f0f540c34def8c8e192c37142af8a3a0bfc8c5417d8e6a37cc29982af0c6a05f42278dee855f0bbc067821f055e44646fd8e090a363234531c07514c537ee3a88def9c0212e470547ef884a1fba512ca251bdd37e611b82c49be3033c0658df30e6a35ba5cdc4c71c0d2ac60f181408737018c1cd86e30cda03dc826855489bb145c22484dc92370a446fe439d873a050407a8ab084df19b45cd400f801e09ba39ac1631bf918ce6fd82991bf908762968eb480171a7c31c821d00e601c40058df91be21cd41f3830b12350876177805b0c6643f410e8223058e423c6fc4c118a2e298e8468e04944b05446fe4a1f86723e3a4e8cd9f1821232e5318a2507ee2762462c9d114ba0fdc50f48b7919622dc1fb88c490af290c42b810912453d5e2df85089a7f013437386e91a7d04be028812e9a7f11447ab4cb58bba1692651cca30c7218ec69f4ca3996a18dc65150c9809a3bfa505c65f095a131c5cf49c187e2077c1944913840a17fa457c913115e090c4e04a0388ce2de20c7c0f9031d26e64d78a0307ee29123abca0b13720fdc525441b8e4e1b220c0c5b106f503a6074875b0eae1d748b3802d093e106c88e8180a17f12bc2518dd2a02b12e480a50bb8b461742854c01b00521202852cde7096a405a845d04f09862de23dbc343054905d60ba87b702d9422614082a291770ecc45d508187ee0f7283bc54d070536ee307867f055a19da3d5c4b50f55309628f8c2499bf337c6dd46058daa1812836c6ff20cb0a0432986df074900060ce800086cf00a40138366963f0a0419c8b1e99b709544ca48b98b7611cc66d88b8a0bf082408f8b049ab311e46ac504185ce036404950218c2e094445c4f8f84aa0b821a8c35102020db27c6c1c700d1197e5d7865f1aa5030691680c09eb312bc25d8f589f031c7c35b4f599eb234ea32fc4af1a75196e32d89690cbe25aa7bfc0cd0196338a7add2590c9d1b06360836a9eb334bc0298efe810f021c1744f578a06120a7a9c6e70dca1bac4b68109112d3d46391871f0bf93d3e10b86b89e970ef46834f1f8dca1ba44954f138dd61b9437490d90dce251c1218c1998322b4a561c59b0b3a2b0a785c0470cdd3bfe37386e90cdd3b8637386e50dd22b4c3338ae2929708244a54ec7847a46d2762cec50dca2c52762c59b0dd22ada0edc1db0d5d3b0606c81bc8563034c1584b4792be2d1a754cf411d520e247cf47af8dd21eba75ac45d09d93ace077802a98af090c62b4e9585760fc2747c5bb08e60e520edc53503b5331e0f08cc69ce707240e081cd1d290eae21282f1075500860148021003642d2727c59f07ad043607281c3021914de02085369c2701441ca4da98a6a36326cfce131b3e36a2720c5bd071938761d887829c371c8c0db4e13834236a2708cf950c763cca13ac2fb04e930ce16684f511992efe1db828105392eee5df8c3303422eea5dfc19f03362efa6eccdd9033e066c70e4dd99c2606847624dbb9c0639740ce8e4e9b53386c0cd8e109b3f067c7604d8d86261a526bcc1c51d1d0bd62da82f4988f)))) (q (q (ReplayFast.packedGroup 6 0x3a647938f191e523cb47658059039201d4158423196c212e448141c1972604c63cd83a0818b0a2c8dd830905c100fe3338a2c80030004841400596aa2d6c3338b6e800309ec13f8281051e01ac148864900ca0a2c02f852b0a6241f4050800102ca100c037800501f63d444958d00800b05940ab814b0a6214ac28a803f000901be82683b2807f059420181570a5602e402f892b042e082c20f8edf007e12f45c1403f9d9e00fc716819f07563e4a01fce7f098639f2002cfa9000a390c25c8e48800b001477384b91dc5001601f800509723a2201fc06f1d723e2c815902d1e52240c02c81c9018a0b3c26b40059f7a00fc25c903080031924147852b014209ec035907d0a6202e4140829100ca00040a281530d0e2e0407a84030bfe0eb46f7892b180e35146ad8d2917c2353c01f8c4a80030194295850d0c920a3c050827b00d641f429880b904fe0a0414886470c960a2c02f800502be010c08980ed080617fc710871d1256107c1188ce718d234a45f08ccf189626cc00086ba800b09ec83e80e30a5619240508531017209fc140816f1d1a19d438f874701f60ba41188b830d12143472c8d9f10ba070442f81310009217e25c8ece90bb3d7c7d38f1d18663eea002c00509723e92002c4f3000a237442f46898016392c7388e751cae39bc739819d000919d6324816f0142192c1c585a518be180c39182e9088a03ec118841f21462e0c344800b0cea392c7358e691cce067413646898a1a39646cf885d07561a247c94e8d8dd208cc8268dee97073c847ea8f831c6a3f1c7e082f317053a2e374892b1abd396671884b91c59394e2d2892b1f99388638f84448bcb3c3c2f2902e8e3b0a2c14782e88143028400840658522233c140828b008e113c03288cf1caa3bfc841814502a602e40a080f50d0e0fbc38e8dee80cb019446749dd85923882032ce53051e011c77f844f0516017c72a8739017602bc05c852b04f600ac089904d00ca37bc07e91e5002101968268113046601944ee853b02de0fbc21081390435395667884809ca70a044674e51894e4052707d011203a128c8154e0da03640a425690309c13034c7044e0ba0ae0df2704c0d11dd9000606180009c0f16d41eb4e05a09a0e322bdc57b0b0215e47f0457b9fc615ec7f843b382260eb2199c33307652e4e10585b9036d0cce22e8b9283833a447468ea11c1e3a9c19981c1000904c609881c31ce60744764485d90b621846c3885c9af3076410d47b3878a10f20bfc38902fe0bc400787b2936726cc0e481c3039e3b0a4d9c9b30382072c74949b39af23a2a2adc0710ab5063e0ef83e5031d214e5398469152510b64e1848f13650eae2168852842704e42228213075517862f08f090bbe3c32021c05f00863aca2f0c5e11e1926ae7ea89ab1e81380e4a9858f1289240e816869f1f151dd6481890b0cb223ea0ebc1d70281032601880c90ee901ce03982ed231537fe6ff8fb29bf31cb42db86b70a1e036444047e78dc215442a985b10fcd305e2bb85791d59246e36a86df0c9d2206287926f0a1121662cf8de10a75211e1b0813685c70fd485741a781fe0b8c03b81a6900b151448d462d900a18b48cb443991021c1a216c42d10b104be84a812e886719a444c442d87ee211a204c4650a7e165c2b185ed034213fa17bc2fb05ee3cba202c6d50d9a1b6c3708df886c703d455843158dbe1b5436d86e1046e0c240a3864e80cb08cc370806506c60c54089853a862b0d8c11986e100ca044c6ea83ad06ca0d7437082330fc601440298047009a420c05d80af017205040c8817102da086c21c843305d2428a07cc0f9032908ce36f86d5064e0c541198b24862b380c2cf85a100ca044c84686e1090e019418a909d00aa303c2318a6708122c542c487ff085a10123ffc6f913c510262c484090ffe3dd458147ff8b121ffa18ac589090e1f4c60b8e071c0a1b8403c8a87071a14fc26983149c0f121c7028b10982f2c542e18c170a0a2a8a60bcc1715553816378842d8a9e10b2701c06502260c9c2eb85a10b3e2bbc5998b1d0de2380c8688b309c071b7c36a86e1165e01e41c684631eea2c8c6788f250c9d044e0898123005536365978b231eea2cca03cc5bd00f1336e25690be84db072c13644dd89e21372270c6cb09c118462dd861088230f1c66d43b9877210420eec1dd220930a636786d7014a194c299908d1b1a004205ac1eb01691c0602f870095730d8455c455b8a3a156a3c2c59f0f09173622784590719160e846850e8adf17342b785828f63013c85e400fa2ce30a400787b09c030134228850308fd37fe2568fcc9bfb10dc39245f38da617ca601c1d31805138636886df0dae13826fdc72d2165202e2a68cd714d616ba1f1c47309ce426c36e86171c82202c1f14c6f8b4231ba106c341041a11126fbc6fb19e20a2464d4df5850608ea6d2c729071534ce2cf87e298b714d434a450b81fe142a62cd08d0a1130962d183d3080d25564aa8c5293e71ba44f94b978e5a16dc3014b6993c20ad41944abb96da2dd433f8b7287670ecc5e3812121890b5e03d82d683b7076c35b4aa18b760e5253bc07323410d9e1b387a093c30c3c142422383be107a00ac223002927161bb86d506e9260e29b816a916b084c45a46c18d821892488c4690ac523367888f1b07123a5a45bc46908ce) (q (ReplayFast.packedGroup 6 0x3eec27a8fa690bb170c2f5484f977a0012426c6dd1add21260ef8f00908316f42cf88d68b970d042e5409781b2025a003c0071c0920fe0038d508667001c19947b1800e1ec23f3c0070fcd044e003811283b7001c0ed43e3800e0f8a320c0070c810606003818083df001c0f7481d800e30422b3c0070acd1f6e00387da841f001c1074387800e0e1a2b5c0070ad509be003826e9037001c51a4811800e2af2403c007100d172e00385ca901b001c6234801800e42d23fec007175112ce00384b28feb001c5e347eb800e36223f1c00712ad1f560038bb48f8b001c53847bb800e299a2d8c0070b611e6e0038dd48f0f001c424476d800e2eb23afc0071a411d4e00388008e3b001c3af4701800e41e235dc00720991ae63758d648d130d5c1e38a128d0f042486346758dd60d543f6464b82ee0a9c3ee464784861b022e3c08f05cd15ee40887068adf162466b455ba026401c2d58edc8a870444295c0070ed900ae15d85bf011e00ac229845d0a2100ae0038d8900560f9c6d5450d88da2a82272c007024e29ea26bc3c50e62306a202c73123550ece6cd8dbd0bc636e21d5c6e10a750e767fb8f490c763f9a1a3c3f71a7a410a185c57b1d6108ce04782e88427047460641c1934a3a92058c12b1c821b841bc40a98b6a17f2050c67f0d49018e2c08ebe80c315ec757405f80a2150a02ac3cd0dd2155c50687d500be096c8628c3b0dc21b6c36a86df06b608f42c4859f0b4201542d887010466018403180a90162252440d816b01221eec0f580a10382207440685ed0bd218a425184bb0b8e170c6ca8d830ade35da0e0c06301421c1437886f30fe902861518653068614e202ac05f0b420f3486281c1042602841a3805504c319ac3348b6080ab084c1e681c1218a017c2d0859f141a1b8430880a1068e1f5412d8c3b04c201541ce8667154e119c185439d8cce2d2a1a3c05f079a43148558343107a23f4101816517560a8a185c5a10a7e243c5bc88a680ab01541e68c3b00be16843ea825b141a1b8430882610b3e0d1a109c3cd18761f5412d8a0d0dc21844130805f0b42167c02a821306160d1e59d8b01112e22cc590430b80be16843ea8a0d0dc2184411e91a51555084e3ea825b079a30ec50686e10c22098402f859f218a084c37886f30fd626d44cc88ad107e14fc50142139082017a0e4c3cd1169028629c80a106861ae40b282a282730ac46f488772031017e09283c50272017c0308170827304943ea8a0d0dc20eb4029881f07de16ec39083c521561f8c1ad831f00aa1b543e290c5038200ac23881c921a604e461d82130dbe1b541a583f506c605c414586530a723f345a383dd0613165446f4139878a1f5486286d50e42014c40f90d30dbe04e43268308842710fc14a848a82731b7c36a8139050e194c052413984261c848e48138861314e42ce8fcc84271c8405d8307042508c6185840483930f1486281c90d7223f44868203039b0c4c21041c9878a30ec62086d50faa08f41ad819500a6207c0e484630dbe43140e685390ca60a1c1458139156205c20e6c1cd0c52225c59088fb0a7e05ec5f741cd8c522a620e4c88d163605ec61d8a8f111a118c62088f500f6386470a84ab09fd01563c28a0d0daa1f1437081250faa0f1485581c9039a390402a8c3b04ba096c04c8231143a27e442888c308ce14fc03d8e3c846304943ea825d078a30ec50686e1039a0eb42c480551c820724855823d04620c241a386690a7e213c50388c1207e2de42e18a6a868f19a44fb4309a15608f4370812500aa0eb42c4825d061108c6507866904610c261188753140d08c63a9823113e10ac62728cdb1bb907361e28125187604943ea8053039228341ad81c1039a33e409287d500a6118c50686e1078a42ac308847113ee0984460853f16f2213a0e6c1250faa014c23181c9078a42ac50686d50f8a0d6c37081c1039a230c3fe802b0c2209844fc834710a1073609281cd0fa9098609283c5218a16f406b8209037a2e044c141cd88c608f43c341c9878a42ac0928a0d0daa1f143ea823d06b6070440d8a190392014c0158471142e19a4231862883930f148558a0d0dc204941ad881b0faa1b543e28a19039200ac30889f5047a07346548a170463119c3c341cd878a42ac40d81250faa283437086d50f8a28640e4835b1c822134015861113ea22fc04c807b039a139c50b41cd8cd2119c71f41c9981e099c1308053009627d450b88bf1c82119c426807b1c5907061ac8a0c81f71bf463740e38b7a0f5a062cff71fd619c47b740a1850a0c4418186b280873edc004cfc7095e36fa000c6491b160a4432480650516017c035828f04f60004015908d2106145429880430dd21b9438f87230a120e8429b819918be0b842d28309031a0022021d0830a621454324828f211a028402f806b04f6000401582810522191c3258065008603ec0e080c5033200240b28e8d0b4a0e2c037c721036d002601580e3080601bc49580091f5212e47e14009a0223e44773902b206a40c481380d305e616ac0e684f10011031602f802b0c92423405080fb0c8e192c84185310a2a02e4145806518ce0e848dd80c5058e0d941f68509073a1c842dd838b125616944f2842305620eac1188f911d7a3b9c815903500b207242ad43ab9db6403c80285ab1b1908c631082308563) (ReplayFast.packedGroup 6 0x96411982e9011208ba1dcc703003e166c1dc439183b6198c16c80450722154c41b89611a2a0ce412c87e10c2a0ad45ac829d053e39140b48163124207cc781455385b2198c022855313522474562455385b20114331859b0aa5076e3da82d9008a19a433586630ad616242cd84bd0b3a2b343fc89a915b22b1437381db174a29cc84588688ad7198c16c8045122a0b642b5866b008a198c82789d48ad7198c33487b50e320b6402288790e5a15ac2dc8c9110e9154e827855290a7119442948798cc61ed416c804510f2413c4d44879a09e008c2a947b58f6a0b64022866b0cc621e42c4859b097a130c49e87f913fe26a456c8ad703b629cc5bc8869116a313451f456b85b2413c33180450ad522d61a690808f6b0b6433187b510f3198c16c804510f2245433182d9008a413c4d4904b21e6224611e846307d521e63318669008a21d682789ca8ad726a42a9cbeb10850e46331866911222b343478bfd12d10b66334866b05b20e4445a8595084e2bfa1c8c87505b219ac3348391116a165457f855305b20e44334866b116a165457f8c05098612f454188e316f221e22a9cd3309ce154c2b5487585b219ac43a88b58cd60b64022890690eb16542ce8af48fd3097466642d985b23a1416c84270b991eae3d587e91b9212e46eb4873954a36e425a8fb08ce7310c59142d987220b643398c5308f221962738d27041d0b6633983910c260b6445a859d0b2a1c0c6298463003e0114184903d10e6422c53f45cd8b9a0ee2339c391077219cc42085cc8ce719a41dc84c30b2a12f42c485cd11c2076c3348a8116f221d21dcd04f0cd2011433943918722243487b43918772109c1c885890e060ee44868c5308c6007c49581db0b2a239c261886516f229ba1c8c3b919e209741dc8cf1121a08f41c8490d8b360ee4629846321e50ee61dc88b48db716542cd8aae845b1bac11686db02cd22d602288b49207119454b48fd870e193a46ac15b02c21102413c0af06912046183829c8ff3198c46a47f3860e0a8a3ddc7e303791bb63098c9b089e2c9209bc2a507260a7a022c66b0cc604dc5b58137008a1bfc1408d8519362e2c09d853320de0c1c37647ad8b7231ca376c6ff0502326c30983bd04720a7429d844f213517d612e8e1c8ad733c429dcd2704be33e2107c6bb02260c7a09ec01908f2083c2fa4137808a04dc09e84e7020a349c35d86ed13ce044c3f9853a841f139c373909b0dba1b5c368820e827b04dc3968bdf027905d63688239100d04f602281370e06007c3d686d902ea08f409e856b0f76350c698866315b91eee331859b10d115ae02287ad0ad505d609b872d0d6e011409b8703003e1eb436c813d1e9e0c5c381801f0e5a0c3405c83eb045e011c09790950ad616244968fbf02e91eb637f8c530c260a044aa846f16491da694180d90f590e46825894486f71da4565413d9a4e0ec41aa825d0baa0fcc1bd861502320d1209bc0451a4e1c0c00f83bd20e60e4427381050d76044c3dd8cf9027a03f43fc8589026d1fe60b7817100da2f8a09bc1370ad50e4638183908f6b166c87647b183be1c3a3c3c267179d17d61f583f308f2201a2b2ccf9100e103e237909a87370fac2378786872304dc495856a8507170c5a1427789ce11cc3fc909b0c2e044a09bc703008a007c6298cf10aca014c30986ff04ee139c59287bb0506103c67c86bb02261ed409b427780a6184c37f86e721f611f445e85a51256113c64d828b04ee2e3c2fa839b072205c22b2c56500891dee05780b904351596629861308de1592022c669008a10ca35cc7190d711b66396893b219e37e2347c669166915ae4f387088867198c5ab441382f64152207c6e90d762042096c413082a41ba08cc12d0231102e22785d6871b16ec2a886bb022611d41eb42618fc6046c0b542319c260fba0edc72d1bf6076c303420f8f620e3203cc05321f101161308079008a15aa03cc261008a1dec1078261008a01e42c482310773166c4814231877a0a0437f82390815083e130804500f21cb414086ff077a1b641fa823111fa167c0a9806d0752246c346868f0e3a240c4138109041e10ca022c3b7068642245df804505021bfc11c86d9077201b41c3840f183e41ba2b5c56b0cd225ba481c66915a901e603c877b8cd2297203cc26100f217362ce866921bd01e636c83f5077a1c0c37f8281046223f42d2815f02a601ac1d486050f7601e42e646d9877a0a0437f91f520ca0e8c48d8533027e1a3c837864100da42222b5c3bd05021bfc11c856a84630ef468082811e7a340c37f823907020fd447e806d00d60e1c2b28e330c9e125c3d0868f0ef60d741188a4d1d4a3d8436c8ed491fb432c844484d83ce41ba2b5c6eb06aa23748fa83a9070e04fc47e419581da0652205c84d063e27b409183870aca113c7194119823233e21b0c6ff05020ef411c86eb11ba15aa11cc3610471042e0858b3c8207102c1db810291fb1ea471987a10ac9237e13c824d0541237612d8bce91af0f3445f46078e5a16dc30348c1811e16fc0dc48418e5a21023f3c7e707dd22fe3988c1c83bb16e410581b703ba05ba45ac1550e1108de11b82c28303167c0c048ad88c603fc6bd4055824a015243bc1251175217e056906689ef16f41f78553137913d627a84f709e613c471644f79f4a13dc71744f59c62))) (q (ReplayFast.packedGroup 6 0x1c0c52f8f0705420d6433689e08e0705cc21087e9126e097400287030e162b7a381c005126e1c2c5878d8f16b510861e181730f8a1c0c2108a5f1e0e0dfc15282a106b203fc19782850cdb040c336442182e61f1438185a504ba00142104703878605cc3958c21187a32f460a86d506ee09343d583170f022dc2336c7db161d0cb60028fcc82e30cb40b843df914228a41ef8b2c8aeb158c56f442187863f321dcc671206905ce1dc83c502e611bc1bb878306fe0d640ab8103056e1ecc4f0829c856f0f14237837f0f060adc0af81050e060cbc7e6892b09ae21a4210446f878a04143818295117e394a15cc46f194d05ce1dc83c50aea1e0c15c81730b1219b215cc3c50f060414381892b057115d612e83c5077204143818575042e394a2bac3b9047a0f1408285751f9a300436d457584aa096c1dc8105078a1c0c2d2873109ae0d8c848811110e611ec40d85b70c0636a42ba4873878a1da2434c1e71225219637f91f48ceb0d5437586750f4241f240dc81b08a2094c240436386f20d8c0b547ab8546278421f41398f5604e2421c6610cce2d5a3b4c7691086131c25c8db2908736fc25d8fac908315a42e6c46d0b9920de2c08fb8894312845a647ff8dbe1182206d17f12010ee620687e9057a1fa426b83c5117e085c57388a7077203fc3fecaed0abd1fe629c8fd48fe30ab446c47e9878a22fc39887d90b46271414a8172881b0f142068b4f16ea169449585451f8510361e284010e563e1c348840c89432894598440d8e560f143f490b706ae0adc088815b11aa1114206819109411fa639583c50fd21b541bc815f11aa1f9c19187b48fd31cac1e2838a8fcf02ec8c247dba18e2b7a3e2c7c50b2e163457947c599922b1a1dccc0d06fe0ee416f89d08f6b21cc02147818f02199c3308b508f53055c5f6478199b22bcc5638d8f166d139e43984e68ed33f1c6dc84c11f4d1c3e23487099aaa188a0d5c6fb0355001e45c84730b7634e4289804b000e408404880af09da4272379c11f0de51c1663087048acf118c27f44fb917211cc8108265000d0e3621384fa84c740841c68e8e83df07bc1318567130234e423c87c48de7082c2dc81bd01122c14699859f18e2038a2e6c5cd06f11b3683d8080822f04a408b88068d7b1f1c3ea899c8d1f2b5c40b8a748cdb040c3f8465786060a12319c47307d5159e624856707b61b7c3c04459864e11641ca45cd8dc217322a1c3570a8518461d888de881f1bc43ff43158d9a0c521ccc615081d0d8e1cc83628b8b1544308418380b6060a05ac5c10169072e02e85c481d3072c074403b862e00ea2d4c01b0fb5161e0e386328ae3131c7ac44838906251a273cfad1f6e128c7e344838b361674468405587861fa402a43a588ca089466b8aea86c3118436986528657119c53a418185d2060417342c58b8e08cc0c0c32b0589050e33680510905040e0818a630b31040e0c481030b321bfc1aa828107620ea40c083af02861f920c0c1810b310a6e234846713dd055637587970ae21d82081c10502060f1c0aa86ff06aa0a041d48361075e01540a48fcd14be08f414d43618302055214dc10509ce3004497410382aa1bfc1aa828107620e941fa818114be040c02a823d0612161a0c0c3550dfe0ec414083a50752078c0c082b71176488c0a2829a83030ec4862824d06aa1bfc14083a50752078c3d4823911ba1dfc1b085b1070e382c22c86550e1e195a0aac155020a16a40c0805506121c122d4d0ad0b520c262ca859b156d06060aa87090b2a166c1848181156d161e08285870e0a1af43788a0711c20f7457e464384b601441bf4309948e40f42ca859d12be0c2469b8a04823304642d8837e8b9b0d6408c8c0f0f89163e1e387c50b1d16a608287048b4f138c7b14599820a0554383458f8fea00942954543878e150c6064173878e085c26b85a703c605ca2b5c89d20a915962318e628aa70cd446b44e795a2163c57f44e583be190a219c18d19f10dee1bd85991ad9095e044825687c727f44d38acf11a634dc51e43b9831e077c4f48378872304ac3f342d994720fdc4fd4127824e096c12682d8824f0ddc1bf81270f890b6627287c506f1088e2948c02827b0d5c15b813d044616a209ec357056e1f5c194410585b2041409e8703016614e2082c13d01660b6409e8391020a08b42e64391808a076e50f825506720ad41e3829c820b04140ed8181027904160ed813d0b9a139c08287c50ff9076e09e80b303b6198c33482d9159a2a4c2cd84650aba152c57d41db83b60b6436c41db8b9a04f40538d270aca0d6c3fe413d8cc619ac16c8045027a275437987090b2a2c1a09ec1db072221040ed83910b7a0b642e684e7027a0f8c1dc85891a4e0aaa1dcc5bd027a139c33180451a4e33e408b800708c6413c4e189d3133e2e1c4dd439183b60e4474282d9077210cc27dc3391a3a09643b482e8886711cc68e43b98cc619a402289cb123a1a3a1c8c1db07220ee42da813d10c90ee61c8866305b210cc1dc84bd0986167444488f116f22a321dcc1db07220b6482783b8886709dc0ed43b98cc6011442189c313a622c413b899f0a7e01ec27d84d313750e4616c86690865076e0ed82d90cd219ac331839116a62b6412c859b07d6118c56c855d0a962c1a1c8c1db1d0a076c16c83910772198c3348acd0672) (q (ReplayFast.packedGroup 6 0x3ff20adc4b7094a406204cc09914261b7c68a809914261b5411b83850132284c181825b0132163c61d8a1304aa08dc0ca804f0832100c18a815b02be052485d82e105ce0a840f491bf092e1ed21a9cdc71fde12bc7f2430386b230ec12a815f0cad08de04c8255199a16645b18c3b01fe2b9c2348302844f410417041f98b4a24ac2e884211fe103e61ba85c515a5026607c8a651826026407c804f0832096c37582271aca163c008859909c61f0452091bb03f1089e02780f9044e0ae423d8236857316645208352846f013c2cc8a4104b603e4113841906ea163c01482c31ece1664556409984b6026411b825d0572163a11bc0f914ca013c2cc80f914820d4c1138599148208dc11e8703180234643338ae4846f0dfc1bb80ff0696046423485610d7e188c002803f07ba0f1204cc04f0832026460a825d06ee0d642cc82c3148233c433a409981f2299404c80f9044e2b5411b8b2b16c508de2c6859b1601026607c8227074a0264203859916e62b9c29c8789155502661d2825b013203e4113804f08061664520841908f60dd471c8237047a213c31442379a1e1bac1bf83771e4603fc370834b0daa08dc08c8f670ac20b3435f83c50c450e9607c8227009e16242d1859906ea1aa46318667007e0f145348d3713bd089e2cf822686072bb42b04227824a0eaa07cc04f01f20ee460a82270c7a43042c486d50df6289c1bb80ff047a0e941f1855f17ce397a113c0f9077230541818b61009e23141138403014a106459e83e30b2e11bc7fa430381f20ee4113840308361ea212dc25b17b5089e07c83b9182a10245b082270606162459e85450bce10f4352846f88de2d72204c0f90772089c1818409083708f44098add16ce33cc5b54409877203e4113830306fe0ddc0af83590cad0c0e60a86fb03561c84181824d04b61fd430c832b0eba19bc58b8b8b11010cae30c908d0b4d0c0e027837f06ee04840af86df054a0a8477e8303069202bc7b1881f0a25089e1dc8c1501f2013c23d8769047a089c20d840306562cf41f1893915350cae31288130c1a226c59f868f08122a72113c04f07723054387832b21821b54513815f0df61c9c07c88c508f61064113470f87720cac2c4876901f2430437d86d5144e03fc11e83a4844f089c30fcbcb0d5d0e96409878315ba11a4313432b809e03e41dc8c150b120cac1f183a515350cae07c8769047a162431286bf0c1a0cac333861f0aba2b92195c6290e1e0caa3b4c3b906ee1b543b483848caf0a9432b82a08ed30dfc0af83b9182a03e423d87688f530ddc36a83848773013c20c83b9049a1664161835b94820d6a354c6a915bd0d6e21085d1155a3db21a9ca1d139e2d6c1a9835a8ceb2aec0528aad1ee10ee61bb86df06960dfc07f804f01f20fcc2cc8a4102320ee41ad892b12211716232846915310dd6233846914f10d6e50e83dd11f5046633a88d881f3013c20c8125199a0de412686e10daa0d6c2cc8375148204642e28f6501f210842e88ed71cf638ec0cf88a686eb16841f7872106e91e0e35f860b0abe2b723c0c4a31fb91cbe25684a71fb119d656f83dd14010a6e46288cb0b9a182c311881708d20a6c4cb83f7146519ce5208abb1f410eae1d583788c4b189433388b70c4d19b605d88268b9b232c32e88c48b6302dc05583488aeb06444f244d796ea2dcc5b1843f180113265b98aab15ce15cc5b144bf957640ca237c67f16ad10ee390843b037110fe32c866516d910f621e843f0cb219ca21fcb290b862c2a21ecb430cb22cf2210cb4f1666170c58a440592062b421efcacf08ca2a521e2c8fb0cce242a1e1c03f14390ee61ef89da875f3a8c7cc83891e750e7e81383b91eed0cb62d58de2856f122c39b8155856e055426484bd09863732113c32d044e12a425d8fde865b3f646e084af1fad067666f8cd309523764005832d033a3932196ce5b0952397215bc155056e12fc25b8de8856f374c262900c80ab009c240404f856e135c1e182b7009e01542028295132901560278055023a0f0c15b804f075e0dfc1bc829506b6082421e8ab102dd0ade027832d0e560ada1c8c84101610cb6196804f00aa1cc415b405580aa16921b9c12b0b990d8e16e839108f50cb6027811d129505560aa832d097212ec6f5432d9bca130481542dd8b7a16fc23d42b78412047419642279b86128c6e2404f80aa013a0b8c1711b4d080e35d8aa0839b1b4c23041c9839218e431d8fb883933cdc31b8f4282e740e45538ae312722d2a0b8cf37095e3cea0aad0112012131c6e7414d85ba0fc2027c173078a013c15b83c50e5e0a543d48445087e43146068203039a1aca027c3c502e61edc0b9817102220f14397804f06e6438c7a78b0d0fca0d0c0e4824d0406056c15182470f7224ac11387ab073e19d40aa814c844f2c341e2834305460c3c3f282030e5e072408885b120de125c3468f2a82e30f1439783790daa089c1968203042e16940b8432d878a0d8c22042b786fe055c41e4171a18a05c20b9c42102e60f1426b832d126e22fc14a837706fe0d6c07f815f1f9a0adc002839b0cda15d2196c3c508de2a2c1e2817308421f1426b85a5065911be0b9842109ae09742378b5b0e072c3c6c78ade8cdb2b7c2328aa289af0f142008c2102be1b545134421878605cc21087e909ae085c1b180ff126e) (ReplayFast.packedGroup 6 0x8e447e4051845a0d5437f8281208e219446e8239027e10741c383130c9d001600283c9182a0144375822d06aa1bf4059812511ba04447c383850e36057c3cb8611023102ce00283b504590016002822d14c6014405986b9004608b41d8800514c6387412690c506ae096a059c22d0762040c55d80a50bea1fe2002c005058a02cc1168a630206014414280ff0db224ac16e83110ffa0c0a059c10304ba02cc116810314c6013c1aa83b104760b0c55d80a50a722ab47bc425d847a097426b42df85be1ada188c86f10f6293c4464303956a2afc4598ac885bb28045048a4f1431046608c875c800b0f1c3bf8004857f1bf46d2424785160e8a073cab5091e2b6a028c3c7000a014437e8385057e09341e3800500a20a14162811111ba305423d83550dfa1bac0af814907520e9c143824701ce04e215fc3c71c3a0012028c103058a014411e825d0991014608182bf058a0a1402885d4858b049414242bf96c62aac40b8b6c850b0f1c862800480a3014411742798b2a2bba081c103050908ee13c829d0b62328491184db04750a161168045127d096e32a837d04ab02dc15f89c0845b0f1c00242138fae077619489c1083d076e05d828483570fbc3698916832b16344374127824e3e7a0c4c599148105ce2d0863c828f0a5435b4127824e370425a8fd6824f13042538dc2823b03e40ca866310a504663d28cf881631aec18f4099a0722dd2002c099016208b400240e78f4241f43fb4005800a0d5c50a8098800b00140588099023a168c0ee4005800a02940278599083219ca002c0990426026450a804f083202c407380990b7202cc208811d132a082c09381b7170205ac14586051be6113c2cc8a411f3e00141e183c5055a3d9c25c8f6881cf1ca40d540b18132084c05840d7916e1012062c0bb1a2102c604c8127018a02c45098a1f062a076a058c099018a0d6400f81190b3202c4231844f028e2d8c6288b6c816300a4161804f0b32106405885d506b229045b1892b0b4a3f6c7b584690481031608c804f01320314073839901ae118c0b9825b05720954333865d16d505ce46588c50cba05ca06bc119018a026407380d703110ae62378b608313013c20c839903122d842378fa0831302c401481891be6013c20c82b903d211a47ee8f670cba199c2068b648573013c12dc4191f41035e04c80b1018a0e64073804f0b32290446588c51372182c3ab86f504b6152c86380d70d890956314823d1329090656f87f11401062612a82c482e7231462788ca81cf046406281890132013c2cc841901ce29040a3844f016224ac2d28b7516c6199c7f94147a1422852073c6190b7e2c5c120844f0a11035e07f8d4c818b035c0a3845b089e039c04c80b1009e0904014811902e6104420c82c3018a0ae44218b608573199c32e8a9f116e2d0429f8fd8818b3f747fb80c507be0a6e23481e882e7013c14d40d7828e113c04c80b10232013c20c859901ae24ac2d2817281af125c22d801d03561bec390864f04fe104408e89950fc6035c145890482e729040b98fec83f318e431b8f44839b18640e6864c828f02cc04c804f0832051c00881f908a61bac16e847b0e4a200c39941f9828e026450a86e10ffd051e08c845f028e2c5c60a809908a202c4027841903f223144dc88cb0b9a11a4800848f0ead051e04c845108be051a12dc58906060e120fcc1f90e5e3f5c25c8fde83f33f943c08fee828f02c407385a50749046604c81190482051c093844f1ead051e04c8127023214cc014857d03f2051c31e90c10daa1bec1bc869902be1fca0a3c029028e287c027859908320d6a0fcc119005215f404c853303f202945d886950356100c18382a31f1e047429b81650e8d07e604c8119089e02c402784190b3229040fc424188ae049a08cc04f0832026412d85bf04820044188899b133a3d5c2318373024e0e642cc8a41142a26541a5823d023224ac7f08fed095a3fca08cc5990b12290415c81190ac615642ae43118482096c04c8311182a029420183911eae190c240809904b6090418880a50df63d5c20183910b1204ec60a804f083216fc01384551ec6194c29a8197023a26540db828b03d60cac7ce84a106a6199c6728b3c865723144dc8d8f0ead0c4602784190482004404c825b0e6633b2120c25b01320c4419582410d9e4302195c099024e00a40a3825b0622287c027859908a202c420c8a41142a02cc1a58119057211a47ee872f1fad0c4604c81270a5e1a54052831106ee1bec1954377809e1ccc6148cec86b34304181c6d51441096e1ac8c150606026412d8a150dc21b7c401847b08c212ca1b1ca1b14ae0fdc4e443598606026450a80b30dc21b7c1ac836306ed0d66027809906060dfc20c8a150dbe10441ac86e1023a02cc00886eb06ee11ec16e907f10c62e0419882a302d60c44142868d0fc50e961b1815a86ff013c39980990166285420c830300221bac1bf82dd0e490cc629b833086ff1b7c370837788c2049a1b0c61906c10c0e04c8a150daa0c0c860852f1906029436a8f6286070264093845102b60264093845101621692173ccc70bb108de5618c1883d32b946d78ae0827b42942638ca51bb5026604c8543004e1a241ab804f027906563318669159904f62ba80b70279056e0ca8ffb02b640342559000832b383c7289009095a))))) (q (q (q (ReplayFast.packedGroup 6 0x8f4214873b062e0a9c170413983d604e210bc4e90e4907862e185e903d61e720cbcde1036d05167e988371d55047e00280a98e5a17f42dc8dfb023e042c0a380a9028a014c15b41459bf61cb42fe85b9023e042c0a38154823f047c0a2872d0d6e0a4c20341458e5a17f42dc80a91bf6051430e80f9032e07844308a891afe29e20f0c1970e5a02a46fd81450c3a03e408f823d0bfa16e410b81e10ae60e9210bc1e118d60e0a0f0cbbd15bd065e0a2872d015237ec4ad89311286065c83b4145823e1cb42fe85b91bf617fc0f5814512da20ec498819718f6096445441979bf624c439680a9128611942fe895b0a9a16e441d897909a615aa0a2c72d015217f42dc8dfb028a065c573810908ca21820cbcd47023d051608f872d0bfa16e40548145157e220c0848d46828b1cb4054811f0bfa16e46fd85ff03d619f46a3821710ae2b9c084854d10c20e942699055085e10ac33c826d09f901861858060823f1cb40548dfb028a0fac1178cf10566047a0a2c72d1bf60614054847b02b614cc4898640823f011c24540fd8dba1b7c07e40bd870e25b200ac343065e316c00a89250ba100560028343066a0f3410481e1051e02f419e829502a6051411b839b002a212c220835f0e5614e47e38ea908e23c8200ac32f06860d041e6806b017a0a5419a846f067a098405c8005051e047c0a28237073643840af85bf02a610dc0cb83e7217614e43928d3b181635246168c93196233546b5844b0c8a039401e8014832f02e40cb4237865e0cd41e6846f00d602f419e8261017200141a18341051e047c0a2818d060616fc21b82e3047229f20a2c25b0b72174208fc2950412051408f815f0f15047e104816f02b6043c08f85a920fa115411b83f308f508de49284010b7e0e6c29c8023058208dc21b892b062a263211bc3a3046e0f640e0839f131509861e68460817b0cbc1a083cd017907860f083cd0f6902f6298830303ce02f20f0c46f04120f3419a8341065e14c42e581e703c2079422082610e4210ec3a888e8846f263c11b848321b2090c4664471915e15142cc89de88df0f3429684618b96079c181c84b0ba105160a28793028a0c0a1c8c391115104a609486ba88bf412438342d197722c9c168445b8aee160475e437787a60dda21ec0e51059106e2c4909688233d342bc8e9c881b017403a851f2315102652c889503e62ce2160c023058110166db8dbd0b5636421fbc5a502a908ae115800504d10f8e1e68a2e87bf1b5c68a43dda11a233c28443d78dce416215ec30905790c2e60b830a84ab35841f64055803201520c8c255032219521e5c5290a4e3ed2120c025003209a203dc86f01ce090403d8e288793290c52a881914910e560ce886e84df0aec1374113872a11c40894265834a33e4132839a878f1b746ac86ba87870a9c7c4420f8b6a167c10786bb08e20e520d9c5b9023e11cc727404b81220064025839a827b2dcc55681b316d901a609e8aa8806b00d403443b989c2233c84d43b58dfa0e2c6298cf10e36184c372828119362ae4227853a876322644b7810915a90eb63ea850e8757152407f831e874b22840848ade87232364084882e85cb06b41724389814a12fa1c3c97b0cb225ca1bfc20900f90df62dd850886f335045b643778b42100a1b9cc630c52313c4bc824311fd0d862d08bc086bf0a840a983a286b70a0482343598692418c7604021857600821aac0b701721a621a9c0470901030e2df808b1ae500e601c80c30ec503066df80c11c690cce0c6810f036d0cc687584408197034c0658db885c71b3c711407d823601f2155c335027f0f341554139a402142c8e941219fca19147a3410b8622042c2cc804510ce2c0a085c005021604845488dad150d048608581210b6a166402281390e1615ec4568500827301144338928824300140858599008a15ec09081390a02042438386f114dd04e64938d8712510486419885b19861402085c0050242166408580450af6140423180ff02721c1c38586f10b120f5c1d685b50dc22be44f3887d05c6357209cc0450af611ac49a41218b3201146ce87068217042c2cc80451cc21c1a085c1210622042c090824d0e1601143329073120d048609c8a5f062204fc3c28120827f04e42a98a5f0f0a01141988e030e1504e600287851e9e0c4409c86690cd625ac56888951ae2273209cc7850622154c09c833115aa04fc44c433198ae140446d8109106104e60028138840711cc101400f8712003a137c61b04dd05ce1e9817286571544286422385fe088a0c1c03d03050c563728e8a85f717042f0400f85f6003a08ac027022a2072090c89912de011456a86db02410c4e17988f2862333c416e43038a6e06d216ec105127d05b6097816c858b02ec86b42ab8412111208bc6dd022e3902126c59d04990a1637f82810dda319a137c35f1be9097637383f30dae1c9212dc15f066109362ca8af884771e6c2de82ab0d7633e42b48ae8845b16f41ed8117079504fe084850082732464383412182121c12060c0c10e8104660ac81118ea61aca03dca7900f62362081c111024233e2075c3a10271014602889b70dea275a028c6f70df22c22027cb3b112e07cc52d40058dd60014027871906ae08b41d886ff0502411c8628e1d01d60934137852b06661e841b0404f800a013c1e380508167) (q (ReplayFast.packedGroup 6 0x167c23180190c26138430b86df0c12168c2c4872d00360ef4057838d106a06440668c3900f5040e62283f28037007400d826702062ffc1f9401180220432060c011009602a4373872d01820fcc1f586d70dbe1b4402387990b6a28aa066c931128608944a840c18e5a051a057c87b1076220c3fd88448023033439680af0022007c31e898506360a4c06040118e5a02bc008835512750046025872d1a4e033400281af015233c462980af03ce0794008811f13e604bc0b7411f84be001414b820f02d9033639685ef00961abc29a86e721ce079c10b40c186aa1ac2057c49b0e01012e0548b970e5a012c77d833d20e214d405786988097007c08f8cf10e5a04c406680c1009504c608f80a90e5a2e5c67885b70a1e14b4186411f81522e5c39682df126502a639686b701520a4c14a80df0d5e41c4102906f0a661ed2086c72d023e1aba054c0050e5a1abc054810c81831cb4060410d8e5a0972054c5f90be202a2074c1c91355033606c8c7e818f29b45a781f3114d02f64ef8659139d02462898091168a0df2057c61321361ce46fb40ad891e21ea051c109110d02662df808f04c2171a049c029003a09a203fc65b017900de17d85e51e1900c67088f9e805b02b41838f5a802f3cec1c380931b4e3cec1c182b7089e420c2eb88cf006e3ba403f814f056e14c479f80931b4e3cec0668f430a2a18d41af8e650062005c79c80751d36074404c802d1e620bcc94d40998126369c0668f43002e3ce403a8f2f187e0be464684d50d1500b615b85311e7e3a6c0e880931b4e03347a180b90176015c01b8ee9002e3ce403a835f1cca02643a6873f17e600b4157843d1e660e0421a87c9082e061c76640998126369c066835f19c23992049cf3b062a0d0c01bc35f1cca02bc01b81c71e7603a406885e31c4a043479a809909de4a0c0cc81f70f22459c0518f37012609b2051c0e91c4a043479a80af013213bc0268095089e11fc21388ce81333cec04c805900ae3a6c0638da6813300dc79d85e301a2005c79c8521038e01d41af8e650266161c8c587170e961e348b38199033607ec76680a31e6e024c0b88e9b013232b2051c0e91c4a043479a804d1e76113c6be8e9b02623d0c39c86a101723cc4214819301460532099c0e91c4a043479a80371e76178c06880171e7214840e381331d36024c2058f4305e60be47988f2f037e028c34d81990a8e24240fb40939e763cdc0b884ab012504ce0748e25021a3cd401b8f3b0bc603440e381351e6204cc34d81bf1e8604c48b3879103ee07ec0cc80a305ee10a2098c35f1cca03940868f35026200da0dfc2eb01d238940868f35009a02bc64e8c9f05fe0be47998f2f17a60b6c2838dfd069104ce1af8e6501ca043479a80371e76178c06880171e7214840e385470f9e1f448b3849f02660c940fd83811e6e108c1fe8739018a3cca09ac35f1cca03940868f35006e3cec2f180d1002e3ce429081c700ea0c4c7a182c10a8e1f3c8b38131864a102c79b410d86063cea04cc1bf006d024e0a98f3c806f3cfc15b81310ba1005e79d80171e6a128c01b407f86be399407282e2802f01fc1af8e6501263894846801703423ba40b281708127013405785030126466403f845108fa38042cf85a1084e007c16e80991e7501fe79d807f1e7903a61af8e650342005e1a0835f1cca005c0728e9b1e76031e7a0815309863cf203fc4ab006f423479b4017865e3cec063835f1cca00dc00b8da700fe3ce43428bb680ff005c8468170802f16241c484631e76031c1af8e65008e059477481531d360e6479b8519026a3ce4228807f038600dc00b810d09de173a03fcf3b018e17742f18f3f0a5a08d4766853f00b20d7c7328037015e01fc31780e905d621347994135818e00dc279807f0eaa1d6c8b381350afe15721ccc38902ca3ba40a98e9b03863cec1af8e650ea23cfc84685e31e7213cc00b43899e760e1e1818f3486870594774430b8e4e30aa136ce9b01ca0c920dfc5770b0209b479e41319e7604c422785d712763d0c7a08a65020a1a745ba41319e763cd41a18387061606fc79a85dd1e760d7c732908d1e7201d428b84f102ca3ba40a980d1002e3a6c71280590262066445187170f1e1e5489884df09ba151c341869b02763d0a1c3c3431e6a3cec1c384bb02ca369a1c3c3431e6a3cec774830b211a09b479a8f3b1e7213c428b807501a217741af8e65015e01640e180171c4a04c40cc88a30e2e1e3c3ca82eb2262137c83784dd0a8e14cc3418f4286873cd41a18f3a86bf3cec1af83148707131479e435f82be0d021a1c4b71e790d066d38f3b098e3d0219ecefb0e4e14d4615830c862b0c5479e432f9e7a3cec18ac4c31e810c2e25d8da6860712e47a042e3829e3a6a160cf3b0d463d02057cf3b015e0adc7a084b90e723cd215bcf3b1e6e12b47a0426d82a63a6a132c6e720b9098632581ba8473096418841758c9e194c2998bb08117022c23b8510818309641f586e707be1c94283823907ae11dc68a86d117be13bc16380c10d260982060c1050b320ef40ba828f0181098612c8633084e108449585a50ba20e2211cc7250a0e0ba20c0c399011e16fc12c81a504ca25640c0418d8b6a393a0a6c3f5100104562d68357031a32bc0a68114846710ac21481eb062e2c1465b8232827304e42154237a36a) (ReplayFast.packedGroup 6 0x143c5eb8451095e12040238b76823312e45f2410b80ee0b1c39186e70dd2088c11a81d90b0611ec085811d02322e7208ec4c109722e9a085c6e70dd21c8c03b82c703a2088c11a81d90b0611ec18086cb0d8e1b94147829919ea12f425c811d01f2353c592810b02be125c3dd41d98e461b9c3748d350972131c68f81d9173d08d611180770e461b9c37286e91aa634ec2c1847b1a5e12ec07c84b7175e042c12d8d5e8447121c1118067096a197a111c223044f2ebc112c2991a0d088e03b87230dce1ba425384ad1a4a2e9c0ecc47b00aa16a411341d180ee1c8c37386e903a211ec02a858303b2088c25a85a9044a089e02383ac844b2e341668b8483a301dc39181d1044a160c0ec84a70445089637386e50dd203e4082822399260b3466a41d9990a0b3466241d199020b3466041a58b3204147a54193897233d20acc0a51576342a09fcd53175e197c1598121897634ba08cc4c71a49044e5c48b9f0c8a2eca088c5b50225043615d8251044d039e8da823d1b7633c45b640c383a2160412540b1818609a2053c249032500ee617803b13ba38aa00ac015027d018e2bb806280c301845858121073901a63938e1f0d261b4403483f2810f07643b840698e4e0a4c1c58295021a26141499068806f039c00dc0370036331c21383391476046201bc6df1a29006e68a80690dbe006c05881a51c2e00446918d1d071a0ce412c8463014e09dc111808703f2085401b81050792108441240b180d206940088d231a3a0e3423180a704ee088c3618aca80d3006c30a81a504ae1faa00dcbdf0036069400887210e4e125435685330472108403480b1022624ac70640b1803e00442d2816904ee0964475401b8dbe184c3688719034a004437381590fee0894393811102b202ac20a801b16d202c2112c6130dbe05644a642238b12080c49542178d9a020427182e6842b217c3bd883f0436095420a83ec810f0cfc04341f98c661692090c1f90241083e1e3825104dd08163538a4280e301c439e41fb80e2088a0bec07102f9060e038818283cb01c494d41db80e21d0a0e4c0710e9506fe038879e836701c464c41af80e220220d4c071088d0676038856c833701c48c5419380e212720b9c0710c6104c603890fc82270f1c08983ee81f7031438840a9806e10b2022c0fb008a2ccc0ce80a9164605cc6128b31163a15140988b29100a2cba098c3d3187a109c528904511dd02a60228b3301520ddc0d440a9826202a40d78a508153011459989bf0fb22c740cd8b3101f6064c0548ac108c61d9c0d941319652011459983d3000a257407d834d03262b042d0813115dd06ce67488848263123c7d98bf7026106be0228b33144616840d4caef1b1e2b020cdc04503362cca0cec04516660f4c0ce8b230cce1974598830b165106760228b3315de03ec0b98b310cc22ca41bb8613033a2b020b9caef07a605cc8608ac10da206762a58da0808b03ec21c804510a903ee2c4827916660f4c2038b1d0b222bba054c193158206a44df80a901f61c9c0ce40a981522cca0d4c3810352166459941a983262b040cd819d96620ddc68d8b288337064c0b98ac08327064c0d4819d0e4e00144ae8243033506a60d4819d833a2cca0d4c193000a408c4ae863f137d06760ce8b1d0b3201146d8419d83261cb42cc8045000a257462b819b97be23ba0c9cb310cce3194597419183220b341678cb8832331d41658c78807730bc01d82cd1e2d061e06f875e82e305c47c286a31f9105c634e869f1ef905b67e8863b1f69026607f8098816310846598b6c80eb0414058870a80e3205403880750b66153c407416190c228dc0f98a8e82ab20845b9414d99f21e6c74a4147852e091a09acf7b1f2a109477840218042008a099c40f162904c619388cf192904be24588cf02a9049619383230052076a091c89f02122b72058c59906120934082833b02460c4411e845f12a604943c382530161001e13181b3000d048e184824d0b1204145888b0318c63004231823d1c0e21dc07f850112a5024610a82f4800f16ec195800708e6048c048412d800a25f2071c5bd0bd6179c0f58589037a038c03b8566823f474c0cd9200821b1bec38683b90f69020e3948082811716fc04540eb88661952073cd270fc20ce468240cd877e0ed2060c72106b102be121836e815b16ec27d40a98cd215ea041c72b06c501ee5d78d3b095234ba028c62b0351012e2db8c76803704b42cc40118022006c2cf804b0da2426c02884630b4616241de8599003e001445380cd18722b9a028c01b0da2426c02580110b3e040c23e844f01821ed200dc01b00a21cb43d386b680a30044025859f0036030484d810308fa113c3da401b8022168c00f80110b3e012c30986090b46162406080a9003601ec6be816b000a0ef42cc887f00a202bc06680831ace26b200dc01102c21b5c02586e70dbe167c00d87990c2613846f880c1015a04146df8fb709523eb2056c01102c203fc2cf804b0b46162443f855f157e2b7c53c80e709a63eba03dc0110b3e012c00d86d70dce1b7c3cc861309c237c430b8615117a168c06080a919f2211c2cc8b6d01d606741ca88a11106218405684d308ca3fe200dd0ef0022168c00f80110b46012c0298311009a18542cf8345018202a400d816b1afa2744453401b8096014c188804d0022))) (q (ReplayFast.packedGroup 6 0x16ac76740fd81fa201a0b3cd930b56372a04cd1b5240208f404c400b80160d9a0a1c00b0285058e00587ac82b3002c0b34151801637f209fc00b0fd904de0058d648263002c6f741218016343208ec00b20b9045e0058ba48227002c3b0410b8016352a077c00b01dd04160058cba81d7002c63940e180161e8206bc00b0dc503564bf834f1461034e002897e817b1cac13286cf1845025e0058181174901fe0c5906e80f730241d582d480f3159468e40538a8a013e2c885ec809707cc4c984c30bd5011e005804a8083045c30a861708f203aa005c10b0016014c36586c7008201ec148864e8083002c023871f0d6a010437386e521aa14e469d84ab1aa5010600580470e3e1ac4020805302a6002c02986e70d961b1c372804e8083002c02986e70d961b1c372804100f2013e6af85390c9e0a4468040418082002c86a80470e3e1ac402986e70dca1ba429c8d6b185a33ac6a98d3b05e6147402c86a101a6128c697847b02ca13bc63681c3196a0722020c04100a61d4484681690e46142437386e50dd2069407c8cf480830104027407b80f6002c023871f0d6a1c8c37386e50dd214e44d88d6b19d6354c69785090d42035a027c00b008e1c7c35a87231ac6339c2fe8d5b1a9e1a84250404180a61c8c38f86e50dd216940b286028017069437286e915ce042c0298041008e002c17483cd077a0a4406a82e1058e05740a881690262069439186e70e3e1b94374809718d2339c6138cab02fe345c38e8b7f0c02386c027887f01c1010614b80528017014c0858169034a011c37386e50dd2002c46c80971abe3e041e2400b8262014c085815d0e46002c8dd81b7079a0ef402080d5012a05a40d2867d0dca1ba403f80bd020a044c04b86071dc208145714105808e339c08e82c916fe333a03fcc8f020a324c76286070b1a3b82005c053021605740b48131034a1c8c37286e9037a04dc090800b00fe31545e18c8f03420654762407f80a6042c0ae81310e4606f40d2807f02d204dc37286e90dd6090c1de83cd128620ec4918bbb16fe025c08e400b808e2fc45fc82cf001504de37286e90dd623641c88c070b1a2392098c10b02c6014a08ec0471a2e339c2128c688217014c37386e919fa341c25c84ad19ea3c2c67b41059e3e323a04bc58d1d89014e0298079808e3e02029c053008e0a7c37386e900f2025c5ce8ba70ef2113c5cf84ad175d025e03c8ba709722eba03cc09700f2349408e8d5280f3025c11a86e70dd2014c02380790cdd025e2b88053021501ee37486e708f61c8c03d407f8dce1b943748f5315a501ee864858280a7014c02386e70dca1bac03d8ce31aa601fc08281370326025c12182c916be332c18e82b5076e296a04bc04700a601ec6a981370512056409f82e080f7014c098813700f604fc37386e50dd6064403f810516da07441de863f012d074608286eb0dce1b9403f804704862d7c351869d014a33ba0c8c04719d6324c1648cd480f704dc029807b027f0ef415a407b8262011c03d8f7f00a60b840ac8ceb1926335432f813f136235ac1548d4882b31b9c37281050ee904de0988047054902f637386e50dd602f452d413180a60a2468386e5020a056203dc07b05122e5203dc053175e041437286e7008e2e445d386a316be20a4375807f01a60a945c281910dde090c17482e11a7e0ad45d18137072e145c5cc8b7d05e2073c098405380f6014c0e881d90c92354c6b5822319260a2468342238d420bcc37386e9097634bc23d90c909de18b45f241d980a6197a0e8c053175d01ee029804719d5014e02380531722131c671405383a2014c34f86a31aae192403d405380a607420c9cc8b051233f2029c6e70dd2047425a84c71a6a3494337864908f643240298d5709de2f740c98c8a83a31b9c3748ba70d4604742568b9d173e11ec864866f0c9213bc5bb805317662e140c9c2f30c5906465c28621173904860238191179a2f0c1648bc88233079c20f41138dd20dec789410b808e0a7a05ec2431245025e37386e50179011e08580470242025c2998739022604745ce4113853233f40238097053214cc39c81930241025e089812102161b9c36586c70dca194c29c8339012e2e7c69a82950232076204bc121021612b404b8ba68227042c08941218216089a023c10b008e044e147828d1729011e09086e70e3e1b940898299008e187c29c8d06808f048402386e70dca074429c8ca306722db433488f883a30894089c113021604145d741138242042c39186e516da07441ee811282431b2c363864f024243520e8c10b0dce1b9437481d08243042c39186e70dca1ba4147828717662ebc5c281050242160c0e8c47b01f22e72090c105021642345d186e70dca43243898b9d171a18843388b5a8217042c8468723024207442c141218dce1ba423d80670242131c08e8d24824304846a9410b80ce197c263807b896a34d2023c6e70d961b1c37486eb058e011c04982950ef20a1c592832700f6042c3be8b9e8217129c25a8b9c808f088c0238097853233f2023c2230216011c1638097174e08d669a84b51aa5088e0858047058e0464505809781b21c8c84690c90a12025404b801d0e921c7c37286e918be0fda08cc7230a6e046484681d1a192142208cc29919ee0a642568d06808f1c8c37386e917ba04645ea847b0b06) (q (ReplayFast.packedGroup 6 0x41541ed819f0fbd0536010820505ee08e20a1cc0904a104ae11e824319e201d2094c3150499045e2338c4e822b3b9481785ab204903e66ef85ab1bcd03c65de822281c7134403a409786da03fc29f80e2811f04ac0f7408b847604241234049808a16e4024808b011e1f4c405858b04a5023e2de824c811716fc12d40498b720b2a020c08900920114020824d0a9a03841118251000a081431f834d047a30c410b40898042045a024c35d00920fb41fa808f1dd603e2024c17700820934022802101c21c640248265012e164c3998bc50f961704266808b20ea3d5c64484630ade17fa024c177000a008408b87190046058c1118045008209342a6808f20aa0a4c14c8089051901060708049047a00841f986df00810126002871901e2058c02440f181c2007c047820504be097431f825106ba03c2085c24305c503e612e8bb904bd0386024808f00ea03841288f5505c503861ae800501c103c618e82d081c3042c38c8163011e01d4102825f04ba191c7aa8bb90a72222c12840ab863a199c355409f87da0ca40bb8045054e1dba047c021041d02261ae831d17720fd419482a7186a01d404482df1f12088a044cf05207501260108022808f153c02384d30b5e09cc2e18260808f09cc14f402b8c1a1f3426982968043088c00282050042069412f802b008a094c2a7817720aa096c02383f50465011e0108047009215246994049808e006c03a804906520d2c1ae81331156088a024c021008a006c03a82a70446183417982bb011e064c8354047808e0ca4153801b00ea00ac022809f044605dc82a860d0cf613344ce825a808f011404f8357040a00ac1f4834b008a05dc111836b20aa08f42e3825a8057008400d8075008a00ac19b82a70446183418d82f2805700840158049008e17dc46040498042006c0d2802b03ce011403a8049018a176a024c2230c1a0d741f882a705e500ae010802b1a66008418d8021041600842dc81b701fe006c03a8005040a0b6c449824c80571c6401081590b72006c36986e107e20a9c15d802b015602e409d820110920454024905302520c040a6814301e203840e6402b8dc20fc415386dd0da6011438c802102b2069400d89e500560c0404484530aa203c407c817f072605d2078c07505920552044c6e100420fc415d85b901e202240a6820b20a503c62dc81bb025203c42aa430188ba13aa015c6e107e216e4047802b00be41aa069c253026621aa010c111020a0084399905f01a5006e022801b0446060421382df0592183c5fd825a842f33c416f418b86023eea08ac18b13821db44604021820a16fc39380810042085c08a85ad0d79085e0828727010200844ce82170d9a0d9400e86bc8637082c460431988d201d2186c205041e090c1864313986e0c4c1088005062b0814084823886271e1412642118e6216e410886030e620052188c97d0a820a62186c223041e2fa412b43099bda0cb46cc42cf9c623df41678f1c860718343138c630cce0b52180cfc50b563b4a17fcb0b0cba2bfa17dc2df0cba01d217cc7d30b86094a061c525018500b605b802c810f10d4043401f80d2007a038c05900e10bde6b8825085eb03fc62e42e3800a0812031c06305ea0b8c75b42f58c6e116a031c0631d6e15e480f42e3882215e431c901c852f0a5c3fd829e83630014173408181023a140028e1702c2097a040c2e31d7608f4002808105c6088c0d88177008a0934880825a83630fc41a5836b040902060028e850446006c03a860d05ea08f419c86b70d661c842c28627010206c217acebb05c70ce417142f397ea096a171c2a70446006c03a860d210e19da0b0c7d3006e088c03a82e305ce108c165860d05e616440b042f3852e292c1578225009632fa086c10d044505862f4850502c10b9e01b822300ea16ec2e8808105ce1422175c5e70fa50b9e2318bbd047a0ce430686b307a20b82171c5bd0222023c17185d10102143a171c1110463095c04cc099040904461118253008a0b2c086c54f20b6096a003c59f000e0444118810c80a307cc028407580ea2d8a069c07501a5035603a80d481cf01d4073413380ea04ca0aac07502a9058603a8160818f01d406342df80ea2db216ec07506f104f603a813c85b701d41ba42d580ea1bba166c0751a8103e603a80f8859701d4210403f80ea00fa164c07515750b0603a8856813f01d404f42b780ea20aa159c07514110abe03a8af6855701d44f542a980ea295214fc07513410a6603a8930852f01d4542429380ea28da146c075154d0a2603a888c84f301d4417426f80ea248a136c07511e9099e03a88c884c301d44e3425f80ea29b212ec07516e9096e03a8aaa84af01d4518425380ea2c52128c07513c5093603a8ae6849701d44fc424980ea230a123c075140108ee03a8850847301d4453423580ea2392113c0751151089603a887a844701d45b941018df207cc1a6863f215e0db411f824507fe0ff4080842f064201142a7885d207e1b1429e844d03b5083e03a890e840b01d44bf415182a21e8a0ecc3e71c4d074638c835d01ad064e236819283930c644bb41bd8e360aaa0d2c73104220f8a0cac3472369064e23a823a83230aec21840eb86ba1c641078b8e81a7034c57380eb01fe042472388a681d71c640758ae7169e293c58a40eb8b6e03aa0bfcfab1f4a) (ReplayFast.packedGroup 6 0x14411f824507f6011426784f8809302dc12f809100ba01e4112804904f101e60488005040a01e402282f900ea02641078049800a081403c804505f2012403a82430c8e12141b584bd19b9026611a82af0096191a048c05d04a608e405b800700f201143e988b304ad01e617180450122017403c807504ba199c05b800701ce0b1c04c823900a2094c2a780e318fa095a071c1d300ea1b0411f854f0b920adc12b817b123e0fe407585b309b229da04cc0b7000e039c11c810b04ad02467428079800a081410780210b3e01742dd8075044601e43968d2d1bf6024444080ff043a0c7a03cc20f00ea090c010830300f20dc202ec09905c5012602480e105c6017407183690461038e088802100921bcc02ec04901c2095c10780e305c5012600280b704be08e4024820500ba04a408f40f1963e08f40784129816e001c8da810b047a062458f82dc823f012405b800704ad017605b8049000e039c00282050472095c03a80b7090e094c12e81c902160fd40c483fb077a41b402e410b823e10aa073c0b704bd023642c80208113001411c80750112097202ec05d05be10fc249849101cd0126024807504b60404233808c8203083c0858074811b03c403a40498202023403a804905c5040604680750cce12c425684a70202001409682d50909040603a8101127637e433e84cd222e088a080c2cb05d5023604684b1095a01d433380b704ba0ce40c280c70bda1f4a075c3f907f601d412e80e78d8208fc122805106a2076a046c487016e001c16682df011a0fd40c483bd20d9023624382cd05be00840468f9f01d6039c2dd816902ba06aa075c29101cf371c2578fee811b02dc003807508321dac140841d0ca204ec111808d163d01e607f8078816f00843c28253008a0be483987d304ba151405b40d398c6119c12d40b78b22179a057d05b044502b613b80208093191c1074047816e42e2010c2e3004208e41b48048804302b401082571d8e02b4023833505c20a9c39d87dd07ea05dc10484430e42065a056c047042209343e980af008202b430985972136118c84b8252815b02b434d80cd859204f2057c0eb015a01d433386c0815b09748398046813f165c03dc46900f5014619081f1085d011e02380510471022610280af041d01460028049849a094c10282bd0d0d011e0448051019a097c126825b008e083c1118bb907ea012412b835d013d012612f8047041e088c18e83d5000a081418680e700e9011e0038257000a08148da823d00920c5c11180ad00ea109c02382e08093001c12b8005040a480407f825f009210bc0f581b702ee1f0c11140ad8cce1e2204cc09900ea034c8da80ac8133001404c80ac819b00140568099044600140568051041e0ab410280cd04be04ac81d40cd844636ec16f40ad8082095a045c6611f6d0146028825c8113010412f818904ae0b8c024813880a30224028824d04a6425c2c587d2811309340028205002201d402880891cc648048da823901fe08f4121820f1726192c75d40898022014412b8e6301c208e2028c00500a209bc0448267000e0aac04582c12401022e00280510112099c003826f148a0f84080829281130144002826f08c6022c04482ab019a46d2045c00500a229141608a4b149e02b41544051849a0b8c028808901160f8412d810188c611ac03a83eb1d8e095a045c00501160142075c07501a7090c107408b841e0104231808b019b08f412183eb00e9022e06a836a80a3022c12680d308c6083c00280cd040a014411c40d3815a0932066c00512ce0a2413690371a623a0c03a40ad80220c62045c24d000e001410280ad019a022c52782b2819b00141029201000a04a2056c007000a08140568129240102b67428a1a80a304240284081891e1984265407b8cce1c2203cc4630319011e1e182de8087062c20284af1f6a3b442d58fae806f0f040238dbf00863e1c39083c106c242347e384bb006e3eb2023cf870e420f041b08009008e36d46dc908d097236cc01bc44f006e233a023cf870e420f041b084c1098e3e9c7d8844f064e423401bc0370a1e0134066866e806f1d94678847a80570a0c5854009801212d42568db8800f011401b80210e3200ac0bb8007008e04dc03c823904be1f4c0d182f5025101e601b8719008e04dc0d84047806e0204003835d06520a9c015817704461dbc12d4007800a00841028079040a001c03a82230c1a00dc38c89f305ce011c0b08a4a8057088c01b8081000e01d438c85d30e8a0cdc10282a700f627cc173802a80f700dc01080810ba608141f6834b02520db203cc129028500de03c8133006d01e61ae8078806f00dc12e822304a200141298021056e097c11c800700ea081403d81010fa501e6003802100ea097c11c803704ba088c1c08005040a02b415388211f120b2434086830502424c1fa842908560c840f6817300f102b600380750042097c11c8d6907e20ca4828817707ea10a42158317018e16d4169831f047a069a03cc3bd002d00de002800700ea0084102824d025211a4449400785c601e42ab8037000d01e6010823900f20932003c24d000a081412e8223004208e412f8369015a0d740c880eb078e0b7c7c482a71d021f4c2da8006815b0534010820504720934128834d04a6088c0a1863f01fe08f4056825b008a034c2a784d30c12)))) (q (q (ReplayFast.packedGroup 6 0x54c75181c302be39c407280591f8e3c7403c83811f0e09f405f877722ce46cc3c880131c6202047dd808b119e3ec428f840d02fa01cc1788fc91ebe3e6434b81d90095022e00a80810e423df402981651de6033c0a98ea30386057c7d38509094e0e8429b8fb1033206dc170875903ee07d40ec80b51f89020600380530b4226248468fa7094e3ec203cc007019e3c7401e8fc700a6168415a81251ebe3ec411082ed094e072c7d38fbb0b5226244f08e3104ea3e62026c0071b72014c2d080371f8e010426081251f4e1bec678847b0cde1a4c02687210b05014e003840300a501de0038bc10249014e0298fc3119e3e9c25e8fc680eb0a6c15c40539f863ec42588fc68097062c02240498a8a2592021c007008601a459e800512ce408c4e48f551a4623da021c005169a010c01cc039169a2b2c024804b08c642140c088f718a62d0c3308015169a295c353867f1691012e565909915f101265658b4d167a11a43338c63169100e64b3888f007200ac0848bd90b1a2be2021c0070b422be41bb83d31686006c247808a8037006c46784588073001c1bb8039000e2d3457c837707a62d0c247866100860ee47db4043969a198459e8c4f096e02845a44039800e2d345a186610b420f4c7e6403581b604ba015c00707a6005455b802b159600d44d78005128a0d3452281f300722b540218f7311b5010e003805315ca208c1858bcb15ba00fe247865d1f6d00e600380150b2229140f9806919ca2b9201ac007077e0afc0038acb20462adc57280150b2233a4522402b984a001a00ac007079e00d401c846908c600ac0248015000a025c1d88a4f160500e601590730092023401c854515ba19840f486a4807341cc01f40358072012401a907315c900fe0248ae48073012401a8ab7000e00ac2a2803500920234511858901022b7201ac035002a21f403b8006806b001c03c8a230b1230e2015c007011e0124565802b144616242b1855f08c611a42a58af1000e0244610402f81462b2a015c313002a01e40248acb0212223a014cd811cda12d473b40158412023c003872b088a00a400a8295088201243488335197a0024015802f0e6e34aa017c4e7005e0c8a00ac0070e56111419a800700521cac2208445060a288c00a853701ba057c3de873520de32f4017c0230fcd005600380490d22005465e8657003b16a467d4015800e1cac00a80290d22111400e81990092108c23d84e7136213d401c80351c5a3bbc7d5802f1f1900d625d8034807336f46d18d9b076635d40e38038806b36e47e280351de500ae00380190e56110408d816b197a2ac200ec00701b202548cc801d0d2200fa014c007013216fc3958441000a0124511837f002a02f404f80b903be21240af8045005209a404990a9008500a6003872b002a110404f81df0b7e0114511884902be02e403a8691009200ac4f080290b52010e276804e8057001c51185bf0e56110404f884902be077c0dc869101720c8c61b8c4d041a005404c84450086140c0258151005602740ff864504e1010e0038a230b7e1cac220809f1092057c0ef869101720c8c00a8042813f001c395810500ea0cc201ac1c700690266003872b037a0472046c691000d01e60028049128a02342318079000a25bc04bc00718460246368909a811f30dc003408d800e288c2c48005212e254a044c0070616187c7db4079a0e6001c0028049186e259c03c809f128901e60028049128211a40038049000a25044a780778836288a03accbd000d017601282410cad014615884c7097212b46e4404f809e014402e8075098203e46cb4075a00616ac76c405d898e12e40b3405180a2131c25c8dd080a3379c260900a809f0c242ad84bb0229012e0258dd11bce128c6ed404b809612ec2578ffe8097402c254901680931d3c00340418012344a01fc32709cd00861bb8006803f001c37d86ed18a5006e00387210d9100465858a87022e2c0a003c0410fa6001401f801b002202dc01080070472095c102859f04c6096c0468549008a104c111401b8082004401f801b0302096c12b87d3003e0974010803f00221504047820500363b1c900822d01fe0f7c23187af09fe01dc27b85fb0f790106008803f00420104047801b0302096c129820501aa01142e180968083177401f80110042010412d9021078e3a3c12c81f8808302dc2ee853f04a6031c0274011800a02dc12f8045007e014403a804100220be402e803f003e0044157804b04490106028820f04ba0c74024803f04b61504020823905ae22445bc405d8a9e00fc00882f900b901d6028820f04a600fc08682f904b6004412e854120890176057825a80a302b401f4049841e00fc12b80490022094c17c801f0a9e31f411c404984ae00fc1028195236a094411e8285019900fe073804900ea02dc01f805d04a6096c3e9859108ce14fc00282050bda031c070805104ad017602e807905f601d433380b7000e0624044846701e20972044c04904b501e6024807501a6088a01fc03f1d0a0176107822305c6012403a909f04b501462428237020100fe05b803f000e038404480e6807f0014028805d007e04048da405d81ce012403a8227062202ac4be403f809201d4124824b007e119c668405180420814379804901ce01d411c8351056e096c12b825d08ce46d408585410392) (q (ReplayFast.packedGroup 6 0x33a00ac0950102007402b808f0046005200ec053007a1b5404a801b00fe028c00e832907da0ad45c081d500660a74005818680672e6c115401d812a020400d807f0146007405a800b01be49640bc803306460182019c005029601740a0401d812a006c00280330482075c002801b012600f436980730e4201fc5cd826904520a8c0ab832707de0072019c005007a1b4c0398721012a006c03f82a5053a055c03b83ef0106027401b809b0cba0dca00dcd2700fe025401e86d500362da404683ed1702014c01a8cc703aa00ca029c07f0146029201ac07f007a006c3688d1501020164011803500a5016604a803d0daa006c3688d1507e6016405d80be80b3025401e86d5003602341f68b811a4e01fc5b480810bb200ce1dc803d0da20fcc0408001025e0a5401984ab095a07040544033810204d402c8033203e070480e8f4d0c722762019c59109863aa4019408d803600f436a80950132078c5c0808c813300f436883f30102025484d8d150daa006c69381030caa00145bd80a7004602840b780ed101a321a041c0010106130c2558fe481073fcc2568fe08037025402b8073007a1b440818d2700fe0264101801b00020394041853f01a9026601e86d11a2a01cc84d84631a4e025403f80a3014a0b0c07380eb010602b440c809881d7015c002803d0da20fcc11e8fa11eba3e5c3388979236a18fc4c540e7814601fc052809500ae26c400080e500e6020c056809b0132162c7e78fb30c6e3f32072cf9509563e6a030c05700c1007600e815a80c716342c88aca80c3018404d80ad00c632ca00ec01d2151035606a89a281c7012402140e18b86010a00ec24f00390366033838e806f0264234809c802b00546bc4007806e001a06ac01505b1034e1dd8006819f005410a406980d2001a066c0150589032e00a87b0819300540ec40c78616001a041c083000d030600a80c0818b005420440c3802a095205fc015042502f615f8006816f30ac00340b5802a16c2057c015018902b600a87568157430400340a7802a0772051c63d000d028600a885e813f0054831409d802a231204dc0151195026600a89b8812f3e1c00340959782001a048c0151499023e00a88ec811b00544f2408b802a041a040c407000d01fe201800680f3168c0034073a0d2001a038c6fd000d019e37d800680cb1c9c003405b802a294a02cc0151495015e00a841880a7005410d404d802a0d22025c01514c101061c58006807b0e140034033802a2642009c01514b900362d08006801700543364009805621b2001c3d3000d00060038003006e001c00a80091f6200f47be80130016005c17780030dfa0e0400080530b46054c0af8ea3028e0ea473880e501860d748618fc48013001c00183810016005c00080530b4642347dd803d1efa0bbc00980091b72054c0af81651d46051c7388ef301ca28440e181bf0a423f12004c0070006019c01b4003800e0054005801700a633fc01e80330082054c0af81651d4639c477980030c6a1bec185809b1f321064004908d027e0f9402540098ca21dac34a4003800e0054029804102a63a8c0b28ef303863f1c01e8f7d002600cc00580170b4600241918fbb1f62147c31d800d009a000a020c03d00160a8a01ec0070016000402985a1052a36e47e3804109823e9c467844f003e1de2019c0150a2a3df401980c51f3100ce009800b002e0bbc02d8053006606740cd874d001e3a8c0a98149029e36e473880c91de500ce02981cf038a3a8c0a78ef28027014c06580cf02ca3bca001c00b002e0bbc02981b302e6000c1d781e502a636e2005c01500020a2c6dc8057001618d414082871efa032c7e38041098200cc7d38fc902e21ce43a880c51f8a07ec7cc400b800e0a2c01b828b024a0102000c00700a6000418590230016054c0af81651d4639c477981c301ca004c03c828f1ef9004e003801500a6002c0a98ea302be39c40728f1d007a059477981c30002408c18585a3002e087c0048fbb00263ec4225818300e23e64026c58101f63f12009c007002a005c029800b02a600047e3902306162f2c1918fc9018a18e41d789d8801701341504001800209ac150801500163eec78e8001043e016c029815302be05947518e711de6070c01e80e5002601647d8844b030606a40388f990eee160418280bf1f8a0e0408c4059800e00540098fc700a6054c751815f1ce2039478e803d02ca3bcc035806d00163eec000821f00b6168402c863519e2026c3378f991f4e1e8c3108449058e029a02cc00700a616845e584e1119e3f241ed80751f4d004e5d0800080174234000826b001600260038053211a3ec42d08fc70012020431d84a702a6057c0b2806b1c622c2c7d38ea31ce23bcc4c3848d091213bc24c400b853a19441838c968003001c0298017009a057c0b2828f1ce23bcc7e380130df61a4c00080811c620b3c3a382e9034220c2000c007002a013400986fb04fe0a046788fc7051e3df402981651de601b478e85a319fe001402c8fa70c42129c7d88033000205c424b800b081201fc0254059800e00547dd86fb050233c402981651de6033c0a98ea3038601640358f1d0b4233fc00280651caa044c7d881212142147c02584e507d23e643f78f5e8097001c02985a3008a17440c54013800e0054026828f1efa014c0b28ef3019e) (ReplayFast.packedGroup 5 0x1a42c4802102d607ac2f48038801f004c005802d003e0a2c3da400b80260ee40058015005a059414582950056005c000801d0a3600cc00d848f00623a7c704800f035d006e016823d006a004c0348005003500ce016800b051608f401a801300d20014057871501d2006e00d863f13b10076009802d00160a2c0348035008600740748032808700b4005828b002e004c034803502da00ca005c7b5002600b412c8069024a0c8c00582a2805b00d400a800d00260fac231802b00d2162400280010072151484b8ae48057004c034803515f201345894013808e00b4009801500562c0c32e804300ca0034008cab708d200542c48d090022047461c887c808716240068ab700f62c4a015c015001a00d4016848f00562b5432e804900860134572402b806a010c025802b009b1514000402b80562d82025c02d091e012400a8589212e12e4000404980ca0222023c0150b1200144b7800d128a148c4a9402d802600542c48b57001a2b742918b0a805700542c48522802700d4063801301c60002009c015001a012400980010a8a00ac00280c700ce0104390871b002a1624016807d008e0364134804b00a60134152815f036e05dc02b8509099a01143e581e11565015e033835301a60482026c721016a002c060804d237e043c1d6808480a7031c14e82a101ba0132025c27f10221942023c66f18b100b603380c7002a00140b2820703fa011c005809f24b200b4150861b0161011e00282a3054a09ec058402b80ce010439080c70f8e26748548055099a1af402f8177008a1f2c57240138092031c00a8589000a014c023801316c2012c00440138092011c00a85890056004c2f681f31131014e00a854516c200342a28009002a1624002804b88d2229461c897c805700542c4807b005621c2024c0350085011e0068014807b3eb47d184b51b6500d603c8015802a0002019cb430a8a2daa011c04b0a8a016a00ec0470d2d005603f8015119e007426184ab1f6d007603f8015119e37fa00ac01500fe00747d48ef509463ecc3ac8fcb0bfe178c021401d802a01fc25b84ab1f460c8c3ac85ff09563e8c2988fab0bbe010a00dc9670a8a25c200ac07f025e00f40118081012a01cc36a8015003a1b4c390801b00fe055c1f7803300c601142e880e11fe240c404e865d013500ce0408af9012a008c056807f010201cc01e86d5002a007439080a301060f7402480008047020404a8073007a1b5400a801d0e4201fc05183ed065202940bb82b51632036c06781ad008a008c2c180010066012457c403381c242c2011c08100fe03a458592271685007602b808f015e1db404380c305ca))) (q (q (ReplayFast.packedGroup 4 0x3845894011802200540058071015600342c482b900ea07a403d87090aba152c17f4011801601c40558015001a162404b800717a20a74390815300d6057c0b2827d07d60fcc1d3822f08c60e6c07e809101920ccc02282e1237600ec10c80110aba07a2008c00b07023aac73c8ef90f7e38da007cef11dee1604748400b8026031c034806500160054002800f001a006c00c865d007e00444a940198036004c005801502a60524063800f00520034002897515ba048c23480190079006e009800b002a054c0a480c7001e00a40068069000a2c0c5ab83b1091e00647db8db5098200f200cc00b002a05240a78b81036a004c0a9800d018e01a400290a908f6195c58287728027002c009800f003a1ed2009c019002a003400e800b003e004c328813b0282000402a80508027002c00a8b810032007c006801d0036231c0a080b9002500660058019061e022a00cc00b1702007400c88c7028202e43da8013a11a1ce4009401980160054010806700821c6c006801d004a006401380f501ee03cc09880d70c26015401e8037024d008600e81250f69007600581530029006e846802700aa1d24009c04f0089003e1938323004e02e40a0400b802600d4015800b016e184c84d800f00ce1c6c01680150e72125c29d804501c2007c14580ef000a) (ReplayFast.packedGroup 3 0x340088013001601c4140806b00da0d6c41c8963164a3a1c38e818f08ae19bc0bf8044802f003c0638015001a0004004816502be004c2c48e5712220312000c015001e003400080130b1200142a28967159601ec0178bd8802733c4145801e8023003c0058071050201ac059400f8ba2003c005807101560292007c00b00e200541c080110026054c0a3828b02ca20e42f9801703a2033419180e900022c2c0a2800f07960bf40688173038e070c7534013800e002a008c00b0022001c18b800b00e202ac00a8153051e20e42f983a303a20fd40668323000203a421480228023002c03880ab00223f4c7ea804502e2)) (q (ReplayFast.packedGroup 1 0xa041ad806f12c64184065891a8003003c00980c7002a001400680010012005c0088895021225aa008c00f018e00540068001001211a400a800f02a6) (ReplayFast.packedGroup 0 0x6002c05e800b000e003c00a800102a6057c0b2800b012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41519 : (runProg 6 (evenMask 217) (s41519,get4 s41519 0) p41519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h104 h107 h109 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41519 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4467 u63 63) u127 127),(R Z7801 u116 116),(R u1 Z5 1)⟩,⟨Z788,Z5549,Z788,Z788⟩,⟨Z1564,Z6144,Z1564,Z1564⟩,⟨Z2503,Z6893,Z2503,Z2503⟩⟩,⟨⟨Z270,(R (R Z5032 u109 109) u117 117),Z270,Z270⟩,⟨(R u84 Z952 84),(R Z5719 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1762 u100 100),Z6370,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2828,(R Z7153 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z446,Z5304,Z446,Z446⟩,⟨(R u71 Z1158 71),(R Z5805 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,(R Z6554 u28 28),Z1955,Z1955⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7469 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z620,Z5418,Z620,Z620⟩,⟨Z1341,Z5968,Z1341,Z1341⟩,⟨Z2207,(R Z6738 u28 28),Z2207,Z2207⟩,⟨Z3441,(R Z7694 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4695 u117 117),(R Z7830 u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5577 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1605 u127 127),Z6208,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2576,(R Z6949 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z313 7),(R Z5052 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5746 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1817 u107 107),Z6416,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2888,(R Z7251 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z480 76),Z5347,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1202,(R Z5826 u109 109),Z1202,Z1202⟩,⟨(R u7 Z1992 7),Z6604,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z663,Z5462,Z663,Z663⟩,⟨Z1387,Z6004,Z1387,Z1387⟩,⟨(R u76 Z2284 76),(R Z6791 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3503,(R Z7740 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4958 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,(R Z5613 u117 117),Z881,Z881⟩,⟨(R Z1655 u94 94),Z6260,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2630,(R Z7017 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z335 7),Z5229,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u36 Z1834 36),Z6462,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u57 Z2946 57),(R Z7297 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z545 u107 107),Z5379,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1225 84),Z5844,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2042 36),Z6652,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3323,(R (R Z7595 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),Z5488,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1430 76),Z6044,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6848,Z2401,Z2401⟩,⟨Z3645,(R (R Z7757 u28 28) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z5644,Z907,Z907⟩,⟨Z1706,Z6316,Z1706,Z1706⟩,⟨(R u36 Z2672 36),Z7078,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R Z386 u104 104),(R Z5279 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1897,Z6512,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z7381 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z588 76),Z5398,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1277 121),(R (R Z5861 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6696 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7648 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5507 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6086,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2461,Z6871,Z2461,Z2461⟩,⟨Z3825,Z7778,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4602 u107 107),(R Z7808 u104 104),(R u1 Z11 1)⟩,⟨(R u76 Z796 76),(R Z5557 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1579 u63 63),Z6160,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩⟩,⟨⟨Z290,Z5037,Z290,Z290⟩,⟨(R u84 Z998 84),(R Z5730 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1767 36),Z6380,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2850 u63 63),(R Z7168 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z459,(R (R (R Z5309 u63 63) u117 117) u127 127),Z459,Z459⟩,⟨(R u71 Z1167 71),(R Z5809 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6564 u28 28) u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7481 u104 104) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z626,Z5426,Z626,Z626⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨Z2242,Z6757,Z2242,Z2242⟩,⟨Z3447,(R Z7713 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4721,(R Z7843 u104 104),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z5582 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6220,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6975,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z319 71),Z5206,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1025,(R (R Z5751 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u36 Z1822 36),(R Z6432 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7255 u28 28) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z484,(R Z5364 u107 107),Z484,Z484⟩,⟨(R Z1207 u20 20),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),(R Z7557 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5468,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1391,(R Z6012 u104 104),Z1391,Z1391⟩,⟨Z2308,Z6811,Z2308,Z2308⟩,⟨Z3519,(R Z7744 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4968,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z5623 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R Z6276 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z7032 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z5245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z5772,Z1077,Z1077⟩,⟨(R u36 Z1838 36),Z6472,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u121 Z2950 121),Z7304,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5383 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1232,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1232,Z1232⟩,⟨Z2083,(R Z6666 u116 116),Z2083,Z2083⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5493 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1435 84),Z6054,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2412,Z6856,Z2412,Z2412⟩,⟨Z3666,(R (R Z7762 u28 28) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5016,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z915,Z5650,Z915,Z915⟩,⟨(R u36 Z1726 36),Z6334,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2680 36),(R Z7118 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5285 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5789 u107 107) u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6524,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),Z5403,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1288,Z5866,Z1288,Z1288⟩,⟨Z2177,Z6708,Z2177,Z2177⟩,⟨Z3388,(R Z7655 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z754,Z5518,Z754,Z754⟩,⟨Z1490,Z6100,Z1490,Z1490⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6876 u104 104) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3947,(R Z7782 u104 104),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4633 u109 109) u117 117),(R Z7813 u116 116),(R u1 Z16 1)⟩,⟨Z800,(R (R Z5562 u109 109) u117 117),Z800,Z800⟩,⟨Z1585,Z6176,Z1585,Z1585⟩,⟨(R u57 Z2524 57),(R Z6922 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z294 u69 69),Z5042,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1004 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1779,Z6392,Z1779,Z1779⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7192 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z469 76),Z5317,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1975 u118 118),Z6576,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3119 u116 116),(R Z7491 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5436,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1369,Z5986,Z1369,Z1369⟩,⟨(R u36 Z2247 36),(R Z6769 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3471,(R Z7728 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4936 u63 63) u127 127),(R Z7849 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5586 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z6232,Z1637,Z1637⟩,⟨(R Z2611 u118 118),(R (R Z6996 u28 28) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z327 71),Z5217,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R (R Z5757 u107 107) u117 117),Z1044,Z1044⟩,⟨(R u36 Z1826 36),(R Z6442 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7262,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z493,Z5371,Z493,Z493⟩,⟨(R u84 Z1215 84),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2021 71),Z6628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),(R Z7578 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,(R (R Z5473 u107 107) u109 109),Z683,Z683⟩,⟨(R u84 Z1422 84),(R Z6024 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6832,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R (R Z7749 u28 28) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4977,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,(R (R (R Z5631 u63 63) u109 109) u127 127),Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z6288 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z7068,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z5270,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z6480,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R Z7355 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5388 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1245 57),(R Z5853 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),(R Z6680 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7624 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5498 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u76 Z1439 76),(R Z6064 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6860,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3692,(R (R Z7766 u28 28) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z5710,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z6348,Z1746,Z1746⟩,⟨Z2735,(R (R Z7132 u28 28) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),Z5293,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5796 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z6532,Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z596 76),Z5409,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2186,Z6715,Z2186,Z2186⟩,⟨Z3415,Z7659,Z3415,Z3415⟩⟩,⟨⟨Z772,(R Z5533 u107 107),Z772,Z772⟩,⟨(R Z1498 u94 94),Z6114,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2484,Z6885,Z2484,Z2484⟩,⟨(R (R Z4310 u63 63) u127 127),Z7791,(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4669 u63 63) u127 127),(R (R Z7825 u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z804,Z5570,Z804,Z804⟩,⟨(R Z1601 u127 127),Z6192,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2547 121),Z6928,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5046 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1013 84),Z5741,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6404,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7211,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z476,(R (R Z5326 u63 63) u127 127),Z476,Z476⟩,⟨Z1191,(R (R Z5819 u109 109) u117 117),Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z6592,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7518,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z652,(R Z5455 u107 107),Z652,Z652⟩,⟨Z1379,Z5994,Z1379,Z1379⟩,⟨Z2254,(R Z6777 u116 116),Z2254,Z2254⟩,⟨Z3495,(R (R Z7736 u28 28) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4948 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5607 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,Z6244,Z1649,Z1649⟩,⟨Z2620,Z7001,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z5222,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,(R Z5761 u109 109),Z1051,Z1051⟩,⟨(R u36 Z1830 36),Z6450,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u57 Z2939 57),(R Z7283 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z5375,Z519,Z519⟩,⟨(R u84 Z1221 84),Z5840,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2035 36),Z6644,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u76 Z1426 76),Z6036,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),(R (R Z6843 u28 28) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3609,(R Z7753 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4990 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),Z5640,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),Z6300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z7073,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z363 71),Z5275,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z5780,Z1103,Z1103⟩,⟨Z1888,Z6492,Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z7372 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5393 u109 109) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1270 121),(R Z5857 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z6688 u104 104),Z2145,Z2145⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5502 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1461,Z6076,Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u127 127),Z6865,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3818,(R Z7771 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z262,(R Z5026 u107 107),Z262,Z262⟩,⟨(R u84 Z945 84),Z5715,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1758,Z6358,Z1758,Z1758⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7136 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),Z5298,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6544 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),(R Z7452 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,(R (R (R Z5414 u63 63) u117 117) u127 127),Z606,Z606⟩,⟨(R Z1337 u94 94),Z5956,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2196,(R Z6726 u104 104),Z2196,Z2196⟩,⟨Z3425,(R Z7687 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z782,Z5540,Z782,Z782⟩,⟨Z1555,Z6126,Z1555,Z1555⟩,⟨Z2493,Z6889,Z2493,Z2493⟩,⟨Z4342,Z7797,Z4342,Z4342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4550 u63 63) u127 127),(R Z7803 u104 104),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),(R (R Z5550 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1574,Z6148,Z1574,Z1574⟩,⟨(R Z2504 u104 104),Z6894,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z271,(R Z5034 u109 109),Z271,Z271⟩,⟨Z958,(R Z5722 u107 107),Z958,Z958⟩,⟨Z1763,Z6372,Z1763,Z1763⟩,⟨Z2829,(R Z7156 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z450,Z5305,Z450,Z450⟩,⟨(R u71 Z1161 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z6556 u28 28),Z1957,Z1957⟩,⟨Z3071,Z7470,Z3071,Z3071⟩⟩,⟨⟨Z621,Z5420,Z621,Z621⟩,⟨Z1352,Z5972,Z1352,Z1352⟩,⟨Z2208,Z6741,Z2208,Z2208⟩,⟨Z3443,(R (R Z7695 u28 28) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4705 u63 63) u127 127),Z7831,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5578,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6954 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5748 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u36 Z1819 36),Z6422,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2897,(R (R Z7252 u28 28) u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z481 76),Z5350,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1203 u20 20),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),Z7531,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5463 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1388,Z6006,Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z6796 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3505,(R Z7741 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4961,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,Z5615,Z882,Z882⟩,⟨(R Z1656 u94 94),Z6264,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2631,(R Z7027 u104 104),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z336 7),Z5233,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5768,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u36 Z1835 36),Z6464,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z573 76),Z5380,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1226 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,(R Z6656 u104 104),Z2044,Z2044⟩,⟨Z3324,(R Z7596 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),Z5489,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1431 84),Z6046,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z6849,Z2402,Z2402⟩,⟨Z3649,(R (R Z7759 u28 28) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R (R Z5646 u63 63) u127 127),Z908,Z908⟩,⟨Z1712,Z6324,Z1712,Z1712⟩,⟨(R u36 Z2674 36),Z7079,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z387,(R Z5282 u107 107),Z387,Z387⟩,⟨(R Z1125 u118 118),Z5786,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1898,(R Z6514 u104 104),Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R Z7388 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5399 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1279 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6698,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7649 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5508 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1484,Z6092,Z1484,Z1484⟩,⟨Z2463,(R Z6872 u116 116),Z2463,Z2463⟩,⟨Z3854,Z7779,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4603 u107 107),(R Z7809 u104 104),(R u1 Z13 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1580,(R Z6162 u116 116),Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R Z6899 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,(R Z5038 u117 117),Z291,Z291⟩,⟨(R u84 Z999 84),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1768 36),(R Z6382 u104 104),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2851 u63 63),Z7173,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z461 u12 12),Z5310,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1972 u104 104),(R Z6566 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7483,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z628,(R Z5427 u117 117),Z628,Z628⟩,⟨Z1359,Z5980,Z1359,Z1359⟩,⟨Z2243,(R Z6759 u104 104),Z2243,Z2243⟩,⟨Z3449,(R Z7723 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4729 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z843 65),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6224,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,(R Z6982 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5207 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1027,(R (R Z5752 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u36 Z1823 36),Z6434,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7256 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z485,(R Z5365 u109 109),Z485,Z485⟩,⟨(R u84 Z1209 84),(R (R Z5832 u109 109) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),Z6616,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),(R (R Z7559 u104 104) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z679,(R Z5469 u117 117),Z679,Z679⟩,⟨Z1392,Z6016,Z1392,Z1392⟩,⟨Z2310,(R Z6813 u104 104),Z2310,Z2310⟩,⟨Z3521,(R Z7745 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4971 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),Z6278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z7058 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5246 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5773 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R u36 Z1839 36) u164 164),(R Z6474 u104 104),(R (R u36 Z1839 36) u164 164),(R (R u36 Z1839 36) u164 164)⟩,⟨(R u121 Z2951 121),Z7316,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5384 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1235,Z5850,Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z6668 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,(R Z7613 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u76 Z1436 76),Z6056,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2423,Z6857,Z2423,Z2423⟩,⟨Z3670,(R Z7763 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5017 u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z917,(R (R Z5651 u63 63) u127 127),Z917,Z917⟩,⟨Z1729,Z6340,Z1729,Z1729⟩,⟨(R u36 Z2683 36),(R Z7128 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5288 u109 109) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R (R Z5790 u107 107) u109 109),Z1129,Z1129⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6526 u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7434 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),Z5405,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5867 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2180,(R Z6710 u116 116),Z2180,Z2180⟩,⟨Z3390,Z7656,Z3390,Z3390⟩⟩,⟨⟨Z758,Z5519,Z758,Z758⟩,⟨(R Z1495 u94 94),Z6104,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6879 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4221 u109 109),(R Z7785 u116 116),(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7815 u116 116),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),(R Z5563 u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1590,Z6180,Z1590,Z1590⟩,⟨(R u121 Z2535 121),Z6924,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z5043 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1007 84),Z5738,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,(R Z6394 u116 116),Z1782,Z1782⟩,⟨(R (R Z2873 u117 117) u127 127),Z7193,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),Z5320,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6580,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3120,(R Z7502 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5437,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1372,Z5988,Z1372,Z1372⟩,⟨Z2248,Z6771,Z2248,Z2248⟩,⟨Z3472,(R Z7733 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4941,Z7850,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5598,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,Z6234,Z1638,Z1638⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6997 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5218 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R Z5758 u107 107),Z1046,Z1046⟩,⟨(R u36 Z1827 36),(R Z6444 u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z7273 u104 104),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5372 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1217,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1217,Z1217⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3315 u127 127),(R Z7588 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z689,(R Z5474 u107 107),Z689,Z689⟩,⟨(R u76 Z1423 76),Z6026,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6840 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R Z7750 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4978 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z5633,Z899,Z899⟩,⟨(R u65 Z1694 65),Z6292,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z7070,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z5271,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5777,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z6484,Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1248 57),Z5854,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7625 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R Z5499 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6068,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6861 u116 116),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3696,(R Z7767 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),Z5712,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨Z2738,(R Z7133 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R Z5294 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R Z6536 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z597 76),Z5410,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1322,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1322,Z1322⟩,⟨Z2187,Z6716,Z2187,Z2187⟩,⟨Z3418,(R Z7668 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z774,(R Z5534 u109 109),Z774,Z774⟩,⟨Z1499,Z6116,Z1499,Z1499⟩,⟨Z2486,Z6886,Z2486,Z2486⟩,⟨Z4319,(R Z7792 u116 116),Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4670 u63 63) u127 127),Z7827,(R u65 Z22 65)⟩,⟨Z808,(R (R Z5571 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1602 u127 127),(R Z6196 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6936 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5047 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1017 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1814 u100 100),Z6408,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2878,(R Z7217 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z477 76),Z5327,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1196,(R Z5821 u109 109),Z1196,Z1196⟩,⟨(R u7 Z1986 7),(R Z6596 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3195 126),(R Z7522 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z653,(R Z5456 u109 109),Z653,Z653⟩,⟨Z1381,Z5996,Z1381,Z1381⟩,⟨(R u36 Z2256 36),(R Z6783 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3498,(R Z7737 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4950,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z5608 u107 107),Z859,Z859⟩,⟨Z1652,Z6248,Z1652,Z1652⟩,⟨Z2623,Z7006,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z5224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,(R Z5762 u109 109),Z1054,Z1054⟩,⟨(R u36 Z1831 36),Z6452,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2940 57),(R (R Z7285 u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z520 76),Z5376,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1222,Z5841,Z1222,Z1222⟩,⟨(R u36 Z2036 36),(R Z6646 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3320,(R (R Z7592 u28 28) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z703 u94 94),(R Z5483 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1427,Z6038,Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z6844 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,(R (R Z7754 u28 28) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),Z5641,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),Z6304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z7074,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5276 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z5781,Z1105,Z1105⟩,⟨Z1893,(R Z6496 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z7373,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5395 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1271 121),(R Z5858 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6690,Z2151,Z2151⟩,⟨Z3375,Z7636,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R Z5504 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1464,Z6080,Z1464,Z1464⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6866,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3821,Z7772,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z267,(R Z5027 u107 107),Z267,Z267⟩,⟨(R u84 Z947 84),(R (R Z5716 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1759 u100 100),Z6360,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7142,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),Z5301,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R Z5802 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6548 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z7463 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,Z5415,Z609,Z609⟩,⟨Z1338,Z5960,Z1338,Z1338⟩,⟨Z2198,(R Z6729 u116 116),Z2198,Z2198⟩,⟨Z3427,(R Z7690 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5541 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1556,Z6128,Z1556,Z1556⟩,⟨Z2499,Z6890,Z2499,Z2499⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7798 u104 104),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4594 u107 107),Z7804,(R u1 Z7 1)⟩,⟨(R u76 Z791 76),(R Z5552 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1577 u63 63),(R Z6152 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2505 u104 104),Z6895,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z288,(R (R (R Z5035 u63 63) u109 109) u127 127),Z288,Z288⟩,⟨Z969,(R Z5723 u107 107),Z969,Z969⟩,⟨(R Z1764 u100 100),Z6374,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2837,(R Z7164 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z457,(R (R Z5306 u63 63) u127 127),Z457,Z457⟩,⟨(R u71 Z1163 71),(R (R Z5807 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,(R Z6560 u28 28),Z1959,Z1959⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7472 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z623,(R Z5422 u107 107),Z623,Z623⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨Z2209,(R Z6743 u104 104),Z2209,Z2209⟩,⟨Z3445,(R Z7696 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4706 u63 63) u127 127),(R (R Z7835 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R (R Z5580 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1614,(R Z6216 u104 104),Z1614,Z1614⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6961 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5055 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u36 Z1820 36),Z6424,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7253 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5351 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1205 u20 20),(R (R Z5828 u109 109) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6610 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z7547 u104 104),(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5466,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1389,Z6008,Z1389,Z1389⟩,⟨(R (R Z2289 u100 100) u107 107),Z6798,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3506,(R Z7742 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4964,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R (R Z5616 u63 63) u127 127),Z884,Z884⟩,⟨(R Z1658 u94 94),Z6268,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2632,(R Z7028 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5234 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5769,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u36 Z1836 36),Z6466,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7299,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5381 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1227 84),(R Z5847 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2047 36),Z6658,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3325,Z7598,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R Z5490 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1432 76),Z6048,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2403,(R Z6851 u104 104),Z2403,Z2403⟩,⟨Z3651,(R (R Z7760 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5012 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R Z5647 u117 117),Z909,Z909⟩,⟨(R u36 Z1723 36),Z6328,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2677,(R Z7097 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),(R Z5283 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5787 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6516 u104 104),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7390 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5401,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1280 121),(R Z5863 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6700,Z2164,Z2164⟩,⟨Z3385,(R (R Z7650 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z5513 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1485,(R Z6094 u116 116),Z1485,Z1485⟩,⟨Z2472,(R Z6874 u104 104),Z2472,Z2472⟩,⟨Z3866,(R Z7780 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4614 u107 107),(R (R Z7810 u104 104) u116 116),(R u1 Z14 1)⟩,⟨Z798,(R Z5559 u109 109),Z798,Z798⟩,⟨Z1582,Z6168,Z1582,Z1582⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z5040,Z292,Z292⟩,⟨(R u84 Z1001 84),Z5733,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1770 36),(R Z6384 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2857,(R Z7178 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5311 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5811 u107 107) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6568 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3107,(R Z7484 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z631,Z5428,Z631,Z631⟩,⟨Z1360,Z5982,Z1360,Z1360⟩,⟨(R u36 Z2244 36),(R Z6762 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3469,(R (R Z7725 u104 104) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4730 u63 63) u127 127),(R Z7845 u104 104),Z35⟩,⟨(R u65 Z845 65),Z5584,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6226 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6993 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5213 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1032,(R Z5754 u107 107),Z1032,Z1032⟩,⟨(R u36 Z1824 36),Z6436,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2913,Z7258,Z2913,Z2913⟩⟩,⟨⟨Z486,Z5366,Z486,Z486⟩,⟨Z1212,(R (R Z5833 u109 109) u117 117),Z1212,Z1212⟩,⟨(R u71 Z2018 71),Z6620,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3304 126),Z7563,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z680,Z5471,Z680,Z680⟩,⟨Z1393,Z6020,Z1393,Z1393⟩,⟨Z2313,(R Z6816 u116 116),Z2313,Z2313⟩,⟨Z3524,(R (R Z7746 u28 28) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4972,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z5625 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1678 1),Z6280,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u116 116),Z7060,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5267 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z5774,Z1082,Z1082⟩,⟨Z1871,(R Z6476 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7322 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5386 u107 107) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1239 57),(R (R Z5851 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6672,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z7614,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z5496,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6058,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2425 u63 63),(R Z6858 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3689,(R (R Z7764 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5018,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z928,(R (R Z5652 u63 63) u127 127),Z928,Z928⟩,⟨Z1743,(R Z6342 u116 116),Z1743,Z1743⟩,⟨Z2731,(R Z7130 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z418 65),(R Z5290 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z6528 u116 116),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z3018,Z7437,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z594 76),Z5406,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5868 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2183,(R Z6712 u116 116),Z2183,Z2183⟩,⟨Z3412,Z7657,Z3412,Z3412⟩⟩,⟨⟨Z761,(R (R Z5520 u63 63) u127 127),Z761,Z761⟩,⟨(R Z1496 u94 94),Z6108,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6881 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4249 u63 63) u127 127),(R Z7787 u104 104),(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7823 u104 104),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1591,Z6184,Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z296 u69 69),Z5044,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1008 84),(R Z5739 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,(R Z6396 u116 116),Z1791,Z1791⟩,⟨(R (R Z2875 u117 117) u127 127),Z7199,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z472,Z5322,Z472,Z472⟩,⟨Z1177,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1177,Z1177⟩,⟨Z1977,(R Z6584 u104 104),Z1977,Z1977⟩,⟨(R Z3121 u116 116),Z7503,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5442 u63 63) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1373,(R Z5990 u28 28),Z1373,Z1373⟩,⟨(R u36 Z2250 36),Z6772,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3475,(R Z7734 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4946,(R Z7851 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z5601,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1640,Z6236,Z1640,Z1640⟩,⟨Z2613,(R (R Z6999 u28 28) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z5220,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1047,(R Z5759 u107 107),Z1047,Z1047⟩,⟨(R u36 Z1828 36),Z6446,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z7276 u116 116),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5373 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1219 84),Z5838,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2023 71),(R Z6634 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z7589 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),(R Z5475 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1424,Z6028,Z1424,Z1424⟩,⟨(R u126 Z2386 126),(R Z6841 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,(R Z7751 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,(R Z4983 u109 109),Z88,Z88⟩,⟨(R u84 Z901 84),Z5636,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6294,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z7071,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z5272,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5778 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1883,(R Z6486 u116 116),Z1883,Z1883⟩,⟨(R u121 Z2957 121),(R Z7358 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5390 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1265 121),Z5855,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z6684 u104 104) u116 116),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3357,(R Z7630 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z5500,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6863,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3754,(R (R Z7768 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R Z5713 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1756,Z6354,Z1756,Z1756⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7134 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z427 65),Z5296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5799 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z6538 u28 28),Z1931,Z1931⟩,⟨(R u57 Z3032 57),(R Z7449 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5411 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1328,(R (R Z5872 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2188,(R Z6721 u28 28),Z2188,Z2188⟩,⟨Z3422,(R (R Z7680 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z779 u12 12),Z5535,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨Z2487,Z6887,Z2487,Z2487⟩,⟨(R Z4334 u107 107),Z7793,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4686,(R Z7828 u116 116),(R u65 Z23 65)⟩,⟨Z811,Z5575,Z811,Z811⟩,⟨(R Z1603 u127 127),Z6200,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2560,Z6938,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),Z5048,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5743 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6410 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2884,Z7220,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z478 76),Z5334,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1197,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1197,Z1197⟩,⟨(R u7 Z1987 7),Z6600,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3198 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z654,Z5457,Z654,Z654⟩,⟨Z1384,Z5998,Z1384,Z1384⟩,⟨(R u36 Z2259 36),Z6786,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z5611,Z864,Z864⟩,⟨(R Z1653 u94 94),Z6252,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2625,(R Z7011 u104 104),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5227 u109 109),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1070 u69 69),(R (R Z5764 u109 109) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u36 Z1832 36),(R Z6456 u28 28),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u57 Z2941 57),(R Z7288 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5377,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1223,(R (R Z5842 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2038,(R Z6648 u116 116),Z2038,Z2038⟩,⟨Z3321,(R Z7593 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z704 u94 94),(R Z5486 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6040,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2393 126),(R Z6845 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R Z7755 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5003 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5642 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),Z6308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2669 36),Z7075,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5277 u107 107) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R (R Z5782 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1894,Z6500,Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z7375 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6692,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3376,(R Z7643 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6082 u104 104),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2454,(R Z6867 u116 116),Z2454,Z2454⟩,⟨Z3823,(R Z7774 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z5028 u63 63) u107 107) u127 127),Z268,Z268⟩,⟨(R u84 Z948 84),(R (R Z5717 u107 107) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1760 u100 100),(R Z6364 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2825,(R Z7147 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z436,(R (R Z5302 u63 63) u127 127),Z436,Z436⟩,⟨(R u7 Z1148 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6550 u28 28) u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z7464,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R (R Z5416 u63 63) u127 127),Z615,Z615⟩,⟨(R Z1339 u94 94),Z5962,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2202,Z6732,Z2202,Z2202⟩,⟨Z3428,(R (R Z7692 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z785 76),Z5545,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1558,(R Z6132 u28 28),Z1558,Z1558⟩,⟨(R Z2501 u104 104),(R Z6891 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z4414,Z7799,Z4414,Z4414⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4595 u107 107),(R Z7806 u116 116),(R u1 Z10 1)⟩,⟨(R u76 Z795 76),(R Z5553 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1578 u63 63),Z6154,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2506 u104 104),(R Z6896 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z289,Z5036,Z289,Z289⟩,⟨(R u84 Z997 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z6376,Z1765,Z1765⟩,⟨Z2848,(R (R Z7165 u104 104) u116 116),Z2848,Z2848⟩⟩,⟨⟨Z458,(R Z5308 u117 117),Z458,Z458⟩,⟨(R u71 Z1165 71),(R Z5808 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1968,(R (R Z6562 u28 28) u116 116),Z1968,Z1968⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7479 u104 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z625,(R Z5423 u109 109),Z625,Z625⟩,⟨Z1355,Z5976,Z1355,Z1355⟩,⟨(R Z2210 u171 171),(R Z6746 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3446,Z7698,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4709 u117 117),(R Z7838 u116 116),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z5581 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6218,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6972 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5056 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5750,Z1023,Z1023⟩,⟨(R u36 Z1821 36),Z6428,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7254 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z483,Z5363,Z483,Z483⟩,⟨Z1206,(R Z5829 u109 109),Z1206,Z1206⟩,⟨(R u7 Z1996 7),(R Z6612 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),Z7553,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5467,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1390,(R Z6010 u104 104),Z1390,Z1390⟩,⟨Z2306,(R Z6808 u28 28),Z2306,Z2306⟩,⟨Z3517,(R (R Z7743 u28 28) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4965 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),(R Z5618 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨Z2655,(R (R Z7029 u104 104) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),(R Z5239 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R Z5770 u117 117),Z1076,Z1076⟩,⟨(R u36 Z1837 36),Z6468,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u121 Z2949 121),Z7300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5382 u107 107) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1228,(R Z5848 u117 117),Z1228,Z1228⟩,⟨Z2054,Z6664,Z2054,Z2054⟩,⟨Z3326,(R Z7603 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z5492,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6052,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2408,(R Z6854 u116 116),Z2408,Z2408⟩,⟨Z3663,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z5015,Z141,Z141⟩,⟨Z910,(R (R (R Z5649 u63 63) u117 117) u127 127),Z910,Z910⟩,⟨(R u36 Z1724 36),(R Z6332 u104 104),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2678 36),(R Z7108 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5788 u63 63) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6518,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7393 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5402 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1282,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1282,Z1282⟩,⟨Z2173,(R Z6704 u116 116),Z2173,Z2173⟩,⟨Z3386,Z7652,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z5517 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1487,(R Z6096 u116 116),Z1487,Z1487⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6875 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7781,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4619 u63 63) u107 107) u127 127),Z7812,(R u1 Z15 1)⟩,⟨Z799,(R Z5560 u109 109),Z799,Z799⟩,⟨Z1584,Z6172,Z1584,Z1584⟩,⟨(R u57 Z2518 57),(R Z6907 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,(R (R Z5041 u63 63) u127 127),Z293,Z293⟩,⟨(R u84 Z1002 84),Z5736,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1773 36),Z6386,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2858,Z7179,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5312 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1172 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6572,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3118 u116 116),(R Z7486 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5430 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5984,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2245,Z6764,Z2245,Z2245⟩,⟨Z3470,Z7727,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4935,(R (R Z7846 u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R Z5585 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6228 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6995 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z5215,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1038,(R Z5755 u107 107),Z1038,Z1038⟩,⟨(R u36 Z1825 36),Z6440,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),Z7261,(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z491,(R Z5369 u117 117),Z491,Z491⟩,⟨(R u84 Z1213 84),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2019 71),(R Z6622 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3305 126),(R Z7568 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z682,(R (R Z5472 u63 63) u127 127),Z682,Z682⟩,⟨Z1421,(R Z6022 u116 116),Z1421,Z1421⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6822,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7748 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4973,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R (R Z5628 u109 109) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z7061,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5268 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R Z5775 u117 117),Z1088,Z1088⟩,⟨Z1873,Z6478,Z1873,Z1873⟩,⟨(R u121 Z2954 121),(R Z7354 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5387 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1242 57),(R (R Z5852 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z6674 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7615,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),Z5497,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1438 84),Z6060,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2427 u63 63),Z6859,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3691,(R Z7765 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5019,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R Z5708 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,(R Z6344 u116 116),Z1744,Z1744⟩,⟨Z2732,(R Z7131 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z6530,Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7445 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5407 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5869 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2185,Z6713,Z2185,Z2185⟩,⟨Z3413,(R Z7658 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z762,Z5532,Z762,Z762⟩,⟨(R Z1497 u94 94),Z6112,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2481,Z6884,Z2481,Z2481⟩,⟨Z4274,(R (R Z7789 u104 104) u116 116),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4666,(R Z7824 u104 104),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z5566,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1600,Z6188,Z1600,Z1600⟩,⟨(R u121 Z2542 121),(R Z6927 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z297 u69 69),Z5045,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1010 84),Z5740,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1803,Z6400,Z1803,Z1803⟩,⟨(R Z2876 u127 127),(R Z7205 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z473,(R Z5323 u117 117),Z473,Z473⟩,⟨Z1182,(R Z5817 u109 109),Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6586,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3123 u116 116),(R Z7512 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5454,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1375,(R Z5992 u28 28),Z1375,Z1375⟩,⟨(R u36 Z2253 36),(R Z6774 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3488,(R Z7735 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4947,(R Z7852 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z5606,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1641,Z6240,Z1641,Z1641⟩,⟨Z2619,(R Z7000 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5221 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1049,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1049,Z1049⟩,⟨(R u36 Z1829 36),Z6448,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),Z7277,(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5374 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1220 84),(R Z5839 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2024 u104 104),(R Z6636 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,(R Z7590 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z701 u94 94),(R Z5479 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u84 Z1425 84),Z6032,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2388 126),(R Z6842 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R (R Z7752 u28 28) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5637 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z6296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7072 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),(R Z5273 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5779 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1885,(R Z6488 u116 116),Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z7367,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5391 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1268 121),(R (R Z5856 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z6686 u104 104),Z2136,Z2136⟩,⟨Z3372,Z7631,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),Z5501,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1459,Z6074,Z1459,Z1459⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6864 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3756,Z7769,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R (R Z5025 u107 107) u117 117),Z247,Z247⟩,⟨Z943,Z5714,Z943,Z943⟩,⟨Z1757,Z6356,Z1757,Z1757⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7135 u28 28) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5297 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R Z5800 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R Z6542 u28 28),Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R Z7450 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R Z5413 u117 117),Z599,Z599⟩,⟨(R Z1336 u94 94),Z5954,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2194,Z6724,Z2194,Z2194⟩,⟨Z3424,(R Z7683 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z780 u12 12),Z5536,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1554,Z6124,Z1554,Z1554⟩,⟨Z2490,Z6888,Z2490,Z2490⟩,⟨(R Z4338 u109 109),(R Z7796 u116 116),(R Z4338 u109 109),(R Z4338 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4689 u63 63) u127 127),Z7829,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5576 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u127 127),Z6204,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2563,Z6939,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5050 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5744,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6412 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2885,(R Z7250 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z479 76),(R Z5336 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1198,(R (R Z5824 u109 109) u117 117),Z1198,Z1198⟩,⟨(R u7 Z1990 7),Z6602,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),(R Z7527 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,Z5459,Z657,Z657⟩,⟨Z1385,Z6002,Z1385,Z1385⟩,⟨(R u76 Z2281 76),(R Z6788 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3501,(R (R Z7739 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4957 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,Z5612,Z873,Z873⟩,⟨(R Z1654 u94 94),(R Z6256 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2626,(R Z7014 u116 116),Z2626,Z2626⟩⟩,⟨⟨Z334,Z5228,Z334,Z334⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5766 u109 109),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u36 Z1833 36),Z6460,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5378 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1224,(R Z5843 u117 117),Z1224,Z1224⟩,⟨(R u36 Z2041 36),Z6650,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3322,(R Z7594 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R (R Z5487 u63 63) u109 109) u127 127),Z705,Z705⟩,⟨(R u84 Z1429 84),Z6042,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z7756 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R Z5643 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R Z6312 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7077 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),(R Z5278 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5784 u117 117),Z1114,Z1114⟩,⟨Z1895,Z6508,Z1895,Z1895⟩,⟨(R u121 Z2962 121),(R Z7378 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z587 76),Z5397,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1276 121),Z5860,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6694 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R (R Z7647 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),Z5506,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6084 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2459,(R Z6869 u104 104),Z2459,Z2459⟩,⟨Z3824,(R Z7777 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z269,(R Z5030 u109 109),Z269,Z269⟩,⟨(R u84 Z950 84),(R Z5718 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u100 100),Z6368,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2826,(R Z7150 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z440,(R Z5303 u117 117),Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5804 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6552 u28 28) u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),Z7465,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,(R (R Z5417 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1340 u94 94),Z5964,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2204,Z6733,Z2204,Z2204⟩,⟨Z3430,(R Z7693 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z787,Z5546,Z787,Z787⟩,⟨Z1559,Z6136,Z1559,Z1559⟩,⟨(R Z2502 u104 104),Z6892,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R Z4453 u117 117),Z7800,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41519 ok41519)
