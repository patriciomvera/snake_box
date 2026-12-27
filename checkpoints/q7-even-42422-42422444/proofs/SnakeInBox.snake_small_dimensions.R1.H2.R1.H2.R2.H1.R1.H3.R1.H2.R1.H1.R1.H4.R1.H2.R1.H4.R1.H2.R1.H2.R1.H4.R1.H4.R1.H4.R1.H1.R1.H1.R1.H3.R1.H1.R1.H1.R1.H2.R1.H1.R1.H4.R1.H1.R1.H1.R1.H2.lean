import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 121506840682637) (lf 7527091331768779194412) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 8855464092651374805076) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154018330) (lf 7010483408616565243930) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 1122437) (lf 1116978477548142603) (lf 1122437) (lf 1122437)) (node (lf 55528357404707) (lf 1035926877187407924) (lf 55528357404707) (lf 55528357404707)) (node (lf 3615931174303144902723) (lf 91268592222216) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 125909316706469) (lf 936836690403262496) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 105562445103168) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1026920777310191670) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333810761) (lf 7231817308207136849932) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129789796400) (lf 8781505956480817807402) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12282159251) (lf 1117019159478976523) (lf 12282159251) (lf 12282159251)) (node (lf 8855301943827497320592) (lf 1080969471202082880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 131955422757008) (lf 747678906970325012) (lf 131955422757008) (lf 131955422757008)) (node (lf 7449862207) (lf 104460584566846) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 954857684640268332) (lf 6375596059) (lf 6375596059)) (node (lf 7084401006900703232156) (lf 8855464095949909688410) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 792718201778995226) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 98961818288139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517413499013) (lf 1080962874132316212) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 122054918258696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 118758262374436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3422724115) (lf 9328836680) (lf 3422724115) (lf 3422724115)) (node (lf 846773498580123788) (lf 7822284280641524072506) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 360330306353922060) (lf 7305658327697637818380) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 811059) (lf 972874283515314224) (lf 811059) (lf 811059))) (node (node (lf 118757994446996) (lf 7084369465202851627036) (lf 118757994446996) (lf 118757994446996)) (node (lf 6863008549520194945170) (lf 1080976068271767624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 936830091722833940) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 107759119450180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 35736342749213) (lf 981879282807259180) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691372703) (lf 1103490773510832196) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376071249) (lf 8191291202118238208026) (lf 6376071249) (lf 6376071249))) (node (node (lf 139275) (lf 100064618414134) (lf 139275) (lf 139275)) (node (lf 15503646887) (lf 8043618185729653817398) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 882780300735184904) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 104464745218086) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004465171) (lf 116554004594699) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 9150503897146556252218) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 122055186694156) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 130855037943876) (lf 2007221) (lf 2007221))) (node (node (lf 102815008792731) (lf 9150449837458353291292) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 1117012562409111624) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 91269531746326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 999907975907491910) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 837755296490422283) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 837768491569725492) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 7674521149379438624776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876195) (lf 122056528871456) (lf 1876195) (lf 1876195))) (node (node (lf 1302663) (lf 954865384912748602) (lf 1302663) (lf 1302663)) (node (lf 32438747504683) (lf 1026920777310076982) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453701) (lf 999873891047030792) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 972868784883318822) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147990677) (lf 136347495612427) (lf 12147990677) (lf 12147990677)) (node (lf 11216124826914795126800) (lf 1035933474257174592) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465229) (lf 8191327223218675843084) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 122060286967896) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1116978477548617756) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986125593821334) (lf 9150566957436944203852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 8191210135125922136086) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)))) (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 8117288054694580748428) (lf 837764093523214380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 846779546229620890) (lf 9150666041026793046100) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060556427474) (lf 7674566195271317061658) (lf 122060556427474) (lf 122060556427474))) (node (node (lf 221195) (lf 94562832187399) (lf 221195) (lf 221195)) (node (lf 10773132750418740527108) (lf 918833285802065972) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 7674593206973476683784) (lf 14161600707) (lf 14161600707)) (node (lf 134155788124324) (lf 91270471270436) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 11879456909) (lf 1026926277485690944) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309580) (lf 8412697182392592056374) (lf 26391299309580) (lf 26391299309580)) (node (lf 50033081294923) (lf 87970325725196) (lf 50033081294923) (lf 50033081294923)) (node (lf 141303419363505) (lf 108863462883376) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805764245) (lf 1117024658312331376) (lf 10805764245) (lf 10805764245)) (node (lf 3557187619) (lf 8855419045659984740416) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 108861583835156) (lf 5704933443) (lf 5704933443)) (node (lf 7382745150) (lf 936853183077679166) (lf 7382745150) (lf 7382745150)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 1035922479140896812) (lf 10805829787) (lf 10805829787)) (node (lf 4362592315) (lf 8855473108646722584676) (lf 4362592315) (lf 4362592315)) (node (lf 6376054863) (lf 114359544709146) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293082253) (lf 1026919680415924276) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 8855419039062914973748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 7305766411889671651336) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 855774094120435748) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5570256915) (lf 125353654517832) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 8486367067296275890234) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301381) (lf 7010528436916257636364) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 12751290430) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 8412535038512355262492) (lf 1269787) (lf 1269787)) (node (lf 3557179412) (lf 1026937269984591944) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547396) (lf 84672461881366) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227913) (lf 8191327254005001420868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 2214830097) (lf 8412697176895033917484) (lf 2214830097) (lf 2214830097)) (node (lf 864796144299327662) (lf 5682227753418909384712) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6308954192) (lf 90170691190816) (lf 6308954192) (lf 6308954192))) (node (node (lf 385031) (lf 100064886964278) (lf 385031) (lf 385031)) (node (lf 11879637157) (lf 864791188845625398) (lf 11879637157) (lf 11879637157)) (node (lf 56630151012419) (lf 8191246156226359771144) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282196226605860028488) (lf 114360350015526) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46732801122309) (lf 1026937269984591883) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452267) (lf 1116994970223034426) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 7674701295563557027852) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 122059079008326) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073885339) (lf 1035913683047874588) (lf 120409073885339) (lf 120409073885339)) (node (lf 65425170161687) (lf 1080990361923141704) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232775720983) (lf 792716002755739670) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 114356189265994) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 918820090991050763) (lf 319495) (lf 319495)) (node (lf 3422871587) (lf 864790089333997620) (lf 3422871587) (lf 3422871587)) (node (lf 106115557105825) (lf 84671522357256) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 855771895097180192) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 1026922978950807610) (lf 1695903) (lf 1695903)) (node (lf 10994520702000933650442) (lf 7822338321638029361206) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933703852103) (lf 7305577262904345001996) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194343) (lf 8191291208715307974694) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295670933) (lf 1080983766665396314) (lf 14295670933) (lf 14295670933)) (node (lf 12953460911) (lf 918839882871832640) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 84672327663636) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121024600) (lf 130856782774366) (lf 8121024600) (lf 8121024600))) (node (node (lf 17594132414476) (lf 9150566931048665137180) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 891795196571336726) (lf 5973385289) (lf 5973385289)) (lf 3326235)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 8117414157133615890572) (lf 7527136367765052981292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 1117012562409111638) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244826) (lf 7231862351899992031258) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 15369281699) (lf 954862082821095476) (lf 15369281699) (lf 15369281699)) (node (lf 55530236715075) (lf 765686708410073096) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273252903) (lf 7969759141945038684196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 1080969473014235200) (lf 14026940553) (lf 14026940553)) (node (lf 103915728511147) (lf 8486529194683838267446) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175256455500821782538) (lf 720652911159541772) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 140753663541424) (lf 122057602613296) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14563942551) (lf 8855211860285916020764) (lf 14563942551) (lf 14563942551)) (node (lf 12550840499) (lf 9150611986836148224064) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 9932963860) (lf 5839151123) (lf 5839151123)) (node (lf 141303889133760) (lf 1071961172301643838) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 8412634126500250615852) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 16442785800) (lf 4362592287) (lf 4362592287)) (node (lf 52232909938767) (lf 7674701303260138422298) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112710479093893) (lf 1080962875944468532) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964839618) (lf 8191210127429340741640) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720617126) (lf 972867685371691044) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161191059) (lf 131950724382792) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 102260353335354) (lf 3154468903) (lf 3154468903)) (node (lf 120960239378628) (lf 7010555458514021908492) (lf 120960239378628) (lf 120960239378628)) (node (lf 2023603) (lf 12751536190) (lf 2023603) (lf 2023603))) (node (node (lf 32437673615379) (lf 837755297430192156) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995733) (lf 119852807929928) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 87970996813846) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 108858631077958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 10805829789) (lf 9150611975841031946284) (lf 10805829789) (lf 10805829789)) (node (lf 860289795624386718) (lf 7305541231908302716936) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 5906235424) (lf 96767761055776) (lf 5906235424) (lf 5906235424))) (node (node (lf 1187979) (lf 1080963973643681803) (lf 1187979) (lf 1187979)) (node (lf 96768164659336) (lf 8043645207327418089526) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217785703672605851654) (lf 999873890375778312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1949866) (lf 130853024677926) (lf 1949866) (lf 1949866))) (node (node (lf 10182981059645553156100) (lf 1117009265149542484) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1450033) (lf 9150566947541339553850) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 882782497745174540) (lf 14027448519) (lf 14027448519)) (node (lf 974903) (lf 14496235594) (lf 974903) (lf 974903))) (node (node (lf 120409073868947) (lf 9150503880653881835548) (lf 120409073868947) (lf 120409073868947)) (node (lf 531454995955236886) (lf 8486457149184428113996) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 47834326425623) (lf 118757322850326) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 8781623070961850581072) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 85767678558219) (lf 1368199) (lf 1368199)) (node (lf 12013838499) (lf 8043645206227906461748) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620231151776) (lf 693629114372014088) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 855771897110446112) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 1080966174479351866) (lf 1140957193) (lf 1140957193)) (node (lf 11611234467) (lf 9150503894947532996662) (lf 11611234467) (lf 11611234467)) (node (lf 48933166964745) (lf 7305586270103599759372) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7010555475006696325162) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 1035953267949748324) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 8043735284817523802176) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 7674539170375017906196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905708437720) (lf 7969876249829001691198) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521223397517) (lf 8855473069064303984668) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820228122) (lf 1035944469373567060) (lf 34088820228122) (lf 34088820228122)) (node (lf 16711885013) (lf 82470352011286) (lf 16711885013) (lf 16711885013)) (lf 3277089)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 8486367059599694495788) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 1080990361923141718) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 747682205505208346) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217674757) (lf 98965375221812) (lf 42334217674757) (lf 42334217674757)) (node (lf 15369347237) (lf 9150539922645040398388) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 108860778528776) (lf 55530505183301) (lf 55530505183301)) (node (lf 4353927054535982596134) (lf 104464611000356) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 7674638256168252833928) (lf 116553870278663) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 9150620988537844842550) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 90169349013516) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 855780691190202416) (lf 974947) (lf 974947))) (node (node (lf 14563844233) (lf 8412526031313100505116) (lf 14563844233) (lf 14563844233)) (node (lf 12282388643) (lf 954875276826345544) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 855765300040679444) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 891820485338775620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 14966579351) (lf 954857684774584364) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 16443031590) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967062686) (lf 882790196339834906) (lf 14967062686) (lf 14967062686))) (node (node (lf 7526974222789667537028) (lf 837769590141796363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282290339) (lf 837769591081353270) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172895966150788) (lf 882780298721918984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 765703201084489766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 981896874993221643) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 1080966172667084858) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 108861046964236) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1108019663920054450) (lf 114362363281476) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590831888008332066826) (lf 864776895194464284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675319574676) (lf 136347495612488) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 7674566193072293806102) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 936857581124190278) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 11074117765) (lf 11074117765)) (node (lf 12953329821) (lf 819754093060210740) (lf 12953329821) (lf 12953329821)) (node (lf 4362584096) (lf 81372987424776) (lf 4362584096) (lf 4362584096)) (node (lf 6778806307) (lf 108862389141536) (lf 6778806307) (lf 6778806307))) (node (node (lf 1695889) (lf 864793392365174842) (lf 1695889) (lf 1695889)) (node (lf 11812520072) (lf 918834384642572342) (lf 11812520072) (lf 11812520072)) (node (lf 1035941177349128326) (lf 8191291192222633558024) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 891803990651093030) (lf 7584211047) (lf 7584211047))) (node (node (lf 99516339626131) (lf 126452897726550) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 918839882200711232) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 8781541968785162420236) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 118761215164496) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 981870486714236956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135801968320663) (lf 1026932871938097228) (lf 135801968320663) (lf 135801968320663)) (node (lf 4353854988144777773078) (lf 7305766419586253045782) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3277079) (lf 1071978764487688286) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 1026906486007955484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235113123) (lf 954862082686779444) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 7305631303900850290696) (lf 1597507) (lf 1597507)) (node (lf 57181383442500) (lf 936836688792600608) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 2214731785) (lf 105562444988480) (lf 2214731785) (lf 2214731785)) (node (lf 12550758563) (lf 8486457137089800208438) (lf 12550758563) (lf 12550758563)) (node (lf 44535120437257) (lf 8781325796003048243212) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913457) (lf 11409113130) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777031044682629126) (lf 1117018059967332363) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953460881) (lf 9150539929242110165056) (lf 12953460881) (lf 12953460881)) (node (lf 114912791199888) (lf 7305631310497920057364) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105533) (lf 8191246185913173721150) (lf 2105533) (lf 2105533))) (node (node (lf 103914386186381) (lf 8043591158634331406380) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 8486484175180238897236) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 972859989864153110) (lf 52232909840411) (lf 52232909840411)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 103914386137229) (lf 819749695953223724) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221098) (lf 9150611997831264501844) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 50033282596890) (lf 7231844337501482516506) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 1187977) (lf 1116978478823964700) (lf 1187977) (lf 1187977)) (node (lf 55528894275619) (lf 1080962874132201524) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 7010510420318724866056) (lf 13356277955) (lf 13356277955)) (node (lf 134155788370116) (lf 8781587015776552484896) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 5436219409) (lf 981890277923356683) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 1035927976699150390) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 7305604284502109274124) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129789599792) (lf 972870983906574378) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12282224791) (lf 1117019160754192486) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 1116998268757917760) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 96766955749396) (lf 1728595) (lf 1728595)) (node (lf 7919747166) (lf 1071961172301398078) (lf 7919747166) (lf 7919747166)))) (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 94563771940908) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 9150612001129799385178) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 107762474844186) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000834017453136398098442) (lf 98965375336500) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229502117) (lf 1116991671688151092) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 9127657480) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 122056797306916) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5570207763) (lf 119855827861576) (lf 5570207763) (lf 5570207763)) (node (lf 846771849111306380) (lf 864793388808405050) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43985633099788) (lf 747674508923813900) (lf 43985633099788) (lf 43985633099788)) (node (lf 679987) (lf 8781623053369664536624) (lf 679987) (lf 679987))) (node (node (lf 118757323341960) (lf 819740898920677404) (lf 118757323341960) (lf 118757323341960)) (node (lf 1482805) (lf 1117004865827602504) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 81370840383508) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 7969930296323065118788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 2214846493) (lf 1035922479141011500) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309487) (lf 1103500669249847366) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376071201) (lf 936833391868379162) (lf 6376071201) (lf 6376071201))) (node (node (lf 253969) (lf 100064886849590) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 8412553067204515938358) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 891787497976676360) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 107763280150566) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801122323) (lf 116557561380948) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 8486457139288823463994) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 9396092940) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 13288161350) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 918820090991411228) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 1035953265466703944) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834291348) (lf 7305658333195195957270) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 8781650087062056714310) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 1105927) (lf 1105927)) (node (lf 2617548835) (lf 837768492509249588) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 675614717875765256) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 10738270240) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 102260353220619) (lf 1433735) (lf 1433735)) (node (lf 32438613270563) (lf 1035927976699035702) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964805) (lf 1071931485487693832) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927759) (lf 999890383050194982) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295474325) (lf 136348770959446) (lf 14295474325) (lf 14295474325)) (node (lf 11216124835161333678096) (lf 1080969471201968192) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434569) (lf 972854492306014220) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528373178456) (lf 14496366680) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 15944730714125) (lf 8412697168098940895260) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 8486529206778466173004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401673) (lf 7305793441184017317910) (lf 5973401673) (lf 5973401673)) (lf 3244315)))) (node (node (node (node (lf 155659) (lf 3260715) (lf 155659) (lf 155659)) (node (lf 8117414157133615939732) (lf 8043618180232095678508) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855786745484361882) (lf 1026940568519524438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 6272631660065350516762) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 352267) (lf 981879286095626284) (lf 352267) (lf 352267)) (node (lf 10773348923200854310916) (lf 8412634130898297126964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 747672311913824264) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 747687703063347236) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 1035933474257109003) (lf 14026940557) (lf 14026940557)) (node (lf 24741830492172) (lf 8486484158687564480566) (lf 24741830492172) (lf 24741830492172)) (node (lf 50032947060803) (lf 7010483400919983849484) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507191877809) (lf 11811766320) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659209) (lf 774704902646890524) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 9150566950839874437184) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 9932718100) (lf 5704933395) (lf 5704933395)) (node (lf 17249018097) (lf 8191327250706466537534) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 1116987273641525292) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 9150621013826612281444) (lf 35738356211759) (lf 35738356211759)) (node (lf 778327) (lf 122056126218266) (lf 778327) (lf 778327))) (node (node (lf 112710479126669) (lf 1035926877187244043) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 855758700957646856) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 7969849213937586257956) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 126452897726536) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 9150449853951027707962) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 7305676342096147333132) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 114361960628286) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 8855256896282189807644) (lf 32437673631771) (lf 32437673631771)) (node (lf 29140413874196) (lf 1035944469373550664) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547348) (lf 7010456384819777716246) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260681) (lf 972885278631592004) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 4362346525) (lf 8486484153190006341676) (lf 4362346525) (lf 4362346525)) (node (lf 864796144299327646) (lf 5903588682303826657288) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6308954144) (lf 91270202834976) (lf 6308954144) (lf 6308954144))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 7527136373262611120182) (lf 11208532105) (lf 11208532105)) (node (lf 56630687883331) (lf 891787499989942280) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878251) (lf 118758396592166) (lf 16040878251) (lf 16040878251))) (node (node (lf 10182836931262867980292) (lf 1035944469373550603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 8412697184591615311930) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 8191210129628363997196) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 13288407110) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008776339) (lf 1080949679992668188) (lf 102815008776339) (lf 102815008776339)) (node (lf 65424633159703) (lf 1117019159478976584) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 108861718052886) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195157) (lf 130849266532426) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 918820095219302428) (lf 581639) (lf 581639)) (node (lf 6644129827) (lf 7527136372163099492404) (lf 6644129827) (lf 6644129827)) (node (lf 141300197630113) (lf 7010456377123196321800) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7674701306558673305632) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 1035930175722176523) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 918834385313693750) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874311) (lf 666609715630997516) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194319) (lf 999890383721447462) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626117) (lf 1117012562409111563) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 8855355995265201438784) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 7010456383720266088468) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410315284696) (lf 15972810856) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 15944663597068) (lf 8486529180390187106332) (lf 15944663597068) (lf 15944663597068)) (node (lf 32439015923739) (lf 9150666036628746534988) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 8781541974282720559126) (lf 8120901717) (lf 8120901717)) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 7822284272944942678060) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 1035953265466703958) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 91269800181786) (lf 14832853205) (lf 14832853205))) (node (node (lf 1400971) (lf 837768496066019380) (lf 1400971) (lf 1400971)) (node (lf 125906229436579) (lf 8043735278220454035508) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412128323) (lf 96766150443016) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808365607) (lf 96768029491236) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879587985) (lf 1116998268757737479) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 8855464076158700388406) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 7674566187574735667212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507124760752) (lf 11812012080) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14563860617) (lf 9150359765465805717532) (lf 14563860617) (lf 14563860617)) (node (lf 12148170915) (lf 8855473088855513284672) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 130851816718356) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 891820483325509700) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 8486421102795223040044) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148527) (lf 1103490769752735756) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 855768598575562778) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552835717) (lf 1116991671687872519) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912192639614982) (lf 8855473082258443518004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954875284410613892) (lf 855758702970912776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 972867686445547556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 136347495497735) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 981886979388538938) (lf 4228243499) (lf 4228243499)) (node (lf 114362968211596) (lf 7305703363693911605260) (lf 114362968211596) (lf 114362968211596)) (node (lf 1859795) (lf 130854635290686) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 125351037157448) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 7010483406417541988374) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 1071965570347909190) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910173) (lf 9150620983040286703660) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 630578719588712456) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7305703374689027883040) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 1116992771199516683) (lf 1187975) (lf 1187975)) (node (lf 11812520100) (lf 8412580088802280210486) (lf 11812520100) (lf 11812520100)) (node (lf 98531217821735768159698950) (lf 74773770616840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1851562) (lf 7305766428382346068006) (lf 1851562) (lf 1851562))) (node (node (lf 10537312403) (lf 119855827861590) (lf 10537312403) (lf 10537312403)) (node (lf 35737416622125) (lf 9150611983537613340730) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 891789696999931916) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 14898937930) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 954848888681562140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642841239) (lf 8855392030659290234956) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 122055857782806) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 999913473465630800) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 85771235803164) (lf 1630343) (lf 1630343)) (node (lf 15235063971) (lf 8412580087702768582708) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 7674539163777948139528) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139264549) (lf 8781505950983259668512) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 2214731789) (lf 1116994970222805003) (lf 2214731789) (lf 2214731789)) (node (lf 12550774955) (lf 954863182332723254) (lf 12550774955) (lf 12550774955)) (node (lf 57729259986953) (lf 675616914885754892) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317645164718) (lf 792726997872017450) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957683957892) (lf 1080989262411497483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 8412670166292385923136) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 87970862596116) (lf 132505178595533) (lf 132505178595533)) (node (lf 140754200461528) (lf 882809987549134910) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 103914654638235) (lf 9150620974244193681436) (lf 103914654638235) (lf 103914654638235)) (node (lf 32438948806682) (lf 1080980466318360660) (lf 32438948806682) (lf 32438948806682)) (node (lf 16644776148) (lf 1071939182068842518) (lf 16644776148) (lf 16644776148)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 8855301941074556616748) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 1117019159478976598) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 747682207518474266) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 918833285130780683) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056197) (lf 981883680853770292) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 9127411720) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 108862657576996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 116557292929096) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 9150666024534118629430) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 7010501415318493364236) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 7969885249331675054128) (lf 974931) (lf 974931))) (node (node (lf 14563942537) (lf 8486313007608072929308) (lf 14563942537) (lf 14563942537)) (node (lf 12282388627) (lf 112155958018120) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 882786895791685652) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 8781541999571487998020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405495) (lf 16443293766) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610177917086) (lf 7674737332057157451802) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 7527046280383705464964) (lf 837769595577647158) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15503515811) (lf 7527109351664846848054) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964839556) (lf 7674728314962298044424) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642343) (lf 96768163708966) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 1035940071326973963) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 1116994970222919738) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 9395847180) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 118760409858116) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897477251082) (lf 7822284264148849655836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098977826827436180) (lf 1026940568519524424) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 8781370837496880168982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326221) (lf 8191327255104513048646) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 810733698323546123) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893777) (lf 819754093999734836) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738289045536) (lf 666607516607741960) (lf 35738289045536) (lf 35738289045536)) (node (lf 6913024067) (lf 10738024480) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302667) (lf 102259413696523) (lf 1302667) (lf 1302667)) (node (lf 11812503688) (lf 954863182198407222) (lf 11812503688) (lf 11812503688)) (node (lf 126457193447558) (lf 936823496263729160) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897103) (lf 7969885243834116915238) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117108525670547) (lf 126450683002891) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446929) (lf 954868679756546112) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 972854491232157708) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 122059750096976) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 1026906483659030556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855784546461073558) (lf 1035940071327055948) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 855766397539041302) (lf 1777753) (lf 1777753)) (lf 3293463))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658555403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8338730055520019054755) (lf 98961818452020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 720650712136286216) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442468) (lf 999887084515311648) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 3288473609) (lf 918839882200645643) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 8855392018564662329398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745221) (lf 6051225687487578062860) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856716849) (lf 114360618450986) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777044239291965446) (lf 1117018061242564708) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16174817457) (lf 981890277923536960) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118928) (lf 720657309206052884) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007261) (lf 891817186803892286) (lf 2007261) (lf 2007261))) (node (node (lf 121506572230797) (lf 8855247897879028072492) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911276715) (lf 8855419056655101018196) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 8781623039076013375510) (lf 50033349713947) (lf 50033349713947)) (lf 3211559))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 121506572181645) (lf 8043600165833586163756) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844221082) (lf 8855473099850629562452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350171) (lf 7305631313796454940698) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1138699) (lf 810742494416699403) (lf 1138699) (lf 1138699)) (node (lf 55528894341157) (lf 1116991671688036404) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 7305658325498614562824) (lf 14161584323) (lf 14161584323)) (node (lf 134155788370084) (lf 8191327234213792120864) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 9731940489) (lf 981890281211904064) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 1080963973643943990) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 693631313395269644) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129386946608) (lf 999892582744703018) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 100615985488019) (lf 1117024657037197319) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 8412697187890150195264) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 104463537258516) (lf 5839167571) (lf 5839167571)) (node (lf 7919747134) (lf 7969930293024530235454) (lf 7919747134) (lf 7919747134)))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 981879282807144492) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 9150621008329054142554) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087631) (lf 108861986488346) (lf 6376087631) (lf 6376087631))) (node (node (lf 95117487743109) (lf 981883684142137396) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565637) (lf 8412697181293080428596) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 130851011411976) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 11006705700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 119852807815179) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580074636) (lf 8043645209526441345082) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336164282380) (lf 747674510937079820) (lf 42336164282380) (lf 42336164282380)) (node (lf 64877763379250) (lf 107764890763326) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 118757994446984) (lf 819740899860201500) (lf 118757994446984) (lf 118757994446984)) (node (lf 29140413874196) (lf 116554004594760) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734814781461) (lf 1071938082557214740) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 4362346527) (lf 1080958476085805100) (lf 4362346527) (lf 4362346527)) (node (lf 105015911309471) (lf 16442523722) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376005665) (lf 8191327230915257237530) (lf 6376005665) (lf 6376005665))) (node (node (lf 385041) (lf 954863185889493046) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 8486340043499488362550) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 7674737322161552801800) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 108862791794726) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465157) (lf 981901276059746388) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 9150539925943575281722) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 7231979437793722482700) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 114362497499206) (lf 991351) (lf 991351))) (node (node (lf 102814874558611) (lf 954848888547246108) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 1080989262411497544) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 747680006481952790) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293455) (lf 1071965570348154950) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 85766739034123) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 8412553066105004310580) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744817) (lf 5903651732698609958920) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 130852622024736) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 102263910219834) (lf 1695879) (lf 1695879)) (node (lf 10994466657705893576714) (lf 1080963973643829302) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259987013) (lf 81373255860236) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 91266445033510) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147925125) (lf 1026940568519524363) (lf 12147925125) (lf 12147925125)) (node (lf 11879702701) (lf 1116998268757803072) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1071933684510949388) (lf 7583965263) (lf 7583965263)) (node (lf 8121139304) (lf 130856380121176) (lf 8121139304) (lf 8121139304))) (node (node (lf 18143888187405) (lf 8486484144393913319452) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 8855464088253328293964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 7674737329858134196246) (lf 8120901719) (lf 8120901719)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3309867) (lf 286731) (lf 286731)) (node (lf 8117414157133615939724) (lf 9150422824656682041388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 1035947767908483158) (lf 12953559227) (lf 12953559227)) (node (lf 122060556427418) (lf 6493992588950267789338) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 614411) (lf 1035922479140667403) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 8855355988668131672116) (lf 11611185315) (lf 11611185315)) (node (lf 1017928977795809475) (lf 8781397851398063046664) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 61029942616135) (lf 93469494558756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10805715081) (lf 1035933476740448320) (lf 10805715081) (lf 10805715081)) (node (lf 26391299260428) (lf 8855419040162426601526) (lf 26391299260428) (lf 26391299260428)) (node (lf 99739700883462732043010058) (lf 7231844329804901122060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303419117745) (lf 114361021104176) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14563860629) (lf 8043555121041219354652) (lf 14563860629) (lf 14563860629)) (node (lf 3959873587) (lf 8486529200181396406336) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 114359142055956) (lf 6107619411) (lf 6107619411)) (node (lf 17249018049) (lf 972881980096708670) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 12819112095) (lf 7822338316140471222316) (lf 12819112095) (lf 12819112095)) (node (lf 4362592311) (lf 9150666049822886068324) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 7305766421785276301338) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552868493) (lf 1035926879670681652) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724199971) (lf 8486529193584326639668) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311429) (lf 7674701293364533772296) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 882795691884707876) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 126450682888203) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 918836583665827898) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 7969759128750899150860) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 118760007204926) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 9150404801462079504412) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557064724) (lf 1080980466318344264) (lf 3557064724) (lf 3557064724)) (node (lf 46734747664404) (lf 693636810953408534) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293449) (lf 999906876395864132) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 4362346513) (lf 8855419034664868462636) (lf 4362346513) (lf 4362346513)) (node (lf 864796144299262110) (lf 76974940848136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6308888608) (lf 747685504040091680) (lf 6308888608) (lf 6308888608))) (node (node (lf 647199) (lf 1026920777309929483) (lf 647199) (lf 647199)) (node (lf 11879637129) (lf 7822284278442500816950) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 8781541966586139164680) (lf 56630687948871) (lf 56630687948871)) (node (lf 1949922) (lf 122056931524646) (lf 1949922) (lf 1949922))) (node (node (lf 10182981046450943836164) (lf 1080980466318344203) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 8486484160886587736122) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 855760901994168332) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 130855172161606) (lf 974951) (lf 974951))) (node (node (lf 120407194820755) (lf 1116978477548503068) (lf 120407194820755) (lf 120407194820755)) (node (lf 531458844581576742) (lf 1117024657037197384) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48934106488855) (lf 10066935830) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 8191327260602071187536) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 954848888546885643) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 7822284277342989189172) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305052832) (lf 7231817306008113594376) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1859779) (lf 7969849211738563002400) (lf 1859779) (lf 1859779))) (node (node (lf 7600842271574581133446) (lf 1035930178205564986) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745468587) (lf 8043699250522946633782) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 5903633720499123699724) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 8781650069469870669862) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 1117012563684425818) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 9150503900445091135552) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436448785) (lf 7231817312605183361044) (lf 5436448785) (lf 5436448785)) (node (lf 140754200477940) (lf 7305793463174249873470) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 17594132365324) (lf 8855464061865049227292) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 981901273039814740) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526426865737) (lf 936831191234461718) (lf 66526426865737) (lf 66526426865737)) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 864785692227010604) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 1080989262411497558) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 7010510430214329516058) (lf 14832853197) (lf 14832853197))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 8412670159695316156468) (lf 12148121765) (lf 12148121765)) (node (lf 55530505150531) (lf 104462731952136) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 7010555471708161441828) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027071633) (lf 1116998268757737483) (lf 14027071633) (lf 14027071633)) (node (lf 103915460059301) (lf 9150611981338590085174) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 8191075021639542636556) (lf 1679437) (lf 1679437)) (node (lf 1153054011731607728) (lf 130853695766576) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10805747849) (lf 810733699665920028) (lf 10805747849) (lf 10805747849)) (node (lf 12148170899) (lf 9150620994035402981440) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 855765298027413524) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 7674737355146901635140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 8855355984270085161004) (lf 14966579355) (lf 14966579355)) (node (lf 4228341815) (lf 1103490770423824406) (lf 4228341815) (lf 4228341815)) (node (lf 14967062734) (lf 7305793443383040573466) (lf 14967062734) (lf 14967062734))) (node (node (lf 112711552966797) (lf 1116991671687872523) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109417990) (lf 9150620987438333214772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026932878448541828) (lf 8781505937789120135176) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 999889284209819684) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013723795) (lf 136348502523976) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 1026922976333332538) (lf 7449468971) (lf 7449468971)) (node (lf 120960239378572) (lf 7969786150348663422988) (lf 120960239378572) (lf 120960239378572)) (node (lf 1859763) (lf 108864805060676) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 8855274910680699322396) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 126450683002952) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237829) (lf 7305631311597431685142) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 7969930297422576746566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 12953329823) (lf 9150666019036560490540) (lf 12953329823) (lf 12953329823)) (node (lf 35738356162593) (lf 5682263782215928414216) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 104464342564896) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 96768164659336) (lf 8486367065097252634678) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486173379) (lf 1071931485487448072) (lf 127007486173379) (lf 127007486173379)) (node (lf 15973761194) (lf 855775195645329446) (lf 15973761194) (lf 15973761194))) (node (node (lf 12147925139) (lf 119852807929867) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446959) (lf 9150620990736868098106) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 7674737324360576057356) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 852042) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 8855392004271011168284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 9150539935839179931724) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 10067181590) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 999917871512141912) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 981870486713761803) (lf 1122313) (lf 1122313)) (node (lf 11476983971) (lf 9150449850652492824628) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231053472) (lf 693629116385280008) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 55531981545509) (lf 891800692116209696) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288473613) (lf 1116994971498381370) (lf 3288473613) (lf 3288473613)) (node (lf 11745452195) (lf 8043735279319965663286) (lf 11745452195) (lf 11745452195)) (node (lf 48933703852101) (lf 7674521151578461880332) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 7969786166841337839658) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1080989264223535204) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 8486457142587358347328) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 7010483405318030360596) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105589) (lf 7674737351848366751806) (lf 2105589) (lf 2105589))) (node (node (lf 86322065875085) (lf 9150666010240467468316) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 1117009263874195540) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 7969930271034297679894) (lf 1794139) (lf 1794139)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 1117024657037197398) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 7674611231267590848538) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 954862082686615563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369412773) (lf 1026919677798563892) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 114358336749576) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 11006459940) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1543675923) (lf 116557561364552) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123812) (lf 864793387868880954) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 7969732107153134878732) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 891809490222497840) (lf 974899) (lf 974899))) (node (node (lf 87970997764232) (lf 9150395794262824747036) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550824099) (lf 1026932871938015304) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 891794095046443028) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 936856480001900612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 8855392013067104190508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405487) (lf 2007114) (lf 106115691405487) (lf 106115691405487)) (node (lf 14966964382) (lf 8781541976481743814682) (lf 14966964382) (lf 14966964382))) (node (node (lf 7527046286980976582794) (lf 864791188308672523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282355879) (lf 7822257256844736544822) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 7969876220142187741192) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 792724798848761894) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7748434236364146507923) (lf 1117004865827602443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 7822338323837052616762) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 114358605185036) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 122058944790596) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957988797898440714) (lf 864776896133988380) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857884217955877012) (lf 1035947767908483144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 90170020102166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 972886378143219782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 819740897712504843) (lf 11074183301) (lf 11074183301)) (node (lf 12953329809) (lf 8043600170231632674868) (lf 12953329809) (lf 12953329809)) (node (lf 4362469408) (lf 82472499068936) (lf 4362469408) (lf 4362469408)) (node (lf 6913024035) (lf 114359947362336) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433739) (lf 102263910105146) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 100061330079798) (lf 1400875) (lf 1400875)) (node (lf 126457663250566) (lf 8191327221019652587528) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856897071) (lf 8191246172719034187814) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 126453166162006) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 105558888218688) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978771065200838) (lf 76972793872396) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16577781943) (lf 13959495760) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1035913683047989276) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161190) (lf 1080976068271849548) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401685) (lf 7674701301061115166742) (lf 5973401685) (lf 5973401685)) (lf 3326231))) (node (node (node (lf 1188989884648439812) (lf 1035913683047514123) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1351717) (lf 981883680853655604) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 7231862342004387381256) (lf 5033730115) (lf 5033730115)) (node (lf 55531914428452) (lf 87967910150176) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 5435957257) (lf 954868679756480523) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 84671790792716) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454063665) (lf 7231979454286396899370) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279781031942) (lf 1080990361923141643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686353) (lf 1026926274868330560) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823360118928) (lf 7674566191972782178324) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1810621) (lf 8781541996272953114686) (lf 1810621) (lf 1810621))) (node (node (lf 88521223348365) (lf 9150395803058917769260) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 9150566961834990714964) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154083914) (lf 999881587628425238) (lf 51683154083914) (lf 51683154083914)) (lf 3227943))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 6936696433977169445004) (lf 9150404810258172526636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844155546) (lf 9150621005030519259220) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 720660607740936218) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 106507) (lf 837764092583575563) (lf 106507) (lf 106507)) (node (lf 55528894275589) (lf 7822338320538517733428) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 747672309900558344) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 972865487422292000) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805715085) (lf 1026926274868150283) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309604) (lf 1116992771199778870) (lf 26391299309604) (lf 26391299309604)) (node (lf 57730333745161) (lf 7674539165976971395084) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303419363537) (lf 107763951239216) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 819742003734659206) (lf 1117024657037197323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 8486484164185122619456) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 107762072190996) (lf 6107603027) (lf 6107603027)) (node (lf 7919616062) (lf 8191291221909447508030) (lf 7919616062) (lf 7919616062)))) (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 1026915279751938092) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 9150666044325327929434) (lf 35738356244527) (lf 35738356244527)) (node (lf 778331) (lf 10335371290) (lf 778331) (lf 778331))) (node (node (lf 112709673787525) (lf 1026919677798285323) (lf 112709673787525) (lf 112709673787525)) (node (lf 125906229436549) (lf 8486484157588052852788) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 7231979435594699227144) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 130852890460196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422740499) (lf 125351037042699) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 8412580091001303466042) (lf 1433647) (lf 1433647)) (node (lf 43985633050636) (lf 93467883945996) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007267) (lf 108864402407486) (lf 2007267) (lf 2007267))) (node (node (lf 118757994430600) (lf 8043600157037493141532) (lf 118757994430600) (lf 118757994430600)) (node (lf 3557179428) (lf 981901273039798344) (lf 3557179428) (lf 3557179428)) (node (lf 48933972254741) (lf 5903651740395191353366) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 936856481612562500) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732817) (lf 1116987273641639980) (lf 35736342732817) (lf 35736342732817)) (node (lf 7084410014100092207262) (lf 5460866824533992112136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 5973352481) (lf 999883786651680794) (lf 5973352481) (lf 5973352481))) (node (node (lf 647185) (lf 100061329932299) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 9150422830154240180278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990211) (lf 7969885227341442498568) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642313) (lf 11140677670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 981901273039798283) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 1035930175722405946) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 855760899980902412) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 118760544075846) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 1026906483658915868) (lf 120407060603027) (lf 120407060603027)) (node (lf 65425170161703) (lf 1117018059967332424) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775721031) (lf 765694404991467542) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 972891874627551306) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 85771235688476) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 9150422829054728552500) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744801) (lf 6125012661583527231496) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892579) (lf 7305766425083811184672) (lf 1892579) (lf 1892579))) (node (node (lf 1433759) (lf 981886979388424203) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833034) (lf 1116992771199664182) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 40136939708425) (lf 7010429357724455305228) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 1071947978161864742) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408773) (lf 1035947767908483083) (lf 14295408773) (lf 14295408773)) (node (lf 132503030849709) (lf 7822338327135587500096) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436448841) (lf 7674521155976508391444) (lf 5436448841) (lf 5436448841)) (node (lf 8121139288) (lf 14899019870) (lf 8121139288) (lf 8121139288))) (node (node (lf 17594132414484) (lf 8855419025868775440412) (lf 17594132414484) (lf 17594132414484)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 7969885235038023893014) (lf 66526426882121) (lf 66526426882121)) (lf 3293467)))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 8117414155484147122316) (lf 864785691287486508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 1080983764853276758) (lf 12685107381) (lf 12685107381)) (node (lf 120960977617050) (lf 90170288537626) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 1155211) (lf 1116987273641295883) (lf 1155211) (lf 1155211)) (node (lf 12148056227) (lf 9150503893848021368884) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 7010528434717234380808) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7010528450110397169700) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879456905) (lf 1080969471201902603) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 9150566945342316298294) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 7305631306099873546252) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140753663541456) (lf 118759067680816) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10805764233) (lf 8486276978811053899804) (lf 10805764233) (lf 10805764233)) (node (lf 12282405043) (lf 8855464081656258527296) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 122055723565076) (lf 5839151171) (lf 5839151171)) (node (lf 17248952513) (lf 999903577860980798) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 14966595743) (lf 918828887755554860) (lf 14966595743) (lf 14966595743)) (node (lf 4362592303) (lf 9150666050922397696102) (lf 4362592303) (lf 4362592303)) (node (lf 778319) (lf 855768596562296858) (lf 778319) (lf 778319))) (node (node (lf 95118293049477) (lf 1080962874132037643) (lf 95118293049477) (lf 95118293049477)) (node (lf 10846928735012479320070) (lf 8855464075059188760628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 7969849198544423469064) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 891802891139465252) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013707411) (lf 126453166161992) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 954865381221662778) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 96766418878476) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 122058542137406) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 7084387479601361141788) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 1117009263874179144) (lf 103915996995749) (lf 103915996995749)) (node (lf 48384216432660) (lf 7674539171474529533974) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326217) (lf 936857579513528390) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 10625612834976808796176) (lf 9150566939844758159404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144030826654) (lf 7010393326728413020168) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 51682952740896) (lf 7674593220167616217120) (lf 51682952740896) (lf 51682952740896))) (node (node (lf 81605370723245044590002182) (lf 1035927979182309430) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 864791189785149494) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 936823494653067272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973761194) (lf 11140923430) (lf 15973761194) (lf 15973761194))) (node (node (lf 10182981059645083369476) (lf 1117009263874179083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040583343) (lf 8855419042361449857082) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 7305793435686459179020) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 13959299146) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 8855355975473992138780) (lf 120409073901723) (lf 120409073901723)) (node (lf 531458844581576726) (lf 8043735291414593568844) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 52232641470487) (lf 114359276273686) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277077) (lf 972891875701358672) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 954848892238331932) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 864790090273521716) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231151792) (lf 7305604282303086018568) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859747) (lf 8191210140623480274976) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 1080966172666970123) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 8855355989767643299894) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745223) (lf 7010438364923710062604) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 96768432144426) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136348821) (lf 1035953265466703883) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 954868679890862144) (lf 12953460909) (lf 12953460909)) (node (lf 7583965257) (lf 7305604288900155785236) (lf 7583965257) (lf 7583965257)) (node (lf 1153058410315284696) (lf 7674728344649111994430) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820293658) (lf 1026937269984608340) (lf 34088820293658) (lf 34088820293658)) (node (lf 8120901705) (lf 999881586957172758) (lf 8120901705) (lf 8120901705)) (lf 3244321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 8043645201829859950636) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 1117018059967332438) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 7305658335394219212826) (lf 14832853149) (lf 14832853149))) (node (node (lf 42334217707533) (lf 98960878764043) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185285) (lf 8855392017465150701620) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 107761266884616) (lf 46734412161093) (lf 46734412161093)) (node (lf 4353927054535982596166) (lf 7969786163542802956324) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 14027202705) (lf 1116998270033264704) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 8855473083357955145782) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 8781370831999322030092) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663295664) (lf 7231979457584931782704) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14563942549) (lf 8043591149838238384156) (lf 14563942549) (lf 14563942549)) (node (lf 12550856883) (lf 9150666030031676768320) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 8191210134026410508308) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7969885260326791331908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 9150503889449974857772) (lf 12819095703) (lf 12819095703)) (node (lf 4228341791) (lf 134700509773850) (lf 4228341791) (lf 4228341791)) (node (lf 122610177917086) (lf 7674728324857902694426) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 6346382602072256233604) (lf 1116991672963498036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745419427) (lf 9150666023434607001652) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276495052932) (lf 7305793433487435923464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 93469628776486) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 136348770959432) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 1035930175722291258) (lf 4228243495) (lf 4228243495)) (node (lf 120960037978252) (lf 107761535320076) (lf 120960037978252) (lf 120960037978252)) (node (lf 1728691) (lf 13153943620) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 9150422815860589019164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 131948912230472) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311307415701) (lf 720658408717680662) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 136348770959367) (lf 10000375941) (lf 10000375941)) (node (lf 10805813393) (lf 6863008549512073887796) (lf 10805813393) (lf 10805813393)) (node (lf 4362584112) (lf 5903624711100845686792) (lf 4362584112) (lf 4362584112)) (node (lf 6778806339) (lf 107762877497376) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433745) (lf 864793387331960843) (lf 1433745) (lf 1433745)) (node (lf 11141415048) (lf 9150449851752004452406) (lf 11141415048) (lf 11141415048)) (node (lf 113263053914246) (lf 7969930263337716285448) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 8781505954281794551846) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 119856096297046) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605713) (lf 9150666026733141884986) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972615) (lf 891789699013197836) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 15972810826) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 9150539909450900865052) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322647) (lf 981896874993303628) (lf 135802505322647) (lf 135802505322647)) (node (lf 4353854988144777773126) (lf 130851950936086) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227927) (lf 1071975465952804952) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188959098322862084) (lf 981870490002604060) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12013887651) (lf 918833285130944564) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620096835744) (lf 87970057289736) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 57731139018789) (lf 7674737335355692335136) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 105562176553024) (lf 5435957261) (lf 5435957261)) (node (lf 12550791339) (lf 8412670160794827784246) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874309) (lf 675616916899020812) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913489) (lf 108863060230186) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632915856606773254) (lf 1117018059967332359) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607917) (lf 8855392024062220468288) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422773452) (lf 7231844334202947633172) (lf 131955422773452) (lf 131955422773452)) (node (lf 2105565) (lf 7969885257028256448574) (lf 2105565) (lf 2105565))) (node (node (lf 103914386186389) (lf 810742495758942252) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399648939) (lf 8412697198885266473044) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909905947) (lf 8191291199919214952470) (lf 52232909905947) (lf 52232909905947)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 918828887084433452) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 8486529214475047567450) (lf 12684992669) (lf 12684992669)) (node (lf 995415378645057692) (lf 7010555466210603302938) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 81000833945388945089052676) (lf 954862086377865268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369281669) (lf 1035926877187522612) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 118756383326216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 114360215797796) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 9060401224) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 7527136375461634375738) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 43985633099844) (lf 91268860657676) (lf 43985633099844) (lf 43985633099844)) (node (lf 811091) (lf 7969930285327948841008) (lf 811091) (lf 811091))) (node (node (lf 972865490509791368) (lf 6863008536317934354460) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824083) (lf 1035940071326974024) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 7969885233938512265236) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260675) (lf 972885277557735492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 16443441240) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 936833390257717274) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 7527046286980775231620) (lf 864791193341919286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503581351) (lf 837769592020877366) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 8191237149027105013768) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755017) (lf 8781442903887011250214) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 8043699252721969889338) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 118756651761676) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 13154189380) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 8043645193033766928412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098981675319459988) (lf 1080983764853276744) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9002984002601856041108) (lf 738672807227195414) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 8781623065464292442182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 13221666949) (lf 13221666949)) (node (lf 864779649745649808) (lf 9150404814656219037748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421873) (lf 675614715862499336) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 118757993938976) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695883) (lf 918836583665713163) (lf 1695883) (lf 1695883)) (node (lf 25841543503907) (lf 981884780365283382) (lf 25841543503907) (lf 25841543503907)) (node (lf 1035941177349128326) (lf 972852293282758664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 936839987327483942) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 136348502523990) (lf 10537312389) (lf 10537312389)) (node (lf 11216124835161333678124) (lf 1026926274868215872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 8191291194421656813580) (lf 1712209) (lf 1712209)) (node (lf 136356019617974) (lf 130855843250256) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 18143888236565) (lf 1080949679992782876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161174) (lf 1117004865827684428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106603593) (lf 7969849206241004863510) (lf 48934106603593) (lf 48934106603593)) (lf 3162395))) (node (node (node (lf 1188989885118226438) (lf 1080949679992307723) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 29140078338083) (lf 1026919677798449204) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 6272640657369000624136) (lf 5033746499) (lf 5033746499)) (node (lf 57181383196708) (lf 1071944679626981408) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 3288604689) (lf 105558888153099) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 981884780365398070) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 7010456379322219577356) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129789796432) (lf 855777392655319082) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10671546515) (lf 1117019159478976519) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607889) (lf 1035933474257289280) (lf 132504104607889) (lf 132504104607889)) (node (lf 131955422773392) (lf 91269397528596) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753864720572) (lf 936853181467017278) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 103914654638221) (lf 819749695013699628) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 8486529211176512684116) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083866) (lf 87971265249306) (lf 51683154083866) (lf 51683154083866)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p37381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42228b3c7770efa11ba8b2c7fd10a2205a8b1c40b08eb1cd4369446d88ea1de423651619d8e457e1e28dcc907b207441e515d90a61f7a8adc5550a6943d604380f5060a011404e4801802e43d44005159823a05da8abc091046a452a8aac033003a12da8a9c22b01d945460c0813ca29f1d443925083819e1bec84145fb8bf61c92158c06905611f0e3e180cea23301a488c514d822e1544076514b822e45262a980ec935f267c21689aea28f0da407647cf90961f3a8a2c455049d450e41487a4a283000c89fc06500ed42be85780cea27b0cc4844513b905620de42a8836a273024c19e80eca257019489550b1819e42c40bc512ba256133a89bc109226b01c419f80ec937311544dc5133800a01da3abc7570e4944c601d80a0a25f434c404483f907e15c2896c1090e2d44ae00380788f8f1f1c067512980ca05e2893c425049d1ef63de80cea107420c1b1508ba1160ac2892c0fb2129448e2168abea23b019488e512187d210e288fd0d3102501fe032807ea23b00fc03b511b80ca4292875c06521d542e622a8362a12b01943ed884710020abc008800521291f6e03287ad0fb642e2857d0af056920664258818a233049410e808b07d20f140db910721661f8a84cc017019e42643cb5117908e203288ac23707b9444e075857e9037087c044881a90472144411511184de0c82419c81d1065206e21c81b71036211c3f3510f8f7e033a84dc3e9019e426c0db510d86861c3a885d0d5049d442686987b4a20f04940bb51058b1a188c2ff510386821132880c42908ad43fe425880aa1fb211440e87baa1f7203442387b8a0e31d1483850f9811e042418c90caa1ef096410550f5908e1e82840c0cf210201e23e2c7c5019d40d61c383a8900b201481a835ca18f431c84450f3885a115a878c74f21df18ac3c350ed84661142875c4ff008201ea874c6b70ec9439e1c6843507dd42a608390a88f971f2c42a87a6a1cb0e1c1f750e38aaa03b2870c105131d41fe06a80db20fd437e1c383a6a1bb0b940679099100d436e4298804a1b3114c1b150d790a21ff286ac7ef21a721443d450d183be093a866c069219905f603380cf216205f2867c0e908a142d640390b506c1433601e80768f6721543d95085a10a0d82865c059016d4326045806904ce42fc863c2e50ff6431642a8806a15f42bc3fe50ab80d242fa4cdc21503c2033c04f87bd10a61ec24c7c08f009e02da3d1c98f13360a144f547958ff220043ca87a30f4a20c485547c18f82033a855d0ab00f5430e06784d10f8220b6428882ca18320044238830a17f099c15850bd88fe174c26950bb824a42b285cc077000605da85bc7b3216b215440850ada15a033a859c8510fad42c63eb90af90a21f02856c7c3205205da40ac7a3102942ae00384d0a153023c0fe907ea14f214c3e9479980ce1e62852c0772147033c840d0810f49428642587e4a13f08740bb509d90a61fe23f0c8550fc120a64298828a1371f8484cc8550f7d425e3f2884b10751ffe12780cf21021faa0ebc09103ad1e76228834108ed1e6609280cf0f7e1f043cc879d0fc21f5c0dc862302f11f663ec884b0ffd42560bb807721271f4c42987a4a12321543e5508f8f462002846c101049d422e40080cf0f461f12844c267055d421e1ae9085819e420e407908190a61ef283fc057016d41f606a907b81ae114283cc74d0f09076e04881daa0ef1d143b2444b8e8a1e12224c44b01ce112283ac4230ea21e12839c0e9089941c62f786c70ec5412620c861d209137ae6f58dc30d1e37a21d2c13f04fa0e92837c7470d7e1d8a836c7450f0d41863a09060a0d70d4422b50698bca1d9a833c11504bd41962c285aaa0c71d4c26285d6a0c30e3c1dc505f8476416c226476f8eb61cec3c6876ea0bb1cec3c5876c8ed71cec3c5876a8ee31cec3b8427184e200da82cc41302c2416282dc0eb0c79416639d83910771415e12b8163041541562c685fea0a7092c22c50518abe1c3a827c7510f0d413639f839102d20ee2825c6150efd0dfe39d876a86db0dfc1b680eca093096c055820ca08f10643bf5045868e0bea2c0c6150a6115de2bb80d90b01410e3a8842d079941062ef903f8b0a16a281ec01d006612ca18ac26f062a0bea80ec557203940ee3a08415076d40e681c8cd709d6331a81cd02d19b613bc662503786c21fe481ac853101d40ce2088408a063035406c8636a05f155c11c8636a05b14042748cca89af01cc26b4001800e000c000853f09d217342678179205720bc814c84b0fb1409e2078391076d409606f80e5006d09c613882730e71408e3878717068640862ad80eca03f04c42cf501d845e18da3b9c78d0ee5406e3ac8770a033034c070825ea02f1cec3b950158aa615fa809c0e704bd4046234900f82260e02806c3430de5402e3a0829d0d1140262a8863980e6120c26c46358c7203a431a50078aa215fa802c22f0aa618ea801c06d0aa21362153c55109ad0a4e1538293006d400630e8fff883e1dfa7fec61d0efd3fee13a82fa9ff31cdc39782c107c13fde3528fe49feb04ec0ea4ff38bca17ac5f94ff18e961d9a7f7c5970b3200da7f6c7671fd71c741d34fe986b21c127f3c38d084a0fb27f2c275068a0b1a7f1c6230b1a17f27f0c5e50bde2d727efc5e50bde2b727eecb830bc62d927edc359060d) (ReplayFast.packedGroup 6 0x4314408836100da041c116808f208b3d5437e86f91e9e1ea47ab502d824a08543da87b10f6e42cc8ae87f102ee06dc12783c107ce114c2235027813a204e80d87b486bb0ca4045835d09b2204c002901ba1a644fa803c10b0a5602ea7fdc483096d0f0e09282150f4a45741e181b89fef099401f8ff585ca44bc89f4fe58c4a17f27eec04504ca3bce04e90fb05c93b8e22c84d89dc3121c24287389dbf03ec01e913f2126341275ec34f089d3ae61c283a69d17166c3074e4d8f16405a3fac7f510110f8e0f183e29c4304542bc43e3823e0b9a1edc3db0e620f8a70cc2b51c0f4304268479984421e6226cc32909b13726034908a9b8f01a4857499b81e6266a3cac06b0f290b9e19982e69b8b0cb485c4d818a8e42f242acfe11fb9214e10b915890a301cc8a6484f842e44a2426c0872261212e19890c89093140c816407d80ca01f203cc06500f106de04481b6855f01a415740a1810e0282172c08b05c906e604481b8837f02240df44d180d6134204ec0870139143e046850e899f01ac26744d380d6134a0ddc08903750ace03482b2856b01a415a417980ce05e20bdc06702f505de03381768a1b02342864511811a144204fc087013d028e04380a285d3022c1744513811a144a0dec08903791e6e428879a8feb21443fa47cd90a21f323dec8530f791e4e4298792906b214c41a481d903a213a423c81d1091211640e8844904f20744134821908e21323fbc8470fed1fc642587f08f2f21543cb47f390aa20823d0c8550fe5005e3d080168f3f1e7c00b479b8f36005a3cbc797002d1e4e3c9801680ef03e403280769af701a489e4d05824a019c84f4ceb8c36415a104c21504113246207904c990f024c822498f8e76406a18ac09306291dce39d8772854f01cc153481b8222401a403c115202902fe04780be8177023c05d46858e7a1a121ddc74107750ef63a083bc900b01c47fb42c780e20b1a17dc09305f51ff60498ffa8b7b1cfc2de418780de061a05cc08f017102de04780b6817b023c05e46838e7a1a0a344c73d0d111a1e39e86868b871cfc2e145bf8e7e16fa2ddc73f0b75170639f85c087731d041dc43bf8e820efa1dbc741076d1db639d876c8ff302447fa41d5812207520e9c09103a5076604881d889b701cc26d44dd80e613723efc741204d1efe0388fe48f530d3c871407b80f63ca226cc80505c90f1e07f821504ce02241958069023e077c01e90cd0f4a214c3c987df0ff2005c10481b9217e422432d859307d61d543924077a21601da135cc5b03c6314a03dc07b1e150826044811f03be06da03dc07b1df1033e336803680f70824135881b1d8e389c133806901160cb4037821f07d201ec1748809100e214442a87fd0f7e204426c818d1ea2396c64d80f908aa42e489090bf019e190c1e386db0f05136610f806901160cb462d8d7b01f6115485c80cf224242fc1e386db0c5e1e0a03dc32d0116099c1f482e9100e21543df880910a21ff43d4879b043e01a408f82e703be31ec07d803d019e42fc00b807b0a761a2c23c84bf09b239d240dc08b065a08241358ec704ce062440d885110120ba41f48e2690371ea464d8d8b0fcf03ec86647d7882e0c72104cf0b04d63b1c3eb8ef8840f08243be82068faf0cb40458267031e1f5c3f38d051c0e0c04172880710aa20443e947e784ce0cb469d8e5b01ea0c040f087e6901b20340f081df19d5203668881e31af51f9e04583e905d2203442387b905ce000c04e47d3865a1f4a3ebce2704ce022c19683e905d21f5c173811f0fcb062c6c547d7820a07744c782fd0fad1f6e72d81df1b151f5e403885510220cb472d87d381fe11541ae42e78116087c1f49165036d09ae1358f2905ce388475e8ef31b9218c604483e9066e099c1748809079321443eb85f685cf0f241738ef91b9a0f14133808b00d20cb43188d050602431a318c3c504ce022c034832d07d2371a173c32d1d7238646e28d230116087c1f4812506020b9c40688470fce06dc0f081e31c9a06546c043c987923be4713826701160cb41f482e9101221443fe8069065a458484445f7843e01a41e2910687933ae470c8dc501160fa410f83c9020603fc76f8e4d03363b842fb8dc5024a0fa40458105065a0b9c745835703ba458440d45f7824a019c404880d10a2211c3eb87e702f206fc2e485f5200a3b8a1e4cdc5024a019c10f8eb907d2022c082832d079207747458809100e20344288855108e1f5c3df87e702f2033c0df858d0c6217f21e4cdc5024a019c10f83e9011606dc3f188510fae4584883426b84d63ca21e1c125043a1e9442987d31fc644a2135cc911d7a3ae46438e191b8a0cb404583e900ca03ec10f81250fb60f241e187e5037e17d413586351dc509ae092808b0bee44cc174826b0e493a2e045808f05d20b9c13282fd21963a2a899c809100e214442a87d70f7e45a40bc47e581f601941f4808b065a1f8c3f2885110961ea440591328fb7087c07d806507d20cb488387d310a61e94032808b0fb6211c4069133a2660ba2648d161066e32446388e211b5a03ec111909499230cdc034808922d6087c19b8c911de5137e03984dea2d70fa41338dc785d2202442887fd211132466488dc6a2d318c40675165a1fe0ba2892c22f0c7932468928c90a1ff43fc3f25121866e01a410f912122ca)) (q (ReplayFast.packedGroup 6 0x202485985f7031636da1f1c26704d6189465583e32232316a135c0950662099c3128cab04d60fa41748809216617dc0c48c5e8c4b3ca4198826707d20ba440490d7031e45846bd404d9d8e0cc4133808b00d201ec026918723161f946558c5307d2446404782e918be202c862806f2142443c0dd853b0bea18946688239205e03b466183430a9a33523f2cec71e52099c1739119023e1f946e65187809a3b1c133918719560b9c88c811f18b7317c0c48c5aa30f013476391871a8e44648c85187809a3b1c8c781fd22a73ca413382e7023e362a026c07b1d8e461c8a98c9b1a76462c0ee833104ce022c03490e105fa0b94862910f1e5201b4047853b01da099c19881dd21c20bf4172880921ae013c05c90f9232614ac1988e9d1eaa3cdc33b804d0fe9464e8c982391ea615047a75193a2be35ea8a9d18703ba3b1c1988267011601a48c78cab18a60fa410f808f05d2202486290b3221e17dc29d8c5f00de454a8c7cec70662099c8c78d4707d20ba440490b30bee46460c78cf2a31f0cc413390e105fa0b9440490b3031e3ca42fb8dcca31b087c10e8ddaa317087c10a8e68a313077487080b718f6015c0ef8c5aa30f01ec1a186d0a30b1c343bf516981e245a28c1c3350f8146060758578a2ff01947f287bca2fb18643bf517ba2f21e9489f8003000a0b9a8bcc3e90666457486d917b00220ba218dc22d08c60d0418d9178a2f70fa410f81b6a2f311348bbc44f22eb0e5c2045173887e03b28b8c3410476452a898c23b07951fd613282e50fea0a2a85ac6f3215f199c369504d88f6133a810c6eb01d901ee03d8f0a9de704ac0c347b980c212ca3d4c23700de1ea203dc07b1df11eb677084b68db700ec0f080768ac7156c87d44d98aae137a1e5c34f20410f1e2ab84dc87871984369435d8f9a1ed2051c6670d5d01ee7138ec704ce0cac03d830105ca445c3dc80f5011601a41ae821503c21f1477980a30a7614542b08c9b1e9e04442bc407b9c4e34ec1ae8ec700f60f2c64d8215078e0f0c6e684d90216158c7a744d9846e015c07f832b0ac63d3c26c80b7017607742958f37008201dc89f84530f4a42742bdcd7b21560f0485a44d984ce022c195806905fa0b9426c90af10962024862845321ae443c6bd86db078241322b1c647031a3d421e1c3c302163d3c3d68f5487870f1c02b821501fe158c2bd82fd016e02ec0ee852b078644c479b456381fe3d3c2b182fd016e07741e18645227e01fc7a9804109da3cdc7a1909f890641162ab84d6898f3cdc2958f4e878f0f1c6c543cb8796427c001835d1d8e01ec0cc9045042a03fc045832b00d23d4426382fd21c207743218f5322e21f043e190b3214205e47f181b8898f099c045832b00d20b94857884b218a1bd4345910f0a761b6c87d8f568797427c822909f1d8e0d7419584c7042a099c09290bf07d601ec07f808b00d2415c1e581991ea2190c7a991710f823724859879b02f2196c2c78724a2e308ec29d863ca13f041484f44c786ba3b1c0ee81df21c20bf46c584c7208b062c6e644c780d203fc04582150656099c17290c5221e2024859812502f21e6c26384791e860a9c8224fdd86063f72779c03b01e23bca8b7c551225145b628e809ea2d718642de4d5d9aa61a446ae5169807644fa8b2c17920521e7a8acc5510af145361c383eca27b035c06a844c8fcf1e943f351338216081429680b88af703fc085826700d20ca404582e5109642bc40490c50d161bd4869910f227e01fc29d8041098615ec29584dd1f2544c6020913ea25f3fd43d251298906135a890c4830965432e01a84b48f5b03bc06a80d70652141437e807f0f4a432c3d64563842a03fc13380690652022c172884b0ac62024862868b21a6443c03f853b098613747d75107871a0fba2b1c32901160b948578809218a434c887856300fd40de195868f0df240dc158483f8f7a20fa822c0ff215e41147a7509f809e0d7407f823f1d8e099c03d909f220e0bf417f80b701761874105841d21923a72885c5a70299441e133832905ca202440590d72142362c157820921b30f0486c50ff8aa618f287dc34f0de543661f38448a19b431c12750cb902a43647fa50c98da6198433782a8a18f114c22450c1a27e00ec69d4ff584ce427486d835f855e0ba41e083e7088d0d761ae835f01f63b1c13383291a760c0401d8ff486bb0d7472d50bf836e43fc174435d86be3b1c1ae807aa173156431c435d845a03ec85c90a903fa0bf41ae8453217b041c12f50b9a17e016485e810704ce0ca46c5811f0fce00f43d287a721b6424417282e905fa02dc0ee90b89b4314ac6d050bf9d3a42f607d832905fe3fda85cd0df0295411637e8f549dc73d543488f4286bf3b8c1af9044a11311ec268504581ea34ea1afcee31cb60d7c64d4e8b8c2e3a2a408c55109bd0d7e763807b211201b403d822d011e03bc76382670652212c1728809218a435c40882af078241141af8453216b3d54347904d9d7a3d5a771cec700f641342118d3b0602099c0458ee2a09b413472d50af865242d4172509f809e0414045845309b20bf487080bb0c3a1064105504da09a326a849c34f08990c6e02c81070636422e0ff80b6a09b01ec763904d21130bf48708259031e08b46e6905707823af436850579af61f64682504d80f63b1c133832905ca) (q (ReplayFast.packedGroup 6 0xba68b08f28818300e40d58ec700f6030407c8e5b01fa362c7a78341045a023c42880c508c63fd43d2803d00fa047c3e4826701860c6c0ee83e3217e05346e683e7187a3d0c2d0844709ce0f5c1e982e91e6d0c6e116846301de097a174c05b0a5609ae77084b2818300e40d580fd018203147638f4f1b16047c01e826b1e510b9e23584690efd09ae133806907d20ba440490d321ae1e6c03e90ab08f212fc34588111e8506ae71380391d8e01ec0d582e704d6326c0ca83c884d70b9c64d818b018a09ac0618e5b063604047a780572266117c1338dcd024a415c86c90be88bf117c2328c3d0efd0c6e036808f01de03141358e5b02023d3c8b8826723120bf417288092166030c62d8dcc84d707f413542e78636326c17383c99a7603cc72d42e7831e34ec17385f68637326c07780c50636023c1a08267079208dc1f58e5b02023d3c3d48851098e0bf4172884b1012202c86b90a11af60f041b7844707ce082424044c7809e0d0487080bb0c3a15cc105845f0701130e30e820a8903369434a8d9c8793030406180c501de396c0808f4f059e3a743ed8dcd009e099c0929057217e362c1e083e700920f2440482e505fa438405d861d0416117c22443c984ce01a486b879b215611e434590031dc50c6e13581dd07c6063c6e6426b845a118c13390e105fa0b9440490d70af506ae0d58ec70072326c7948267018a0fa4174880921ae35ec0c5915e83573b1c01c80c522a61f6c64d81dd04d6063c13381ab1a76438417e82e510123ca41e48dcc835732ac3188c5e82531cb43b6404d871e0eda01ccef91d8e01ec02681291c4e00e410a821306820cc413381ab0636344401d913f0f4a427486d8d7b05d20f041f38450863706ac01c821306820cc4231831a835700e424081ab0212023c1108215019a084c1a0833118a639ec03783eb079645c42ab8e7f1cf239d434a84ed0f2a42aa240c21504260d04198911d0f4a3fd42318e5a807300e4240842306a234ec72d84570db5120601c83410662118c116831b9fea1e94860403986360cc401c87a504ce436c17282fd05d20f9c3d587f1213a35ec1e08e5b0902164c6c544818212015c05b81dd21990fae037823701d900e688e913f00fe00e40018041007a04241a0833104ce3a7487c831903ba02ec85f861d07ce0fac101848108ca0e04386844d089208dc1e08f4f20ae14146f84481890231143bf44818a0a131a1f5cda31b3614146d0431b86820cc4231822d225e44740d5c31b1d3904a6713804d1d8e01ec0948109022606ac794435f807613e428e80790363442404f41aba3160cc413383e909860ba2094c04d1d8e0cc4133808b00d201ec1af81750992087c8c581291a8e00ec89f87a50f4e427486d87b3212242ac17481ab0362062404f87931b2a196c0a68589092612043488f808253087c8c5833104ce04a48548d95007a0fac89f44c980f63b1c026835f0662099c04580690c4a130c17483e91a8e00ec89f87a50f4e42743de87b3212242ac29d84c91b2a062473481e1013e14542b08f7f0afa1c2c7c1868f1f0113268ae84c889870cc404580691012431486990d7221e44fc03f90ab0a76010401d84c30d16354431c8d528c4b01ec763804d0c4a3ca21f5c7a5213a436c6bd90ab05d21d541f583ce8b270cc4133808b00d2047c01e81df227e1e948ae87930372164c8bf46258662099c045806907d245ec17481dd1012431487c90d321ae443c88e913f00fe42ac29d804109861a2c75686391d5d132608f81e30f2606e404f814d0cb613242c9849309010d7e19882670c4a376c1f4917b05d2077440490d3223a44fc6df803b06bd1896198918d212a0f14794435fa1f233ca094c2fd06323fdc754404d9d8e01ec0268e270252043c64d4129993604a41af83310c4a1f923ccc6610d0518960f08e5a86bf063c19882e71fba0f8c31242e783c606546c5412985ce1e641738d3b00da08dc1a0808f01da14ec1988129042a088473d83cb22e2155c73f8e791cea1a548558803103a1b9c37b8e7c825301b411b8341011e0cc41338069025207741af8e5a8f3334ec0478c5300da0d041988267011601a463887991b6e0d7c3ff87c10f8a1f0c86b91170fe235ec174824f07820f9c86347ff847637bc07483410a9e15043ff8df28f33023c629806d06820cc40458e5b06be03a411d8f530f32153c2a08f570fff3d3c38590b486bf0cc4045806901da14ec1af84530ffd31c662983410662099c045806903ba462409482fd01d208ec172884b1012431434590b3221e316c6f7854f0a8237cc7a7870b2019316e09281791cb63d4c2e481df1ea206646c54c53842a08746db42e7831e0b9a406c44d089e104c8ba435f8662099c04580690f821f1486b911706bd0b9e17381dd0bef37341f1c22d08c60d041988267043a049485f83e7088e0f0482b42e7845a0d046e6833104ce01a410e8d3b025301b4045808f21c203b417e853b21b90136763833104ce022c034807b009a043c0848113022e31c46558c7b18a6462c66783e903c242fc1749179000643143d8910f0ac2027a026ce271d8e0cc4133808b00d201ec02683e3231617dc4068cab07d20b9c174812910164314850910f1fca06ea406c3310fcb3f741678e9c8c4b0b3c6df45f7812a0cc413381e1101a31ec73483e905d2) (ReplayFast.packedGroup 6 0x10d43c251db8dd21c426b4cd731ad2078467251d98e7e1dfc3c7857ea3af1d2c3b251d5882e023c0498377064146ee1c283a88a170a1486f45098a12142c84c4e9586060bfc6984d1b9a360c0474a489f913e46ec45251d38b56161c4654e0d8122184c8e94e0b827e0ea267dc08f0126024467d8e0b060238328e9c5950c1d35d620d8d74a3a310d421488be8fb700ec2a287da9aeb0a541914cff811e0244673ccff19ce35d40f18d0a99ff33fc70051cf859e11da85ec741217947362bf8534a397189c2ff51c984b211c28e3c5eb118947162128458a38700ac06d8186a38317ac7f851bf811e02440c68191040d341e0f281df1a0d46f685a86d099a3105c66851bb8bd6161c2d54d6b8efa11da67fcd6b03ca33fa673c1df03c2339a8dcc05b017546de38c871f0bad46d613b82790e7146ce31e80d50af946c62a4847f0d2a134a8d7c08d0a8e1ef28d6c337044e1f028d5c0f501fe312a8d4c165077d469e08483130175469611983ff03a5468e11680eca343044c11780eca33f156426e519d867a0c3c8cdc26f05f52f2636286c11791466635d86bf0d6e2f128cbc5870bfd46561ac84568c4b189426751938076464628c809ea31f17e4286518d843a04940db510b8096442a8c5c093068e03b23e5c4fd0b4e01e43e5814ca163019c858518980c200da8c3c6690eba1ce285bc54d0d1a13421b0d0b706c145fe1188133030d45ee1c7841d077145e61ff8c86a2eb026c2935153821202ea7eec43b072e100a7e3c61d016a08427cfc55b20193c0e28b8648988b108c6224eb18b0a17742d54e7d8caa1c9266ac6550cf533461b78476930305841dc495b852a0eda4a5c169077124b63c6877e921704b40e944bb897639f44c085db0be2252c496895b0c561614820890b0c9125f624785a892df1ccc341490b8bb61d3c2eb84e1125922ae044808d0c0122361a3844e90fb16542dd460386920c522dcc73b22e914862ad86f2897739f44c08f030976252c49685e90f1625f42b78fdd0c9112ee78187770976180c2dd44bb99aa252c29085b91156223473e89810e76334425d8cd5129612a44b788ab111a123c4968e7d13021de43c6878b121625f4361856f0cfe09f462d870510fa0d446f8c0b5064933562478521027e33544964cd199a21dfa455c92d0a42123c25d88ab1be2252a66ac5e90b5d22ae73e8981095225bc75888ab02de21f4781878d19a93c0e73e901713013ac6043808b12770a1418548eb8e4219f225dc93b091e02340438524896312c401084ba8a433ac44969153129623ac66885e90a4239f44c0873b011a45e43bf893b0f16159c2bb8fc69d6324b48a9894b11d617a4290808d01163ac424d849712de24ec7818f9f0a6d45d63c5877e9f3f0c5c3444eb1925a454c4a585e9011a3e7a475c92d22a6252c2908e7d13021cec44688eb1d6225bc3bf878d0f16242c4be83590ade1b0c3824eb1925a454c4a585e922c219847588683125a454c4a5888d11d617a4290806122ea45e673e89810e7602340438d5b0efe14ac3c58fc70ade25f28bac92d22a6252c2f4808d010e24ec2b38d5b1f8e042c05d4eb1811a3ac28b0c27d1aa123ae73e8981010e022c3bc830b04fa23ac4b7915f86fe1cb434248eb8116021c18585e909360a142d488ab11d6107443e49678e6a1a1a290c089011a021c61e89670c2a24ec2b38520a2a7022404691330c02259a8a4c6270c9544ce30985950b7944be3908678a23b0e4420451198b2a17021f8c42907e10c26043808b0611436e36b8782a1b30a741dd50cd8f1e0dec3884dbf8e8a36fa863c6210f0543061c2842d079d42fe39986850d06018424284b2a17b10543bf50a9871e0eea84dc4a90d0d42561799032a0af1984366504988461012801c6150c113fde30b81c90c1539f673e8f829feb0e0c1d44fe58cca00da300c6270c01180e044808d0b0616543014fdd8c56256a7c1c7450ecd3dfe3c7837b08ed3b8e1a3844c9d5f1e3c3bf4ead82da1702754c6650cc600da73ec5e512b539ee2af86509ceb16543044cd18112022c208841b19a137ce208877e8c07180c4b34521892e14826f8d04112b537be3a487669b7f176c3b34da582de0ef26d1c1630b790c261ac83089b43051c0f54d9d8bc21d9a6cdc42308b1365617986ce9aa3198434248eb8112022c39183f318b623ac206890a99e70bcc2014cd598b6242a668c8eb115632ae1c383f298f702340438c5e98e30dbc2374c5f8ad6148a62dc089010e314e12581e8988b08fc2384c3d8b0e180a425c34707fe43b2006c069106220b484787c1001a0ac240ec08d0a921ef2405c08f020e03b2404c61d20921064076808f0419200e30a860e8fff016c05c47e58f6620aa3edc47f09e618e2386c22f022a452236dc1e501391a6e33386cc8cb70104273863989a218968a180788bef013c05c4593846204cc0e9457b8c0e1fe2264c77304bd131e11183c502ed12fe0e981d702761822240c559091911a605186f2819f19bc067445f8d361a8439c43e38c361dfa1e4c1e11fb90c6e105861d017507f61a083808357122c24487388183022c199909a80f710741db40399df2389c01c81ab01e234ec01c81ab01f201ec060831b1cb6118c11681fd21790c6e0608039035603e476380c51cb6099c85482fd05ca202486b8d7b0312)))) (q (q (ReplayFast.packedGroup 6 0x2e0388ecf00de37547aa80630e163dac19c800b23614956036925300e616dc92a8c5898ab01b462a926524ce3272932cc5509da24aa62ac06d00e632649328f4492a7494c4af8073005200642da84b30a5231544a98d891e8a065c3228e5898ab01b401480190b6a12cc2948c9d18b2065c3228c7692a700a400c92530b6a12cc3bb926d0c2a3154294895f00de13b46e78f4f1c52174c2fc8952a50314a42bc527f849619428a0c0fb06561ef485887a5228149f627784fb196d494e039925300e601b464c8c9f09de328a92fd25f1f2e141c7cc525f89fa497a93dc4e709e613c47d5527984ce372293bc4f109e613b47e75275866242aa939cccb09c63302938ccc7197a139466f526f882e0c92936c02900321cfc39e84b6a4d70724934c3970809499e2798f5ca4cb14147a552638a0a3e62930cca309ca325a92fc4ff1f79497638e83a8a4b7496c28185051f79496e7da85071f71002e417882d20521f04005817892bf23044af88f70c91496632f8684a46f1d0491b499b8112266a92bc81d0f491ac63c7920c8d5b1ac439686aca14b00ec85252559b1213cc6c85253a4a6141c2788f4aa4a73d1c2798f62a4a3494427f84e71e95494679a84f31e7d484e8c282d883ef0384012801903ee484c20781729c0b00f489f435d83ca0d72687d2511c0a078c687525183ca077c68152498e461c742eb523f8e7a1dfa91ec7450f05257e2f785e312bd48e605a853898cb098c9164c5788fe143262ac0e1004a075490e81da9897161c2d44c4982e60672623cc4918ae311c0f08c549893312462581e318c931260f281df18912566142867e86bb027c1ae814c925701cc0368c9909d6328a31cc015000a18e2460c959118223de7769248918324ac07280e301c248f422788c111ee10b431e8f2e9f87104c91c492b8f1a25643b687591dda4924495923f00e23f0c766524f884643c2926c41706ee11da85ec61521791f963f2809ea4971d6c8f3524980e601b49238fc10a0a3322923c4ed09d6338232dc47b0cb549063f9849e92b349047768958a48b1d347ecc6d90f052566037807300e23d847a48dd31d9a17343b8875912b23f0e3488f669ddb0394070863c9dbb3f0c7758edd0d1a3bb27e1cfd91f821a3c7e14fd98d221a547ec52438afe3d6a920c5db0c9148fe0398f48a47b038c070807100de0f6c3ad83e123ce0e5c226523b885a413a7e3c41f1f8d48e630b81c9041548de20e8ffca46b103423952338c2e1dfa4b3c2a312ce0eda918c65f0d5d44ae3d5882f09da44aa917c32b001948b61958dc88f2b1e54158522b88221012914c47b09c6133a913c263244b0ce41585223804200a401780351fde16fa910c55909bd487e19780f50f81181e30381daa43b104c7fe521b8bf206fa90cc067044a1f1290bc137030d4856257805d0d0d484e0fb890aa4230b7436a4fdd881a3f72907c1af0bfd4836206877ea4171b0483b52098eb60dfa903c7210755481638d85aaa40712643628678a40319ec38c8764a3ff08b48c551fb8e8a1d8a2d2c71f0b4a19f28fbc20d0416015c05d46038cc20f0c30186cca3d7197c34151e38d72476632a8678a25f44bc1d450af8eee14d278bc41f016a0c8274ec42d08b1383e02d80be9a8b024c8574cfb86a21c024abcc811d86139c76248dd84fa19ea42fc75923cd215e1b7832085c70b8c04b4509811e024c151832285c7023c049836f052a0c7a170c295077d06d63c685f106fd06ce047809104b2081a04bc09723be23d445d874b11ba02662f78766812f217c4ab8d4519f624fc706896d1122215c04780850036024c0168091078625ec78b88830832186c107816f116e0aa41428e0f1a323a7474681b3036a026404b82e105c6142278bc93f011e024404d81af19f933ee706896d1122037c068808f0036024c016861907861b444bd853523b215fc20c84150e16220c45b82a9035e0a1467d4efd850a0c1a6a2c85f12ae478c1c689511a8a3bf404986d30ca6199c392875513053bf604885830b0e200c4b64d4590be255c44891e323d6037c068857d127e254406e80db011e00bc00d8093078625ec25c84510da2127421a870b1dfa35141808f169a4f0c1469351eb90be255c8f5898923e70dec8f7c78f0e2d47ae49f8951005e006c049856b078625ec25c849d1e71255e8fb91f310e647ec8f991eb01be036c04889570c6e47ba8fdd1eb23e647ea8fec5690dfd47ee3138956a3f3024430b860ca3ef10643c680dd01b611448e451f58eb21db28f9d1e301be037406d91eb0c6e114431584351e5d47c623f9098a3df06bc71551ed8ade1bfa8f5c78d23ca1db28f4c56b0c91479e3c6876ca3cb037c06d80910e5e18f430851e390be23548efc78d23a71db48e3c0930e5a1b4a464c49d0cf121be24e85a890bf023c04888c910de217c20c91de90bf232442f8ff10bde219a44fc093078521be42f889f10dd231630e853490df217c8e0886e913f0e3404780910832096410682070c2e04fc0b083a9113d217e047809110be10648f191c7118a096410682070c2e04fc8e951e38832023c04891df8c36096410648c9a3be478c4628e0d119606bc88288c8a3c7477c8f18ff1128717944a151e3871a383421a83ef035e3fc42f28956a3bf17ac7f891dea3c31b5c3c251df8bd61d9c3a488c8a3bb) (q (ReplayFast.packedGroup 6 0x17742d452b1828e3ac2957c5e11bdd4ab60308538a557051c8dd52a9828e16aa152c4ad054a1a1a953cd851b261e046c752a58e3e16a2951c48f24d94a864fa814718114a7e36c9078a53b08a40764c4386ee310a94dc27d07594a660a383a8a52f051c1d6529584964a4e2148458a5230a64344528f939a1b044e5528d8bd217ac4e6528b8bd24a262f58bc6a50f0a64342491b8016246a942c24b03cd4a0e0a3824b1ae549ee1258b96a4ef17a42f585dd177149b60a385aea4cf08a412f526586e61c5a931c3710649498639183a8a4bf17a42f58a84a4b708e40c340c1843e03023a3c6b70e8d038607f80e0a25703f48954d1b9d2a346a90fc087243d478e24c91e2a35b01a48d651b38aa646ca1e5c08f079546ae08f91aa81430114050521ba4f6497a110c2212435495e30a853697931adc5e4516d81ee45b236dc0430db50d7e07b835e9b8b03fc6e252558a92144a912c6172449310629e8c408f3704243cd51b1808646c291cc61d247149363c7924c929710544a54981883a2602929c6b519a94946117906690a7019c429484d81e22132303c2350c0d142620d8508a2f705848bd457b846a15ea3fec3450ff948be02c82a88c731a5431c522583921832906c1c90c161cdc20451998112022c65550ab8ab6422e1a480eca073058c2e0502d811a021c813c49d0a49406e1cb83dca03308fc1a884769f8b1d3c3c14f9b820e422a7c9c7350d5d3c7639b83e09c6b0e4420784048f2b3bcc0d346398c721e526f4c6c30d7a1b1c6154de382120c641c04d599ab240e2424cd5919b6212466f4d8194fe2ea40a389c69ab349dc92d4d53980e12745f44d4f8d6a1b0c3608bca9a672f1c8cc8bc2986700ec61946078276181a1e5c06d020a0f2a695c263066e0aba2fbc1050bed34862ca860a921708d44854d038cd600da621c78f0e29310623e85170a1930d6228844f081a1022619c0f1204d259e20d8966986319b43664953846e113a495c26d058d23de179831c8fcf1b643c2479b86261dee02d80b68e8f1d1c3b242ad870a1c920f9c6952449039630e821081c307943bd40d38c321702039c1f10171018e41a850e804b085c07f90b0801701b4039800b12563272005c06d00e60094930800b00da01bc0398c5d023a01c46408c31004a039406980630fce313447b85150a52326c2a2847f0afe0ab463b89530faa131c0708c95043a31a40f9921281c301cc036800b00de3174012811d01ca03840bc85d30c7a3282156c043010e047410b91b101e61ed43d890b30f361ef4156817691ef039406985788fcf0394069887880e7009407280d300e613b427987e701e249447ae8d4310f314ac2bc47f78fee0a2a3f3c00b007a44fc01284f309da039406987a5106a3d742bc85151eaa151423f850e804f08942e98178804b01cc9179251245e002c0398c3b004e00f407280e101a600947a585051e8a15e42bf85150a5214ac69c80f1227e1e9c3d9809f03ba078c80c8e250f1e48340e9477b860a02722c7c22502ed0d761ac845c8623360427c84ff1f71099e0ff877e804f01cc72c88f7004e01cc7a240e38c2a14d2013c027042e48bc005806f00e603e401e80e501a615e428a8de909fe378c89f852b0f4e33c43d991b0804f48bc00580f9007a039407080d300e600942bc857f0a2a009c133831106ba163c30e86150a52075468780e309fe1dec3da91b11aad1dee07c803d2035038e07180e100e601bc6a78de31c6a46c408e902d0f6a3db485984c68b1f145407c803d00e6018c3bf91850e0e44fc3d287a70f6646c46998d59065620746a9435d827e01cc037873d0ef649b461a8c411866084408e81e506ba126c43c431181ca034c2bf857900e614ac29683110e7e1cec62084fd0be6310a188c0f9007a01cc031877f230a1c1c7cd8339062213fc7c99257227d0c4619c80f900e6018c7d88f1d103a1f9a133c07300e23b12013cfc501ca034c2bc8515245e002c07c803d00e601c40138d21102646c2013cfc501ca034c2bc8515245e002c07c803d227e1e943d3915d0f6646c41338073004e0f9c1fc82091a05009e071807100da009c17d831506220b52133c0f9007a01cc0378063227e1e943d390a7213a1ecc8d88cf11aae354c695811d109e141c1988267215646bc2c790629f8b03940698579245e01cc29592509f373e6c27f8fc4a45f01b40398c9891ef191447b51b183ca46c2133c08b04ce1e5a8d8c0f3013d46ae02181e3029945063e687e283e7038401281f307ea074a62ac04301e60d724b7c7330b81003e30c84a912de1702006c691065603fc00684d3001e0054916400b98aa002c039806d24c23262050c305014136069318f9498ab002c039925092bf20ac4a9c8370a1d251613182ae83ef1b64216907880331b143b4400ba4da123c92985db12be0394069807300e201b44a98c5524aa002c6c4857f003207dc909401980e63d0c3108e250c1a17e42d789448017315492a895300da257c0058c5900da00a400c84b3193614ac28a926d01ca034c2bf8ca308fe01b40378c5d044a01c4640854b01c2018c01286911b0220ac41b850d0bea17e463481f703aa46140f78c93235648ba005c95f0a963154014801924aa12cc29580e501a601c4037806309e63d546ea8ecf1a86023411285d301e215fc00591411e25) (ReplayFast.packedGroup 6 0x108c9fd547f850a19eaa15c66b285551f625185c0a8f706a4a3cc7230bfd51dea2f9104a70b1e3c9c24a398bca17ac51c5475850a51ce1d683a7027e1c84a2a85c0a8e30a3c14d8036a8df0d3c1a586aca8db1e3c90e544ba896305aa35c8350f6151a608186fb065e4212a33d35d160d2e8624e849b17415196211931ea8c702c407241b58c3606d23abc3850ead51863108786a8bf06a4105545d8e5e479a0dac1b50e5e4c4aa2dc61d0b714dbe3c5936ea8b31c6c2ff54578ad61942a2ac48f0cf9514e313862b181d4c4e0b193129c17382c10554518c8a3caa9fec62727f9497692e8786a89f057c058820ea5f34be42ff544d8ade1b0c37f544b83524412a24c58516f5511e0748578a88b0a743ef544381d215f2a20d091105541463a7862b20a150fe2b58567175950f602d820ea87715ac38154398e621db2446c409111a1012a1bc74d176950d61ac8700a8670d5c1a987c2a8634de47ed542f892e4102a16c55f0c421922a15c2bb0d5d50a60d491caa84f082c10781070175509600f80350965508e93b8f82a83b0a7c3444687894a1a1a9c1c5e915cd497e92f8a850bd22a6292fd25f27054b2e2f78b5aa39b023c06880df2399008e0488023282949de93b92cb28393a1e7e78e870c8a3f52a10d40f0805507e2ba8534a83b2fd42f18baea83715ac2b78a7699d7186c0b18ceb2372083aa0cc5e514f5505e31586271535505620284070126503aa09c0910126101aa08d4111f0e191c73754118c8619047354e6d9cda3e143228f8aa81f0e741cf8036a81b0244047820ea81714dca04c10b0afd4f6e30d93daa177019c85d54078c5650162f1864aa80718aca00c5e30c913f163158fc4a7ff18ac91e539d82c64e729fdd3fb0bfd4ff63158b7aa71b1d249c6536b8eba4daa9fdc1a908094fe63198fc4a7274e4c1d353f7827e4a6a9fac6af0d564fce2ac84d6a7e31cf490e53ef895247aa9edc5f127b54e1e1ac9386a7db0d649c053eb8c5619229f4c3590e054f9e32f8686a7cb0c141d6538f8e9a1b649c753e38c4e49129f0c7490ec94f7e0f781d4a7bb189c3c353db82c6170a9ecc5f10ee54f5e2548682a62b189c98a53d5859a1ab29e9c5db0c954f4658793cfa6ba293a9e6c75d0cd61ce29e5c6270c914f2602b8109016d40e630d903885871ccc39782c2a78f199434153c58c3202c42558538a7871cfc30c86b08d67159c32442c385861aca9e0c50109f613bc7ca53bf8e6a100a9dec13f03d54eee33282910d094ee604d8c52a76f0e5c2218402a76b46ec7f8813f0bb616f29d9c6130b2a01849d8c05d0b8141260d49048a75f0d4487953ad86f60b4a9d5c73b072e1d6c39c53a9872e102a9b8c35126e14e9e2c68bf4a74b48ec57e53a3893219e29d0c58518214e7e4108830a73b096410850518f06414432448eb91d60e9a9cdc5e9093616a29ccc061096d4e5e3a68782a72b125c2f48c4aa6ab0b049aa53938706100a9c8c7310e6a1aa28bbc1d522ee101a9c7c62b0f054e362f387669b3708fc6cd538b8dae1c4a9c3c45d270e0c327f2c6890d0a12b47f25389884641aa04cc74501314e1e0f283aca70b0dec23753838bca2a429c0c24b08b944368868716a5931d3c964537f8ea210b487752c98b0a18ac964537d872e4dee3ae83e0a6f309f434253478eba4d1a9bbc37d01d94dd61429296a6e71e2c9b65371847e11729b7c75d0ed94db63ad876ca6d70b041ee5369850a0e9a9b3c75521d14d9602c80bea6c71b5c2af936186a21c4a8a7c385229d4d7e36b92f4a6bb0a1475c520d8c2e104c906535b881a24b29acc6d70d514d5e2068397087610129aac75d20354d4e142935181360c2a292c09b0a494d3e02c80b893a717944e9534d870a4cea9a5c24b1d394d0e9a183aaa6930d4418e534785821aba22dc24b082240cc20181a90846314c22d809506a20c829a2c14724c14d0e39185aca6830c741908717052e042c05c50518dae414299fc62b20d94cf62118456a67709f41d3533985b617dc1925261a4c216b299bc49d0b5d4cd62b3851ea667092c998c5dd25794cbe2c2886ea65b0e5c8c3532b9f0a3ddc2708f70a6530a6418e517783aa45da993c42d15e94c962168786a64702240438da0a56b105c95a52e384964b8a990c6c10d8a2a0a98fc74f263b18cc3c3531b8c4e41b298cc75b0ee14c5e074844ea62b18ac6054ead8c3212ac75653138be216f2988c41712594c3e2f28ff0926b002c49a530d868e4c2e119844ca61304fc81a530788520fb2982c03103b54c0e1c283aaa603157c38252ff88461e1a97ec23f08b14bee2ee8c16a5f31c8c1d352f786e60c9297ac75125e710b43c252f184a203b2977c14720694bb635d9076a5d717842f68bb6a5d30f7c973c23102660752972c1150afd4b8e311864aa5c3108c3c252df8cbe4b4a96ec24b03d94b6e32a86b50cf14b660a385870b594b5e22283dea5ab0b6418782d6a5a71d6435452d194d210b452c4e519e1a39443228f10a59f095423852cd8c4e18ac5f652cb8bca17bc5d252c98b52175c27086489ab30dcc38948499ab22122963c6c520ed4b16125864aa587051c0f652c18c663cba95fc103107d472e2c391ca8f2b1e540d2492d8e7624b2834c74920d14af6315864aa57710a45a952b9885243c295bc49b20814ad61b78324a567))) (q (ReplayFast.packedGroup 6 0x98c0f9400b923e24d42f2800a9b47186c6d1491f9f0624d2005c00b123d55ae2c285d6a1ab03e412790d500f155a60059568926b002c49a88c12ad318ac48f50478c36411aab3cec52acb174c76655638e6a1cb41f0550f8f1e0ddc3884cf3882233ca695cd9505e64efa400c263100234aa967c78d259d038602180e0a97f02d4a5f54d3883a534aa5ac4151efd528e30b94a2a627186c98943cb84760f2a47bc41111ed028607a80a08db703cc36d512b8c2e52d2856c40f2a1d21f6309887c9c0f019c85641f38d2a381c0f9484f842e542a312c4f9008201e2001d12b09da40a44278013000618929f2d3e508b95586a728980aabf0a6492c495b8836256aaaec41b0efd556e0c383950771556608a90e2a9d7189c827491b883a0a74a7540298052246c20f80b505324bdaaabc4290f0955560478536aaa702443075271a43649c2aa8c7790e2d553e2a385f918ad55360c083e0aa970f7caa4c2bd2615551e397873102795076256941c9237246ca8a554586d61bb43894eed8e7a1f6a48dc0290c3a4eec39e946d0cc21a0c25684a50046246c91294a30b3a3bb248dc0290e7a51b43308683095a129401184a9091e4eec93b891b094a12b4209861d2a4e503c01b8153038a1024107820b015647fc406c6eb20ad008e20980910126036c06e880d004500a6a5d8028aa87197caa0c75d05824fd2a9fc105017554f633184a70d0554ee0cd8210aa731a243428663096554de2148a60aa6b1984a74552f895e5072a8bc7350e5a0f7aa82c19b05ad00a60149514aa071f843d354ff840e45fc0ce54d781b618f2a50c7452941533e3518738a743066416c5395a74216a2757c23b08991f6e20c8eae87b31d7435740298e7a104c33086830d0a0a7c14880290c36129c3bf952f20ae1c2408c806d00e20b6208cd40f2a0900a639e86610d0a0a7c01480bb0d061b4c8d38105020e04641cb85f305b206941ec826a82331984342829f005242fc34190070da6469c38b877729461e3ca8190570dae4e52014c73d0cc21b4c82b83490dd61b5c3418685053e12cc014802f2a06104c3ed877f2a2e1c1c20992f1041a0704076808302311f6e30b95350966120c014802f25e2533c1cb826b0be649dc31a8f6329fe03b41be80830fb60f640d254cf8c2e4e5693b9394a97352e4a6753959f064e54a6b553588261e3c1bd94e104b63dfaa99c5950b32076aa98cee3045a08cc106552f8c36058ca0655058c363fbca828036aa5b08a40ed552b8736076aa94c22d040d42be2b990aeaa4f00dc0e29414aa4b054c8a855238ace4faaa90c22d1119547e17f8456a60b129c2cb85c09e831ba43674ef58f023a62777c09101261022746c7790421349e7778d271d193a5e98282fa9d1f34f43228d089a533c9479e87811e81346e68d8ef11a520c147474e918476101269ac41d038a05641074d2d8ef21c4268ecd1d1dea34d41818e969a3b347417f83051a59347668e83011d21248e87f860c9237246c0058c4b1245547639793f4a96b071ca5a551b8c7a1832a8cc33d06861b3aa8bc73d2a2e1dfc3849056aa2f104ca8ad5091aa1544e19e82faa88f0354a23551180c21a0a8b6c04722d9543e1c883b8a9eb17aca7a550d81d60beaa85c11d02f15406313862b182152e62f79500a72b52e42169394a92f1cdc39a9496a9931e1c82794c8a9431d3ca5050c18ea24302a84c66120ae1b4c13794e8a8a3394422a94509ddb3bb401b55079e5a3d843c08f64a7434e9c9d05505a9b6056c20981c5027a064410555038dd2415aa80cadb0bd62b9aa70c71729c21c42a7fc1c1088a09440c1823ca98b1d74a6f87389e1f531478754fd88522ae2a7dc62b169153e601e8078a9ef53a482b54f58bde2cbaa79cb7908522d12a78c3e1026e1ce2a77cfc1248e3f4aa76c4eb0a0a3262a75c6850e6a0edaa74c6d30dda0beaa73c159006d53961c98395006d537e1cc94dea00f016c80354e3945617a451f54e18aaa15e2a6fc39b006d53762a985789e1f2cac21a8ad69a7f0f841ee8347046e113264fc6350c7a070c128820a8fb734fc7878f511d963d1c64f80f50d221f6aa6dc61b1fde00dc0ad85bca9b30844107825103b5535e3c490790c4e3092a6ac0b51189534e0b083bea9a31cdc1ee51238852448aa67d38315f953362f58abca9974b2c5b285e916f14b2e2f592caa9931d3458c4e5f9e5a3c3c22a8e5ea98f1d7c39c4b21964210d456654c5885a10a456354c38c2e070c3075395961e2bc457e939515cd04be09781310e71521e3a29486a5e3095c97854c1841a065c10754bf8c3a14daa5ec6170c1152ee3309286a9732db45c58b79272a2d92a5bc429253d52ce2b394b2a96b16743054a8d951a159c54154b3892e17a47d154b185e61b4aa57c2f3078545ce21e9172a95b3bb48984375883e02a41ba8320a95752ac2f685e1176152ae5f685e7174d52a68bf820aa94f1adc3608ab2a94b398c78984551e61528e0e4860ea9431d3460d549f81ae0354227549d94a60a1455a549b8a6202eaa4cc2b907c1525e246940ea92b120c26d5493956e1b0c54254918d7230baa47c341089d5236a3883b6a91703e403c54498b0e5122a42c49d2909522652a8285156d521e3a78751160d521624d8ba2a74f161c9d3548384b23dfaa40c61b28e9340e3348d02a7f7) (q (ReplayFast.packedGroup 6 0x101c39887790ed9346e0498091199a4ea2188c4f3062133363ad80dd01b61db422687791999343e06f80db1c1a18da674c54523e133361cb8eee991f063c1ed4c838d22333263fc09301220e5c8194039913e00e2635cd0f19d106fe85081be98cf4d3434248e9811e024c68d4039807223a4b00897b2c06260c49b86c31312319c49b80dd01b6023c00d8093005a113c228840d06f6475488e8f7f11220aa40cd8d1d0bc6258a633c09311aa023cb088917085a319c16682cb063e346c4484c67a6be1ab2627c7311f2523a64749373127f037c06e8093237923a64bd88e913121ad44c188f18eba0b0405148e992f6024c050960313050fa628d893e807300e46a280df01ba024c1f4898326e61bcc36843e987d200e46a28c99003600b434688e90d6a23c44c48c4f06f6475416d82a9082a57849c24c4f91ea245c484c42920f123c6925937301ba036c22680df0de624444788429196923a606f80dd01b625ec474924b089a24242148cb526e61bca1f4c0391a8a0e5c777877907d2313c9b6897a989f00e435c936d126d0fa61cb8eef0ef24db44c140399a8a32641f4869100725852467c4350f0d00e646780dd005a0b1c06f80db011e021404980910de6584c01c87350a8a30d4b08840b121a23b42169293189e31ac647821501e60cc493c43e981ba00b416380df01b6024c0488c7f18ce585437996130e6a30d4641961108160fa446c88bb885a22eab0ac0930da1584e04986d2a9af037ca6b5611ac1a57bab07c75d2c15215e04780932c1a025c20b8856ac1b024c048960698e3105c638560b85821abc39a83dcac13024c0488411080d581e20684069b93098c19b8dc8a23b024c048840f223958164bd96038d7224dab00c09301be03748e3876d0f1646f2a2ac5830e3e5154a6855ff85820dcc16954d3852a534a4b7c619095225bc84d55af8066166c40195af0c1157f620883130682102411980eca82b00dc0e89414abf70bcc20888f72bf30c8c08480b8abef106c14a831c87170e2c0a083a8abeb086c03b55f386264382884c34f0d9d2136884884cabd357a454c55f18c42400aaf7d1d5012d57b6550856f14f5529ea538aad0d762abaaf5c19107bd57a624e8a8eabcf44d4355426984c609a41d355e58e420e9aaf1c1c926ad57862119078abbf01f48a1d1432ae957761798fdc85630cac15855db8f6646c2aecc52b0ffd1f9607b95750a321f92aebc2c705a1189607e8624a5f74bec601528ba5162ea2aeac73d0e7e3feaae9cba90d822eb2ae8c259034d573e13e90deab9b0dac15e82d8ab97042410850838206420a8eec75123b9572633386ceab8f3b3c6ea83c51e614d262128fe708ae0b749a455c58e7e107c1f155c3825e00da485c80312161822ae0c2852401432e00f90caaa7f015c05f526f853249ba91ec55b0d353a4611a8e909d7f0cd419883291d7d3ece39f86130efd3d06313923c99fb013ca9f428b886a0e341f640a18cce3d0200acfb32b8233f2003c305002a001c3fd87b30f4202841458657092a19e2a68c61b0b813f2e374869a9f67079467e4fb19e4e1a447604ee7866e0ad2594c72f29a12b56594843515a918e62a686389db303c403c4e038aa213726bcc2c105a535de31394590f0535be30c85c29a1b34347728fb10d2a3f2a686cd0d1db21a347734d0d8d221a3c7d94d019a02078c0ef8d0c9a0334040f28e0299d335bc6744d6d9ada07846bb4d6f9af207846b74cfd9a12077c67e55c183c637faadfc02f096956f60928178ab77106410651b5a36a0beaadcc23307fe12faadbc5f503a956d624384b4ab6746d46434dab843236aaad8c47f0a8a13423a4c74b0e922b72a21c0d5288556a600e95a8ab5f08d40e955ad80c200dc2538a2cab571a045165083865e420aad4c0330969569e01a803307423b82ad2c08b06520bfc84355a38a5617daa08cec5078a3c9a9cfc8270f75418e4e486c313e139b6a088e6c94674e7c3734a2f82d20efa508c34d1255179e5088a370bce3e0a50fc25908323dfa2f3ca2f142228dc2f38a1e946314f42b84a2d80c20aa2508ca11202e28c42f88a2c946328443b68a2f0b0a1d6451990170bb618ac8318a1e94231e2c3c68a351422287c36186bd146228cc8f58a2f146a287c3618a310d7a28cc32f862b2b4648ec5168a01094e5502ad1c62b0e9e28d42ee9580ab430a74acf83b70ef204a60948684ab3f1cd4342559da9ca00dc0aa83b8ab37103c1de43d1879a0f441118178ab33185c2dc559785821d74acac6670d55564e16e914cab230954220846cab1f1054026558d85560b4aac5c36f11ed476e3c7837b23b55626206840708e608a4aac558790be492c3df82d2ab0b09642365583820615048434c9f8ef21ddc0b18c9eab03192437b878280df01bca0a8133006d55fe2fc8e12aafb1a543478f4a84cf0804133557b83ea0752840c065210155e680b878b0afd540e01e811f03be03e40dc950300f155de11285c92a1548a62a59228868b024c1a280ecaaeb151423f84ce8f97047c10a81b884f30bec13c86cc88cf00f43e5446188ce11843bf557382225372ab8c6610d9d34863098d20aadf3b2c1e28f2c85ab0aa416a4427884e115aab4c6671b292306ab488c0aadb1cc4397860b0efa10122c8c11d0b22176249ac1c9123f104c20241f38a9a) (ReplayFast.packedGroup 6 0x6ee187879903761e2c38786e90dae188431a85810be20f922dac74f286d0f962ed939717560f945cf849d17850fd61fa913c861f1e2c38786eb221a1c5c4608911061e08d49bb430f8f161c3c37587170c6a17c431e85b50efa185425894251aa219841e1830f29ee50e474845b58f1616d431a43e5976a40fc5d541bb8f161c5c460892f122206ec0879023046a24a431a41bb8f16405c2f8878b0e1e1ba41e381bb128625d411d8971126213cc2758cad0e2e4434497890919121a441e283e50baa262636b90c687cb2c0c925875b07ca2dfc1cb8429168d25d63c5870f0e2e24bc48886eb221a23049bb497192861e2c38786e9078e06ec4b884f309d631824b8c9430f161c3c37483c703763d742768c6292871e2c38786eb047218f2498c78b0e1e1ba41e381bb1eba13b465141b7824a1ed43d887b7216645743f88d05224e06da497c78b0e1e1ba41e381bb125e3d742708f3e925f13942758f389223006c017889f1a1e12da0ddcf4b0f161c3c375910d0e2e230401c81bb021e03b411a8635122224a61678d510eda405c39785f1100612c248ec4f71f69244679a84f71e8906ee01c88491222331427b8cb70c6a1e2c38b870f221a1bac66288c1234231e40dd85b5046a0df481145b58c1e1cbc3b641bb8b6a330c29e86350bea185c30a8605096231bc6a883c3042a018487c919d096631441f3847903c2144c84b81ba922314147a2490d8c7a18d411a860e92130b246a8936d058e240600f8035096d22fe66c84f31f6d00e644f88bf0126028401c48e982de23a247cc6730e4923b616082d891d3107430d940c908f0584a0640398072211c49486bf12e1236616082d691ab17ac4a148bf913e22fc01c86c50d8e25d245fc03912621b0449448bb81364b0a458c0930122101c205877d0e6e183a452c08f012635d2449c08f0122186cadd48838c3212a4aaa485785d21cd4b09463f803600b431f484780721b1435b892e8c7f0dcc15445fb8c4619222bec0930122184439986d287d3037c06d80912a350c7e3a785d6862325f4aaa40398072037c04b42e9881a3bba16ac3730e21025e01784d68073025c01c82e923be0b52174c89f1a8a58144c142d5871e1d6c9b69319199a0f7c3bc818d20c100e66a28097223a037406d802d058e0b8c223803911b223b44498fb08073025c1718d45007201d417482d5122d0b8e88e82e285d3351406e802d058e025c88e803900ea036c0488453088e0c4416a88d5071a109431f88d50eaa037406d8097223a114c2238d45005a0b1c8e1803900ea024416b82d905d209f414e829506a225ec44886550bf625b43928583061a19f440183e885ab037401682c701a20b52188c0dd012e114c6a2802d058e00e403a80d113060b5616b82d9052a0e043c591d2812f00e403a80df01ba0c4404b831f122e211c2be875d05820b54356837b08d115f601c8311108e0c7c48b8075003600b42be837b11620b6a2bec0390622260c2be8988908f025c01c8311063e245c03a808f06de475493782d9131225ec16086b513050c7e04b8039062222dc0478093063e211c63f8373117e23d2423c097007201d400d802d108e1d74160923105520b5a423c0390622260c01c8311012e024c04886d10dae242447a95e127511b2601d86c91db2211c3d7431f88a6025c01c831100ea03740688989063e0e0416a89830afb1ad444f897a85ab006c016875d058248c416a431f80720c444c48097113e25ec35a898305821d74627831f08460f7218fc0390622025c63f88f5116e023c049845721be0d4413e831e812f229401c8311012e245c42b898911aa037406d88f5088e10942be906b084a22dc04888831176387a441c08f01260d6445f88908afb00e41888097122e235447a842501ba036c2238857131222dc06f80d1011e024c44188e911f20d6437e88911866352478b857c91f3023c0498ef11d7234c474a8c3291d3245c212906a90af00e418888b710ae23541b98891113e4d744bd48bb916e06bc4b68e0d25562542452c09701ba036c22780930122458a42bc0390622025c48b88d5085a00e41888857012e22ec20888d501ba036c22788a4917722dc46a891701ba036c047809311ea111c45d88bfab9e0c7a45dc425114b22dc452889090af00e41888097122e235445b80dd01b622b4448885711ea111c21288a5a69a23a242bc093012e037406d8091089e101a04bc03900ea215c18888a508c60b6c0168097003622b4458c89f055122b604780930641229604b8f7f114a262204bc417081a025a452c8570846235406e80db0126024461a87510e621cd494f878526b2260a451c0df01ba024c20c82591efe46f2449c429117518fe71686911c290c468ef807501ba036c68d844d062218fc3ad93732c16244448686bd11f118fe68d88d901ba036c22680df238622fc624843523ca18fc48092c112090c4606e80db23be346c226807501be0c444498429115a470c62491e50c7e228c96088a4915b037406d91df1a3611343ad93732c1622c445686bd11310c468ef807501be0344017801b1a3a1d6c9b69373263231243bb85f1032246fc0c6857f239a12cc18888672506247268ed1df2386471c624c0db01a2023c015801b01221dc43b685f10eee1de4a60825f1891346e06e80db0126024468d844f0816))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc2eb55d998162c2421a933e82cf4fcc39a86cc82af055c0b38036a34704548d15503842a540a778c23b1de1347610b8d1caa3b1ccca8e4c578a8a315a835c51720d537a63938de88513045c14455ab8f1a59a2a3ec78f2c514afe08b92bea4531864a3e5137811e44da139c2732b551f5e1bb87d69db300ec76c47cb8b8e48a21a2c1df0f9501c60388344804700bc0114e758c2639d20f7c1ef2c49549e08595d8a8a308fca2854c98826549a836d06d299153c61cd94f0a8d3150ca34551d8b365472011c01b0045513e30e944eab7b120c24485c0976318ac5d855a3a2de14d2845c6cd0da615648454d539aa60b62901c1070ffd01ce083807284e301741384f1d843a56f270fc25508d9131e85990d71c3e131a6d1c06704461f121b0cf5108fe07cc2758f6281eb0154ad1852b200e0a6425a84b1090a368a04ec0f506c2027270cc3391c3135a63978f1c998f331c6b484f109d2138c65d4cc7998e480c27e84f51989480e7ca8503196d331e6638f969bd31cb439a8de8899313243ca4f038ec61c6490145fd8b0e312c78185fcacf31924b3bc55f1a1d437686e83f2aceb0d5436e8700a6030d449805661aa1e5984b0d48cf8c56233ab39c419239159c690b8ef30b7959be1778408a8bf04fca2f566d88524c7ab35c6d90dfd59a63ac837eab3708cc0eb51a38aaa468a994c34d05b1331e6638fb4a1fb105c1b79328a1eb105c3c7959aa14b59643df84028ff7051c0f347a1810e019407890a48513155487e400784c601a41828045010e1fec00387b30f421e5c87a838b051138662a686951c31599e04d830caccb104c30b81c9284d598e2099598acc3155420b93851efe04548d1565f8da61b34b2ec3490de5565636c9594acb718642dd50dd81164372b2cc34b058d595e1648710acab1b643c4565399fa0672b28c56b0e09590e12e9642ac9f190c22c539f9406291c9b98a44808f011c24f939f013d5796af2867aac9b194c38c964ba3c21b3ab24c6d30e66200ab23c49b0b5d59169ac86aa9d33033c3694dbd9d123a641e28dbc97432e845d6849917a5590e1bc8476ac8308ec8df40038a7e000a384c7090efd0b563c582d4ac7f178c2fd563d8cc21b4c344925700b20c5c9d4563b83a6076411a8608860302541808d2698fb00ec022804718f958e60d584d6a84b00c401a94251fca12dab1bca7f14ef29dc24e8a78ac6b017c3d65633820e02f2b18c05b0f59134e2a585d309a5119e08f8466a31f151c8c7562f841a015c105562d80ba01641074ce9811a33a2b15c0d101b6097ab14c4171f65589e09681d4ac4b04b411481d4ac47015c05c4de98356136a614d123159d2f265e48de929221b1435f8c28a92337a461686711bd25242b10c03505f60d2461852c98bc64b22b0fc2f308220c8ab0ecd5100c21e62150c16b05414bde14b92f6a5af060c1cb92d6ac371e3c1bb8716a0431bb48105619883653941de56178956034ab08c415077d582e1c781650775581620f820aac07017402981a2a4df106c14a804c85430a84937560194aa15ac51b4c0d8c563032af0c40d08e156d63be8470aa570e5ca9555a58e5e1cdc1ef559b86ee11ba663cd6909f2331aacac6b50dfd55ee82b95b50d9947c603891f0aabb155c7db5529822e4052a8dc61529fb1d04aae4da5883a3692a7bcf83299f176c6d1533b870a4cec6a854838826520aa66c3cf0b92413a18dc31b040d52a6a54819ca983495c2519437806e4f7e33793cd85f21b4a9d9c171276649ba9d4c0b7021616029cbc7770a6214dc9bbc10b016d3a5e1148e97215a04b49ef43e388261cfc1f153598e6a1cb41ee51a3869e468a961c12d2af5477e07f91de900304741e288009dcf0f1442987d91dcd11ce20c84729d1b1ddc74652c1846654a295fc3430e160e02699c41520c12f266998bc91a9e2f3295dc08f082602c4a9352798d4a467a937c3912b3547c61368e2c9c2b145428740639c2a018c3d251df865e1f02844c53f09c242228e9c4f3216d46be10d91aea1c7045c87151bf8ab618f2110c3e70441468634f86a70e711a7634e94ce87331cb436642c387320b0c9e651898a860cec3e050e38686438a8b1c33505c9449e22a95a4a21b1a2c37950fd8e1615fa840c0fd2101431e11b8186a12f106c830506b8a7a11f428750238df64afa7dbc23b0c793e4e10c832d0f793bc62aa863c9d2b06ac1534e2d9dc2462270fc011055d385607e80789aeb0df438b811105b535a66b48cbd09da3e8a6b4c4e109ce335a593c3732bed2b5600a8d6895a74aec5c84ac395862b4c21a8b26958710b42148ac2958b2b5421684291589354e49582da9a933c3c698cd31085210b4a664d318bd62c8268ec0f9049d262620889889a372de44e0814714e9343e30e8530999b354c6154cc3823a381a644c05702e531fe02f81729463145c518463f8c7e0c8a63cc21d205242840bc8623037131be119813c98c705fc09e4c61a1fa15c2628c1cf1c6931263749594986b004c2674989a06608cc2014975846a18140eb4971821614b4a6e49438e720fec369493184fa23da497c63b07d203b20ddc1bb20b924a609c81d2922319dc5d443e5885a53f20ddc3e5037524262c685d6918354642eac6ed0e210f9639785530c6a18f4a23830f846a200a0ddc78b0e1e06ec1bf87431311) (ReplayFast.packedGroup 6 0x48e2b91d069176d5c86a1e84b4ae3f128c81c4323883e0c8ab80d70116755c761a19328a28f0de48a356bb821202f2005c00b2d752f8e0058be28d4b002c35256b380165acab58c00b2d6109c600582709b4b002c6d2568580165a120abc00b02ad5a9600596a4a117002c84551a38016468ab30c00b2cc13a660058e98ac33002cb0c542580165092681c00b1a0540860059020a577002c95d4e2d801638b2871c00b21c557f600595fca98b002ca62541580165052754c00b1d5124be005892ea28f002c8a355ad801656b2a10c00b284155660059558aac3002cab0559d80165672ac4c00b2b11532600594c8a5e3002c97854978016525a08cc00b023145ce0059172a9b7002ca6d54e580165392a6fc00b29bd51c60059470a81f002ca074fe580163f928ffc00b23fd44e60059138a317002c8c5480b8016202a404c00b10111c36005870ca2e3002c8b851578016455a8a5c00b22950db6005836c8527002c14940ed801603b201bc00b006d3fbe0058feeae370e444ad53719be24dc47e35719819e3652b84cbcd17465214b845717893a270ab8ad37315b95c4e25f860cae23092c4e6570f8ca61b32b86d069176537be6f78ba8ae171d041c79638ae1315ac7d15707a6e62b82a7ad4f5167559e6625848f2cf15c160d482dd195524b620c861d12595c0e14295e4ae032cd43608b38a51317845db4f9b80b63e6a191c0b5064537be5e392891bde2ecab64cae50d822b9a96dcb630d822d927d6c5e117653e8624e92da9c733eb47d085f91c7112b600586610da60be4256941d2d6112b600586610da60be440191312d920fe425684a528295b7620896dca86f128c2559436ad93002c40181cf200618542c085752d92408417b86d0a263002c40181d120060ffc74c86d1226215d405380e2a77f0bcc9df94b0a42b12bc90a85c0a983002ca6084ab24ad383e05f8e0f00b21a22b7fc10907015b862b183ff1005158e36986d10cce158aadcd003244a1cccadc53b380164ecc20796e0adfb104c91955b98c2a1b4cadc860ca90b2ebca428bc6adf7002cb588608a86f002c25a880303a250dab7cc739019f002c06756f782aa5236005948cadeb002c14794710cda5acab79c25f0f295bc605496aead4f0714b534ff7801648347fb82ef2d6154b6a968210a9cf002c0b594e6ad5b0ce4b5656ef88f6127ab76cc771942191464e456d8ada4262b75c62b1ec144663099118a4d7104c9354dad811a02246d656e98e6e1702b73c29d1aa13b5e7c88ed70d223df27f3c4252a3e3f9ab72c41f06393de636b94349bc33de46f04df1883e37c2ab7c48f0f31030e0618078a82305848564dd1aade37426ecd4111bb15b8e3668733200537ee2e98dfa9bbf3de46ef56e18392528c39b96b12dbf0be4204543d80be50f2b6ec2f3212a101c39a839704763af46ca56db8b2a1fe2b6cd62917655b5eb148bb6929705a44a58c910e7e0b84b6ac7350e625b4e39b96d18d9a1b4c1a491b4ad9f03ac22856cd869e1142b65c23f1efd594e8bf9652ad9315cc2ba892ead8f186c2e1515f8f1617c48af56c58cca09b43424d7dad8a078c0f08d7cad8b33940ef8d129e471bdc37e8f22ac6f1de4105529d96ae1b0c59d46a581224a7234fc6a50d3e1b32545d637152a125c54550838a86420ab61c5f32bab49dc7b14d198c4e308a036c06d2929059e17f8d1880db0154aea8483059601b4b60912901be0aec7f7816723415b0692c84b6923b139448e4faf9f563ef42708fce9f2b3eec7e684eb1fa935566aa8faf0a363e52729c1031ca542ee04490ba9ca7040472956bf81b6447422656bd8822100ab5dcfef0b815ae624e8526ad6f11ec8614f799ef2174c2e48f769ef33de42e68f8aa18701ac2a690c2ad6b075c09e4b718b1a2dc2b59c7392d6316742cd8036a03f010c0f191909fe7198452b965e8b6716cc80f4e019fe630742ee8c089b6713146354dab81b2035431e4da79b4e087410b82231c01369e6d38215043e36ca6d3cdab1b4d5abe20882f306410b8620d82e0a157167409e4be3812642aa494c23307fa24a25e8cb9f17a2126c5f156ad81e218e2b55c0d501d215faa16c581285a400a8bec73f22f95aa620684029d0f5aa474086411d0d570e03680512b855aa63218e86ad4f054c103557d97422f92811cf6b2afa3b3a7e8c54320453c7e7e886f91e3d5a9606f860d0c1e44c439986d4ad471ccc36656a18456061a815d02b1e395a7e01e80f9227d5a7604583290f813d9608b857e86c33d947508f591e8e0d84765569b98ae44ecaba4da58e6e165c2cc94711b495a662e385c91bb15a5e39887350d551dee29a877b0a615a5616e9306ad27020c1685691883e105c4e08411136e4ae44f0568f8dae3f12b46c74d27b93c0e3628f02ab7f006cadf568b835e439ab44c2dd2b91295e378869a935f56941a58d68933f295c4cf8147157926864d089aead0f2f247b15685851a0a5c01b49a188522682b41d03d18fd268621a89a0a9274c84a495681892e159c2f485af0ca207942934a739332092c539567f84964712199c33706663ada93dd27b13e959f63df82c7069a55c293ac1df2525180e33086030d091f6621490e487db441c1f68f1d0fb249d2b3dc135218d59a6b1d860eac5310d48785625886a413a2ebc58d0bad0c7e2c6831e8baf)) (q (ReplayFast.packedGroup 6 0x2b126d2c37b05b60b64495834d2e8d2afe0b78da482d7179455f407b80f60a6c147976e80f7107403d83bf02d65392a73d4e707795dbe20e94e729ca0ee2bb6d06914b55786af091670e2e468c23b576ba0d2280abb4d4472ab15d9eb278f8282b712a40ad5765aeae0c725e8c49717a15d8e1388ae30d762b92bb0c6d721995d7e7f88b10852716641495701ae0244ca8f7d66722ea0d448f7564fa47610b4b275653a0d22c12a76c61b0832058c12c82112ca6082aa0fc619283d318ea768c9d09e63d120e5c1cb18c55d7621194c907c90736b5881cd10052f9624b8be4aeb7340c3555543832e11c2a96c0d907014bae1a182d2a15702b429a4d9d826e0f7a6b0c05900ba0842695d2f1042128a632f923109064fd2301c4a71ac109c613886c70d76367469580390c06123c25784a9094e537caa18b9f1452058c6a893bb1c8a536c0c085db21562ec48f44a298d8e1aec4e486611aa24a1c13e8a2922ea1bf4b3346038f3234aa138c60304e21afcb9142718c0634ac01c87991b3a54f49dd8d612a59056e30d800f0d12056c1384d9d9b3a4bac36386bb1a565a2c5d5574f8c5647a26ced2eb2e9e1d1436386bb1b3a2ed2baccbb10f054bae301974f25d6301435f8baca5d7180c9758f82ae9f34acb45c7990cc21d74160923109065502a11d4bd0b253a1614e804c9c8b4eec14f80368ccb198c33294929ac3197c257968a84e354f439e80390d061ccc3968270991f358472281e11d091106220818307b5180e69593bb2e9e1d8401480390c06323ca9e952f1fde055ca6f8037030204f46df81a10346020c9334c8f8ec2508a301c78f06f64334a708c8f2c8610ec30150938466424a833d44720cd5d5e9a78320a3df157c8f75755806e3aa4ba9c4a50d055d3e69587612e9e508aba8d50f2c36468c87a574f80725d36a9e84a9001e1a0c3328156ae9715d42b980ecae1b0364074825eab9b0dcc47b4d2b9a561afcae6970c9b37366c93551c59b561dea695d5cd238a34aab94d6b10c215c661b982f31e2d57368e286b70d8a5ca2ac8c40d08764e129cec4192739323e1bd959108da5c64ae6834d191d5c6601c97192ab211b2ba4c2530832185c0e1962f017656eaba3c78f0e215d1613c86d0ae6315e4710811708d95c663c7955108dd5c062ca86132d9359a4096860ead171cfc7f794c4acc3110c22280eca92705c4a4945bb8c3259842de85bb0946055ab30c6190b2e3fbc0ab84ab0b85591630a80e30c12029cb5856318a6258c429a55efa5e2057c0ce55e18eee1c42138c2710b8147168e28c4985821d7462455d3847603b2aa6c27d28e54b6e09681d89b37366c7e151c5a38a1adc36092db2a5b41a460c52dba38a1b0436282c125b62eda974c39708764ba49ab54f7a0d22a82a7ad0691701524e0ae8036a87f0de423653ff88765782907c58d0c66483a98ec39b2a994c6e23f90c2a157071c85552db8eba4cfc9ff86d708465912957c43b26a94a3e15c828f05ad4a2614d960aa38b1d845e482c10eba199c35586d7238a1b1c9ff8bb2a38b1d7433382c10d561b5c9ff8c149f5b0d648804d2ba0d2304a599c4111a552c7683b970d0d825c8a512d43f173126c62b59174931754b44c591d713624b6ca4983850d8210b43a58767299a2eda4d8cb5f14fe10b41c2874b1fe253345d9498b93162d7c96d907693170fb44c5952d085a26c483b9053251d26c62168bc52e364654513498baa5a262c58e90770d824b6c51289b1177d289621686c114492c764c590772512574a512d31d176d28261c882a1212a0714b8c498baa5a5c045d4898b177626c62ca94f6931754b45af842d263e2eca467d5cf1be11d2621a94ea87db0f3c59d8ae70ea2233c5dc43cf8e9226c458e83cf07da262c50491072d1657bc4a58a7d26ba59845124a09886a4c6c8838bba93172cd44a58a6126ba2824a3e841716665cbc2f0c74b27b90fb63a496c913622c741e795ef138e252c4ca966126ba262a1e7cb1d238a53d47d6838d086a1d2c1e794cd17490f3e2f0838d086a1d2c1e783cd0e8e0fb28e2cff116393f8620a9384963b1d244d895ef15c22ae4957894b14b25984b9849b1ad920f94ba28f8313623f843a591c50c861e1a4d8cb1d20a626c2ba2c3e51346414c5644fad9f5a2ea292ec62124b95b26b648a1f0e915b261f296c92e8a1d2c7f885db02c644cc3c38bb18c4e2ec2ba2d6c924ee3fc2ba1c621209d5cfe20f80b50c3a0832b64c3e5267e2b72957cadb255e2b7298ec7512639441e21a904f0c42441c0d48d20aa5b5b245704da59b4a16f2a6cd52d016a5362944c6c125123e0ab64d6c920ed5c067d68ff08e931d245e68ae716760a2c16e91dd0dae1b64ae48bca8e931d24b8087452e7e10d45e497418f0a1b5cb44828aa4231b5c908573fad922b82b9ec6ef0de203b2b9dcbc91e610f961f28ac907ca10d458e57398dde1a6ab9bc5950c2651d2b9aca812e674d7451457318a1627fab97c4232709411e39f9046ae5b437c59d572b9d722b22b94d06917695ad60c096b4ae4f0b2c0ce5725a6ba288a3a4c7490ec90dc61b2837101d9404e06b9012a9b3186c89985bd0b325362b90d7212e4a146428b8d36ae4b3cdc28e8d3aae4334f47a7851b1e7154b630d91330b7a170c2cc8597096a5c8402d952ca603188c3265239a602) (q (ReplayFast.packedGroup 6 0x1460288c8d0e8240ec39a87310fbe5b4a028c415191a0efc12a874120761cd4028873103325e54ac787df032a11447bf82e30726570c0c583950e6e0dbcafb92b508da11dc93b91a50bee1ddc40182a51c3e51241f6853109063e54a298d151f9e37d47da86c30d8e174c60b4d158ade514a646c255052a4384147829d05960b3c0299795234617cc93b8c8d1c6a12c42bb97951a2a2f247e78fab1ab647ec5d14d1581061054b6782e31a2a5e0a646c2cf2f2a49dc2f991a3053a32345e48d631c6a15dc2588fcf1f5614742708fbd233e3c7cabe4e35a3460a7420a82cf01060a5414780531c3e14cc25b866d0a6a1b4c3bb9167068e0bec8e790ac9c3f15fc06f855518625e0a646c415059e020c14a828f0596014cb6782e3191a5e0a68ac6672f22135468a8e1f211534568b98c870da532363338c3114ae1b4cb9e82fb087e387a642c6352f31320e641868f0d223d32641cec50d1a3b421d9cc83190a1a34646425584aa0b6c12a903b07261cd43ef836f2a261b4a12ac4150e820a3c1d9878f0efe52d47f0837b2c8609542118fcb299a4334a7087171a2a065c8cf90210a5249dc93895ae87670a3c20a83b305b234542f992771c6a5d4c171825d04aa43e46a987bf069a1b4287cd73d0d3538d620a828f1a2a0a7447696869a2b1e34925885f25490ece14e9611082a0b2468a90f91c6a09542319277223e0ecc0c4960d1ba20b8cbc1979f2a862c74573554386f22124b7b949517925e4a71ad0f91a2a0da416482952c2206940d397790766550c23292772c1a0b8c8bf80cf1c6a585e8cd86d2ac1b0a74b3d9686aa8743e40d383b30e820a740d2841508e25dfc1eb9635051e5844bbc9617027e345493b92711ec609c4b0650f99a2a17ca85ed19f0da9345687c8379053a584420a878d2496217c8f3877305c61cbc398872d2f060ee423c81972a865e84bd284b10a2a30c485e965f295a2ec429d979d194201fc8b480f91a295e96246919f0d995e8e07e807eaf431054b08924b05c65e0cbcf885f1fae5254631579f851230c2bcec7a5106a143c7a954b38ade2faca598c08af373b142768ec8af332ec47b0579786920beaba8c6d1201a1b4c3369024997b3eac7d1850519795b3602f84b6aab70c5c20451a38f1e105416791cf08ee11bc83090ad04aa0b8c8d196cd0e25468e8d190cca99b1e3c20a83b90e6241748ea82550be6447a8eac415299a11c289fd1d52ea1320e3478c82a23f4184aad436381f60d8c88f913e9e032ec47978dd3078a3b32198c33106720cdc7805795882a1dcc8f381990e620ee2aadd55b03455e4e7d58cdf24e213e47018fcea0f7433cb55907b0afd5d4e23685f32efd5c2e3a0911d07225acab7bc369059203b426a86ad05122122b67cd33071e1d740c583e0acf71d741ee56598aa23d92228c0d701aa043c228846cac2f0e3c3a0970b03564092b06d277177241945d755afa1e22482a66c3b907a60672952c2d92cb211ba939d21b24e53f5e9528fd70a0a13dc64b4fd7994613e479f4c6398c656ba790c4a329990ac62548576800f098c00382b09e3f3c7c7eb8f210df63f3aafec5d31e9956be6518f5d09da3d2aac4c56717d52efe59c8ae50e922efaa71d0f1176d433e07590cea89308ecb678fb6a39f06548e749d398c6274a952cf5d193a13fc79c5275893648169528678a40348143b14d5b8a2e14746ad49678fb249d481a450984fa4802152c41b054a14241518967076e0594a714883891e149a149c88305251a1e2f98eca852705a4149456d886a4a7a1dec4950ad90a9615183bd054a1cd434342a5854614241de96190e6a0a9231fc093011e18fc1904b7181a203741c04665a8922dc2149c4a90cca48a414980d2a9c71294a7254cda99a0ee291cc09b1a85426e91c8df0867f0cfc163496f89521a22332d09b110619944b754cd8e6e585a8fcc3912ded072e1cf81ca9413447450443cf8ec20f3a7fbd1f91fed4ece47493b2a03f03dc80f45d78e9e175aa0ac02d2829000e07c80029fcb198c7f253bf88224efa2d9c4850b65530630a95ae8cc7198cba943d387a659ea914c597245151463a794cc900301a44005425ac1a5622674c62128a131e60358ce8824b049463c4fd1865e3f4210fc08f2bf906de10f81b6a66b125c99a430186a20c02a0ac01f28493e4e07f8f92a8273834a6048b19162505231cc3390c7101bea09806e947328e4a715421a82650824e9cf3f1e9613847ae45eb8bd6274a931c0ad24c55e46246872f0d5d12e6770805f09715e3e39b85990b2e51c41dd4b3d8936126459e578d83160b42b5fc0dd2d7d5e2e2bf8532af130a6c02f83beaf0b1cdc9149616957f23a455f56178726524cb0b94e496e32dc45b75783a9ca5e0a791c2592d4d3c7e7918f1ea95352a430e9784af0f058c30d9604a953106412c94a8ae930354ba4578584b21064a7f819d017645fcb218777284d5e0eace803129195e063bc831ca2a70c648a9577f834a5de486356f7881e5bdc856561185360594b08577d827e4462bbdc5e516095de60d3812b03495dde01c872f28563fba57bc27115f61b0457b4ebd84663af2bbac1c105ee03b297bc41f015e4bdab94c1cf2e515dce0e797570c1a1cdc7485757839e183a3ebc4172eae1f5abb8d069159d30363138c0caedf4f7457f57478d6e) (ReplayFast.packedGroup 6 0x2cf43b844818e6a1cdc24086f2967b256c1c982e1052a2c9e0cc833e96432b0c3b183e5158a49f424d91d8900b263c0cc84b105ae123440286cc91cb57e418e425583b20b844ad83930afa23945f292db04aa2c9c14a83730afa2294bc1926312b60e4c1708051089230c41768fcb20420b1c168819503163c8212ac05103b20a5451782e1027e15f447283ed0bda256c3c894fd114a5e0c1c98be524c61cd439b84490da630c470f8b211ff614bc19282551f3e2f247c78d151f11095609f83ed0bda112412a92770be632ba590c48d0a66201418982d28bdb2b0c3b185ed2c8d2ba6ba39753180523960ec8295267215f40ec88a52f060a5451788e4957b16bc3b148e592b61cd402886d30d9a0b8439b8295089212c41f68577091a201496a8199031649dc6e888e515862c4c2b78f8491cb11244728eab1ee219dc7c648e5ac863c3a470cb53185a2e44a5b8c2a8bdb3c3c2f68763964210a42168abc8d4f19fc8eb97468afb0a6c8d443bf8aee18d45d88f87209e32ea19fc2db067e0b5a1dccb6707c907663b1960d03b257dc1478d5b20ba1cb490d41d98ec60764726898f07720efc147829b2b3a024c01580dd1bfa584a1dcc76303b2263c35395a12c1a12c401a866d223e15f4673827d0ec639342bb898f2b4258342588051089218d45748b3d198e1dc4995873127820ee47c781951d0d15f63b181d9076e1cc43b843bf877e0edc0aa81650e6a0e4cb09803683b31a9c3b195a12c1a12c402888e111ca0a3c14d93652b3a00ac06d80df238e18f426b857d1a8a41740ec48e5ab4212c41df83b7174205540b283932b5e00da470c7630d4e5684b0684b100a200d401980210cda3f8405f88e111ca447c0ec8ce78b3612320ecc27d0aee11240ec8ae9167a23a40cc819b03260b2c67394e91bb226a259ecbb115c248ec5af4ae99e3e1c64ae148e5806a34c2470c66d2bc20eda353d60d0ec6568402883e515861a9c4c78ae88d4f01443b195a115860f94b0684b10d4e2e84147829b2b3a474447288e1167a41025d0c3bf076e05540b281990e620e4c812905d09ae15dc4e946a78ec658343538ba11fc319b401a921a974309f402895a115860f9425885771fc22b1432a8ba09fc319b43a087591fc2274c16586ae9fc319b424496d08d4f19b43b180512b420f94b0684b1077e0edc0cc873716ce0b6c16b95190d4d36fe3fe86ce9a63199ca244be59fc25304015959c8ec71d8c5f295f705360a74147827d1a62194c336959d007219ec4bd476397ca57dc14d829d051e583402884490e823f2c6df921b0e6a1cb433683b92c6a5674049808f01ba00e43688533058e1d8c93b828927423e326dfcbe500a23f2c3a295f7053a0fb4b06844909621d8c6df8d310cda137c93b97089a630a3c90d47638e8a0fb493e8d310ec52f960288be51e1e57dc14e83ed2c1a11246ad84b10aee5b3ca598f851ede5d1c97d4be580a257dc14e83ed2c1a1124b7b8d5b2d9e00662bb84b10bde3dc47c280190ade2f926adc29b053a0a3c3a097790e6a1cb433683b92c6a356cace57798da65e5c3665753892e126c5f357478932126c5ea57099eee1d8c2728f70adef0fb4b69cd492c8557deafb83b6ad9f58342f94df58ade37d2b21c019158558360b4960cac23020ca70560d877257de39a95e18e621cdcaebc7412da1570e3c38f1f0caa303278fc67b1e3e1e1c827874f0e9a2c0aac7c7332c263fbaabecac32e8e3c3aa63c0cf0dd2531a99cc3732671550eb0990210da154363158c1aa9d35334a72cf5d09c23dcaa66c4eb09ca3dbaa5ac0e723aa354a8f1c98b16ca10b45734b6795862ba6562927d0caa19e48f1849b167a2ba42128b66995f3e1465784ed1eed51263698a5705f52e8633d86c3174219f299bcac324fa19fa952c0eb2a5911d61c894e52c4211d293ecac50d722b0a26fc4df244249ce075974499af262c66b527189464e5c8be521ba9d21b328fdc0330c2659a28eac0e701aa0e028e7c1d51119469665784e71eed468e1c095d6a27f1ff4168511f89ba543485e503b9c023024616933717d53f86a60861507d200da7d5c18d1ec53a5e1c88403080a0bdc8bf8e9703493c7e78f945292a3514c360931491ab23544a885dd12c53c1617d86d29c8f16bc5fa89d717fa483c5a24dfd8cda1b4481286f28c633e3c6fe8eeb1c8e18c4782446b8eee11acadd4f218c6a08f278fcc0d0d6a4c5271acb1d179a4a7c5e54b2d893a2cb48738ad897cb2f946004d5b811e034406f978a9a6747340674cdf8cfe25ea66dc78f2bc1334e6e78f2b078a3b2265dcae50ad62b62646c5f919a5141e38b87110aea15cc1a787a918de03b220ac415197a141c27d85011975252e938921b24fa49ca474c8e9191a139c27c8f7491d33dbc65384ed1ed9105665e841509fa13d466d44159982140c7d3405192965e5402888e902c2252c02884151a660efc1dc82cf072a096423690c70341252e028894b0f1a356a4a5ccdf11d3252c2f9416f91d205bc7904abf9ac62afc2584cdf80a20584ae84cd78aee5c2265eccbd19ae13dc27c8cde99af335c27f8fce9beb2f342b58ba29ac7186c30e84b09ab709640b091d4991b32a42708cac80a3252c02846a78cce1d0424691a10d4e49e41c891b50da9114689f924c85c7467c82b42a5af36320212ac2cd189d)))) (q (q (ReplayFast.packedGroup 6 0xa6c14783b504fa014420784490efa1de41c9847509020ee448d816f17fe1324472876d202e1cbc2ed83bf091a183c0d48b2c9237137c336911e8903563c2e04475896a19b448d4393881e199c3698a5706290586b8692e4803305841dd83930e6a03543be8019239a106c20e840f00a211d45178481178a3c143679519227d120606a841d083600643be91cd02c20eec23a8a2f2f0a01443bc91f5090128be87080550f292686b698f0e82c305a406a877d00324734207841b083a05540b280cf02c243843ca857d006e4eecb66416181aa00640b080510efa103c20e841b02d205940aa89a1239a033c16891d52a32061c78285392022069401a96cd2b4217ca4d0c7bf0efa34cc369416180a20354207877923ea05a422492770be649641f6813f02c11e563be8536890317cc4d084810f2a044c16d49a1a3aa0b6a29cd3c90702045c29c48e993420f940ec8db31589006606a80190ef223a4a1c83ba91d3014406a80192b421de48fa813f02d223a44728a2f202d23a600c95a102d212c402880d5081e107420d877923ea30a42bb844902aa32bc01a84db11d20664659d32b19663dbc2748f6c9967138c27a8f74995f0064ad081690962035420e8051081e106c3bc91f5185215dc224816504aa447c0b74255819e0954b0a4c2993420f940ec8ac5098a30a41dd873507260e5488f8f0501ae039c80980bd03a631aa614c1691641006600c83bb0e6a1cc439b80d5081e106caeb45ed830e067200ccd51027e014406a840f08920fb40b492770be617b4258801915d23dc25ffc3ed096205ba5f2c4492e752f16365895123460d3416841618bda3cb206ac0d5282205825d0c1c91d150a56075931682c303540b082952c2a01ea5b3cf911efa13cc65a45a58caa1a5a245c68f0d1a3b4a14ac161186105be0b794cd1eda13dc7ba416fa9ca3dea0b0c0d502c205bc03d809301ba156485a8fcb244105be06a94d30e820584245848913021cc4b68416181aa058430e816f246e1c1c29a8d0f011e0a5403d448d8b5e16942d4416f82c2035424695a116ce5e240b784b7052b00d42439779052a53541448df096cf1874aaa94bf167b01ec55fc66d0afb5884369448d80a203540b0861d0e821e443bf416182c2568406a857d13021cdc39a931309621234b0995609237597c0758f048d97035c06c86f284ab033c36580dd1bf9058606a898129a61cd41c9921b01aa246c0b08577157e095230fc67f11c1058602880d502c2534c48d8981167a12c4adf8d6319d645fc30f86ef99fa54ea30fc61f033a313c15f86ef25e12cf639a8737091a584c03d498b8cda486a350d57d0d4125461a183808d4319fc561461fae3a1bcca968d5284ab1a9c1f641d9985210d48918b2281ab076488e91f904aa035222fd28b0bde4bea12ac3910e8206ac61886a1233d035622f81d9223a47e401a87df288a3244b8d83910afa01445b380e701aa03a47489729167a30c412a82cb0c3e39344c786f28c3f19b4856813f00660e4488e874124ee2e84397848d298e123c2bf861f13163e544a88f62974349dc3578f61176254048378c0c96cf00cc1c891cf0c2a166c304863d0ab630c259ec1d9215a176c09f911d23f200d464883910afa3a44b948c310cda1b5c59e872f0e86123424785af174122fe5b388be97434b343c14b678a0a491c6644b3d83b244748fc971b08be32441c890ad20fe1d0477085330be64174b55461f8b5e187c3138bfc957b1afc3628bfe923b1afc362975e8d4f24749e08abd1f4e13a47cc44c997862f1457081f716bd117e0ec911d23f25114648845f09924174397872d0eb212c4bd244c983b2117c88e91f907221d047e586a703b244748fc845f1f96511464884b100a242b43ef8b6703320b3c5d087130dae2f942648b3d29724bd4a654b3da15a04fc59e4be5a4ee24725d0c1d908be3f2c88e91f900661f7c1c8857d00a21d04a2391cf0ebe5bd248ec91d1f5d2d9e0ec911d23f2117c7e59445192212c4856813f0be6252c2649277167b19b42d5858309191a9e3af81aa89932eac5d78ba926ce2b6a22fc1d92e3644748fc8035215a5114648839100a2117c85286a70992122c26e80d901d2422a264c577096204fc26481990ee22c9e397872d0919247648e8fa309d63e5a55ec4f509c63ee2264c4b1296a0b644e988e5145e13240898794945f176c2d785ab0b0a2e6c24e8bb2944b4dfc5d948e597562eb45ad81f715b51a9e0ec845f19221f7c13e944500a22f2447285f32d0e52e435391d725f523968f18e348cd319fc616445f83b2511464890ad027e44748fc8035072215f43a0866908be1d644c784b10aee5c2c39c81ab0bb606644e98583176216ac402ca250c91187e9d28b7888bf076488e91f90cd20144a2287df19220e443a084b10aee17cc93b861f0b36201465e82cb114a117c36648a58cd25e42402c4b119ad187e0ec8c9100a21e443a0861f0efd095674b822d2efd07660ec895b0e6a4a1c12a44818be65bca170ccb31f1213b47bd42558afa076440288a52f060b844ad8393052a09545f292db145e498c028873120ba04fc39a84490da6387c61882ed11ca1204b2f848f2e1a156c5938e6d0ec60f942f48abc91cb263c87c8197031a3c82402c57d03b20a5447282e112b61cdc3988735145e09544529783100a) (q (ReplayFast.packedGroup 6 0x23d49448051071e1d04026877d145d262e59e801911ea11d41db8051215209f430f801921520a3c830877d25120e3c02883e9163e5ac48a881811a021cb4a8b954926390ede944838f0e820a7486c8689076e09aa48bcae9290923d648b801924de014447a828f0536262c9b98155165a1ff456586d2965b05543ad838f07ba5afc6438e989317245c09f84752dce014459e8cff2a0249dc68a8ae9258a2cb247ac0192c16006448b926f11ea4dcc3ad8bbf0b82055456548f5803249bcb738475122e014459e88f51316137c0aa80cf191e486a68ad2771c8d323e0288b3d003249bc47a8155019e4b6ca9f813f071e0ae413d82f5251e062c0ca819907b63b8c757950124ee511c7238c8f1f2a2cb24c5c019122e49bc02881551596170459082d705a6020c1c0491780a22cf400c838f20c242a414d88e111ea262c399872d019e060498e954b22a123d647a891712c659b44b6498b9316340600c90a9051e49bc90d498b88ea0064b73805120c242a4470827d167a187a470c77926d9187e5e4861f199a3354470447582d211d22e0c2b9057a3c1223ac01924de5b9c83090a90efa0a3c14d85c1131611d267fc9c116da2de4b408b64876f1cbc39883b70efa5b22675cc171d62300a2d6c67d0e3e19542d68c0699cf306c2ee8c0694af34046b68ce4934357ec02b961e8f37017c39c812f195e0ae44d0827b0b3e295c3cd811701c5335e9478036999335a409e959b07b5235614d828f00a223541fa8155195e486cb5f935887eb41843be8cb3195e060498e954707b61cb41fa823322f232f681086ce91ab0a6c1478051057a0b2416581a302aa32bc90d96bf11aa3eaca8b41a3a0c21df4aa88cb30be65d2c0c181a29317262c25a4cbbacc21012628c44518a12efe1c783e1222a2efa65ac77d0ef235d43bd4cb3805e12dcaaa4caf819e15f401b4a2f87d2033c517872f2d91329e9858eaf0c1530a63688093019e1b325ffd69301d92f461388764977f0e3c1ee805121521f7c88189a0967b006459bc27120ed2c8615e951905a52c7e14796b12cd128beb5982b91a7e09ea4d0d78d07c12396706859523f600dc30988e52b5114e629c82d2923b195434c48478ab6597a2b1c6d928691206147977925120e3c3a096f52d620604a8b90032b66158a1dfc41d0c3a211c59e4171881e44740b8927129250eeea808fa8877309f424643b58806113c1d8c403046610221cad0b90d990c5607582c681ab467c701870e803300641ca905d0e620ec41dd805101aa103c3bc91f52b420efc59087430e5a230418a964a8763014406a840f0ef20e548fa95a1077e2c8400c905d0e8639341da819905ae1efc1d7d1e10da10e5602880d5081e106c00c83bf072a2f141d883ed08921d047e584df09020a6c1d784c90be649dc1dc8f7089031d04b6a83ba876326841f6439581aa0ed46a883bf01aa103c240841b083a43840b283b1072a1df43a084c90a6d120606a83b5177e1204439d3bb067d12065df805101aa103c20d8019077e04fc1da887302ca0ec4224874107da137c26485f3090121ce7e58d51163d0e5651780d50ef2006448e8be507760e545df80830102103c20d8bc500a20efc1f689a1096211244398b36923b0354207841b003228bc5e28051077e0fb44d084b108923f2c48e4a2f81aa0efc0288019081e112420d813f076a05540b2953909620fb4517819901063f2c58f8b3789be32cc2bc80df01d61bac13c8e98945f2efc06a841b027e0efc0288019081e112425883ed163e2476439848109bf3f8426f48738be60efe00c83bf0c6317c472643bf945e03543be81691236123c00c8bc500a2103c224841d0ef22cdc5ff83bb04fa0b3c16587110e2e15545df891d0122024c06d803923863834b15863703420efc3188cff0c5621ca48ec16901aa1df45df8b3700a2103c20e8a2f17fe0eec147827d1236106c8708bc507da12ac24792290a2a1684224978f28e216f408d85db03360efc5e888e50c6a2474a808d971cde31546a54bff8e6a584cbc24b3780a2035400c8169145e1df448d9229083610743bc8bbf17fe5e3cbc285bd077651c459b81911f3604f4a0f9266966f06740bf8b3706d60df4ba5877a97ff470cb15819c977f3f2c00c491baaaa246a517c01902d22f1406a877d0836107420787790e8228bcadf90cb2b525e3c2de85f11f961d7c5df87352da128be0b48051123628bc06880db2386097c0ce8be5859e58425e8cd991a9a31547384bc5853a1a1439a83ba977f1d0471683ba966f1c449948d52965b2714b8b89c6957b2ba455e86bf17a1170651785c1051e0a6cac74b1f9a921d8cabe92011e1d2b2e3378254957736acb894a57aa320e02240ca570902469252bcf6d194e13c47b84a2fadd20eea48dd78f0b81120627e84e319510ee67c684e51eed0e4e3338a572c2d05be0b78435085a2c7a0b7cabb08522b2a00cc3b901aa00641d7829b053a0a3c20d841d081e01443a08393090205bc264c7ad096e1cb42be416f84fa05bc264891b2752495a48dcbbf24a62cdc5718749177905be13e8a2f123611240b793770f2928be1f28ac30ec6126c99b448181aa103c00c828f07261df414d829d076a09f4028958f090216f424783bf0be22f92472d003039a1a8687f91c4877f17c435043b981aa106c00c829d0aee) (ReplayFast.packedGroup 6 0x2df2339c2dd0da5168e679938911ed05be33394c482d72cdc0b5816f20ee1b048348bdc82df05ac00c9077264205bc2d1867326ba4d2c3a586c1132206144da93490efa23e2339c4c71aa24c843a5894c8b471b04b29416f898e1b04a7a416b82d641dc36284c7003235443b085a302de10b4339935d0bce57341f64673a67e2a220b7c01914d64d742f38b692b9a05bc99f45a3a0d22baa0b5d077098e35444d5816b070a3e0c9ae91bb027e3ae43398283229e168c50c842d21e6410c97a845901fe40da50cc5db26ba1d2c35b8fcb0ec22dd450c91332b9a2e1cabe93dc82d7131c83b89ab1f065dc465380a105ba32cc4b3816b2b9a4d4cbb54cb3a0d22692653c6b715ef41a458149ab80325db47c1964f20d229ba4a6c6c11f0626ac5bb8af713aa253421690f324760e1486092f507163a74a28832f0a9e00924d5c49d24c24d142d189ab055a19cc75c48f9870a4ed42c188f91d7132462588f3e991f17bc7814c8788464f72637c0e7068e32f2628c65528fd131e7c18d51098e17bc58e4bc58caa1b6434c44c786f61e3c26394e0977f0dec6bc44c781060de416d44ad913e12b20e6c01d03990f161e284c6967b533c93b4b2da81a34aa593c41f29b12c8600d95ee963f0344b224801809220023ebc3770fad2ba606d9728839b036c0e64a2f91aa5bea4d0d13113175b84adc4989843a42ea4c0c0eb1fe5256e06c96a4898f0cdc263421f8212087a48dc2dd12750e3eb0f808f015e52c439a80cf038a42520c2c2f32bf60e3c4d0801d223252c439a81852129056601981592c31242e3c783e291cb108c48f436d881a0db48b9846e91ab024430648a5883248ca426ce0d0b2a5312402ccfd040d1f7e8fe879b8dae1b32377d2e708091aae07590728cd3106412c84768c3f186c9ce45c183321bba2becd7529c114e617c81188993156c82b44b98bde5062240c6cd0c2a52c4b2f855b01d25c4a23ac84d22d10fd60ec83e5098a2b121dfc77d06490e3eafd805b2c3d0ae6366965f0d960a762aa877a853730145f984c517590a4e36b9056851f2f5404d8a3e84f72d243a48b0684ab43843ca41a38c3247347f74185931207520c1cb450bba2d220b8c05922a50556523809b17bd04ae4f7824b172101ee08b8578809b275c2ee89e080331d0403d8155223a103c1c880190eba0b049bd9061009a04ac1478e2d291a06ac45241698d8649d20aac07b00a205520aed31d2eb5055600c838f0eba0b049bd967b25124c740c196bf089a340c1a786aa80f701ec0ae905902a905760ae8155003249bc1df415580f656840ae8741003249bc1c7875b02aa05a4944936d2c6a4e5a0aac07b08ea006203dc155081e00648308391223a05743a0818502e2487403d8c310dd61c1c46281f5015632ea0b8c01902aa06140ae840f009a0a6c147911d23f230c4375817118a25ac431e900282e305740aa840f00320134937828f20c205c493b8b3d0c6a54042f98f60830b05541c8898102aa006459e840f1d0a49bc026829b04fa41841c8911d02ba47e43368c312cbe1b2c2aa80e9016e038cb138533080a123c2118bc90c3d059635a943482ab12e412a8185003249bc0ae81a302ca0a3c14e829b02aa235401c8cae82cb068c12a815d030a014400c926f071e2cf43a0804d1aa21df40aa8165145e32cc96d8caf019e00d415c827b177e0bd465a874319ae5d2c31a95010316065497f823c834709540ae8185003249bc02890a9178a0a3c14d83f5057a0b2416581a284ab05a40ae8293003249bc8548669051e0a6c472801921520a3c14d958f02ba19a4247827d052649bc1c78b3d04aa32bc01c8cde84ab45440c081d704525c9c664418582ba014400c926f071e1d040c2816904aa05540b28acb2c2617042be978328e21df459084c90a7109560c2816902ba00641c7926f167a01443a0829d1d0a402c330889f0efa123c252879b0e5e242c09f8d14830b0064937815d20c242a43be828f030a5de4399872d2aa612020c2c01921520a6c147838f0fbe1ccc3968255030a5ad23efc01921520e3c93796130b8215f4a388181199106160c28c6f07bd19a630c891a82bb12e40ae45ad869e329a25cd17b00310ede97894fe82bb0edc0ae87df05360a748568391223a1d0433484b923f20554b7a8c290dd612c426e8b26897300641db87df05364474147815d2d620e443a084b90eb65bd40e8936d0eee183a25cc669076e42b409f87df053a09f41c8895b223a2cf48fc83bb05ba16b21ddc66d0da505761db8391081e42b41dd80190eb64b5cb13840508461f7c147911d23f219b49d5858326e60a6c0ae85770e8206ac14e84b9100a1a9c5d886cd11eb1b5c3c448058aee04fc2ed81990b56274c5d8880482bb44740ae8fef019e4eac00c45ad8b5a40ec666925319d5238616583da8b5b16b45f389ef26a229421ddc3b70fbe0a7459e86690962245c31a85f324ee0eea334cc91076d187e33f866918563464b2a43b780320edc3ad88f5071e1d0430f88e105360554b7a876d0eee0fa2470c0190eb60e3c9378051009a2efc3bc877d057a17049048733194e06341ef461f80320edc23ac8e120c10ede4c58155167a006493788f508ea0edc944805115d209f430f8c290dae1bb48cd8e990072258c49b898312f61d3c2d2c4c50b492ba64c581550032))) (q (ReplayFast.packedGroup 6 0x76cb16405380b200a417b805d00320164137827d090228b401080530baa186c7e58be50be61054408894a97cb49dc7c18baf122e12345e345d584de00649178e6d0902016417b841301263584b1682290baa2f943758b2c97cb09bc8bc848100a6006416e8713219a0d4416486cd145a09f49ac8fd7060e283c87989fe8bab08fc00c855f2ab21b343998fa324ee194202ec41300b2024c30e805d2e9600a40e0962d090101766b680290901016639d878b076e48745f2878b00b20edc39d82f7243a0f8c85f866127563f2c49587992c3a55ec36b84b30906598c02e905d0e86318cbac40598f1601641dbc26f05f646742ea405980b24dcc240805305ee3f2c495805d943e0b6482e92bf073101669b9848100b20174029878b0126551438786eb076d1206137801905510ae630a8481057144c69088306a247425439a94b09cdf39bc980511f8e425a54b26511d878626048cd5033839248cc3959032a22b380ca4a8530a1f30a1400c8a5ea1b317c4989872f0ee1432e0819085107e0bf428a8cfc986b429c41485d30a9630d40134e4f808201e431280f91c9d3786b4c8de0995314142758ca88b7f5484915437f8b7e170c397877706fd42ee06b91809a0f311c68384ed18d542e62a7854d1e9142ae3bb876ca1531554379507f8c2e183a6b5c7771ad53cb673682da9c1300c400e82a89afb04f4b7c4d719856305c9c78c2c9a0f35f47048d7d1a0e35c24a6c627129926be30a9310889b26bc2264b9d8ade15ac5ce4f1f8aaa597a146c75b0e764db41608777263a3cb478f828d052e38b47fd8c4e9b3b367439c5073816e007402c8fe4a0df380ca4a8d0ea0b34384b5d936505b540ee247903784fa1a22808d3bb283a5d52805d53521993fceac895149fdb178ca9148bf917e53ba7f0c4a90f313f7e32f86632a813eae2b78faa9f5f010403b4fab8d7a59aa7d4c75b23d6496432f873b058248c4a788fa7890639127d1c2a9145a4ec27cdd0210e1d116e179845a9f2f301c0a389f29f2b28fc0a38992988b18ac3a792bd188a1e1a7c8c5370aed32f61cb83732d5e33cc84a82f3015211147c38cbc9f130e5c84a94b11f0f19b40e280cf2d0a02bcb0f429d81b20a74ba24f8583e20c8233acbc90ce93df630d816d287a53422d6d37d26f60f6c6b485ad2d2d3dc624d8a868b4b1ae42d24ead9d5a046225ad16b096a16fa7b7c66729613db655b86b515693b561cb843b2bd64ffa476c37b00321d7422882c1177e23b498e80811da93d8620c825919993d061cb8cf29e5b3c7c14b96851a061abc26a8f21015a15fc2984f21ab4614da78fc2d305ae0204681975b27ea1abc14484830a613c0e18c82d692a31b2c4a84ee38eee56d276ac2a91a0600d4aa04ed38be21dba6ecc5971bb137d66fa958917993a2e80186cd0da6200c6d5823517c53a1e2f8898e8ceb3a2c7438e8b19aa19d451b849914553a2e74591d914a519d61428675151e4e8c5424eab8be24c62359cbe92a1a1acc5e54e9785ae064c1ed4e8b92b2476455a4e87979612645f44e8585824dea737c1df220934061428d009cdb01741544e478dae1a6a71ad73d0d9d387e1c0900f2b9538368c285348faf0bc4695425da49a09743eb4dfd88462ca26ecc4a32f4936ce30c83bb09460c5c29b444d889a569268ac01d038e054ca1343cf873e366405a8d150ce20dccb5792c7079d366668a801920ee1b1435b8fcb2e6a2b8a6cbc413278a329c6bcc4a31a1d35d602a84b69adb187405892ac9ab70bb478b4d5783825cf26a6c2a904de43226a4c733019e071c4014847908e1b3269fd13b2b61332620994a30e663322699c19b03323f1a698cca308ea350a695c617145d34961cf8a1f1a2b41dc362867116393406903867a99ff07140a9820a99d71554687479d8f3a11c266fc16d28c503ee08180fb1939335e61886cf05f200da666c15f28c5039620c87351dde19bc33692bb2992333402f80e4999b19bc336861d257614da664c61d0d9a4894bb991be83b7495c0ed4cb5a06a517c8724ca7996a53225b4c2f306e91c9e2ca8e0d2786400c4018ca703a2405408594128de31e3c20b8726873f00641cf45e19a4a1a546ab45099ef61a5476a439fa0ee1b1433885091639087e20882f3043e0e7c37845099f962da483b8cc9199a1adc36280390a122a04571842d19ae17845de4cd793425cca666c6b70d8a2d821cfc3bb073d332683b86c50ce20f3a1cfc39f2d09087e20882f311ee587c1dd808f0166503ca108295043d168e1c1827d0b4532ee05984b6996b0be4a104cb38b0645aa653c595286e16025b4c0190a1241dc3628b690ce200e458e878f06ee586ca8785730aea1bb41e7917305e650925b4d0770ce214243628b69163a4f0c1e74b698ec23e0c92f8a3926ba52e2535c61507d22682393c61520961ca4393860910061b3411a86ed20422866ba590aa93b71b5cab449b58f363d024d0d4b1277e1ccc4d049ab8b2a57c2378c2f32ad21bc41da494d8c562762284c0190a1205ac13e8fed1d723f7a284c50908a626aa284c16b129a142413e8eb92ee114264a685090d8a1adc360816b04fa26d47f68eb92ef526d68ed8eb915c5253628486c514d2142436286b70d8253dc8ed8a808a1314240b5cb3720d235440b5894d13b64d2c580494d898e35440b588f9a0d2) (q (ReplayFast.packedGroup 6 0x57c032836f08d602ec28a870d0b3236b46dc91891b751c367358e731ce21b2e37b85708ceb01d412c841903ba0dbc1bc836908a603a4109823b046a08e42388b2108d602ec687909f098e01fc3d587f1049e3954229807f0f561fc412787a51052434c032836906f616646db8dad1b7236d48c495b1221a36ea2ccc45300fe1eac3f8824f0f4a457485390d31cb2396c6ff83b71a0a10cc8c644c781f203f472e44c3a972117c51c925f050a36f221dc43b0ade1664570443b9636349458942e983720a3e2fa863484e7062c261818b100907a66ea81931ec5041ea5d93bb020d079e8a38bfe820f3fcc330803f13023c12072c03729be526201fc39705d24abcac88fdd05f210ec9258107007e03947b094c90cc62f22072c03f020e0e5c17492af2b223f7417b843b2496096407286cd2152365cb61403fa6ae041c0e295e3081a0e5c174924b2b224abc7ee82f72bba10ec1f3845303ce11c4a1f846d0eee00fc83b845307ce492c1cb840d08763f749ab95dd05d20bdcac892af020e578c0e281e7287e11b42388777007e540431a8f66807f09c40f490a922ae1b349ac82c9007d07a60f48799179100fea80803e83d309c48dc821100be033c423828e83cf0964083cb37087607a423695dd22ce041c9ab8229047e492cac892af003206a47ee82f704e61b5c85486cb17c6079c73a828faa0237d47ad41e7a942079c3c14273a49657741cb82e9087607a42369167020e58ccac88019255e3f7417b86cd2a2e205c0c786210e1a1fecb90827305b5041e1cb82e9255e56447ee82f72bba0a3c366872d102e4ba438680e3020e1dea147d0a90d961dea0f4d24b2b224abcaee935708760a3c2638675128a07a497392e92a2e1d0c594d0db0d9925167a996bb1a821fec28c85771eb51fee5f4924517d519d6aee924b0032131c1bc840d072e0ba4ac892af1fba0bdc9ab8e911f3e452c31a90570c0a1dec33a8d70898f0a3c1bc840d072e0ba495795911fba0bdcaee935704e21fec7488f9f2296451c2ab86350c0a1decb5d84c705920b3c7678c6319463dac7a596ad1a851fee1388f66851f10349ab843b249618843fd82c907b62ca497386091cea1ddc238828f032209c4aea47fb928a2cdc14741e9a55e56440f4428fa6ae08fc31092af2b2200640d495dd2496540473a81e703d3185440b82b883cf2e6c0f4828f03ce1fec5474b9b8c5627820f3c1e701362d8e7ca89fc928b18841bc8351081a4abcac88fdd05ee0b74aee843b249611c43bb88170d9a1b5c854877b2d76131c4a28a552c021c0a4a2c0191d1e251404d899d1dfa35444f749458c562f7a40bc7330e5a1824974403f87823cbc7b48ea31cc2086419d8439102e434c86b89451d9a0b346a88f67194209c4a48803f29152d763cc848084b7096c0764b3982da3fba598c0e320612b9611d918a950711bcb918bcc939744140d5476f9fd61d92237c46f0eb6538c2118ae516c601443c696730ede3b4c54189cb1daa2eb40a3903516712b9623781ab0c561d3ca7184230eb610a459c839707be05d43b885db0be22eb42c285d892434ae40d5446f95ca11bcb6b8b3888df2b94490835108de2d8c56ed23b14f718ac0d5446f8f1a1034237842329c524865728921035610343c687730bb63112490d0f316c516d687881ab835629ea146c78d08321cf4919975883570a345d98293035616d49708b9b1d722b745ae8b3118e22edc5da8bb90eb60e5c1468bb30cc24eac39e89211aa21e641ef829f05223b8409b8036976b06ac9768bb498e32e6c75c8add18e22cdc5dc4c7197363ae4b8a4b9b84fa0a346a88bb296bb0a345d98a238cc21f9e9bc90de851b0a34598850b03562ed42da828d16622d743f38bb71736288a3f3c4290fcd2e6e0d58bb516ba1d1c5dc937305aa4d7c56e4b5d835616d45da8b5d173606ac2da8bb50f1a370c5db86d924a60a1451192e118e1370e6e181ab26e62e926e1c28d1662105c2858a22974b36943b9819b1efd0a360d585b5176a0a345cdd0e917710a36146937315ba5c949a695cc851b0a345ae81ab176a2edc35a86d9286a288c67d81ab176a23dc13e8eb9253e2b74476c4231e810a360d58bb512420a345dc8603176e494c13e82852b16288a301c73b081a0dec66d86b0851b06ac3a38bb4835723b40d5885f16b906ae47681ab1f962ecc301869b0dae24846e18b31085237e456e93190bb63aac5d2828d17361e1438d886e9bf34d7c34d4a7b803229ea6e1cf6f0c0523b60d58fcb1bf1180e0d58bb31446006453d82851b86288c00c8a7b03562ecc142875d0582180c5ae8b3717724dcc5db835921be2cc499e901a8c0706ac5d9892110be23b45dc920b176d06ae00c81aa87b31d7439e8603072e09aa0d5ca7b1cda1d7432f873d058255041ec8a2903564f9c1cb827d21be2cc2736c01914f64cec56e4df9963a2ee26e1ceb915b931a62e385d31bf1166652c828513fd0dfe2cb872f0e664fd42cc87370e7e0dfc8f8925897cb2d942148b3a9297104417991768bd754dc534458f823a163a026c5eb009920462ed903e8bab3b6c2e48dc2876f01ac04685450f810bee195894483b72e3c12589ec80bb326c65085f918d101661be8f9a80a70164137801900a60bec8ce83b701ae039c07586ed2a8a34b43bb857900521204516922f003a) (ReplayFast.packedGroup 6 0x4fc0d490f6851706bc58c838d06f20eac235828a887716847cb8c1b0b0a168467385aa83db07b409f9119184a306c31185e30c9d0fbe3138b2886f3294c00c8ab5035e2c641bc8019156a06bc99d8b1886f34d7461541af88760de43bb803f16aa06bc8bd8ab5070e096420c836f1c1656140d4842307dd0de60d783792ce51196311864b047e51da1bcc42306f110ee529803f16aa006455a8387074e09f41428d5118550de68788c1a835f06bc5e58c1b0bc61aca0d7c019007e2d544f98465184a06bc21d8ab506f200fc2618b5488cb10ec55a803f16aa260c3788465100606a486f84c3995611ae16e836088cb1ccc15c443b956a041c615949d06f300fc86f8b5486c3105c13e836f06390c6e00c8ab485bf4c2410542b59ed257f46eb427f8f7e1b4a00dc77d0126006c45690c884e726b40a38afc83d337846ef41b39d524a1a0d2c7b70a8e023407986db0f86093c13f82df28660c1a09ec5532ba5033639987350279032e7b68ab0818f16c425b40978116460a03fc37b06d20de403f9015012e020416680c7019603342ad8469228e1cbca618634819b01fc1bd8379202a025c06382cf06de06cc35380cd19fa187c6a884b0819b06cc04b877306f60da41bc836f00fe405404080c727aa03340d280cb059e09cc5e481e91fc909ce04b837b06f240540d98f5d00fe031c7a584e906f60de480a82cd018e0b3c1b041b380320dec1b4837906de01fc12c9015012e020416680c727aa03340d280cb059e10640c981b304e63f9415a84711d2e1e345e48f5d2b8e10ec75242b584b2031c9ea80cd03320ad47e18634856b1194867936d208e17ca139c36f00fe020406393d5019a0dec1bc9015034a07a60e38634836710642e086050c6906961678259083209cc0d281990635069612c81a10d4e054c0b1941518624092066c36900fe0dec1bc8259202a020406380cb059e0b3420c836f0032451c11d823504724b3c2208471193e1ddc235820b0176054c0cc8fe509862f246e88fcf08763aca065c259012200bc06d80df112606cc40484b303321a9a063c2cf01020dec1b48379202a0dbc263409786f60de480a80c70aae025c06640c786f60de403f901518c501fe1bc837b202a031c03f825906de0de41b4837b18ee397472d8081059e2a0c73186f71cca0694b2082b51cb1031e03f82590196031c64c8557019a024404780db2b76185c31d40c78196031c046836f06f20da41bd8081059a0b3c54181e91f3e1a2cb2082b51e4e3d147628e9b043214f40808dc883d30b3c040836f06f20da40f484c78aae0ad411d88a3228d0ad62ab8259083211c43bb892f193e036c11a846b041602ec0a98fe51ff6343a0f4cf451e961bdc7a640cb818e01fc0ee837906d20dec22984bd08fe06940f995b1019620bc41887f1211e0ad48468219042e07a464a41f3897a131c16682cf19063a9476781f31ed5131e652868d1945032e11d837b06d20de406381a508fe12f403f81dd06de114cad8882f10621fc484780cb056a423410b81e90b3231720f4c647059a0b3c541836103d2064c6eb42b5993a3d7c16682cf1d92489c74f40cb8782032c8468c9d1ebe0b3470c8ec881970f040658217056a0fac1668a831da23b240f4c6470dee07a21f5cc5d07aa32020d2cf9f0d1656c441588372c823e7c2ad854508fe096420c84710eee3514b9e90b50a1e08d428a846b2c5e469a066c25908320dbc1bc83690aae451c11d8235047211c4590877708d6427ca4d40c780fe07741bc837b08a6031c6e68c9b1e9e085c1668101049e2a0c7aa8ec70fde00e437b83c51eae52b479440c780fe326c7a781930c8e3d4203fc25903ba0dbc1bc836908a601d433a80c7098e01fc3d587f1034a093c10c8215019a389c794809107d652b42ab8f571e8618e42cc83d51d8d033612c8675098e01fc3d587f108a607740d2824f019a085410c87a5106a4274063836f0c0e11fc31a85f50a25181e03a8599078200fc31e85571e4e389461d83d507ae181cad98ec51af63bda0d2c2591cb6096433a84c700fe1e9c3d981dd034a464c38687fb0ab6451c0478d088ff70964732470d83ba096433a84c700fe1e9c3d981a523261c3472c8d090aae023c8a3470d80fe1e94414825908fe474c7314599830e3bcc00e94a8834b096472e40c78cea01d412c836f06f206740af81a5018e03e407880fd1cf2344c04780bb228e14542ab855b1cee3a0c23f895f23a63a020d2c59904b201d40d285db0c42192a2ccc07f0f561fc40ee8453049e347410a8da900fe1eac3f881dd08a634742cc87a70f661e94414825900ea067433a8379012207d48a394ad0aae37343868cf919e211fc8e98cf68e1b00ec04f85191b9d166603f87ab0fe21e9c3d987a5105201d412c819d0cea10640ee837906d2114c2388777125e155c2ad85991b4e07d43868d1d043233bc6ed91931bb91c363fd870d044636dc6dc919319d91c367348e6708fe474c738459986d219d41bc8259083211c43bb892f0ab6155c29d807f0f561fc43d387b30f4a20d403a819d03ba114c127859903ea1fec3868e691cce39ac685847f0a32143a3fdce7f1a2e00ec8c88e828e1b019419d87a1103a34422ccc07f0f561fc40ee8453049e0da433a837904b210642388777125e156c2ab853b0f5e21148698075033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419424f41ed8312066464081ed00063b0c0ee863b1d92080c1af8d1e840711840ee820303ea081470985b90112085454181990202320403280410c4a43543d284530aca1ef419383551d76378c16b463b83da06241dc8199190203e437b8e130d0e080c102863b0f4a20d42dc90150aee15fc76685511d8e3b1428a954e8c77000c7618189033218ec640468780063b0c0c48199190201040ee86868def000c76181890332320402081dd03ea1a1e68f846f013e1ed433dd0d30c7743ac767446f8a363b1a0f6c18903da17ca0c4c1ed031249dc76541899d96000c76183b903120c3c76484f5035611bc33d8ec5131e0f1a237c6350bea320431287a5106a310476341899d9a3b2c0018ec30312190c7254189832a06246408dc109fa17240d5405f8a2a4562001c05f1d8a000c765846f1d9a171c31d446f800607b4765927700be3b141dc8809061f393480a400383da0ee42f986f7000611bc80a878b0eda1cbc187446f831a37040cc8c8100be1a1c762430f8c6a0c3c87f400383da065c725818d1b820664640805f1d8a3b2415280030ba63b34764846f0be51bde0cc8c8103da065c725818d1b8217cc02f8ec50f6e3b2415280030ba63b34237c1bb08de3b3c37e86f71d763b441a1855b1f3e1d6423447b787725374343cecd1d9e174c27981aa8c771f5c0d5405f80be07b461c8ffb0c761edca4a865f025e1d6493b86868f6f006463f463b8f6e054c0f6805f1ff6120c01b8fa7282907be2e4883e83db205c762863b090607b476481ef1d96190441fd0451d9918ee0f68ec903de3b2c40b8ec510fa18ea418c5011d9d205e0f78ecb03da202676484e9035617346e08189100b191c725463b8c8e1904725901d1d9916de23e8ec688c313e40cc8c8083df16dc76181ed1d9216840cc8c811d8e13e402086250a2e11f492087a683db0ee40f681ef1d864564a6e8ec51d9a11840cc89570356174c0c68dc088c33b347628ecb09c6171c0d541ef83da0ee402f85790aaa55ea0f6c46103da3b148b78c392cb61cbc39b8e9483db07bc72584611d9618ec32181ed1d9918ee76381ef1c96118476585151b821f5c2e686432aea5a6c766882f0bea154c31d9029046a3c7470941ef88c23b2c0f7852b1a3e3b1c0ca81891902370427885cd0ff7450c76c41ef9d963b0c43e900503de06247668e131b82172481587ca88c314540cb84611c951f5e2778ece88c316840cc85b719023b0c21a80f9008201e43d387f32dde127c7628479054d0b9e6408089187211841738ec11d760cb484047b780723b3a3a0c0f718c2027a386c4f71d9d1c260c88dc0808f147402346f18bea3102365cebb1c963b0423689b887a7086410b8ec107a63702359d5031c2519ee2e6818b1b8119d62a186ca877336ac1dc8ec91d9a1914725810d02260b62327c5191d8d18e62758ece8c0f443c302c2170b83064c6e045b199023b14232c4f31d9d10d627f8ece8773044408b82d8876310d48ee86d72e865b8a1b0d74b01c50d5e39e8ffc841f5c14107431b83920bcc1d842a1838e1674401428b883e0c9418e80af0fad07b611c90fe835f456c82b4159a5422ada05fc1af017e2e540ac89f305162d5412590531d3a108c1b041ad8f02193205fc15913e6294c05f8c0700322ad47cb93751856055e930903b252d02fe4c181ad18565d3452981ad185654bc9dd81ed2a7a05644f9898317d202fc04d815719c907b60d78b9502b227cc09f800f17d2026c5e58567049607b20d6c1af172a294c150835906ae0d4c00c8ab502b227cc4bf84bb293a57941d383ad0e4204fc33e848f2232306c6128fe31cde441429e84f70a2e06b441f42a1835e2e540ac938113e507b68ba848f03d905661458b55063606bc5ca8159185e294c1ac82a11856104c00c8ab5293a3bf422b82dd08464e4a1d8d6dd24190c6e1458b55130652c47c391228543056461781af05162d545ca94af14a60d6415095710dae0c6ca1d8be886370a2c5aa8159035e1e449f842a185ba06bc5ca8159185e0a2c5aa94af14a61984a18415985162d540148c2b0542301c30d815914a60c6c61293b30b2a51d455a431b86360564529802918560a84603861b17960a2c5aa8413050a0eb409f8c1b0723178c23241598542301c30d828b16aa260c0ac8ab505162d544c195cd197a09f475c8b18854300a46158bcb05162d542f4849b00320a841dc95cc85435274246415985e6104c3a083910542056450483b1019e550c38496f082b30a841c88413038a34d4aad81588b3349747fb44c788b2115c11f83511f8e4fdc6f8446ba1be09f422b914d06a20b74b72443fa6124bf47e3428b8636437c0d78b950852453413e843f06a20b7417f8a532dca0a2a21fc1af22022e5221ed293047e32d21bcd10106a2233a1b0cf4116310a2e4f981af12ce2e520d7c36105162d54235843d130610fc1bc859918865d2c5f48bcb098e27cc0d78b190ea2108c9ee9681184a51f4603459988d606bc58c875108464782263c28b16aa11ac1bc83611306586ca87855516d245ca261c2eb064111ae1458b55277e0de21b0c28b16aa0de41b094af18550d861458b5506f20bcc1b086d30ca619c45e4867a8877074474c428b851630940d7874916310a2e1458c07035e441c58c428b863610ec30b8379082e06bc58c828b21ce) (ReplayFast.packedGroup 6 0x11c762813d04063b0a09ececd0aa60ee42bc851501823b1c0238ec50a8a176c0018d7f0a5214ac68f80f303ca46c43da87cd216604f40c98dc11036213c2e881b7062246aa09ec4651901030676680031afe0ee409e80c1190200f407c80790f4e1ecc0bb85530af2145429587f282ef000c6bf8ecd0182320401e80f900f21ebc42287a522ba429c869813d1d8e011c762854500d6023476485c11a3e016c0d98dc1023a085c0bb87bd031208d411d8e131d8210cc10441b39d9a04f42e08d1f00b6023c76481ab008e3b14763854508fe000c6bf80c1190200f407c80790f4a20a426887530f5e2114869806b0bb6023461c8239031208541e982191c263b04099917f07ae3b8401b82610b221e4a0c4c08f1d8e151423f882909a201ac04683b90f7a0c9c0f680ed1d76156c76880970dba3adc2378570818304f40238ec5000635fc1dc80750c0a10ac76485c11a3e03040ee81df0ffe384c28a82351d8e18d431e85f50ab6315c3038d3e818310ac2e08d1f1d92040409e860500aa01d476380471d8a11fc2a2806b047e02340608e13046a06cc2ad8ed105d23aec0f98ecf2b6220b40c442e9865e1bec86541b3811e040403a8ec708fe1514035808d077218dc07685f5064e443c3e387c3106e20cc3f8850d09a21f2c2b581f321963aea060c08f0772064c02a8003035203043ff80bb2c0a5e1c6b1903d0365030676480031afe370408e80751d8e151403585150a5e193c174860707963b0436580c12be63ada174d5b110561f84174464f8a2a06a476480751d8e11fc046800329aa082c20c84130c9e3b4430390c3064e0cd413c8eb68c9f0f2c76083db07c9181e763847f00d6023476881f31fa23aea2e0c0031afe0794009442b877204f40c98dc11d8e011c7628545047e000c6bf85530af214542958d1f01e6079440d81b70352081c433413d9d8e011c762847f0a8a3b0c32784d10c0e04f407c80ff1d760a240f9413d8c0e154c76380471d8a151423f8ec30b821fb43ea87a7000635fc025806b011a0ee403c8c810c0a443c19381931b8204740bb86b3011e03b409e82351d82384c21590d08d670ee43038553000635fc761804b1d8e011c762854508fe17043d380791902064c6e085790a2a347c29b81e51036187443381b68c0f3b1c0238ec50a8a11fc76185c110821e9c32784d100d608fc0468ec91c9e04045188c810c0e1bd434583270dba1484768464f9d8e011c762847f0a8a20ac2e0c8371d8e0ee428e8ec90aa615e428a828f0a19147641b828f1881011e11f855709ae12241e380470c9e2432023c5c10aae135c24480210772000c28e909f0be64464a68902f0c6e02e40ce82351a3e2b54023464f8eee47d22e0c3c70aae135c1dc80030a3a427c91485f30eb242ac298451d8aae15e42bf84d7078e18d430a95bd10fa17ca281c06709b301946e084a183263202237c515234d0d7e0018d7f023a1c22101c4e51d9d06c601385d30fba20cc826414b800635fc11582310d66392a07bc4f3013f45bc762409d860a0cbc37c809c802711bc0018d7f002604746e08ec903263b2c0c788048027052c7658ec901ee000c6bf80431d8e146404f87b50f9a05344188013000635fc0218ec91d963b1c28c81b1190201542d080950c82177476687e51d8a120c26c84b3131e231494641b18a0606c20a5cec901ee000c6bf80430296320476388132325052e2ed8013091e3b240018d7f0336392c0c98dc1008e3b140a58ec6836f019c0018d7f00860ee404f899b036e0c9cae98ec0829703dc0218519013e31543da90b3109e17442d440478026066c7258ec9213e20fa009cec91d861c347648ec322da1ec441a87b50f9a0d7c640851d000635fc021809500263b2c023814b09423b140d58ec70a66066c62089c30c46081c1018ecc894345b43da8823105a1ec428e808700d6193c23d908909421e4c1419252808f000c6bf811d0b81004e8b687b50f9a03dc2d3910b0026011a423c18f1b81193e29f864e907f191476647418336392a327c51d09c21d02237cec9000635fc0218c8108de193c0d8446f9d9211bc640481b800635fc0f280431b8204740d2883f0f9a05342d088470a2a46c43d885dd106a3b2c2f9910518ae3b1440d8e0310fb1e2c8fa48479b8211e40d248439b8245bc76295732ac911e61dc8478907f06940018d7f07721ed48d8851508f34564a6e9566834b085c0018d7f023a019c0f28043011a0ee442787d5216640a43d990910fde46c40a6814b0a2a146c2d08ec300aa12cca6e84791d9a06943cf4817909e3702404c0032d3e35fa3f9d1b11a3d1f2e1a1834f1d763b043dbc0ff22891bde3e5944122151bc62e385d30b823b2a343cecb0ceb13ec76740418082522a31dc7d71d9516de41881aa899f45bc764446f8a0a3b3a230c21d214e45743de8d05231a0c9c21983c107ce111c76042059da20cbc75d41b19db203c40d841799052429c267801302f1080e2ab82351d8e1bc431b41ed8772477c1968ed1295a3b020c4c0390a7e0ee442183b7064e03b42ad8ed10cea025c19785150a323adc75d91a71a3d000e0c48003032e392a001c189033232040018ec303da081421a8202840b000c76183b90a2a588c2378d1e840706ac0018ec30b6e06240cc8c8100063b0c02080f900f21e9c3f985db027e)) (q (ReplayFast.packedGroup 6 0x151c10d808d07721f0488787cd106e053408d811d03aa37042fa81930a1a017c4ab41258192027c0238ec31d8e00242a3821b011a000c6bf80f30a36140c0c440b99d863b1c0018d7f07724464b6d81d501a6007408d80b9027903de0238003024a03dca6887332a660f8c38386cc824b027c0018d7f008e3b0c0258ec70012151c10d808d190203e488d40f78352032402380091d8e03dc2aa85510ae6049468f8193103504967628ec31d8e151c0018d7f032633f46e082d5252204740d88ecf0d5a2af207bc0c9008e0ee42bc861d0a6e07e4a2d85f281933b1c0238ec30012000c6bf8ecb0192384c0d980f70cea06aa07bc2310c4230e42e3917f1d8a154415384dd0912461c99694232a55032608f81df0bf2442c060d1410689027e0238ec30012188476380031afe0ee4193809f018232040628ec50aa20a9c26e802f091203b40648ecb0366488c4c785a70462384c30885f929562ff2064c0c11902027c1dc80c51d8a0a9c1938551005e03b40648e1304663b04196833b034a3aea064c0c11902002404f81931b823b1c0238ec308fa000c6bf81df024a20ec8c7851508f1031637880088183011c7618435008e01d419380031d86002411f83b901823b142a882a7005e03b4064819c8183000c6bf804b018a01e43d283271d8e151c25e865b186a1a2c6e080c11d7603dc38590a881ef320c76740c99d8e08c4abf814a813f011c761809f190210d40d5409f813e37040608ebb064e011c76180031afe032408f8e13012208c44288ec50356138c07b40c9813e37040608ebb01923adc19a81a585123b42064c09f1b82030475d8327008e3b0c00480031afe024c1448ed106763b0411b88511d8a032437b80f783263b2a064c0031afe07740f295f31a3d03061dc832d06520cbc7608eb71da2024c3d4409f81923b1c0238ec308fa000c6bf804b0012151c10d808d023a213c8b287d5106e027c64081a51a3e03dc75d832901823adc169831700a6438207bc04f1d8e0b3c74482651d6e38548d340c187720cbc76885550afd027e81487ab1011011e00480031afe03046e0809f109e40a43d580472d3e3202023c0c11b82002404f80471d8e0ee40d28d1f0a56401c2bb857906e615541024047801203046e0809f000635fc08e8ec70a8e086c04690b1004a03cc023409f8ba6027a060c0c1036e320407b8ece836f027c0c98ecb0fae03060608ecb036e384c04881ed0462128476380090a8e000c6bf83b900ca00f407c80790f4a20a441a91af064e03b42a88ec508fe55d4311851283db00240018d7f1b8207b4640803d01f201e43d28c35013d07b60db8ec71036347c2958843035506de0608ecb00123b1c0018d7f023e17e4a81834519021f8c85981931b82009c04f40c18c860022023cd1f1d7614ac80383730aed002676680471d8e00242a28ec50a7a3b240608ecb000635fc84f8ec30b4e06cc11c83c7054e263c01992231d9e2ebc13881868367000c11f81a0827b069c68f40c19d96427c33a8ec28013011c76580091d9a03041018ec28183011c7658675001304f476880c11d8208640238ecb1d9a3b1c04680031afe0ee40048c81007a03e4a4581ed0f4e1eac19683330f661fc475d8be3036608d468f86471c260c4c76481df08ce401c7614009827a3b440608ec1008e3b3411f80030772085400481f3066608245f14009808e3b2c7668ec7000635fc033800900d6370476282e91d92427c76185a70a2e06da174c06b1d8a3b2c0018d7f213e0a9c76192230b4e246210acecd008e08fc001810101e603fc7648d1f1d76023c8718209847206820f9cecd027a3b442ad80c11d8208640238ecb1d8e02340018d7f0772443c3e287bd0f6620543f581b31a3e023c02781f303ba077c05b8e1305fa08d407683430fa63aea0f9c2191d8e02343de87eb0f6e191c75d82891d9106ce10c80031afe07942e086db0f6e093c17e8ebb08a64afa09ec0c11d8208647668ec7011a000c6bf86d7067604f476181b31a3e010c07981e5041207b484f8ec500d611fc861881d03e61fac3db8eba83db01940f64209827a3b0c0238ecb1d9a080e84f87d71d8907b6851948a836704f476180471d963b341dc86471d92154c43c413d81823b0419d8219008e3b2c763808d000635fc24785a70082320409e8067001237040d38d1f036606dc28a85f72d8e24620dbcec708fa000c6bf804b093e207c41288350f9e14340a685f503ba077c9738e128367011c34341a78a36315209ec0471d9619d409e4189abb6443a09ecec7011a011c76580c11d82086419d80411902000c6bf85a7091e3b3409e810101e603fc7648d1f1d763b3c16789711d121a242e18910827b3b1c046821906760104640847d000635fc2d3804b0f82443c40e87cd104643143f5849f0a2a146c68f804f0bee33f40ee82fd0f6e442c75d8011234e458c75b404180ca13f407c90a300810306023823f0006069c0018d7f008e3b2c09e8ec30b4e3b3476383b901823b441e594ad1a3e024428d8c55023e384a060cecd04760ee4060855323161b5c368413d9d9a08ec1dc80c10aa6462c75b80471d963b1c84f8ec508fe3b3c01c84ef295a45c47688ebf19063aec85b86f9146503060238ecb0c8e3b22023cecd008e3b14060813d0c723b220bbcdc51f26203a09ec0c11d9a) (q (ReplayFast.packedGroup 6 0x392c1af81910002155c7668013190245bc76480fd1da214ec34580031afe00f4763808d1b82089402580471d760cbc88d404b844a004c64080fd1da20194763808d000635fc75b8097066a434c90c910f29f2208441b86e70c6615a428840478002155c7668dc1044a004c64080fd1da203a407580650012392c763808d000635fc02387a521a6429c8ae91890b1e3b041e084631096111c1108e12808f004c64080fd000638146bf40278002133c7678013190214140d540138002002472580131d92009c76580470906063c6e081ef0b6d011e0138ecb00263b2476380031afe3b0c025847d09ea145c2d3849f008e207a013c0090e81004e0048e4b033600048b780091c96211c00980031afe3b2c76185a71d8e11f402580010aa2002472583b91d9e55e401c84fb004e347c28d849f103e209485387cf2aee46ac7668e13045e4944a6e88070f1e0db44ba8536804f17dc00c8d6f175e09c43cc839f1b01004e0018d7f1d963b0c2d38ec708fa012c00080091c960ee40ee818f1b82456408e8515029a1f444138ecf09f6127a000c0091c9600040c78ec5190211940018d7f007a004c76395df1d89004e0048e4b000208ac76280271d96171c766801321fe3b22009cec5004e3b2c00080091c96063c64084f1000635fc01e822b0b8a172c763847f00d6023407e80790bba1e943d38829212256c4009818702361e4c031814e80273b140138ecb000200247258013031e32042788ec7000635fc01e80fd00f21e943d387b3106a151404f8ec308fe06040278d1f1c2a480a027c0091c9600041158ec51d8e000c6bf901f0a32384cadb8c56804f002472581910001004e0048e4b000206440138c8103ba3b1476585c71d9a004c0048e4b000208ac02790ff1a3e3b2402d809f1d85004e7628ecb0b8e3b340138c811d8a3b2c2788013000204dc0018d7f007a07740048e4b04563b1c762847f00d602340278d1f011e07c487f8e131d92047c07e809f00f23b0c3d284850f26098401b40139d9607740048e4b07722cf41878635002641fc0f88d1e80c719741c48724809f00247258001045643fc00940278012392c0c780019d8a00247258dc1004e00042e6819b1d95000601380011d8e3b1402795750012392c0cd863a809f3b1c23f854512bd009e6e08ec51d8e000c6bf8c81007a009c2d8804f2ae9009e64080011b823b142e98ecd08ca000c6bf803d1d8e3b1423f8545004e018c764409f9d8e18943d28047906a41aa013c009013e392a000c0031afe370408e8ec71d8a15140048e4b0a2a000476480271d86146c68f804712ae06c405ccecd013f08bc87f404f905e20cc81487af0186542a023c0031afe047476385450012392c02785f700e6066c0ee8e131d96087427185cd221605e43e440279b82000476485151d8a0ee40138d1f29ba3b3411280091c96011c640819b1d9617340018d7f1d8e542c3ee88330fae55d2023cec708f211943fd40279b82000476485150012392c61c9527040207fc0138047242615da023c19b01ea0b4a013d52703fe08048c28576800314540018d7f023a3b1c762847f00d60024725808d0772146428b8d1f1d86016c90191b900e607741008e13043a009c07e810319023aec0cd831306323b2c75b8e890b9a00041329164804f08740018d7f023a3b140048e4b1d8e009c3ea90b30fc20edc0dc83270bf23b34117880b0ab63b4419783351d760c4c75b4027843a157c0018d7f023a3b1c762854500d60024725808d2a16009c2e68ecd1d9608bc0cd8c81054a00f403c82e708c21e92004c009008e191476440478192027c0238ec300123b1c0018d7f027a02e468f80f30a3646c43da87b10c4642cc8d7884f09b102e6064809f008e002410d8ec7000635fc05c8ec501ee0edc06290b301f102e606080b90b42049406440c5813e000c6bf80471d86012c004821b1d8e03dc1db882d21a6031209ec0c101721684064809f1d8e011c761847d000635fc02580090a8e086c0a58d1f024a3b1407b83b7027a20b486988370a1a125c062c0792aea03146404125877230e4092414b88fa146c8d8946b0a1904961538489004200cc2a891590a5a052c3bc81f90249052e3bf857f0f1617ca09ec09f1d8e00242a3821b011a01ac07b910e818302e40648ec7008e3b0c23e8009000635fc70985f9068a1f8c3f490b3107a463c28a84972a0632040c98dc108f23c7205cc0031afe011c761804b00123b1c05c8e13023e077c2fc80c102990496b1d8df3016d02e6064809f1d8e011c761847d000635fc02580090a8e086c04683b9017215dc2bf85150aa23b1403580f70f8242cc411849f01f3255c0c986f1102d03de06480471d863b1c0048547000635fc07c8c8103263704767811d09ca06c205cc0471d863b1c0018d7f187202e411894471b8204740d38d1f0a5a03dc07c80ff19023aec8c2837303f2438207bc0031afe04740338515013e3b1c0238ec308fa00242a3821b011a42c488788370c66143205cc091013e011c7618ec70012151c10d808d01ee02e412481251902019433d87c0824b049468f86f50192027c76380090a8e086c04685f703264384ba58dc105fa0d9403390851d7502e607b8047017204f407f824d1d760dec4dd413d808e02e40648503138a027c7638ec308fa000c6bf804b0012) (ReplayFast.packedGroup 6 0x1e0a1ddc01914d10ee687281df20690e6e1cd92b907750e6e1cd885f07710eee1998b58877341a431586f5174637d4a00439b86664e3c5cf43338bc60cca1b6c1c50776033ca108ebd0d9d0d9610d854f23bd0d8622b90df06a209f4ac9831c86bf189c3c44345885a43cc22c835b03dd0d0e3ac82e318c50cd62628fb4866715bc9f543218efa336a063c485018d0c662098cfe86230e6ca92430f81ba31ba175c09f1315073601881cc85d353dc55b42e78ac20ef2170c02b0a0d0a9604985388347068c8b5428d8e7e2132139c6671595098634983cc846f55c4119c2dd1fb508c6214911e843b080410e81b4845f2d941ac8a2a843b087401f822f046206ac119827127c108ce0d58b650c563f845d182330f2237d41f197110c9908ce33080291aa24a1c4e6827d036e28aa118c1ab1aa208c414f968f185108c644f86610062007493b85f3190a5ac4745903d0f3108be10e83970e7a1d6c9b6877927763bbc3308d510f324eac06596b31c5a16cc09b8bb10c6a53c409d8d8f1ba60b2c1648e2b19423b7c788421d843a08aea5d819e84432cec95c8b64843b4dcc6a8827d21be2cdc59d421592ce2d92100c1b504022a0c107821514462ae210ac9a31aa219843cc827d0532123c4ff81b715b2027c9eb8adf25b22b6a107cd512976081602983c2840306d446182050402083c56c8663202252ec018801d13fe24b456483592eba115a107c1b50402083c4618d51053e0a44a9e94db0bb65d3c0d5420f836a145410086f51aa252ec3cc827d053e0e9c259911d20ae1c745d086d72eb1080e2098402840308046a889a304062b6437a827d05324d944ff966701361bf4104c5771a79081610086f515ce3544bb1827d053219844ff820513464a5c0db8adb27de2b62102cd5105220a7c57387450ece198410289b515bd081646196b116790806100907715cd08061008209040a268c28a81d513fe416491c4209840a217c8f38ae30e861b641464205a9762b244ff82932869080656c907715ce0804101c9a302ae2b6c00793f712dd0806a5d89ff1aa21984496827d15920d64898943482af051c0ab41ffa07649820f9c48f0d1106d60da81f303fe2d7c028878f14fe080c9258ae1070a0ea41008d80840707cc6f7420186f619a20f9c1f316be07fe0ff8a2515c107ce0288a7f03e62cd40da93c3121608045708eb904fa18c40b58bc683ff06d49b981fe8403492c0ff41f3836a07ccb6c970683e72f1c3a283e717a20fb20dac1f316be06d4570820124962f1a100c1b5166e2b820ffcb37178d06d653d81f316be014453f8385036a271c0ff9299175107fe0f98b5f163a2f1c54185f12b5606ac9c78bc2836b06d4b128b34836b07cc5af8b1d178e1e3439d8a83243a2e7432481ff036a2ea20ffc5dd035507ce0f98ae1085a2a0c493845708b20d6c00c81f703de29fa0f9c1ff072e07cc100824b138e49ac48f8bbb0352272a100ca8303e60e5c1ae8cf3144d07fe4908b3483e7108c2da41ef870a4bd491d8eb92086153c10d8c6483db4e8c32987de83ab0dbc87e82992b0d073e2c2897c837319849af86cc836f19cc9a841b38f1a47220d8c7790eee387a0d3c285270d06969439515033f44746a8418988522e5a0c0c18120c627aa0c0c6b90d7a27b20bcc5e11ac905560aa89e082ef24c41d3414fa7ca4b72060c0c1140d052e3c79046827b5e5c82b4125a5a630c426b40fd807e349207cc595217d03de4cf83ac80274db400940f580322a12065d5110d0903261398a5e81733bd475140a7941a10a450e409f813e02e466486150ef2029cbb986a0818b320c81140a78c2a02e41f48779014e5b8cbb982f90e0e2c7c81040b9895a02e2061c08d0a8a05da05cc0b9014f18541f496490da61b4421d81cf0e661bb4810974b0c12029c59840c1a1f22c5205cc61501725bf43bf86b107ee0fe430688030e5e16542cd80c101c614dc2ba92512c6a12dc02a80c28183185404f80b92dfa1dfc1fc860d100616742ca840f0d62438464480c10ef64944061c0c317c608e40dd85f3033d030eb518802818302e430a877f021215d4aa840b98c2a1ca4bab8609017243fc07140b98e521854304975721fe1ca4a51809f0c2a44b43bd409f8c2a104405c9773013e48fca8d863f06e60304192831d015a0bac5f1974b0e29030630a8411013e1dfc91f951b0c7e5dcc05c80c105d60c5c1b040c186e61cac208863f06425af405694ad0e21027e3ba861507d2027c05c80c3016a02cc060857b1219030e1b980b90ab615cc38940c18822200c39b966f2d6102e630a88d51341027e30a84112ee6038c70684c32e95025e206907c80fb006452d40798e9e18ac2c285dd257a41949f587830f0e086408085430676330c2ec406385c232a47ba84f31959017e4f084c51399013e30e841f016a083c191404b806a00841544047a94e032a01ec85f1749009e59b8d24802724ac1a6965680133ec4798400381ae0d0caf340018012392c0238ec90006000405c4003804e3b0c0098435190100060018d7f0026320401e807d1d8e151c00080271d8611f43d288350c4e1432000c0471d9200041dc805e808f3b1c0138ec30026320431287a50f4e20d428e8c410c4e3b32013c001090645bc26b8ec90aae3b3401386411d95009e0008483004e135c9f994950012)))) (q (q (ReplayFast.packedGroup 6 0x2260428ff10ed209c445e4085803202a404680bd036218c4743890f09761b64042890327f223fa042c0a9003202340d885f1010a022404393bd226502a662d8085815207d442e80bd10c6021442c81b126e6070a0fac0a90032216c04288591d7209f41428d5110f5070e184887e811b02a405e8089010e218c0e18894810b02140548089011a07d4300887483eb316c04280bd0112023430089028387368447e4085815202f4042886303ea243c0e18a6b11ae004447f41c3810a02f40fa81c3121d07d605e80a9010a218c0fa81b10e760224043878b1f66412c47e88fb205a241c6a882a31b422252042cc5b010907c61798cf308460eba042c0a9010a023404381f1134221a40fc8c5f10fd07e60548085134221a4a57887b03621cec04680870f1637cc813843683eb106c20881f518b607c20fac0bd04e507c605480bd0112022c43083f110c506c605e89150152316c44040a98152103c05481f111a607d4479926b084606c444780bd122a006445a8d9b027e057c2cc41f5815200648cc88b4836302a420780a9003222d421580a9003222d405e891505fa07c446980870116104c0e4839724d610242119195130e24ec02981b083e302a421980a903e2223c054919911e602f418d840e83e302a475c935d04fa06c66a88978815302f404680871a760c5c0fa834707fe07e417b82770152104c39d808d03f607c43bf85b903623ca472d84551e1507e60fa81f9011202340438e271a7607049614317811a022c77c41f983f207d213bc1f5082622ac4818cc911f6566463d890e83f3022404681c91c4d07d613b8317011202340438d3b1c4e07e40fa906104e509de18b875b01520234043808b067a108c1a38d3b1df207c43fe8e5b07ba115413b95131e150d1e044808d1c4d0cf6044808d1c4e0234045833d261a3be219ec08d1e510c5e0548089011a021c0458449062e0d1c44388b9085a38bc77f8d4703f207ec2dc88ef06b23c6419e96fe868f11bc18bc08911ae439c45e427391ae466444a40a98152021c0468d3a815302d420f8089011a02a43c595c52b3209cca5783170c0224e218bc317011a021c4559027128d0c5e044844684e7107c054959908cd02a613984670152448a139c0a9016a185c1f48273121e0224045831b08750c4e11d892e84e702d4044808b063609cc23284791c3a38c418b8313068e3abc14544798112022c2b583f111bd119605a84650ad610a446f44658112023471f43e9a886248a139c0890116235c65580191129070e63d88fa81530fa43c584650386071c05480af04e61b3436982f117c634aa237c08901160fc2232c46508cf022404588ab12060fc4473446587d21e2c05781c508c309cca5844479292472c4b2443b87e223ba1f4c1fb0e763ffa05ec0bd07d2103e4b5808d1fc625821f4c3e90ee617c44a38925259225521f4c7730be202240468c3d1fc6250205ec40f017a00643c6873b07d24d6c4528615086e21a4438942f10c910de30b861310d90fa620687730bb61e349ad8fb30c2a0fa49918c4512810fa644e889b114250bc44b40bd803202f41f488e30666236a1f4c0bd0f1a1cec8cc88a1114a004442d40bd817a23bc00c9199115d02f63c6873b114a114492581bb07d221f48f380bd0976137c39688c1086a24ac1bd857c886b02340438d5d1a450fa6a2e9002817b58ccb5d83e90179103e2078881086a332449e843718f6261a21bc1c90c2e02240468c370d6110d600c842b1169103e2078433803222d2207c089010e10cc4478da1129e07ac207977c88674c8c4a7808d010e51f44c38c5f127a02240458a6b195623ca215d19911e5103e247808d010e022c49d89790a4a12a449e43f38c6a30347b343ed80a655c21e7c6710ec234941e78d99082a323c1f643cf87e60f3c2078a010bce475a207cd250ce21d8420a840f07d9105617993bf22463af4368440f879e17bc9c68ff115d50fe600c8a6e87e7006483b82710d6e1b041fc840f1f9641a41f9440fa6ba2bda1fcd0770d821adca7b8fcb20d22a7a1fbc2f72e950fce9ae8b0487d341f423643d7a03259421e9c21d15090f364e8824b16d90f0e573923b16c90e6e8888324862b35643c842e59e123c9c22a8e588573437c5a24239a2e61012108c0d72225078642494950829077e26d84dd006a0c520e9c019153d049e35a86b91505049600c82e88237186c3268649047e176c10896c7012a220a020c78b24c90046315874f0dea049428a856b1f8a1b6436f86e123d21e1cb14864d0bc610dc1248c7b023615dc0ee83e70082026c0f08e410b2637dc6d18e07222e004409382e507e5010628a85271abe01042fb8cd8823714540ee83e7236636ac0ef863d0aae046c0f08527091e0104b5b8d550bee331208dc11b03a6164c71f931b1c75074e6f6931b1bc9046e2e68e071c76046c0e941df8a2a08d411c81df1b5e019c6618e0703d60044093809b21b9077e0ee81df03c226246b3962319e904961e582b907365ce43338fc50dae04921cdd38f0c56589495c839b0976483c03c8bf88737483c5c38ed316150ae61e5873b07360f0c37a81dd07ce18541e682b90e661cd439690031b564054b1885f12e010f3630a873b0cce5ce43ac8e8b0e6e1654b18857f2d562aea1e5d38f20d202fcb47869a878718ac3a783bd8526) (q (ReplayFast.packedGroup 6 0x72c81040c3ad4e030a1ebc46d05ca134433285a8818711b437a806b0002030c1eb8bb1181a13140ec800887af3cbc7308dd303863b9a061cd851b0635cc6c580c31b110d5e3c591f50f160b6400982da8643352c65886c91f1d0806a5d950883ab1044809970d0d4a097c2df84450809074e1008a5882d305a460994bb03a505a60ea8169166e02fa0b4c1d506422fc49b98c19035617a40b443219d5607520d6c1ad0dfd07be97a923b0a9e10b41c2845708b23ae482180ff043610da0eac1d516fe2c0c2168019153e115c22c80ff03dd074e0e983571832290c1908c132e061b0c0d543578642304c1ab8019153e290c14293731d722c0a1abc1d30642304c52180bf2b821b140d5432189e207545bf8a430642277400c8a9f06ae306404291951606108c2149319168e06ac2ed8397126a15bc606864886af006454f937320ba133c581432183aa2dfc00c8a9f27da30649b9863116064aac5f841d589fa1dcc3c685db00322a7c925832118264f640d591e717e21cbc1eb8c190ade07543288649047e30341ab89dd09be49b21abc41906ae5d24a51879c87af13f48f3872d0ee64f645f883211826006454f85db0d06123c9368a1f13b90c861eb89dd08320c8427e878d04b206ac23b86c306f630621ebc3d717e2006454f814709fa1dcc2ed964703550f5e9ec84fc8643006454f850314860c84b818c1286430c844ee8019153e13f43b985db23ce1cb41eb8bdb27ae1a0c9518bf087af13f419089dd27b22fc4b4081aa864313f43b985db0f1a257420c850718260d5c5ed83d718320dec1908eec8a0f006454f85032e06290a1ebc3d728ad140e27e878d08a2334460c823f09fa1dcc2ed94570c962f6c4d78c0c89fb02fc2788027182513c605f8019153e2cdc99d8b0289bf123c24d8497182658f45ed448b8916142226cc1030a820d9217dc74d0db21ad432a925305f61a6226bc413194d13465ad84d116ee15bca018b6e89a313445bc8fcb16ea1d34965876689a33f2c5ba874d09ae134486d82d489a300649b98acd09a209f45368a13050a35445b944d78c562dba268ceb914d9133e3968c6689872b8c4e48a8125562eaa25dcb0f09673ae455544ad88260724b3286172c59022e13e808a85730a6451f829104fa1cf401489d7057247cc86687992a6a123c35891ef0a522f5215cc0290572275a1a2d56f22e90ae65bc824b24ee0ae48a48bfc857309f400c8a99175e0d142b7856718122f5404f82b8868b2ebca018bf4810b02141a241ef810a07ba250c08522c9127e0428cc280f3021403c42e7810a0b9a249c08523bd11e6042880088df021488d4467810a3f42232c085210511560429098888f0214ac1443b810a51a221bc08518c900960428024886b02147034433810a48b2215c0852359106e042879e881f02143cb43f1810a1f1a1f4c0850f850f76042910e875f02143de4395810a1f021b2c0850f89005e042801686bb02146e3417d810a05f21a3c08521090cf60429086864f15dc2588df5122e3ce218bd41b15190c265238c1d0612305c1ac86610617354413e8673060d0c2660e8a47034e0a144f090df1692104c60e8a4706b2258c184861d06ba08fc18c8ccd019e335c36b87030ade06aa184ca47183a2f7c2b58309182e4fa436b86d9017e0064acb946715450c265ef8c1d148e08de2b593e91aa21b5c13e82368603572405f42a3852a3eda13bca7709323dc2139c9db017d080e24d904115fd07ee3a985a482a317a493a400b8c36002a090cd2706020c0c749407b8d460b1a03bc11322710196032820304ee09cc10d81e52d3e19143d387b323621454619804300ee1e841a981fb1e2a01ec2a88f6b09e63d32032c06503ca30cc10d804300ee5a7c3d287a721221ecc8d886450406151c99a8151024214ec13b82730a2a07ec03d8f148243021407981e500860c141a98121074e46bc0a183890a3e124c3c94277810a086c0f280f31866010c03b827706a618bc88d4121829a054409083a684ef086c0f286451866010c03b845305fa07ec10192bf1e2613cc27f8f0922de3c1a139c08504360794b4f804300ee434c032854f06ca09dc3d0420384360794619804300ee09cc10142778676115a101c085043603cc021911b0c5206aa0fdc21b03ca03cc619804300ee07ec101827386a610bc22b41fbad3e1e9c3d991b103ca30cc10d804300ee114c17e80950c4208fc0fd832706a6394422b8273067603647af86eb070107eeb4f87a500ca03cc0fd427380ea5c848948c628407019476c87a503f746bc7a741f99916332c34a8ce283873d9c3488f4883630e0c10140bda532168c94b40a9a5321c8c954408d827e013a043c6d72b2d02160428b37010e021483488c6810f0214bb38086811333ac36640878112021c05e808d01520212043c087010a022405e802712e502f604380bd010a41dc00c88af010a09c46a8934d11a102f6044808523e64334a5d8d51036209c405e4087810a070c37a87650d8e2c74044808503862f4469287650d8e006404381f5a6760872043c087114d070e3a28084810f354413e8299010e22120d8d077010902f63cc866123b628441ca9007086a12ea054cd25036a23343a580a90d7e476c25d40a98eca0212046cb370109022e138876e810f021c045830a8113021404485e511fd) (ReplayFast.packedGroup 6 0x2a0c0fa82151112049c117c6d90e9a1e1437f8783044e24743808337088d085610a800b044206d410e84cf23cd08860938c50842b002c3b985db0f1a1a2c007937323ce0dec0da8da50e5e1c5c32a82850106157c33e94e10c92123ca168bb083eb002c50781f5036a00645348c51050a049c9b9972a83eb0eec33881f4817b195436c874d0d2e152c92240b981723a9a027d08b0cce37a2005c04f036a002c05e83ce840b189cb3c41bd86ce356a0d8c163165903d620984050806365c0e083f6817b2cdc005404f80162cdc02740af8cc21a0c342873d052243348f985290d6254d2027c00b003219c40e9874b0ece19c40e9933b0971002e07a80bd00162d945418937009e2734057841f023e2b9c7c481bc823f07dc04240af817a002c541811f036a28ac1178285015d047e02789cd00162d940d8841f023e06f659d8be506c106c6515800b017a2a0c1179161015f02f4541804f139a002c5b290df232a0c1c59d842305ba06c41d3404f809e002c10a404f967602bc515804f15ce002c5b2814591da414a08fc04f074606f2057c00b16ca02f454181a7009e0e8c1e9404f817a002c5418b65009e08bc879404f85e61d440058b65017a2a0c0fb92f3017e1b5cae4400b801628ac0288a85015e2cec0278204815f0144542811f036a02bc028828a823f014454280bd1506002c515970326ba353c9578ae68017002c4e680bd150606ac53d874f00222cec9c782730f05002e02781b500162cec05e8a8300a22a1401f8ae7023e4d74515411f871e09f47b79253017d013e028811f1509002e0288a850016013c08fc107015f4cec573404f840a28aa005c051150a0e1c05e8419126e0dbc1d490df027e09f402792b5063a2e8c6fa8095015e0bc46a88527091e002c48b40bd823e0884ac8822116ca047c1cb82e1139a116c5158b6505c2273405e8bc10442006454283c11266189c1e9814184960a14829864d075a0e9c218842f028a0504390871d0712117433e878305ce119a170c0bd1782088400c8a85023e0e5c20982e1145600a431381b5050a0e9c391871d0bfe0c8682493dc85c3088408f8937197908b6b9793dc84432b9c11080bd17821d4431397610f05088605e8bc10c4e0f0a08fc11f145602f417089cd045a0882170cb3b1782483c0d5422197ca2d9459d8019150a047c515846b12ce273208fc019150a2cec08f82058a1606d208fc11f078200640dec67107a5047e59d80bd17821d2457340bd81ea02f451585f5126e0e8c11081dd0c2e0b840da828506420f9c04f841303922e841008205023e16547be8118823f06d44998baf122e12c433e93431c22196432b811f029206f4850841a864302f451582e1036a0a14b9642e1805208861708ae726760882170c2210ce20e8c145c3c107a508864e680bd145606d49ba9737175d02f607a8221017a273459d838725322ebc4b3947d16c9088620f80bd16760e1c86f827d06e60c7414582dd260e2d943c7807e817b104411082f3017a2d943c7837704cf40cc9a040bda95e06d4229831b139a02f45d795cd0b2a184caa642218356027c1108019150a2cec1bc8b65045b1e3c1bb86688443273404f8b3b00322a141c38221253251f45d7417d844a174c0be4205ac5a0aa2100c39d2dbd07e66b682a8802f1fdc00b41978bbe4e520b3cb53050a299a090cd270242059c697417f9dc214da03fc07f0cd104a63728024801f06ec0074063876607e202cc5c71bf500ae0f481690027122c76b400f8f16003c015876d0026479414f837d2776016482b8ae920410166100802b801e00ac9dd836b26e621f416382d680571e2c167812880271e2c43e80d50026003c3b6872d0d0a0b3c7a494bb001e0dec5d8878b0eda1cb41a192bf0d99004e9dd800f06d64dcc43e82c70f16405c0099505001e0dec9b9878b202e004c061876d06fa52ec39e802b2a1255b4b7e92668057003c1bd93730f16405c00980c30eda1cbc16793bb06d621f4163837d29761d8439e86710dea0164031802b032e0fd490e825f2c56072c80840c3845a523a031c73d011e099c8394059801e52ec3c5876d059e405c00993bb06d64dcc43e82c706fa0dec00c867100b2081412f8191045a0d0c78081d280b34afc1f69066802717c4007837b26e6004c224836b12a600643c5876d0e5a1d0c342868304fa0b3c0ce8059013e00649b9842310fa19c40318eb903a6030c262976e818730343c34063a82e1e1a02cc68529760814b41402b897a00aa009c78b0eda18c40098059238e404202cc0192776003c1bd9373097a1e2c3b6872d01961a14167863100261cbc1b5887d058e0df4a5d87610ce21bd405d805902fe06740b994bd0057030c03192bf16ce122c606802a82ff45fc0c38611288e018c061cbb106410166007837d0f161db439680cb297602ec00c93bb06f64dcc25e86830d0a0b3c318801306d621f416383f5040a5a0c0ce917f030e55b4a23805909862ec40e1800080b312f4683894d117d00ae65884f31f1d004e3c5876d0e5a1a0c81e802b001e0dac3c5876d0e5a1a1416780132e960162009c17f047a04b40ce400fa9761e2c388871700324dcc72685db06ae04440cc94e1001e1db40cd81930cc621f4153889f0e5e1cc439690110d0a1a0c1708013091e401c294846d247e18241eb80c30842))) (q (ReplayFast.packedGroup 6 0x644cb80af137e047c4f34145872e2cdc0a289e90eb60b842118145015e26fc12e8157232a26320abc1f7088a110c21180af10ee0e5c84a894b0ff20074019816f253e27920a2c1f704ba02bc59b839702ae05145c58905142e0abc2118443088a42544a587f9003a00cc0b7929f170d051659b825d02ae0514a5782f0855f0e5c91592e7055d0bc6527888b05e2108c94f8fa914950bc63ad839705c34db43bc86ef07bd05161258145149e29243ad845908464d5480d8a4b05561d3435a8bc4855f1d6c1ef4157815e00640ab93ed14e1055e05782e1055e055a170d3ed1715055e75593ed015e2e140ab84d0855f5c0c145c6c3001509760578b8913ce092ca298c0f0477501400540af851608ec3a28bd1015d08ee11d8019155627a41578b5105c2309c3c7841721ea108c9778bfd229a0b748be825c85c3004460842af84765774057423b815e08ec6139591015e2d441578a4f056700642858aaa8477293c00c8aab015e08ec157c107184508ee142925321be02fc9578b50815f0064145823b15562c3c1578c23279e08ec1458c11161e1d4405789e92a024e3c0088783017e276c5a842af851608ec1578be100322aac58789e91fc22ff40a3838522c20eaa157c23b05160aba11dc245015d05ae363800a815f0a2c057816b184e0e7c610416b815e05ac1cf907723b608ec60f416b815e0acc1458c2308a20a2c9e840af851605ac61380af05162f84157c00b1fda30420b5c2b305c205ac13e94bb1d72269c50282af15d90b9e99d8b0c85c302bc5868799095247045fd40afa97602ba159c019051629745558019261e2a6a157c00b0ace0d12145c00b00324f641458a9b055e0ccc55442af9526003c95b8aa48517002c14582af05660b840078c0f2562279a170c00b05160abc60592b113c50ace005828b055e217c9648fab02d10abe9ec8bf717da003c159428ba7b2002c1458bed055e0ace1998bfa855f217c5fc86b918a2114451d428b8016126c9a2904113b109ce1c18ac124562812134cc0b001e303a126c7851f8a07620fac3c1073e07d447c4245a0e2002a0fac74b0eca09140fa842d07820e7c99f8fcb182507d68798ff1085a07d41e0839f003210b43b082e9070a514460a4245a3ae08ee35f800a845f1af436380be8443015461884b6843b13d40054215869e0c4a0fbc73b0e7e49dc39d873f0be630fa0fac6f90895074e282800a839f0d3485441b58476113a0d5cf1f0d9905068ff86ce817b13cc00540a989fe002a020c2890d99006e24e848c8017010400d8eab0015006e0d580a90082002c05e8141174e189c42f801914f20f0400d800b09a206d454182c1131e00042ed92c523d2192c32489c5173209341228565098e10bc1ae41b5a6de002a0a0c1cf008102f605e80a9008200640a081cf14f105060da800b039e24645108ba7050a189c86f924b165e0e9c26883970e461c740a085ff27ba27140d488e4839f0f040e741ab80820f0400d81d2824710a41b040bd803602f4020801915020f04338821c817b010433880190782002c7d4821d113102a600d80bd0152048c5d58b6104964cc40d541238016010405e80a90246010400c8a6920a6108c9aa85ea815302f400c800b0ee6176c00d885f150202a45d540bd8036002c39d80bd0f1a217c45289c8817b01041e0801b017a074e5d581cf80f206aa05ec041001602f4091c3c100364db4160898f0eee00042d68269056642743d285db0082002c9b98a83035618ac3a793eb03265604bd18ca2817b0104005801900362a044ca885f05825474a5180190bd616d2020c00b0082217c02080bd035618ac56487511c8e1e0a05ecadd0082002c74381ab00f22b6a020c01b15c601045b0801903de2a02020c01b15c609cc005878d0036014454081ab0ea22eac02092b113910106005801b0e76229420c81b3190e2ef200dc01b1506002c39d81230ee61e3402885db008202f40e788a5125a29f418b93ca839f01445308995002206aa05ec01b15061b643a680bd25c24efa091c04100362a0c36c874d017a006453481f70f0a29642118f410bd5010600d8041024e2a0c36c874d017a0bf4929966b0f0a1e0c1418227123a1c040348337045e136408f908f055d010605e94bb0369006e0e7800b0f161d3405e801908a201041b982d526e60a5c36b86eb0dda048c005873b1be6104417996af076a006c296810b22b24a04a4b41cf80161d3405e845105aa4dccae686d702470f943c240bd8016073c05e800f15061d3436c92f320f2555c2118661113e19c4005873b00324eec10e81d31aa21e64530875b072e367471640bd836a085444481f5039e002c01289ff26e62a0c09380bd0db21c0494f967506b60bec218908f06c900963a68655055a4bd48dd842d218248ec22c90f302461b9437185cf004908560da81f5001608843c582150dae1c441a88efd05ba1b4210ac74d14f61e0a0fac1cf003227dc0fa8a83024e158a0fac01908a6002c3c5937325a2296483c86d7275e1c420e7c1f500a208541458a79039e06d4028800b0e9a1dcc2ed878d249629640d585851cfa0e34530840d1889073e0fa8051042a002c1458a790ee6176c8f3872d0d06073c0d5428b83ea09ce9ec800a842b002c0fa87730bb61e340d58273036a414410a42738016003c9c78a82842b) (q (ReplayFast.packedGroup 6 0x7dc39c419f9ef2565a07ec66101f9065e7908551281105beb9c9128828b18540134097a19a1e3c8f9837b0aaa3884a709731012e3dfa07cd10101970bfc98340af81d60a72045d6c52cf9021e01380872776022c07c87770cc2032c51784c91219022e3bb86610196354444f866320ae1b4c1a4826f2d6200dc4019003039a07442ad8be32ef22864b2f4087804e557c3bc80870cc2032c6a8889f0cc60e4c9dd88b12d620baa043c777113e03e482b86090c1e08d46d5973c804f009c0438b7b033e1344964800a804f009c057841901164f640d9924f17d9022e0a280270f1a02bc20c808b0016096423b835102de217c5d28169181e1af4b28416f828a50bc0054145828a009c49680ae82af274c0054145828a022c5768b3f2c522f5a0a2c1f7015e009c3c6921d08322f5c92781b28117009c925808716f6009c3ad905d17120ccc00540878032021c54d808b26fe2972045c08b003205140438a5d004e4dcc55481570dae1b64acb8aa682af021c0a28a5d004e4dcc554944d00150516043801902dd021e04380250289021e013815726e6055c04381450016009c7558bfb256e303a043c1450516055c0a2819f032e0d64af2827d0016080c11586790e3e4e6c5fc808723d908ae057848f0932126c5e7909b1475080e36c91ec833f009c86c80ae832f051422e84570e0a1c04080842f08621e0436c86df06ba0004af2828708de18d478882cd1941055e0a2802702ae2c34318800b04062bd20abc02702ae2c2c743819682af49143158afe828b02bc0cf8163004e4f6c98985f1011608ac57f8157028a232c00784a906fe002c2b78577161652542f183348457067c013811f1d7248ec13e931522be514a0cfc19f023e009c0cf937f04d1067e045819795ea01e457f416b8d7a002a0abc08b161104f6214846a8117009c09e808b26e63082045c13d0116009c00794bb149904f6045816b2976002c1998a408117022c09e815702d7002c2b794031815055e00581f706b2009c3ad80af02ae00e435e8457084610a47d48b4d072e247c80d87991aa207148f8415786b20bf401384531e262dc47d489511ed61b641f9413d811630849dd822b03ee30844b480270eb602bc1cb86610f32032c7708269249e5322045d373004f02bc0458197004e04f40148157170a5d9c5844157832e0f3c09ecb37032d022e0cb8b37032e04f40458c210e8e04f40138b0d171200640f78aa8827b0acc0cb827101161b045848019154a009c08f8b84811700640138197027a29c46a8808b02ad04f60cb813d045e2cdc586413d803204f499d8aa8827b10b4a5d8019267646544fc40fd8da604f417a919a804f067c07e80271696065c15982712bb1009e013819681fb05ac0cf8197015e03f460f82b30d76287c610416b832e41dc0cb819f255e34948ed816b1841067e0cb80af0032067c01482451551067e0cf822f845e0ace83b8196845f05ac0cb419f815e00a408382e6832f0acc005822f033e308c61386c3032e07b45f0422f832e2f840cf8c23093209f4057822f083e0dcc19280950ace149a159c2b3161e006425942b380322aac86f8b51045e25b47c480ae845f0064555819717c2067c6118a4f050a0e9c390867d03f71264005419fa97607ec0cf81fb184e065c5f0800b0ad20acc05f822f2cd50ace00c8aab032e25b492c829104fa0a7c3cc83d91d722c3a0fdc029015d065e0578197184e07ec0148c2283f707dc0cb8c27015e18743ed81fb16a22e2c21480af0566293c21f8300856707ec1598b5083f7065c61380af0052308cb8c8a4f00322aac14281fb17fa0a961d387232736002a0fdc0af032e309c4b6802918465c64527801915560a1425d839701ea1114221974b1af24f1408c82a50cde028436780bf0dae30440fd800a85e3104c1cb966108065dd448f419785e2308c3cc82f1184612a45fe848f0016065c60842f1851602bc17882fb016a293c24789590603006455542fb85f6231405742fb8abe1bfcaca86d705f50bc617886d70db20bee34d80be85e302bcb3b86fe85c31b5c36c8300855f1b0c0f642738ad2002a12ec5df001506b624d800a82af4cec56841459612003c58640af803202bc0a2899704960abc0d64145815e051412e800f04e64dcc0ab8b0884e7051412e9373015e09cc01289a684e70974057814504e6051c1704025804a07ba170d0530c624c9a139c0af2376092c94281a925ba414c81a83a927ca108c13940af84ba051431880af09a202bc4df801914e2051c7588b7a855f09749b9814484bb02bc12e8b8b015e002c2f78ff1166e2b4212ec099001627a41259407182106b674e8a5c813302640054145828a06b45a780af17124a544f341ad815e05140d68b25137e00445bd41f58ade178c32841ad828a06b44d98429015e253431a8f2f00161aac89e856f248506b60d693ed04964a4c50594bb169506b6125817788b2002c2b786c3035905be9bf8a9a82af4c5491d414582ae05140b780af003205dc9a58a7082ef02bc1c2934b17124a642688e87170e4e3c5bd414582ae051400c8a5d015e2b44586824b20a64fb42118a0519e611741c1835102ed05be057801902ae05140fa8b0d184e05bca7b41f5815e00640fa8a71171605bc56841f5a6962c3c9f6839f140a52bc584416fa67607d20abc145134e) (ReplayFast.packedGroup 6 0x3ef22b9c6a7001507860f0800a8ae33bac77285f91c3515a61c3838507c9159e04f84c72cfe130a2b2c499050a126a0c2d34f030915862b3800a83e30bcc21180a1017e1d343c286d71b2a1cd40f841eb88460e5c204845703520f3c28281ea8aa752ec04c454389a2414c1ce425f822a00a412f453da806002a0e3c1c7004d14e687884c28a6f4ae425d4261883e098425d812309850986130852f804a4ae41f242ad8916125c9bf84ac84c34ae4222414f8496053a065c42d0ea20ab40f7838504c21e1204cc09901950b8604c82e084f7026413d42b981320ae20b3c09902cd149604c94fa8613026418440c9813203221e6c0990799062604c818881830264060415581320552053c099014d147e04c8b6280bf026402f41598132056205fc099017d147604c94888a3702649504519813257a20c1c0990305145e04c8df48a27026494e4511813249ea286c0992d21142604c939e8a0f0264b0045058132346a281c0991e1d13fe04c94f289fb02649d344f581324e0a279c099116d13c604c88b289bf02644c244d98132244a267c09917e9132604c8c1c898f026458344c381322d2225dc099154512e604c8b2a896f02645cb44b381322f52256c09915e1126e04c8a3689330264547449781322f7a245c09916d9119e04c8bea88bf02644e8445b813227d2227c0991325112e04c8a74888b026453344438132297a21bc0991531109e04c8ad68843026457e441b813228fa1ffc09914a90fe604c8a1c87ef026444843f381322d021f6c09914190f9e04c8b5687cb026456343d981322d121ebc099140d0f4e04c8b1a879f02644e043c3813226da1ddc099148d0ed604c89fc876702644ce43b1813227821cfc09913590e7604c89d6872702646044391a7f6413a1c7c6b9001507d60fa800a82c7058c08d438d87fe4c321c4ce331f1e17e47c0437fa256009a1bcc595004d0dde1cb81b281ef09f407b43759356009a07bceb921be03da1b3c75f03650d5e333961301ae039c17b8e3485db199cb0980d701ce0bb471a4347a232009a1a2c535197614c21a1cfcb09b50cd637585730ab90cce30480268637348401342fb86aa109a0dfc32f068d04ae24b800a819706fc5a98c170196009c095920f13dd04ae60b80cb004e0bec601812b172210640b1861b0722002a17dc1bf16a61d2403c40cb85f606fc5a98c17019627bc0088c2d02562e4430a81cd082e0c6c58a90f108463f1436b86cd0da21ff49ac431b837e58a45a941bf982e04ac5c881bf0b0a163460180270e4e0bea0dfc12b172200fc58a8c170e9e18ac3c186d700322ac4b87875682570ccc0df834508a63464095864d0636157c22e8351182e4e2c7e2431b837e0cd4528831b185a047c8ca8b1508460e5c9b58d19248a02fa19ac31b06860cd21a2c1bf182e34643a783570f0d0cd660b874f037e34643c3431b837e009c229833516a50bee5f38c1705433fb400541bf85420f9c22980cb13de25dc09582fb086210bc60b8019156218ac3a785f5257a19343c185db08be150c22e91330716040c09f83e9037e4a1217dc0cb20a627ba150cb53019627bc00c89671561032e60b80cb17220d5c87840cb8032032a0e6c78f0399032e17d831b162a032c7b08ab119922d4c4bd8d49054232bc369827505ba3a2c6fe914c8637032c66483b116a5032e17d84190c2e25ec0658b5303922e8410082591a2a58bc01b42fb8636006417d431b80a20c6c12c8fc7027e0d1218dc1c904b25cfa17dcab105f60d9c18d8b5286cf096430b836f08da108c87281a90c1d0bee5f382fb185a15ac2ca8c1708be4faa17dc1dd0f1e0bea065c0cb162a58a460b43279fce437a065ca5107ce45ec558838721be0c9c5c88ad30196115a193d17b17ce2ac481a813f143e30b42b5832719fa57442ed93eb182d0c9e50f861f064d0d5e229842315a610b458a839724d60d5c48f43658c4e51649ee4357a896009a1a2cab1206a2d4a18dc97b0392185c179831b2c0e0dd44ad91728687108c2168f4116290cd65c88429263e305a17dd69105f50cce00c8ab084e33cf479b85f91c4503360668ea884cf27ec0a38a3c849b31b42fc8cb88303331c00541518302002a04fc27102a22e049b98acf0ea20064537826706662df49ae8a1505aa1b5c1268783013e4ff2133c27102a22e043c58335142a3f2c0b4937306e60b5456786d70eaa09343c1841105e6099c9fe433584e205445c0833526e62b3a19ac33316fa00649ae8a6e82a3002c2b7833316fa1b0c138815109a23a1cb35816886670fe419a89bd04e2003c5c091610666002c7d5929702d24fbc268433584e20ccc005800f17020cd4664856f27fa3eac32481690bb6263a19ac33507f10cce00c8a6f066626f46a8827d0686198451183ad164604fc1d3871d095a0fbc0134343a95e437c591433594462c8a199cd5104fa00645378271252e134475c8eab159d09c604c8b82811b437c81a827d011907de5c1801914de41dc138933b159d05fe0fb817e864b07dc7ff431383ee35f2180c1f72df10bee0fb923285eb07dcb1c42eb83ee4682161c1f705850b9e0fb869c856707dc4a1429d83ee5312137c1f72b4d09ae0fb95b284d307dc8da424583ee400211ac1f70f5908be0fb826a825f07dc097422b83ee51b2101c1f7243907360fb877e8367))))) (q (q (q (ReplayFast.packedGroup 6 0x104c06d80d1289e161c2e182050e66194c06785dd229e0c4426341c986ca0344209841b26d20e0c38e8c87080904c6101810506ca03440d481310f2200a404c81c908364da431394788393472c0684181850a0a92098c22b035203442e880d10c4e00fc09884210ea216cc3c141058032034421b8105030218741018791031750a406e40d1839203420c0c0190c4e0414174849923d2006492f4105803210dc08281318352472c0e441058052026400c843701a2161c0828499003210dc92f886e820b0064313843724be59e206ed35706ca104c10080dd01b20964b1791f7020a5ce406d875f063202260678037060212140444105ae7202fc06d8735281e022424784a50b96476404c40dd81a20a3c17b841301b6094c105962f041a080406880dd02160424082818b04722ce4098859b090a12242f9818084730bdc8de83fb082658bc06d83190602033cb2f86cd0d460b620c5c41301b60bdc129820d041658bc06e8413041a042423640dd86ca036c17b825301a203b405d823922e6503c11e84470afe062c687818d094a3fec31392771f763f342768cdc81b7215c01140d18942096c06880db01ba037c497858e84b7128412d858f0b02156cb5142f788260bdc20484070e6a442212dc4a109e6104c100825b2c5e5324a07803708120dfc6d58ae484b744942c7425384a6096a279c4f30b0108de1eb823707a50c2618484ba846f109c11b84ac8bbf186c0e483790b010bbe0d49105039105fe30e80b505de5824209973f1ac210040bf94c88bab05fcb42436586ca0724891436586ca448a2e8c627232e0e4a1b2d3bf0352108c1b241a383463d3a2c7c1c90942166225ac66709925a3c36644af81d2036406f908a895306b404c42b189ee13946c68e031b1109ce0d6903e84bf0ba4139849883d333846468c7483473d6c2fc8e2881fb0ac40f485772d5603f412f95b7006204b42f881a284bf07a4b5596db21fe097a07ec2b101fa1d6425585770be21daa251d30307a50ac625181e90afe15dc25582b101320a2c07e855f22de1324bbb85b1095236ac12f44a98bf61322251c0fd0aaa1a6a1e4c37904bf118c19941e99f9603f2083c3b522ea0eca07ec1e904be172c25482b12976172c01c848f020e03f404b83f8820f172c2458097820e025a07ec029017e1d342af9175079e1e3c866837b1aa21b5c1e480fd0b1e1e121b3c27d2569097e22981e9017e40242e584a90562511c014825f06ce0f3424b84c51cb10d9e0f485cb056200a4a5d8367017e123c0b5855f0a7a0ec48ba850886cf0d9c21681e9017e5a341bc4367878207a401c85cb095e129c15893bb2976198490d940f06cd07a631893d90aee1864b5582b1096a0f0425190090ba217342f890ff2ce207a42e745d189460ac42e8842d096917465c9838f171d173e0b4838f18291736a4f82950afd12d625184b50c623aac158838f162512d62518eab0c622c5a251c28b0be2128c37a816b0aee12a498c8b1089471bd42bb84a9094612ac2f8828b02d600645568773171a1d4421691bb027e12d49ee83788b9702fc1c780988b9313b47ae45c7803217140fd86788b8b1264b81849a8b870fbc3a68fcb017d170631585b1258916d681f843689830ecc12585b50b824a1409f8c53012a13043139149239617fc2ed8cb3086d13060a283330a6a130473d45c18766038c1da93b9093116fe0a285988b73476405f45b58766092c0d485b5063616de25d925f257916d61d984bb0b624b8a260c37924bd002e260800a89c3138400544eb89d6002a274c4e90015139e273800a89db13b400544f989f2002a280c501001513be277800a8923124400544f789ee002a272c4e5001515be2b7800a89c7138c00544fb89f6002a262c4c5001516c62f1800a8b3f17a4005459b8bea167a0ebc5f503ad009e30580268b33183401345818c1e009a2bec611004d07460e880268393072401344f38b36009a250c617004d118e3098026883b1074a73417d8a9605f20d8c61b03610f2685d9768861f03cc1e44239881a08e2001c0e700050ae63368dd8842b156c10a409d801e0ae2022c0450139030e23180c280f70d3403d40d781ae0c3a223c5972e3d0abe03384a080070374001428d882216fa0f6d61319ad038e07182e903da1b5c14681f116650a3607182e908a216c20f6c5b501c60ba422885990895038ea5d857d013213cc15784470cce002c36181ed093218542d989a129821bfc222855f23ba160407183450886016c1464447a976026417e84f1017e353c3a686550db259ac34c924520f2111c38042afa976026415785b329aa157c14586fe855f52ec04c8499055e002a2dac74f09751696acb80be8afb16d42be85a48b3316643c245b58dae16922d9c6d70afb1b642be4447866e089c2cc84468b6311142d6c5370895169601393f9097516562ca862b097516561749245017e199c2d280270b2a3a2a2d3c00b0d864f5c04c45a58b4a002a2d1c5a3017e4e3c25d45a38b461a6a2d2c56f2c7e12ea2d1c6d70b3b3f1425d4599884610a497a84451e82110a0adc00b02b61b0c04c4591a3761262119c285286a1b5c11995c88b1f108c91a457d8d3602fa2bdc123078515d6227824b07f1016602c857b0aea37aa2bdc68d18d1016602c8deb0b923efa2bcd0ff005515d62ea85c90d1e) (ReplayFast.packedGroup 6 0x120c26d806580ca14d402d8fa91ff501963dc9259096100ee9b6878b0eee4c642ed8eab24965aac2bb90ff0a2a03bc0c28c991e9202a479a852b1a723d0c01d854700ca03ac06c85551e9a065c78486f9065e03c41b18227043611620cbc38105fa11d2078c32f0f4101962bb80a91e6a3d0c2a3852b1a7203c401d851525ca3d9472c8f09043611bc032847506a616bc2684185832e15da077d36d0f1615dc28a96ab21fe00e498c84e5017a325c650852b189a326c077818502d2189c2e98c5718ba20f40c681910f7631648d88c76830b1a343488ca5039e0002077cc9b19421d6c333868b08fe152c03584bd0aee1454b5586af0d520aac162855521c655642bf8c9318ee03bc287821b107220dc1ee882d065a134c1f58c94826704cc05e84eb193904ce2e48ca28167562c03940ad80f20ec2052c56127d501ce02b81f1277d015e02b96af082a587c03994b10592558a039c0572c3e10541cb909502660a5c2304057882a0bcc2088f4106ca025402b909700e602cc05281852eca0d440f5407386ca105402b8397212a0bcc23081330da6558c03980ad03ee07540ce41f7859a0b2c47b40738bee01cc0ce4057872e4254179893f025a015c74c41838746060c2c841cd8dae41d49c241c9881a07340a28751045903261d180c9073e10840e484ad039a05142c384f50b5507261eb96cb117507061cf811f079d060e259814708bd060679284e71e4d05b62b783d282b715bc1ff413183f64762091ce431fa617e47e441198032110c91d844a820b112c1529461098103d604c851d09460ba206dcccf0bf2336206bc0db07fe035c04c828521be0f9c00d851101ea58cc9b28e4881eb0ffc23380f508b5035e08280d708b504161ff81dd1c1e119c07ac09b0209036e23383ff01b6116c04d80f51c1e041628b820881eb0ffc04c80f507ce00fc12d40f587fe0376285809881b7036c06b809881b7008c1f3850b07fd035e0118a2307cd03461e183d92562130a065c3c3028e0f62055c0d10942186c065802301ae02ac0c185fc8157128406580d701a202ac21485fd0bba027a06bc61b0196008c1ec84d1085202aa068c0190046187424c83f30916437c1c3877d260e440409182ff093502ae3c380ab2941033e04f84c9232a0eea065c627094102ae7238788804702c405580d100460724a1481308157006c33080b10156034406584270ea20fba065c0d10046072405880ab0b0e033c1e980cb0249033e00d866100a60d6418540b18052006a055c0d1072e104c05584050846014c00d93570162465498f84c881634c7c0fb40ab803206a4068802303920d9400d8029007e08f431991968047006c8b080190046186c00d820f01ba06a4068862725f20bbc25d402387c6006c107879080370d9420980990156006c0688019004602c40b694550c4e05b430d85ff035258bca1e823f27a65b1a058c16d0132159431385610235008e06880530132008c106867d050a0412011c1c9003202ac04c81810a31006e068801b0046521c33383ee8047006c068862726aa565c21188f4803702fc00d80990826006401180d1006e02c40e485870e9a39f48e58383064100de01880350cde00da058c09900a6006c01181190cda02c47f7948081631e6c2ce40ab819e006c101879101a20a3c0ad906f066a006c101879101b6104c058801f0cde080417c81c106da4edcaa180ab036102c60ad82b90036080c3c880db08263ab408c87330e6e02c407a80d70361056e00d82031f961e4200dc01b0c3a08ac06880dd0c4e06a48cb81c905ee056c25a85ca85ef006c17b836507460c047b08d4c8603034402982f70c4e026414782851d69006e00d8365007e0c0425684c707a615ac9f594ed2971006e04c805305ee0a1401f890b290e03440e484fd061212b4a5c801a86130e147e58e7d017d0c0604c805326ba0bde17b830106ca00fca76430185ee026400c925f097614642da42f78456033c028c0510b290a96221842d0895096e9ae83d284a71b6405f4037a79a00da023c2e9017e011c2b1423d8612027a0f6c0190895071600c84ba8317354404c4163825640fa029c1632906014a0b1c1c506ca03440b1841b00a6141c30e818a838b03449e583651472058e1b28053007e53b41b2805312160ffc30d803f07ae0fdc20980d101ba189c0e2875127c61e0c05f86d70cce0d5cb9c81ed04a6337a029c0530f22034437a81631f960e5c1e0862706ca104c05f968d084610140d490550a11058e1b28029013208f41fc405386ca0fe4068862700a648ec1eb405386ca014c36b8fc50775014e1b2820300a6157c387850680a70e5c10183e303920d9424d83f907ee1b4482b86cd05f202640b1866d0302014c20e83b482c70d9404c8163047b0f5c012823980320ed20b1c4130472177c313816284730d9404c83ff08361274aca80bf0eba199c1bb8583147216a20c0c3650b4203442c38181093628e4437420d8ca61c641f74205893a23aa0e4c1c9041a02fa0e4c1c907261d3410241c986ca106c00c843701a200a404c8627039251ec9b4420d8cce034431384130d9a1b5c3c187891aee1d4421181a924d21082102c0d10c4e3f62098c0dd01a200fc12c8ee30846189c1af8e4720d9033e30e8131019e08ac06e40cf84061e440148099026204140e482030f22)) (q (ReplayFast.packedGroup 6 0x59aa02bc05722c2437c029802307b2167c2b785250c91015e02b805301320a2caf240578036026414283ed0836096c1dd40538162014c014805708a2056404c814f025209f42069591270a0324a4384230392060c10290ef099d0566014805308a2053c09490cd02b21034ac881cd01910566014805308a24eec805414f8052287c02941298052014c058840d00323dfc11f85b6816300a402991db00ae02c405f805704fa02642e58cd48163014c01484512a11015e01480531aa2026400c8057086e114420d828524ee17cc75040579aa202640d69277207e014c0148d51013206b42288a1f00320dec2d7851f091a16a49028049050a0a0438d87230b12162c2e584f1081e0b4c5df87d505560f44221405380a6008c1c984c91d6204fc856815880a70e4c1f3825b0991013600c851c805300a402981250162013401480530a3640d402b83e6816300a40298125016202640148053009a0ffc22d9375072502c602680530052116c1c99297009a014c014851b03fe0e4a029c05302520fe4058804d079e13449a29375252e123c100412981620e8c02680530a0a00a481a80570971014e02680b10252014c03981ce80a7013409480b100a64a5c0a7844e8253014c02680b1074609f4094916101320a140a4c51f1d620eea094c0b1009a01cc09481438a1a15ea094c0b100a6051c930848f0d1212a2029c053009a0e74014805727da106a029c0b10746014c1ec40b183da006402684c10c42038c1da9245247602fc22191951f5a108c9aa84448157167c04ec1ad035502361ad824708b9014e268804d073a259c21b404d803202c40268053013a023405583ed08360ed4053838708ae11641d490df06aa05243ec8231229a04a418788c90dfa5ae2055c08d009a014c04e80ab07b2050c05f8fa10aa5050e26180f904ba4cba07cd55f013102ae05580e3083e0374058408d81620134029808d015612641f9849b083e0376214843c8163013401483f9015b02ac3c88324809b008c02681ed097203c486f404d8046027402680ad011a0d6422b842909fe0fcc1ac8457085202c48b0835908ae108c1d3838326d603e2058c3a30132059c10240ad813a008c7d680ac811b02740588019011a03742258fad0769037606e86610fce02c2094c3f905f61fd498340dd8162023404e809901ba0a1420d83f904620a2c0d6867881bb437c058408d803202c404680e281630064014809d009a02c401183ed0972037407cc0bf02d6158a06ec0dd012a008c25c83ed06b23f7c0b3830c81bb008c1f680ab004612e422280dd1fbe0264289823281bb02fc36c8165013219840d7965e81630274a5d8099016202fc6a786d924a609f467d8df08163008c22283d90972082405a841f0046111425c804d015609f4191953126e204fc7fa936a813b00a40928029096e008c1f38189013a119c86f827d032d02761f38387087e4c1c86f951f07fd01360118503005202c402680f9013a04a406e83d2825302c40268503290e04a204ec4b7084e1d4404e82530f0903e628180290162013407c84b7084e1d44094c7850dae1b648a69689017d03e628180b1009a107c055843c81bb0c9c1ff40b1809a00a41f384b9023e0f92026c04d004602b600c8444809b0064026409d8ea25d02026c0e30896110c01482e9084a46541da402980320374014804d016214dc222404d8766092c2db402981ba0134014809d070e437c05680f9083502b686f8387015a40fc07c8a38815b03e41dd404d81ba013405881f707b1013606e809d015a04a49a283b1009a40fa094c1eb099d02b606e809d015a0e74267824b0e9e18ac3c1864d26c61172056c3c1268a02b2014c0dd013a01cc11581f3025200a49a283c2825308341f2850324764bd48dd90c103de43cc22c862f028604a2014c073041209f4aff80290b3e172c902809883e708ac0f980dc845701cc06e83d909fe04f42a140dd89a2027404f80cb8b0a4aca04ec09d01960fe411684d08197027400c844b091e032c05884b90456437a065c019013a13442828eb1013d02762478019019602c411e83d9086e04f420d83d901ba0274344423d847a032a12dd62900f108f60d68029013108b6a5d84a8845709f414286890131082686f81f7841a130a065c0cb03ee08242ba93310775082600c8209029f053c1d8820da6fe01e2104c3b30982092c310859f0c95080681b809883ef0e742e084ce8197006403980e301960f644b3839c819701cc00c80e303e6032c75884c283e700640719035028e10a4286836083e3312405f41eba6fe10820a7c147029d073e86f80cb075906ae1459204832f0e4c2648e01265e40fc0f980988317092c1e140f184fa0a140c540ef898a02fa032c1850a6101867a48e250bf23d0a01dd24b1d564db43c5803b194601947a584e702663cfc2bb85150a56350c03080f11e2603bc75281970d0206aa0cbd399090e06aa078c5770a2a3d9408b80eb032d03be0788d4280c300ec65180651e9604cc2738f3f26da1e2c2bb8777239a3aac077806111b103c61828d3080c345540308d03268d03be9b6878b0eee15dc8e68fa880cb4db43c587771d5606147ae84f91e7e44a4241949501be019201dd36d0eee3aac01c803b026603c464c8c9d09ee03bc64b40f180724db43bb8eab0152074c79c8f4501df) (q (ReplayFast.packedGroup 6 0x1bd4261808d084600941f284c3019203ba046c74f00d6115c22c87850482091c2a681be80bf00fc02380730132017c00c80e30142259c1f384c3004a1d3c1f2808d0f0a4a7c36b85a4811b0264211842f08620234064c2c1097a313c9b540a787721162050c03f00e6050a02fc03f00e6027c1e784b7002212e2023c00b013200fc014805f0142029c023809f079e12dc245801908965c0c14280c92cce1be49fc4047803200fc2118099008e116c1d984292e0607041e193551a9d011e04c8047034e035a023c429007e108c152844526aa011a053c03f0142017c211809907f2029c1dd83ff089e10bc218842d07ae00641da9355011b01ac05f8d4f099a132c046405f80be00fc01480d3013e1d3c98f87870c420f22069c0990052414c1d8931f0032118c1bc94750765017e01f83f920a6113a005c05f0016034c07e803f005203e404f9195099103f601483bb01f31d3c98f83750f0d034e02f80a1813203e47e580bf0b96131466a82850389002e02f803f01a6002c27080a1024a026401f895923b202fc00c86e92b2e0a9207cc03f07f20eec2e0844e8143002c270853f01a6017c0358099007e19e432b80a107f20ffc227842f08620462050c09923b202fc33f803f2e06013400c82a5033e112a005c0d300be002c27180f909c612f404c85b90bb600a401f8d4501421ba42dd82f90586140a005c00b01a600fc02f809901fa5c0c092c3f9077610b426281f107ad03f600c803f076649fc225400b81a6017c04c800b07fe5c0c092400b8132017c01f80d301f2124403580fd07f20eec227842f0862002c08cc08d047103f601f80992cd61bfcb8180bf0dae1e04acb811881f3026433f804d0b661bfa069c05f097a026414580bd09ca034c00c81250a3a23aa069c5cb084603e407e80290dd2034c9ea828f0c4e328207ec5cb01fa1ba49c840fd8052172c37480d31a5a1c4c1478627080a03f479e40f9807e03e202fc4bd007e01cc02f85cb09de13ac07c90f1007e027c93f83b0811b57941418287011a0e2c22a40978052518418d405f897a00fc039805f017e025c07cc4232c1e140a04bc4bd00be02fc798803f00e623c4224405f807e01cc262805f0986071401f8967013d014601f84d9096e2154145856f0c921c1437f86510c5a18a407f8050812b0f9c0c581f480a30cbc19e403f807e025402880970e92131a04bc03f00a202540a4862702ca15bc3a483d280a30254313805102920f9c261856f02c9025604b802901a60254028801901f200a401f8149012e145c0a780f1029615a407a848f068e06241d293e6812b00a404b80d3007e00a40a4851706f240e42478051029e149c04a861e81f3025c07c8051007e05240aa814f0a2e07ec0788527051619fc04a836682ab025c01480d3ae7204a2028c0511ede025a028c0510292145c028802301a603443cc848f01eb14f40aa852681a70524078805100460622028c0f50e6200640a4845302b2026402890f11f8a16c495e853d084608640ad856f2d52137c28e82dd08ca0c1a028c1490032056404c80f50e5a103401f8029097613241dd82850b4e19fc028848f027e034a0acc02927de025a07ac019029200fc0ac81ab02da04fc07a80510ade065a0b6c149007e103404b81ab005248a406984ab0cce4f7cb09818280a300640a48029013200fc07a828b1a020142069c02901a635bc1a385830e6e176c313839102da19220d5c159004606aa083c099050a159412f8106835700640a480970132145c0cb80d10312199c22d851d036d062600c8099007e065c0c4849926ba12b20c4c019013200fc0cb818907664d741cf41978a7a0eea0c4c09903f626c20acc0970052197c6a8829f05221a0ca9e81591451060e7f7940f03650566014889f20ae3fbca0782e6807f00fc0ac41658b6219220acc14902b2145c04b802902ca05ae2318379079248f44864165829205642bb816482cf0de414e809129ae0c6a0b2c627051e3d6a0acc029012e052430c91cd05820564220875d263a5ce417681e71b665a120acc0970cce2afcaa0414f892e12b4b1483f28297053c25d4149a3b6025a068c53d092d0326231837928e502be7f08028812f025c01480d108a218649e1814b015e3f842e580990dea032426d80bf003204a4313828f02920f047a484c509763144284414f888658a422241498052025c06884510c324f0c0a580af025209ec05f84c5051e189c06484db1e9104a630c8379121a0f22068c0970052032426d80bf1fc2172c7a584c5099215bc2e58099017e03446d590151f721314aca84c881a3172c05f80290792189c7e084c5248a132204bc0970a2e02fc068816b01e314f426440d1812e032426d85170aee02fc7dc84c52cd6132204bc0970132172c05f865508a2171a064c66d0052165cbd28029094e172c01484a70132123c2dc40b3898a242202bc0e720b5014e31583ba805300a400c85a300a500a601480570192034202bc02900ae014c17982e11f8a133c1d88147253602ca02bc05701e2014c09483cb099d04a6014929707623ae403c40c980520e1c064825b25320ec2064c053073a0044267405780520e8c0a4841a8053015c1b280c900520dbc12c846d084614e2064d5cf00ae00a41b78419063a0b748a68cab084606a412c841908e61ddc16f40b182d6) (ReplayFast.packedGroup 6 0x217c6d24073a81615da02fc05f03a613dc2758cb680bf017c66084e1199501860308073011a025405480db18e502567ce85f91c6d02360e984f7049901ce03981d309ee32fa039ccd901523e92030c1e91c7213e4091405f89f213b47cc400b801609c202ec13300a7008c64c4051a7b2001a011c13300463d2a026c4db02ad011e0038759145247aa01fc62b02d100a6b5581610bd9008e0e98f44803715bc9e5400b80ba139c0304007801652ec003400b8032001c01f800b003602bc245401b807e002c150809e8017006c00584bb05421262005c00b008e0134003802908c64c141bc8023101a3544722950903a2072c31e831a809b001c09f91610759011e00d8517003600a4005846306f2011c01f8007009a02fc32f953d242a059ca43810501e2047c11b404d8036013425d938f05d1013605880d6808f001c6a8802900160de40038047094e40e2023c0290016118c1bc8047038e1602023c029000e002c23183791c8a008e04885808017002c00d86270046011c24b83b10496158432640478016008c00d803f0542023200dc0af000d002e003800b09861d3c31983bc801700fc00384292cda12ec06780a7041e0ec2003c00b00a2001c8788496800f001c026803f008e02640fd805f00e60a8433e82310985001e00d80070b96026414580950032014c2b08fcb01e1014e028805307e5025604a80070b9602641458051007e119c62482ac809b001c2e580990516011c028803f04fa013424b84670b6218ac00c92c50aca117c03995ff04c10136026801b0132001c33b800b0ac2025400c82a10a4e130c1dd84bb0606453204ac0190036002c02380e3054211ac261404d8132001c13e85cb051600fc2b0805f00e60a8407883b12bfe159a005c04d007e002c00d8051092e02361e68096809b0134005801b00bd013601f80730017002c02382a101a5002e023805108520fca003c03f000e01cc023809501a6026400c804d011a038c01486270016476433c912f017e46dc09f8fcb0bb612d459380a0812b02340268627013219e438c8786811b001c01f8073009a0144023809903f6125cb3683f2800f0064028804d0c4e0a3c02380990b8a07ec098867f017e48ec0608c49058215dc28b851d1dd2149c0038704809b00fc0288099009a01cc00d80190b8a017e04c81fb00a2158407a404d8032017c014837908c60264026844528ea0fb2026c05f00520de40469039091e0132029c051013212642b290de809b0144023809923b219e433f80bf0e323f2c21487870a2e01347f48052811b014402380990b8a07ec09886790cfe02fc38c8fcb08521e1c083805280bf023402f805100520de481c846325ee0f24abd86eb1219023600c80e3008e014404c805f1f9602fc098845f12ce0fca02fc051013200a428b80d1026205ac05f4047807e011c03984b90032112c02f83cf00a20234245405f807e00a404f862b00a2122c023841f0c3601cc25c801908963f1436b9035027e046c192855f0629011e04c803f07f2011c00d84b90032142c2254047813200fc028848b007e0f3c1fc809f1f8a1b5c023855f0ad612dc00c844b050a4d84b334047807e0f3c1fc81ed007e027c315864d048613641248fc50e9e1e1c19d809b0a4615241f4881907e220f48ba849524aa16349078047070a10e2028c00b007e014402f809f10aa175a02fc095014a017c1d880dd089d017e04a801900be014431380990b8202b206ec01900be0144313800b01320326142970311d60e9c27d9248815b0eecb81824b258a14043264095814a00fc0398095015a034c06484290785034e21484c281931704056c0510c4e002c01f809f10aa0c7a04ac03f00e6029400c805f00a202b422c80dd031659b41d84051803200fc014805100e6017c1bc86190132025404b94750775025e2d892bc812b02640148619014a0de401f805100e6017ca3a857480bf029401f83b30896170425d405180be00fc05280510a4a12e4261818b04750146028803f014a00a41bc8619012a108c28181290b021bac2c995170d99025601f80a5012a1d3c04f90530761025604b81a921c9014601480c9007e1e44014917d0a1a0bf4052809900a2034c06e84290129037622c80a70315014601f8051013d028601f8073015a028406985b327f1034e4b384c2815b00fc04f83cf241e12e202fc01900bd029600d80290c32029455f80ad0192034c26d816f00c9034e313828f00163d22064c3c90252156c93940ad814a006c01480ad02521bac93940ad8036029455f834300160a3c3138fcb0b963f02052c0290c3200fc20f80b5064a1e440de90af0361002e05680dd01a6002c01f801b014a02642979629084d02b60778c49007e002c05680c881bb00fc069800b0192107c05280290c36037404f40ef807e034c00580c9014a02fc262813d013d034e005801b098603e406980ee81f3002c00d803f0986140c87840d3897a23c2064c099014a032414295e509ca23aa064c03f0016006c1fc83ed25720eea052c0190016006c02fc445007e16b2023c2850f0617fc39286d70ca60eac36a81e31235002e00c8047007e01cc00580e300be0f3c24584b9011b0e1c01f8029013e0ea4907813f08c60de42de85db0149017e02380e3007e01cc0a1804701c6259c02380e300be00fc039809905fa)))) (q (q (ReplayFast.packedGroup 6 0x52547a28545076e124cb4e832d1ebe3bec7958521071a0092026c00b0eee3c3401b819b1cba03fc0c98dcf042e066479c853109ca17dc67e8f4503ba5814bc083c7049e0e346748f5a808703fc74f80490f7e077c77d8f4504ca0ca463c8f4e807b001c64e80370be200ec7ae80230152077c79c875924b212c47fd876d00b61ddc7904037800e263c01b8f59292a3ce427d8f5c806f3d647a284ef1eb900960d185988043167c095926c8023004400585c109a1006e005802509a1005600584d104960044003862b27a64c62008c00b000e0044268801517de2bcc98c936d0bb6092c8a48086802b002c9a584d08023002c00884d1049605dc5f94013801613445f98af3023e2a42008c011001613441258e9d15e500469b9800680170144008800b002a08fc031809717e50046003803d0026005411f800b012e001c338802100221dcc2ed89df254601ca009c007002a08fc005801b004200443b985db00c601340b48013008630542e79149026200dc5ee404d800e005411f87730bb64af201ec015047e1dcc2ed804c802b002c00a848f007a06b403180738042004405089ed2562305201ec063000e01440058015091e1e34668801b00222fcc6028a3d015a13dc62880a118010056003878d19a2002c028801b002200f40318c05147a0054600838f18a10056003806300a200f4005878d19a2006c5f980ad0ac22f4c00a80990cc24eec04582d906d23c14206935b08e251940a24063803615bc03980070ade02aa01ec007001600843b985db007a018c81f89de80c7006c2b7806300e702c40b440638136001a01ec00700221dcc2ed926c8017001c04c803d23e610340054043982a29142e78d00802b001c3c68cd100360084008804300c615bc8f3872d002a11b41bd82cf0d0a01cc4c889f102a231444f640738042004c31580510036004400c814704ce0a6c0648c00802b001c021855f00c615bc010878d19a2438404c801b0032014403980150f7e0b3416581210e2e099c4c84073800e1e342b780210ee6176c2068f7f188a004a00ac0990036008486784dd00e60dec1b4900d21da031400a89f080e7026401080110032014407b82d280c7001c02187730332006c6c882b109d6361ca4a8d888087001c00d878d0086002c701840d08ee11c416682890846031487881688087001c010878d19a243843b981930332176c2298d8d1cba373c69e811d042e079402180f3049e1fbc3f687cd21661ecc0a6884f02c646c201bc1452621004e028801113be051c5f9400b801608fc2af80070ee6176c328400b80160234009800b249a00848708f7f0f2a02ca009c00700164934007801900a21e344808a2d06f6479c9b993ad00f61c42005c00700421e342bb96ab0016123c294852b01321e7483d841708da54a4b2c8f65051212fc075853b04f2217c2cc91e70e5a01cc342892b059e00dc0318edd1a1a17e400980bd1c2e1a3c71e40139dba004c113857102f20cc43d04037800e1dcc2ed8169207e00da039c021003201448aa890118fe28b416380c515aa1e8c05c400b800e5aac2bb80210f1a002c039924b0f3901ce20b82548017002c2a896591ad601ca005c0af1f225aac2bb8021028a35ac0eb9529001502beb558577004214b40858073202a154425f800b0b3101fe52b8c6b09ce311a029c74d0e9e05a2010c259004101362b78650806f014457c96291685008650f80af0aee001c20c878d08ee02bc01082cf00a2217c1b791e702661cb402680372242014a01bc15716ba42f2010c00708321e3423b836f000e02bc3c6841908e211dc1a08a1f0ee6008467e810f0332081c960885f012203b49258081219e212c79180372ea10086003805110be0084925833f004f50549e34021800e1e3403f8a1f015e15dc20c847700420774028845309625bb40138d371cae3cf463e95f4804f13e464e8f5b004e3972026c007003a1e3420c847102be067492590c68043001c08480bb2372008442f8577009902be4968006804f086c7d74011800e004400c885f01660c5c013816901622a82013c0070032004402887730bb6009c057903f150d02ce003878d06f6584404640af8ac202b600380ab8ee6176c9f54027800e006400887730bb6009c007831727d5009e008801900a209dc5454011800e24b4008401b90be001a008c00710be001c3b985db0022009c988801b0289009e0088027003202ac2288aae8157001c00887730bb600640078aa115664c443a9862b01660512053c4c52ad5004600380270ee6176c00c805100222a4454a800f014a2a5a008c007004e0064008800f153a22a44cc8aad098a001c3b9878d011a4dcc1bd860321c206640cd80d5219a11b4635834f21d900460038011091e009c3b985db0032028454e8aaf014b15bc9f540a1800e479c39686828023001c3b985db0022312c0a24011800e009c050935b000e009c00c801124960a4c7e28aa114c605a42b6807c80232a74557899900222992050c0070032003c54e968f2199009e00387730142479c046937306f61cbc3a1819b23e6433401e846d1ad63bc41a7840d084643b49ee80268143001c3b985db00320144050856f01564fac54840a18032014454b81ad000e014400c8a971542026e4088772811b001c9b9808c8133492c00340958062382419f408d800e) (q (ReplayFast.packedGroup 6 0x13bca524025806a0014012872d0081015e01c856f085a2c5a01cc56f0071012602b8520806b01ec01a9495009214042748f4a809301ec01a94951e8e13ac7b14035815201ec01a8f3b09c23d1c26e83c70ab2034ca834035815201ec10e84e91e6a137406984e91e6a15642ab8d288057009402480a900e61de4398802b006a021c03d80770b62036c14786331f163f54059838f015d036e012872f00e61ddc054808700f60324061800501ae046405980af01fa0e3c7de40d7878e0cca03bc049015201cc3bc80250e6200ac01a872f0eee01ec06480d100ee030c00281190ac215bc88a8bdc81875aac87f833280ef02a402480d100f65a340b44049815201cc3bc80250e6200ac67980358092027c06991ff018603847c280f88057009439680a9006a00ac04f80d3028100ae01a80250e6201cc3bc80a9010e01ec064802b080610143df917f0452035c169801100ed035eb018480806b009439680a9010e01ec064801901b609fc16982d901023532015c0a9010e01ec064803501aa004408980d7226a449408184dd0055040e00c818f012a061a01ac0a9010e00640818e092d420064043804b004a1cbc0398777015201ec0649603055209b416c810d032a136c2de802b202a00d2081c0250e5a36fc1694087824a02a4012873100e61de40848123080a45fc08d840300f60b8c77793bb214a1cb4341848f250e1a14064801906923c7c06d965d0a4207840438103034204b4ad6812905ca016c0658050820701cc043853b000a45fc0ca8129023e37447dd8edb1bce3c6c6cf8227066e040c24f4129800a13a427586271fa904961cc802482470094396807b019202a406990fb0d99047e2808f4a823701cc03d82e3277602a401287310ef20424852872d0192101408c917f000a3c7cb5585788233046428084e91ef504667c684eb1eed0426012872d034900ae024802a80b304ec09c81b2806b04242b9402d806a00b400f84d6805700ac05780d100b23b72085c5610ade273a084c901004f0a4401340ad80d250aa014c0ad035a02ca005c00b0051041e00585cc8077002c47440078076001a082c00b043d03f600583f481f3002c0ea400f801e001a07bc00b0d5503d6005909281e7002c1c640f180160a8a077c00b02c103ae00581da81c7002c22640e180160a3206ed1f5000d036e005895081af002c5b840d580164752069c00b0529034600581d8819f417400340c99c9a001a063c00b201d03060059102817f002c53940bb85aa001a05cc1bb000d02ce0058ac2815f002c56240ad80161d8a055d36d000d02a698c8006814355e4003409f8016527a04dc00b1119026696f8006812f4b4c003408d8016254a045c00b1bc501ee4c7800680e7405c003406d8eb6001a034c759000d018e3c5800680b7002c04f405180161342026c00b16d5012600584488087002c5c7403d80160e0201cc00b172500de3b68006804b1dc400340238016286a00bc5f1000d004600592a4801b00444ea4005800e001401d8007001600347a280231e1a00e40128001065600143ad83c1002e00dc0c981991b9e23841f08d8d023a05f41cb905f1eb5003600283c1004a000400b80371e9e008c786832b0072003464e81930332066c6e788e11b1a397408e955d042e10d42a38f5a801b001c002807500750016003800b004a000401b8023008601240c981990336373c6c68e5d000a1a2c3ac887d1dce1db479587770892003417a873707fa0132006c0070eb21ab4a378468800b002c01b80490326373c0cd8e5d042e3d740118f0d0072010c012800109ba3d3c7a285450d22003401e80048093008c01282d88047001c0128017006e17c41678c9d1eba008c0548f39292a120c02393988087002c29d8f0d00860a54795404380720094000832b00d200dc02183af072a1e941e28dcf032606340c88c9d1b1a5a7c72e4043806e088c10c8dcf0322397201cc03701f603fc0cd8e5c800b0094000832b006e10cc1ae800519a611bc0c98c9c804b002c00b82cb193a00941608f5d004602a493c8f391ebe44a484f82951eb61e047954025800e0b2c01d82cb03be008a00bc007006e005c43e9373004a064c0cc819b1b9e363472e8217023a00e402182cd1e1900e6003800b006e00940c98dcf0332363408e8e9f0092066c72e8217002e4dcc00082631e9e00e47a2847f08f20abc795803d8ba60a8c7ad4039800e000400b8f5d10fa467c1e38f5f1eb61a3c01f4025807a0b5a00bc02505560b5c0058f4f1d3e00941318069006e064c0cc819b1b9e363472e82170092047402880171e8a11fc23c840f055e3cac3ea85d30682214c7ad83c10369005e003800b00a23d7401b81931b9e06646c6811d1d3e01240cd8e5d0102020c7a7802504c601a42f880390d1649647738ffb1e563ce40fe867708fa0bf400b40399eba00e404184dd009f03a40274051ab1a0096000803d004a3d741668f0d00a23ce4272869f1e890146003800b1e9e1d643b687770582496401b819b1cba03fc0c98dcf042e019c0408e9f0be2006403696c1018e08d47a2826f272215140268ebd08023cac8938efa809b160414781a2804b001c005803d059a3c3401b819b1cba03fc0c98dcf042e06646c6811d00ce3d7474f804307824db415e88530eee1f5485987b30fde038469e8f4f009a) (ReplayFast.packedGroup 6 0x13c1b581710096023410193990039004e0018025031a06448bf82070016005c7e5800f00260dac163808d120200b400ec0d11ee5004e0058003004a064c7e5800f0032354c16d82b7069a02ec91740118016033c3988003004a005c0c8818d03263f2c011800f003200440098d5305b6039c1a6818701763822009c7bf22fe003c1b9837d06d60b1c046801f1202102c05b803b1ee5004646e82d68017002c02180270422004c16c80110055004e0018025004e5aac0c3801722aa04d490b8577020e43fc108801d0046002c0c8818d22fe010c00c82d905ae025404594bf002601fc01d857d02a20e22013c003003a008c021805c803b002c03480a3000600940c68069006e1ddc8bf81910ef2082c0058047002e010c01f804124b6061c07480288017000c005834b0119002e0138069004a000c0c8818d22fe010c01b87770ef2082c00e925b030e002c074805d005344a40308598803b000c012802700d200dc3bc8017008600c400e8033026a04dc03782eb0366197c8aa8073005200d2013c0030086077c013818700620b1c108805c804f009400b804301ce5aac1638005004e240402f404f9e060b62021c00303260092020c033026e455482280610af900fe0018025031a0a9c019800a807b1d3c2c2862b0bb1004614c80108047136c26e803301d2061a009c4110135004692c88728013137406c804e8007010c001800f001201a406e865f008e1ddc15f82cb002215dcb5581850cc6473404c803d1c89004600180130012037432f86830022427c3bb80690086009489480df09aa391402c8599097a176c2eb401180060024021804705960172004c0030086004c007802500220b3c165819b05c6008c108800500aa000402085410011008e00880250006010c0cd82cb059e004c0008023000a01042a08055001300fc26280091b96394c1e2842a80ab010402180110596000c00780d321f6031401f4041808203c4026cf6709d63d22020c0250006010c008819b05960b3c007804d0092031401c805700820b92026c04300220b2c0008003001e3cbc0e180568047003c85490568023004402e800300860a6400782110045004600180430532003c0ef84dd00220b62021c025000649649dd833f03321a1434480550e5a00dc3bb800f2b3e005c11791cd019a06a4754848f0026010c88281c6808700942ed903f014a0032009c01300b5008e0158d528027000c009925901ba197c341877700d2003c0118a29057e0b2c2b780050aee5aac0c291cd2022026401ec12f2ab20672011c0030026496413e800f00322c1475c8aa0802705a4001800f002606e458240138ade02c2001c003002600f4011816900b6010c60a8b010db215bc21680050422041c8548f32808705a40d6812723b1008e01e80130006014c02180250bb618ac053802326fe2c42021c0250bb602941398042807b00942ed803d008b016c0319050807b033c39780130006006401e81ad008a032c0b4807d071e10b4a7581311512051405c8332808b0094009803d035a01dc00185db207e05a41c78c91007a009400185db002606b481f8169071e3144067872d00c602e436987bf008a280c1b9824525aa4e844d2819b2505011600187bf085a571ca75884b0b7d00f6009803d00f22c0201ec019007a4dfc54e403d819e1cbc0098077000648ec010c621085a014c313862b007a12c45ec8561004204ac2938eb921e61e140228f3e807b0514199401380ee0144009801b807a006c9bf8bee807b018c01285db20a22bca00dc0510032006c9bf8a90802701dc0288003004a014c00c85db002618ac052932515f5008e01285db04e5000e7e5868b000615dc04380050ac215bc02681ef15dd000e0128017004602142af94d500323f2c03480370eee47343bc80250006333403280ad0552025c01e809d05b60664041820b0a6201a46ba823504de355c9c8409d8eee035400891370a6900f67e582d305ae043c01e4097857e4bac35640659ff60192001c0691f96009400c819b04ae094404b8011018e44d400182d70cd607e204bc01905b20b6c15d81f8810b008c7e58069006e1ddc8e680052d5608440838085030a025cb9c8370812f02d403480370ef21ddc00c8df11e2e0e6c14b80971f8e05fc0a983a10ba9025e0349559297e4e4411a40859f960014108802b2d5601a401b8777239a00942ed8185015a02140768555012e1ccc9e580c2810b006408881151e5a0672015c1170079008e7e580250bb60064015802300ee021404f800d035a40fc550926d13bd021600c8fcb00ee1a2c01285db013a02843288085017d028629e805a810b092c04289a8804700942b7809f002e008a04fc09f0085008e2b7800d014229140119333132102860d680250bb600642d4848d0b0a0a14af6402b804a005c0508069006e1ddc00c802b0abe14c41378344805700ac002409d804a176c00c809d0c9218ac009402b9f9603bc03480370ef2006433397390afe0444931819d052e00aa050cfcb00d200dc3bb91cd0209027e589937f1829021e00c8577062e001203dc56f146901de00b802480e73cfc79a80bd192d01062758f30806b060464a402b825e05ca012c0a9004a00d400280c900b65aac87f85b12dd50096012809f006a001406980a0804b00d4002807b1c0600ac01282e51cbe))) (q (ReplayFast.packedGroup 5 0x40c98081000601b4067804929ae0f7c61894de8003000c0008007004a064c001806d0dae00241cb83df0846014c3c24009804a467c001806d019e064c004800b057a42a4002804d0de603a4055877701c6189c199400b800601b406782d32ac635a41ed900d06ee03a40604009800601b406788e1059643ecab18d69056603da000c00300da033c01283c1001200440c988e10596066c04195631ad200041bb80f709ba15fc062800502d20ad400590b9067204041ae821b042e374a008c007000500260018009000e0d44001806d019e00940c982cd2ac635a41ed83770846030407b96ab09ba0014062845700710026001806d019e00946a88009194a3c547b481930332066c6eb8d931cca047407f80ab1ed61ddc00884db0912189c06b40118006375c7b483c11e9a0ad40be805b06aa173a004cd510006002465082d1192600441ea878119290046001806d019e009400b8c5d0022004c26e8de9095d004e0018c97044a153c1e08157193215dc23d85d30a2a05ec3ea88370a1e326a008c22500ce0cbc2a78003078252542588c990ba605ec859921f072a313429580fa80130044009801511ee0bf40478083004a06640408193000601b40678009003602ac3bb801d000a15dcb558d331862038c25f94df0625007600e855f003e084c21d8f1309d63c2200fc55d00e10076033806b1b95006e00195630d990056008801300065e040554013811e020c012819b0102064c67e90e10da21874001806d002609d43fe8397063202241784013800601b4ab18d6907b60ddc1354011810600940cd81990102064c6a8800300da033c00b801105fa048400d8005003a004c00a401d812602040128193000601b400f401b800601b4067857700360072008cd51000601b40678025002e1b4400883bf004208847c84021802200940cd8199000601b40678017000a14d400a8e8d0649005600c83170006042c00a8ad5028e03cc95340118126020c012819b033202040c9800300da033c00b80110036007400fc01f0ffa588498e80e4803f000c0368025002e0e5c11a8532803b000c03680cf04225aac00e8397046a4e5c055401d800601b4071826880373a3410188c524e615fa009ce8d015500462bb80050ac201ea007c7772c6d002e72c8e610ba636c2001c00b004a000c00781750bb6004c008801d003600f4580401d801600942ed8044803710b40098011004a002c7e580cf0e861cbc00b800f003243c43c380211539004e012800b002e003c00d8050802306b40058003004a45fc00b8191031a064c7e5800f00c605d42ed8019007a05a432a838f0022081c00982d905ae) (q (ReplayFast.packedGroup 3 0x64c0cc819b000602ac1608e85001e0f6c9be80f52d2d001600280011f9604442bf855501be0022002c00100223f2c0128019002e00140068013001627b40a38aae801700047e58025002e001400681ad004a00040c980170016004400180ab058202040418ff91d0a1ddcab183db268e08544948ffb04e21602009c0011f96009400b8005001a066c0cc80110bb635cc07581ad0b5d00162b7800480234964165804680170004001968b004a066c0cc801700160244017808f15aa35d4b90853310d5002e0008009800601b4160808102b90006001800100ea001a000c003000e000431080090846014c3c34009804a) (ReplayFast.packedGroup 0 0x6001c0008025000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37381 : (runProg 6 (evenMask 217) (s37381,get4 s37381 0) p37381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h92 h100 h101 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z693,Z5211,Z693,Z693⟩,⟨Z1490,Z5776,Z1490,Z1490⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7298,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4115,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z871,(R Z5358 u100 100),Z871,Z871⟩,⟨(R Z1680 u161 161),(R (R Z6808 u28 28) u92 92),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2596,(R Z7481 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),(R Z4436 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z5475 u107 107),Z1079,Z1079⟩,⟨Z1835,Z6924,Z1835,Z1835⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7659,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z522 76),Z4703,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1232,(R Z5622 u107 107),Z1232,Z1232⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z7101 u101 101),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u63 Z3231 63),(R (R Z7785 u101 101) u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R Z5248 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1547,Z5825,Z1547,Z1547⟩,⟨Z2401,(R Z7347 u101 101),Z2401,Z2401⟩⟩,⟨⟨Z270,(R Z4279 u107 107),Z270,Z270⟩,⟨Z907,(R Z5387 u107 107),Z907,Z907⟩,⟨Z1735,(R (R Z6845 u28 28) u92 92),Z1735,Z1735⟩,⟨Z2656,(R (R Z7527 u28 28) u92 92),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4480 u100 100) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1126 u118 118),Z5511,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6964,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u57 Z2946 57),(R Z7728 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4953,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1282,(R Z5660 u100 100),Z1282,Z1282⟩,⟨Z2136,(R Z7158 u101 101),Z2136,Z2136⟩,⟨Z3325,(R (R Z7806 u101 101) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z761,(R Z5277 u107 107),Z761,Z761⟩,⟨Z1585,Z6602,Z1585,Z1585⟩,⟨(R u48 Z2459 48),Z7389,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4322 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z952 84),Z5423,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,(R Z6861 u116 116),Z1770,Z1770⟩,⟨Z2677,(R (R Z7588 u28 28) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z446,(R Z4555 u107 107),Z446,Z446⟩,⟨(R u71 Z1163 71),Z5540,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R (R Z6998 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7747 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z628,Z4989,Z628,Z628⟩,⟨Z1341,(R Z5685 u100 100),Z1341,Z1341⟩,⟨Z2187,(R (R Z7217 u28 28) u92 92),Z2187,Z2187⟩,⟨Z3385,(R Z7830 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,(R Z5328 u100 100),Z811,Z811⟩,⟨Z1635,Z6759,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7450 u28 28) u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4384,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1025,(R Z5448 u100 100),Z1025,Z1025⟩,⟨Z1819,(R Z6881 u116 116),Z1819,Z1819⟩,⟨(R u63 Z2834 63),(R Z7619 u101 101),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4615 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1205 u20 20),(R Z5593 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 Z2032 48),Z7031,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3071,(R (R Z7763 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z654,(R Z5027 u107 107),Z654,Z654⟩,⟨(R Z1391 u92 92),Z5730,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2245,Z7262,Z2245,Z2245⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z700,(R Z5223 u100 100),Z700,Z700⟩,⟨(R Z1498 u125 125),Z5786,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2342 u101 101) u125 125),Z7302,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4205 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z885 u20 20),(R Z5364 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),Z6813,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7491 u28 28) u92 92),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z4448,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5482,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1873,(R (R Z6936 u28 28) u92 92),Z1873,Z1873⟩,⟨Z2913,(R (R Z7690 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z573 76),Z4724,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1244 57),Z5629,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),(R (R Z7130 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7789 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),(R Z5253 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1557 63),Z5854,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u48 Z2406 48),(R (R Z7357 u28 28) u92 92),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z287,Z4292,Z287,Z287⟩,⟨Z915,Z5394,Z915,Z915⟩,⟨Z1755,Z6849,Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R Z7533 u101 101),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4492 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z5516,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1961,Z6973,Z1961,Z1961⟩,⟨(R u121 Z2952 121),(R (R (R Z7735 u28 28) u92 92) u101 101),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5666 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7178 u28 28) u92 92),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7812,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 Z773 48),Z5286,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1601 u127 127),Z6715,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R Z7401 u28 28) u92 92),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4336 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z997 84),(R Z5431 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1777,Z6866,Z1777,Z1777⟩,⟨(R Z2692 u20 20),(R (R Z7592 u28 28) u92 92),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z460,Z4567,Z460,Z460⟩,⟨(R u71 Z1171 71),(R Z5557 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z7004,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R (R Z7751 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z635,(R Z4997 u100 100),Z635,Z635⟩,⟨Z1360,(R Z5699 u100 100),Z1360,Z1360⟩,⟨Z2196,(R Z7242 u101 101),Z2196,Z2196⟩,⟨Z3412,(R (R Z7835 u101 101) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z825 1),(R Z5340 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1646,(R (R Z6769 u28 28) u92 92),Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R Z7455 u101 101),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4400,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u53 53),Z5454,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1823,Z6894,Z1823,Z1823⟩,⟨(R u117 Z2852 117),Z7624,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z482 76),Z4640,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1213 84),(R Z5599 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,(R (R Z7058 u28 28) u92 92),Z2042,Z2042⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7767 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5034,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨(R u48 Z2253 48),(R Z7276 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z704,Z5236,Z704,Z704⟩,⟨(R u126 Z1535 126),(R Z5794 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2347 u101 101) u125 125),Z7312,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z894 84),(R Z5373 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1715,(R Z6823 u101 101),Z1715,Z1715⟩,⟨Z2623,Z7508,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),Z4460,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1104,Z5494,Z1104,Z1104⟩,⟨(R Z1895 u53 53),(R Z6940 u101 101),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z7694 u28 28) u92 92),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z579 76),Z4934,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1268 121),Z5641,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),(R (R (R Z7135 u28 28) u92 92) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7796 u116 116),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z5262,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1563 63),(R (R Z5990 u28 28) u92 92),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2412,Z7365,Z2412,Z2412⟩⟩,⟨⟨Z291,Z4304,Z291,Z291⟩,⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1759 u100 100),Z6853,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2664 u116 116),(R Z7553 u101 101),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4504 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6983,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u121 Z2957 121),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z611,(R Z4967 u100 100),Z611,Z611⟩,⟨Z1320,(R (R Z5672 u100 100) u107 107),Z1320,Z1320⟩,⟨Z2164,(R (R Z7192 u28 28) u92 92),Z2164,Z2164⟩,⟨Z3372,(R (R Z7821 u101 101) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z785 76),Z5301,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1605 u127 127),Z6724,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z7434 u28 28) u92 92),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z318 71),Z4359,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5435,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1788,(R Z6871 u101 101),Z1788,Z1788⟩,⟨(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125),(R (R Z7596 u28 28) u92 92),(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z466 u12 12),Z4584,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1182,Z5564,Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R Z7010 u101 101),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7755 u28 28) u92 92) u101 101),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z644,Z5010,Z644,Z644⟩,⟨(R (R Z1365 u28 28) u155 155),Z5712,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2204,(R (R Z7253 u28 28) u92 92),Z2204,Z2204⟩,⟨Z3420,Z7845,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),Z5344,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u92 92),(R Z6773 u101 101),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2560,(R Z7459 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z4412,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1056 117),Z5462,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1827,Z6910,Z1827,Z1827⟩,⟨(R u117 Z2864 117),Z7634,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z486,Z4676,Z486,Z486⟩,⟨(R u84 Z1220 84),Z5609,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,Z7063,Z2053,Z2053⟩,⟨(R (R Z3121 u92 92) u116 116),Z7772,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z680,Z5048,Z680,Z680⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5756 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2284 76),(R (R Z7281 u101 101) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),Z5242,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),(R Z5808 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),(R Z7326 u101 101),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z266,(R Z4268 u100 100),Z266,Z266⟩,⟨(R u84 Z903 84),Z5380,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,(R (R Z6841 u28 28) u92 92),Z1724,Z1724⟩,⟨(R Z2635 u179 179),(R (R Z7522 u28 28) u92 92),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z386,(R Z4473 u100 100),Z386,Z386⟩,⟨Z1114,Z5501,Z1114,Z1114⟩,⟨Z1928,(R (R Z6949 u28 28) u92 92),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7699 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4946,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1276 121),(R Z5653 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z7143 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z7801 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u71 Z749 71),(R Z5268 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R (R Z6410 u28 28) u92 92),Z1574,Z1574⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7375 u116 116),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z295,Z4315,Z295,Z295⟩,⟨(R u84 Z945 84),(R Z5419 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1763,(R Z6857 u101 101),Z1763,Z1763⟩,⟨Z2669,(R Z7572 u101 101),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z4523,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R Z5529 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u118 118),(R (R Z6994 u28 28) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7743 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z621,(R Z4979 u100 100),Z621,Z621⟩,⟨(R Z1337 u92 92),(R (R Z5678 u100 100) u107 107),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2180,Z7197,Z2180,Z2180⟩,⟨Z3378,(R Z7825 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z796 76),(R Z5315 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z6738 u28 28) u92 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2516 57),(R (R Z7446 u28 28) u92 92),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4372,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5443 u100 100),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R Z1814 u100 100),Z6875,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2830 63),(R Z7612 u101 101),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z472,(R Z4602 u107 107),Z472,Z472⟩,⟨Z1197,(R Z5587 u100 100),Z1197,Z1197⟩,⟨(R u71 Z2022 71),Z7021,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R (R Z7759 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z650,(R Z5021 u107 107),Z650,Z650⟩,⟨Z1387,(R Z5719 u107 107),Z1387,Z1387⟩,⟨(R Z2212 u171 171),Z7258,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3427,(R Z7852 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4098,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u65 Z856 65),(R Z5353 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z6786,Z1659,Z1659⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7474 u101 101),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4424 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1067 117),Z5468,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1831,Z6916,Z1831,Z1831⟩,⟨Z2885,(R (R (R Z7646 u28 28) u92 92) u101 101),Z2885,Z2885⟩⟩,⟨⟨(R Z515 u12 12),Z4687,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1225 84),Z5615,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7075,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3203 126),Z7779,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z686,Z5200,Z686,Z686⟩,⟨Z1481,Z5763,Z1481,Z1481⟩,⟨Z2310,(R Z7288 u116 116),Z2310,Z2310⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z695,(R Z5213 u107 107),Z695,Z695⟩,⟨(R Z1495 u125 125),Z5777,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7299,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4116,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z873,(R Z5360 u100 100),Z873,Z873⟩,⟨(R u65 Z1689 65),Z6809,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7482,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4439,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5476 u107 107),Z1082,Z1082⟩,⟨Z1836,Z6925,Z1836,Z1836⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7674 u101 101),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z525 76),Z4704,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1235,(R Z5623 u107 107),Z1235,Z1235⟩,⟨Z2083,(R (R Z7118 u28 28) u92 92),Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7786 u101 101),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),(R (R Z5249 u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5826,Z1553,Z1553⟩,⟨(R u48 Z2402 48),(R (R Z7354 u28 28) u92 92),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z271,(R Z4280 u107 107),Z271,Z271⟩,⟨Z908,(R Z5388 u107 107),Z908,Z908⟩,⟨Z1743,(R (R (R Z6846 u28 28) u92 92) u116 116),Z1743,Z1743⟩,⟨Z2657,(R (R Z7528 u28 28) u92 92),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z396 1),(R Z4482 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1127 u118 118),(R Z5512 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6965 u101 101),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),Z7729,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4954 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1288,(R Z5661 u100 100),Z1288,Z1288⟩,⟨Z2140,(R (R Z7161 u101 101) u116 116),Z2140,Z2140⟩,⟨Z3326,Z7808,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 Z762 48),(R Z5280 u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1590,Z6638,Z1590,Z1590⟩,⟨(R u48 Z2461 48),(R Z7390 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4324 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z958,Z5425,Z958,Z958⟩,⟨Z1771,(R Z6863 u101 101),Z1771,Z1771⟩,⟨Z2678,(R (R Z7589 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z450,(R Z4556 u107 107),Z450,Z450⟩,⟨(R u71 Z1165 71),Z5546,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R (R (R Z7748 u28 28) u92 92) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z629,(R Z4991 u100 100),Z629,Z629⟩,⟨Z1353,(R Z5693 u100 100),Z1353,Z1353⟩,⟨Z2188,Z7220,Z2188,Z2188⟩,⟨Z3386,Z7831,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,⟨(R u1 Z814 1),(R Z5331 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,(R Z6762 u116 116),Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4387 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1028,(R Z5449 u100 100),Z1028,Z1028⟩,⟨Z1820,(R Z6883 u116 116),Z1820,Z1820⟩,⟨(R u63 Z2842 63),(R Z7620 u101 101),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4616 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1207 u20 20),(R Z5595 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2036,(R Z7032 u116 116),Z2036,Z2036⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z7764 u28 28) u92 92) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z657,Z5030,Z657,Z657⟩,⟨(R Z1392 u92 92),Z5738,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2247 48),Z7265,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z701,Z5227,Z701,Z701⟩,⟨(R Z1499 u125 125),(R Z5790 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z7308,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4224,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z887 u20 20),Z5367,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z6816 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7495 u101 101),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z4451,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5483,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z6937,Z1876,Z1876⟩,⟨Z2914,(R (R (R Z7691 u28 28) u92 92) u101 101),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z574 76),(R Z4925 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1245 57),Z5630,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),(R (R (R Z7131 u28 28) u92 92) u101 101),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3301 126),Z7791,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R Z5256 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5855,Z1558,Z1558⟩,⟨(R u63 (R u48 Z2407 48) 63),(R (R Z7359 u28 28) u92 92),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩⟩,⟨⟨Z288,Z4295,Z288,Z288⟩,⟨Z917,Z5395,Z917,Z917⟩,⟨Z1756,(R Z6850 u101 101),Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z7535,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4494 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5519,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z6975,Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R (R Z7736 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z602,Z4963,Z602,Z602⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5667 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7179,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7813 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 Z774 48),Z5287,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1602 u127 127),Z6716,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R Z7413 u28 28) u92 92),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),Z5432,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1779,(R Z6867 u116 116),Z1779,Z1779⟩,⟨(R u117 Z2758 117),(R (R Z7593 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z461 u12 12),Z4571,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1172 71),Z5560,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z7006,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z637,(R Z4999 u100 100),Z637,Z637⟩,⟨Z1361,(R Z5700 u100 100),Z1361,Z1361⟩,⟨Z2197,(R (R Z7250 u28 28) u92 92),Z2197,Z2197⟩,⟨Z3413,(R (R Z7842 u101 101) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z830 1),Z5341,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1652,Z6770,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z7456,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4403,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R Z5455 u107 107),Z1051,Z1051⟩,⟨Z1824,(R Z6895 u101 101),Z1824,Z1824⟩,⟨(R u117 Z2854 117),(R Z7630 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z483,Z4643,Z483,Z483⟩,⟨(R u84 Z1215 84),Z5605,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u48 Z2044 48),Z7059,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3118 u116 116),(R (R (R Z7768 u28 28) u92 92) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5042,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1464,Z5750,Z1464,Z1464⟩,⟨(R u48 Z2254 48),Z7277,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,Z5237,Z705,Z705⟩,⟨(R u126 Z1536 126),(R Z5802 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),(R (R Z7322 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4260,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z899,Z5374,Z899,Z899⟩,⟨Z1717,(R (R Z6829 u28 28) u92 92),Z1717,Z1717⟩,⟨Z2626,(R (R Z7512 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z368 71),Z4461,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,Z5496,Z1105,Z1105⟩,⟨(R Z1897 u53 53),Z6941,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R (R Z7695 u28 28) u92 92) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z581 76),Z4935,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),Z5644,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),(R (R Z7136 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R Z7797 u101 101),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),Z5263,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1564,Z6074,Z1564,Z1564⟩,⟨(R u63 Z2413 63),(R Z7368 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z292,Z4305,Z292,Z292⟩,⟨(R Z941 u20 20),Z5409,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1760 u100 100),(R Z6854 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z7562 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),(R Z4505 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),(R Z5524 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1973 u101 101) u118 118),Z6985,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7740 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,Z4971,Z615,Z615⟩,⟨Z1322,(R (R Z5674 u100 100) u107 107),Z1322,Z1322⟩,⟨Z2171,Z7193,Z2171,Z2171⟩,⟨Z3373,(R Z7822 u101 101),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z787,Z5305,Z787,Z787⟩,⟨Z1606,(R Z6725 u101 101),Z1606,Z1606⟩,⟨Z2507,Z7437,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z4363,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5437,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1791,(R (R Z6872 u101 101) u116 116),Z1791,Z1791⟩,⟨(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125),Z7598,(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4590 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1184,Z5575,Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z7016 u101 101),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R (R (R Z7756 u28 28) u92 92) u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R Z5012 u107 107),Z646,Z646⟩,⟨Z1379,Z5714,Z1379,Z1379⟩,⟨Z2207,(R (R Z7254 u28 28) u92 92),Z2207,Z2207⟩,⟨Z3422,(R Z7846 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z847 65),Z5346,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,Z6774,Z1656,Z1656⟩,⟨Z2564,Z7460,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z336 7),Z4415,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1058 117),(R Z5464 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1828,(R Z6911 u101 101),Z1828,Z1828⟩,⟨(R Z2876 u127 127),(R Z7637 u101 101),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z491,Z4683,Z491,Z491⟩,⟨(R u84 Z1221 84),Z5611,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2059,(R (R Z7072 u28 28) u92 92),Z2059,Z2059⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7774 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z681,Z5049,Z681,Z681⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5758 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7282 u101 101),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z5244,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),(R Z5809 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z7330 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z4271,Z267,Z267⟩,⟨(R u84 Z904 84),(R Z5382 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,(R (R (R Z6842 u28 28) u92 92) u101 101),Z1726,Z1726⟩,⟨Z2651,(R (R Z7524 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z387,(R Z4474 u100 100),Z387,Z387⟩,⟨Z1119,Z5506,Z1119,Z1119⟩,⟨Z1931,Z6950,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7714,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4947,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1277 121),(R (R Z5654 u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z7146 u101 101),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7802,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1580,(R (R Z6542 u28 28) u92 92),Z1580,Z1580⟩,⟨(R (R Z2451 u112 112) u127 127),Z7378,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z296,Z4316,Z296,Z296⟩,⟨(R u84 Z947 84),Z5420,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1764 u100 100),Z6858,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2671,(R (R Z7578 u28 28) u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),Z4535,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R Z5530 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R (R (R Z6995 u28 28) u92 92) u101 101),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7744 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z623,Z4981,Z623,Z623⟩,⟨(R Z1338 u92 92),(R Z5681 u100 100),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2183,Z7201,Z2183,Z2183⟩,⟨Z3380,Z7827,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z798,(R Z5318 u107 107),Z798,Z798⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6742 u101 101),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),(R (R (R Z7447 u28 28) u92 92) u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4375 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5444 u100 100),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6876 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2831,Z7614,Z2831,Z2831⟩⟩,⟨⟨Z473,(R Z4603 u107 107),Z473,Z473⟩,⟨Z1202,(R Z5588 u100 100),Z1202,Z1202⟩,⟨(R u71 Z2023 71),(R Z7023 u101 101),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R (R Z7760 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z651,(R Z5023 u107 107),Z651,Z651⟩,⟨(R Z1388 u92 92),(R Z5720 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2242,(R Z7259 u101 101),Z2242,Z2242⟩,Z3428⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4099,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z859,(R (R Z5354 u100 100) u107 107),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z6787 u101 101),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7476 u101 101),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z340 7),Z4427,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,Z5470,Z1070,Z1070⟩,⟨Z1832,Z6918,Z1832,Z1832⟩,⟨Z2888,(R (R Z7647 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R Z518 u12 12),Z4688,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1226 84),(R Z5617 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2079 u100 100),(R Z7076 u101 101),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3205 126),(R Z7780 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z687,Z5205,Z687,Z687⟩,⟨Z1484,Z5765,Z1484,Z1484⟩,⟨Z2313,Z7289,Z2313,Z2313⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z696,Z5214,Z696,Z696⟩,⟨(R Z1496 u125 125),Z5780,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2325,Z7300,Z2325,Z2325⟩⟩,⟨⟨Z194,Z4191,Z194,Z194⟩,⟨Z882,(R Z5361 u100 100),Z882,Z882⟩,⟨(R u65 Z1694 65),Z6811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7483,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z4440,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R Z5478 u107 107),Z1088,Z1088⟩,⟨Z1837,(R Z6926 u101 101),Z1837,Z1837⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7685 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z531,Z4721,Z531,Z531⟩,⟨(R u57 Z1239 57),Z5626,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R (R Z7128 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7787,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),(R Z5250 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z5830,Z1554,Z1554⟩,⟨(R u48 Z2403 48),(R (R Z7355 u28 28) u92 92),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z285,Z4284,Z285,Z285⟩,⟨Z909,Z5391,Z909,Z909⟩,⟨Z1744,(R (R Z6847 u28 28) u92 92),Z1744,Z1744⟩,⟨Z2658,(R (R (R Z7529 u28 28) u92 92) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),(R Z4483 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u118 118),Z5513,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6969 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7733 u28 28) u92 92),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4957 u107 107),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z5663 u100 100) u107 107),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2145,(R Z7162 u101 101),Z2145,Z2145⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 Z768 48),(R Z5282 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1591,(R (R Z6666 u101 101) u116 116),Z1591,Z1591⟩,⟨(R u48 Z2463 48),Z7392,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u7 Z305 7),Z4332,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z961,Z5426,Z961,Z961⟩,⟨Z1773,Z6864,Z1773,Z1773⟩,⟨Z2680,(R (R Z7590 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨Z457,Z4558,Z457,Z457⟩,⟨(R u71 Z1167 71),Z5549,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z7001,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7749 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z631,(R Z4992 u100 100),Z631,Z631⟩,⟨Z1358,(R Z5695 u100 100),Z1358,Z1358⟩,⟨Z2191,(R Z7221 u101 101),Z2191,Z2191⟩,⟨Z3388,(R Z7832 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4075 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z5334,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1641,Z6764,Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R (R Z7452 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4388 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1046 u53 53),(R Z5451 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1821,(R (R Z6891 u28 28) u92 92),Z1821,Z1821⟩,⟨(R u63 Z2843 63),(R (R Z7621 u101 101) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z480 76),Z4627,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1209 84),(R Z5596 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u48 Z2038 48),(R Z7036 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7765 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z663,Z5031,Z663,Z663⟩,⟨Z1393,Z5740,Z1393,Z1393⟩,⟨(R u48 Z2248 48),Z7273,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z702,Z5233,Z702,Z702⟩,⟨(R u126 Z1530 126),(R Z5791 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2345 u101 101) u125 125),Z7309,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4235,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),Z5370,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1706 u101 101),Z6817,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2619,(R (R Z7502 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z365 71),Z4452,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5485,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6938,Z1893,Z1893⟩,⟨Z2924,(R (R Z7692 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u76 Z576 76),Z4929,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1248 57),Z5638,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R (R Z7132 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3303 126),(R Z7792 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),Z5258,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1560 63),Z5860,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u48 Z2408 48),Z7363,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z289,Z4296,Z289,Z289⟩,⟨Z928,Z5403,Z928,Z928⟩,⟨Z1757,Z6851,Z1757,Z1757⟩,⟨(R Z2662 u116 116),(R Z7540 u101 101),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4495 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z5521 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z6978,Z1965,Z1965⟩,⟨(R u121 Z2955 121),(R (R Z7737 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z603,Z4964,Z603,Z603⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5669 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7182 u101 101),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7815 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u48 Z778 48),Z5289,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1603 u127 127),(R (R Z6721 u28 28) u92 92),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7417 u101 101),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z315 7),Z4347,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),Z5433,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,Z6868,Z1782,Z1782⟩,⟨(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125),(R (R Z7594 u28 28) u92 92),(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4579,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1174 71),Z5561,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z7007 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7753 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z638,(R Z5000 u100 100),Z638,Z638⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5705 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2198,(R (R (R Z7251 u28 28) u92 92) u101 101),Z2198,Z2198⟩,⟨Z3415,Z7843,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4083,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),Z5342,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1653 u92 92),Z6771,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7457,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4404,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u117 Z1053 117),Z5456,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1825,Z6902,Z1825,Z1825⟩,⟨(R u117 Z2855 117),Z7631,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z484,Z4644,Z484,Z484⟩,⟨Z1217,Z5606,Z1217,Z1217⟩,⟨(R u48 Z2045 48),Z7060,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7769,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5044,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5753 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2256,(R Z7278 u101 101),Z2256,Z2256⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R Z5238 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R Z5804 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),Z7323,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨(R u84 Z901 84),Z5376,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1718,(R (R Z6839 u28 28) u92 92),Z1718,Z1718⟩,⟨Z2632,Z7513,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z369 71),Z4463,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1107,Z5497,Z1107,Z1107⟩,⟨Z1924,Z6943,Z1924,Z1924⟩,⟨(R Z2928 u118 118),(R (R Z7696 u28 28) u92 92),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4940 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1271 121),Z5645,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z7139 u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7798,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),Z5265,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1566 63),Z6206,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7370,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z293,Z4307,Z293,Z293⟩,⟨(R Z942 u20 20),Z5410,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1761 u100 100),Z6855,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2667,(R Z7564 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z427 65),(R Z4506 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),(R Z5526 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6988,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u121 Z2962 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z618,Z4976,Z618,Z618⟩,⟨Z1331,(R (R Z5675 u100 100) u107 107),Z1331,Z1331⟩,⟨Z2173,Z7195,Z2173,Z2173⟩,⟨Z3375,Z7823,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z790 76),Z5310,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1614,Z6732,Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R (R Z7444 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5438,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1803,(R Z6873 u101 101),Z1803,Z1803⟩,⟨(R (R u117 (R Z2771 u101 101) 117) u125 125),(R Z7603 u116 116),(R (R u117 (R Z2771 u101 101) 117) u125 125),(R (R u117 (R Z2771 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4591 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1191,Z5579,Z1191,Z1191⟩,⟨(R u71 Z2013 71),Z7017,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R (R (R (R Z7757 u28 28) u92 92) u101 101) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z5018,Z647,Z647⟩,⟨Z1384,Z5715,Z1384,Z1384⟩,⟨Z2209,(R (R (R Z7255 u28 28) u92 92) u116 116),Z2209,Z2209⟩,⟨Z3424,(R Z7849 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,⟨(R u65 Z849 65),Z5350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u92 92),(R Z6777 u116 116),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2570,(R Z7468 u101 101),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z337 7),Z4416,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1062 117),Z5465,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1829,Z6912,Z1829,Z1829⟩,⟨Z2878,Z7639,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4684,Z493,Z493⟩,⟨Z1222,Z5612,Z1222,Z1222⟩,⟨Z2072,Z7073,Z2072,Z2072⟩,⟨(R u126 Z3200 126),Z7777,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z683,Z5054,Z683,Z683⟩,⟨Z1476,(R Z5759 u107 107),Z1476,Z1476⟩,⟨Z2295,Z7283,Z2295,Z2295⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),(R Z5814 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z7338,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z4275,Z268,Z268⟩,⟨(R u84 Z905 84),(R Z5384 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R (R Z6843 u28 28) u92 92),Z1729,Z1729⟩,⟨Z2652,(R (R (R Z7525 u28 28) u92 92) u101 101),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z389 1),(R Z4476 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u118 118),(R Z5509 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1937,Z6955,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z7716 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4950,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1279 121),(R Z5657 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z7152 u101 101),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7803 u101 101),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z754,Z5274,Z754,Z754⟩,⟨Z1581,(R (R (R Z6546 u28 28) u92 92) u101 101),Z1581,Z1581⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7382,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z297,Z4319,Z297,Z297⟩,⟨(R u84 Z948 84),Z5421,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1765,Z6859,Z1765,Z1765⟩,⟨Z2672,(R Z7582 u101 101),Z2672,Z2672⟩⟩,⟨⟨Z436,Z4547,Z436,Z436⟩,⟨(R u71 Z1158 71),Z5532,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R (R Z6996 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7745 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z624,(R Z4982 u107 107),Z624,Z624⟩,⟨Z1339,(R Z5682 u100 100),Z1339,Z1339⟩,⟨Z2185,(R (R Z7205 u28 28) u92 92),Z2185,Z2185⟩,⟨Z3382,(R Z7828 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z801 76),Z5319,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z6754 u28 28) u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2522 57),(R (R Z7448 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4376 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,(R (R Z5445 u100 100) u107 107),Z1023,Z1023⟩,⟨(R (R Z1816 u100 100) u107 107),Z6878,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2832,Z7615,Z2832,Z2832⟩⟩,⟨⟨Z476,(R Z4604 u107 107),Z476,Z476⟩,⟨(R Z1203 u20 20),(R (R Z5589 u100 100) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2024 u101 101),(R (R Z7025 u101 101) u116 116),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u121 Z3059 121),(R (R (R Z7761 u28 28) u92 92) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R Z5024 u107 107),Z652,Z652⟩,⟨(R Z1389 u92 92),(R Z5722 u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2243 48),Z7260,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4103,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z864,(R Z5355 u100 100),Z864,Z864⟩,⟨(R u1 Z1666 1),Z6798,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7477 u101 101) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z341 7),Z4431,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z5471,Z1076,Z1076⟩,⟨Z1833,(R (R Z6922 u28 28) u92 92),Z1833,Z1833⟩,⟨Z2897,Z7652,Z2897,Z2897⟩⟩,⟨⟨Z519,Z4699,Z519,Z519⟩,⟨(R u84 Z1227 84),(R Z5619 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2080 u112 112),Z7077,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u126 Z3209 126),Z7781,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z689,Z5206,Z689,Z689⟩,⟨Z1485,Z5766,Z1485,Z1485⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7290 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z699,Z5220,Z699,Z699⟩,⟨(R Z1497 u125 125),Z5781,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z7301 u101 101),Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4199,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z884,Z5363,Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z6812 u101 101),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),(R Z7484 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4447,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5479 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1838,Z6927,Z1838,Z1838⟩,⟨Z2912,(R (R Z7689 u28 28) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R Z545 u107 107),Z4723,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1242 57),Z5627,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R (R Z7129 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7788,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),(R Z5252 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,Z5835,Z1555,Z1555⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R (R Z7356 u28 28) u92 92) u101 101),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩⟩,⟨⟨Z286,Z4291,Z286,Z286⟩,⟨Z910,Z5392,Z910,Z910⟩,⟨Z1746,Z6848,Z1746,Z1746⟩,⟨Z2659,(R (R Z7530 u28 28) u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z401 1),(R Z4491 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1129,Z5515,Z1129,Z1129⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6972 u28 28) u92 92),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R (R Z7734 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4958,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5664 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z7173,Z2151,Z2151⟩,⟨Z3352,(R Z7810 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z772,(R Z5283 u107 107),Z772,Z772⟩,⟨Z1600,Z6713,Z1600,Z1600⟩,⟨(R u48 Z2472 48),(R Z7395 u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4335 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,Z5429,Z969,Z969⟩,⟨Z1776,Z6865,Z1776,Z1776⟩,⟨Z2683,(R (R (R Z7591 u28 28) u92 92) u101 101),Z2683,Z2683⟩⟩,⟨⟨Z459,Z4559,Z459,Z459⟩,⟨(R u71 Z1169 71),(R Z5554 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z7003 u101 101),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R (R Z7750 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,(R Z4996 u100 100),Z632,Z632⟩,⟨Z1359,(R Z5696 u100 100),Z1359,Z1359⟩,⟨Z2194,(R Z7232 u101 101),Z2194,Z2194⟩,⟨Z3390,(R Z7833 u101 101),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4076 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z5338,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1642,Z6766,Z1642,Z1642⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7454,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4391,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1047 u53 53),(R Z5452 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1822,Z6892,Z1822,Z1822⟩,⟨(R Z2848 u53 53),(R Z7622 u101 101),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z481 76),Z4631,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1212,Z5598,Z1212,Z1212⟩,⟨(R u48 Z2041 48),Z7048,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z7766 u28 28) u92 92) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5033,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2250,Z7274,Z2250,Z2250⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z703,(R Z5235 u100 100),Z703,Z703⟩,⟨(R u126 Z1533 126),(R Z5793 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7310 u28 28) u92 92),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),Z5371,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,Z6820,Z1712,Z1712⟩,⟨Z2620,Z7503,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z366 71),Z4459,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5486,Z1103,Z1103⟩,⟨(R Z1894 u53 53),Z6939,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2925 u116 116) u118 118),(R (R Z7693 u28 28) u92 92),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z577 76),Z4932,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1265 121),Z5640,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),(R (R Z7134 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3305 126),(R Z7794 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z740 71),(R Z5259 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1562 63),Z5866,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7364 u101 101),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩⟩,⟨⟨Z290,Z4303,Z290,Z290⟩,⟨(R Z938 u20 20),Z5405,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,Z6852,Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z7546 u101 101),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4496 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R Z5522 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,(R (R Z6982 u28 28) u92 92),Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R (R Z7738 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,Z4966,Z609,Z609⟩,⟨Z1319,(R Z5670 u100 100),Z1319,Z1319⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7183,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R Z7818 u101 101),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z779 u12 12),Z5290,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1604 u127 127),Z6722,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z7418,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z317 7),Z4352,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),(R Z5434 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,(R Z6869 u101 101),Z1787,Z1787⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z7595 u28 28) u92 92) u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z464 u12 12),Z4583,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1175 71),Z5563,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z7009,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z7754 u28 28) u92 92) u101 101),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z641,Z5009,Z641,Z641⟩,⟨(R (R Z1364 u28 28) u155 155),Z5709,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2202,(R (R Z7252 u28 28) u92 92),Z2202,Z2202⟩,⟨Z3417,(R Z7844 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),(R Z5343 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u92 92),Z6772,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z334,Z4411,Z334,Z334⟩,⟨Z1054,Z5461,Z1054,Z1054⟩,⟨Z1826,Z6908,Z1826,Z1826⟩,⟨(R u117 Z2863 117),(R (R Z7633 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z485,Z4675,Z485,Z485⟩,⟨(R u84 Z1219 84),(R Z5608 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u48 Z2047 48),Z7061,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3120 u92 92),Z7771,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5755 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2259 48),(R Z7280 u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z5239,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R Z5805 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),Z7325,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z263,(R Z4267 u100 100),Z263,Z263⟩,⟨(R u84 Z902 84),Z5379,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,(R (R Z6840 u28 28) u92 92),Z1723,Z1723⟩,⟨(R Z2634 u179 179),Z7518,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z370 71),Z4464,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,Z5500,Z1108,Z1108⟩,⟨Z1925,Z6945,Z1925,Z1925⟩,⟨(R (R Z2930 u116 116) u118 118),Z7697,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z585 76),Z4944,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1274 121),Z5650,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z7142,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7799,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),Z5266,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1569 63),(R Z6270 u101 101),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7372,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z294,Z4308,Z294,Z294⟩,⟨(R u84 Z944 84),Z5415,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1762 u100 100),Z6856,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,(R (R Z7568 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R Z4508 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R Z5527 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z6993 u28 28) u92 92),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R u121 Z2963 121),(R (R (R Z7742 u28 28) u92 92) u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,Z4977,Z620,Z620⟩,⟨(R Z1336 u92 92),(R (R Z5677 u100 100) u107 107),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2177,(R Z7196 u101 101),Z2177,Z2177⟩,⟨Z3376,Z7824,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z795 76),Z5313,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6733,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),(R (R Z7445 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4371,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5441,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6874,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,Z7604,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z470 76),(R Z4592 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1196,Z5584,Z1196,Z1196⟩,⟨(R u71 Z2021 71),(R Z7020 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R (R (R Z7758 u28 28) u92 92) u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,Z5019,Z649,Z649⟩,⟨Z1386,(R Z5717 u107 107),Z1386,Z1386⟩,⟨(R Z2210 u171 171),(R (R Z7256 u28 28) u92 92),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3425,(R Z7851 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4092,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z854 65),(R Z5352 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u92 92),(R (R Z6783 u28 28) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2576,Z7469,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z338 7),(R Z4422 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1064 117),Z5467,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1830,(R Z6915 u116 116),Z1830,Z1830⟩,⟨Z2884,(R (R Z7645 u28 28) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R Z514 u12 12),Z4685,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1223,Z5614,Z1223,Z1223⟩,⟨(R (R Z2077 u100 100) u112 112),Z7074,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u126 Z3202 126),Z7778,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z684,(R Z5196 u100 100),Z684,Z684⟩,⟨Z1478,Z5762,Z1478,Z1478⟩,⟨Z2308,Z7284,Z2308,Z2308⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),(R Z5247 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),Z5823,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2396 u112 112),Z7344,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z269,Z4276,Z269,Z269⟩,⟨(R u84 Z906 84),(R Z5385 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,(R (R Z6844 u28 28) u92 92),Z1734,Z1734⟩,⟨Z2655,(R (R Z7526 u28 28) u92 92),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4478 u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),Z5510,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6961 u28 28) u92 92),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7723,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4952,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1280 121),(R Z5658 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),Z7154,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3323,(R Z7804 u101 101),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,Z5275,Z758,Z758⟩,⟨Z1582,(R (R Z6554 u28 28) u92 92),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7383 u101 101),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z298,Z4320,Z298,Z298⟩,⟨(R u84 Z950 84),(R Z5422 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,Z6860,Z1768,Z1768⟩,⟨Z2674,Z7587,Z2674,Z2674⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R u71 Z1161 71),Z5534,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R (R Z6997 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,Z4983,Z625,Z625⟩,⟨(R Z1340 u92 92),(R Z5684 u100 100),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2186,(R Z7209 u101 101),Z2186,Z2186⟩,⟨Z3384,Z7829,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z808 u112 112),Z5325,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1634,(R Z6758 u101 101),Z1634,Z1634⟩,⟨(R u121 Z2535 121),(R (R Z7449 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4379,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1024,(R Z5446 u100 100),Z1024,Z1024⟩,⟨(R Z1817 u107 107),(R Z6879 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2833 63),(R Z7618 u101 101),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4614 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1204 u20 20),(R Z5592 u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2030,Z7028,Z2030,Z2030⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7762 u28 28) u92 92),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z653,(R Z5026 u107 107),Z653,Z653⟩,⟨(R Z1390 u92 92),(R Z5723 u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2244,Z7261,Z2244,Z2244⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4111,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z869,(R Z5357 u100 100),Z869,Z869⟩,⟨(R u1 Z1672 1),Z6806,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7478 u101 101),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4435 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R Z5473 u107 107),Z1077,Z1077⟩,⟨Z1834,Z6923,Z1834,Z1834⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7654 u101 101),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z520 76),Z4701,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1228,(R Z5620 u107 107),Z1228,Z1228⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7097 u28 28) u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7782 u101 101),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z692,(R Z5210 u100 100),Z692,Z692⟩,⟨Z1487,Z5774,Z1487,Z1487⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7297 u28 28) u92 92),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37381 ok37381)
