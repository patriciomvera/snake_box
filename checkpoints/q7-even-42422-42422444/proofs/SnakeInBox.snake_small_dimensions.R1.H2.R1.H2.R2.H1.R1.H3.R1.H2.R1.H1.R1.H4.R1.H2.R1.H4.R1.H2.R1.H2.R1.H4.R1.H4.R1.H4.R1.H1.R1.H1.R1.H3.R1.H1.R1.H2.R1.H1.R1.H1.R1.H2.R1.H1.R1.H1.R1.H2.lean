import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035911486239457304) (lf 909828290939273254) (lf 57349)) (node (lf 10537353364) (lf 8412670146501176623132) (lf 10537353364) (lf 10537353364)) (node (lf 102816351084699) (lf 136353133035596) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331))) (node (node (lf 9740205138888510980100) (lf 1116994970222805003) (lf 999906881764573252) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 8486511174787770613804) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 1103473177297993736) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927727) (lf 675621313334919188) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731785) (lf 6715317487938654404632) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049612) (lf 828739306377019400) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249018049) (lf 7969732112650693017622) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856606773254) (lf 116558433779736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 12885491776) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769417) (lf 747672310303211528) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 891802890870751264) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335429) (lf 981870486713761803) (lf 972868784883367974) (lf 1335429)) (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 8412697198885266473044) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 76971182915596) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217707533) (lf 123151745351691) (lf 7305793463174249873470) (lf 42334217707533)) (node (lf 11745419427) (lf 8043645206227906461748) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 1103478675661520916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64877763379250) (lf 81369229426708) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3422740499) (lf 8043555118842196099096) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 8043735279319965663286) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 6051207670890045292552) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 1071957876451164182) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233365) (lf 1008889886931681304) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091763) (lf 8265123235300205346880) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 891813890416492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293511) (lf 118759604551712) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 94565516541963) (lf 972870983906623530) (lf 2483101701)) (node (lf 87046201075363972785569808) (lf 7527136367765052981292) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4362469408) (lf 126458467762266) (lf 4362469408) (lf 4362469408)) (node (lf 135805189808295) (lf 7305703363693911605260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 14630469643) (lf 7969885260326791331908) (lf 7527046280383705464964)) (node (lf 11879620745) (lf 9150503893848021368884) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 1103512761596231716) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 101165002522644) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 8043600154838469885976) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 8412724203990356328502) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 7231817306008113594376) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3277077) (lf 765696601867157530) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850651272) (lf 8043591149838238384156) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 112157702848584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 7969876220142187741192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3285391) (lf 828753601907441700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 837769595577647158) (lf 891809488611885104) (lf 13221798021)) (node (lf 55528894275619) (lf 8043735273822407524396) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (node (lf 130857723248842) (lf 7969876222341210996748) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 1026940568519524363) (lf 1695889) (lf 1695889)) (node (lf 11611234467) (lf 9150566944242804670516) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 134705074077790) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130745) (lf 1071938082557263892) (lf 16712130745) (lf 16712130745))) (node (node (lf 117110136316053) (lf 9150449835259330035736) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 9150503897146556252218) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 6272631650169745866760) (lf 48384216432660) (lf 48384216432660)) (node (lf 3277089) (lf 101165405175834) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 7822284264148849655836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 1026943867054456904) (lf 12416622745) (lf 12416622745)) (node (lf 53332220182560) (lf 6493920523659648335884) (lf 53332220182560) (lf 53332220182560)) (node (lf 774702701744422923) (lf 7969849213937586257956) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 1071957877524906022) (lf 548869)) (node (lf 1302559) (lf 119857237147676) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 9150593979034708475980) (lf 102816283967642) (lf 102816283967642)) (node (lf 55531981545509) (lf 7010456379322219577356) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10268844169) (lf 918839882200645643) (lf 972886383511928902) (lf 10268844169)) (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1103490769484300296) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 6272586620770541846548) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436088337) (lf 85772107743256) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 954863182198407222) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 630578719991365640) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 7969741119849947774998) (lf 3187075) (lf 3187075))) (node (node (lf 711652314142883974) (lf 954846691403137048) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 112163071557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987383320) (lf 7231889363602151653384) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244351) (lf 91264834125856) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 1035913685531148316) (lf 882806693443436586) (lf 1335431)) (node (lf 14966841503) (lf 8043591158634331406380) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 8412724220483030745172) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911075) (lf 7969732107153134878732) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 1008918473160097803) (lf 8781532989073698357310) (lf 81000834017446539126980612)) (node (lf 15503646887) (lf 9150449850652492824628) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 134702523662358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 738671708118220820) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 810731500642664472) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 954863184077553718) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 7231799291609604079624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260685) (lf 7453376400973216923670) (lf 3260685) (lf 3260685))) (node (node (lf 101715094462613) (lf 9150611964845915668504) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505339063) (lf 8412724209487914467392) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033282596890) (lf 999900281473581064) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244363) (lf 891817184522125344) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 1116987274916986924) (lf 891813893100847152) (lf 4630618117)) (node (lf 2886000675) (lf 9150449846254446313516) (lf 2886000675) (lf 2886000675)) (node (lf 106115624272048) (lf 126458870415456) (lf 106115624272048) (lf 106115624272048)) (node (lf 2040039) (lf 882806691430170636) (lf 2040039) (lf 2040039))) (node (node (lf 385041) (lf 15033524320) (lf 7969903275824812474438) (lf 385041)) (node (lf 1351817) (lf 8486457135990288580660) (lf 1351817) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 1103490771497566246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 855765298430066708) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 819738702581776408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681342992) (lf 1026920778115612726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 738665108095631368) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 891797393312579610) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 9150395794262824747036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 1026937269984591944) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 8191246156226359771144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 828759099465662500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 1008906378532012043) (lf 8781623053369664536624) (lf 188423)) (node (lf 10773348923200854310916) (lf 9150539918246993887276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 130857051963562) (lf 909804095912099852) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 1026943867054456843) (lf 1302663) (lf 1302663)) (node (lf 12550758563) (lf 1035926877858742324) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1103500669115629636) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711884985) (lf 7010456384819777716246) (lf 16711884985) (lf 16711884985))) (node (node (lf 117110136283269) (lf 981868287690866712) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 9150539925943575281722) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 7231862342004387381256) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309861) (lf 855768596964950042) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1117018059967332424) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668568) (lf 7305577262904345001996) (lf 140752589668568) (lf 140752589668568)) (node (lf 837753097467133963) (lf 7969876235535350530084) (lf 837753097467133963) (lf 837753097467133963))))) (node (node (node (node (lf 548875) (lf 810733704162213916) (lf 8191210143922015158310) (lf 548875)) (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 4362592315) (lf 9150621000632472748108) (lf 4362592315) (lf 4362592315)) (node (lf 6778552356) (lf 7969687071156861091852) (lf 6778552356) (lf 6778552356))) (node (node (lf 221195) (lf 1026926274868150283) (lf 972888582535184458) (lf 221195)) (node (lf 30239724199971) (lf 8412535051706494795828) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 1103512759717183496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129789599792) (lf 7305604288900155785236) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456905) (lf 702645112269930520) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 1116992771199664182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 666607513789169672) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 7969786155846221561878) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 8265096213702441074752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 828759097586614280) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178821) (lf 891809487940616224) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 1116978478823964700) (lf 972878685991010346) (lf 1597579)) (node (lf 35736342732825) (lf 100067101294636) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144299327646) (lf 8486529211176512684116) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040911015) (lf 828755799320117260) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 1117004865827602443) (lf 8191246185913173721150) (lf 112710479126669)) (node (lf 1368229) (lf 1035926877187407924) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 1103473179177041956) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 7231889370199221420052) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 7969669054559328321544) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211535) (lf 909809593470238742) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007063) (lf 7822194192156302082076) (lf 119309428007063) (lf 119309428007063)) (node (lf 100617327796375) (lf 9150620994035402981440) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 7453340364479616499720) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211601) (lf 891820483057057824) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 864790088797028363) (lf 999900284157935664) (lf 10000343173)) (node (lf 15235063971) (lf 1035922479140896812) (lf 15235063971) (lf 15235063971)) (node (lf 140750441873584) (lf 15301738596) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040960203) (lf 972878683977744396) (lf 16040960203) (lf 16040960203))) (node (node (lf 385055) (lf 15436177510) (lf 8191327255104513048646) (lf 385055)) (node (lf 1515657) (lf 123157382692916) (lf 1515657) (lf 1515657)) (node (lf 120410416455883) (lf 1103489672657010736) (lf 120410416455883) (lf 120410416455883)) (node (lf 136356019617974) (lf 882786896194338836) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 864793387868880954) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 855758700152094728) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 7305658335394219212826) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 100066027552796) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719513) (lf 14630469704) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610177917086) (lf 1071931485487497224) (lf 122610177917086) (lf 122610177917086)) (node (lf 112159246352395) (lf 882806693040783396) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1237127) (lf 918836583665713163) (lf 104465953325118) (lf 1237127)) (node (lf 15369281699) (lf 126455380754476) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150531) (lf 1117015860944175200) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676941) (lf 8191327223218675843084) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 7822257256844736544822) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336164282380) (lf 5460866824533992112136) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007277) (lf 855766396733489174) (lf 2007277) (lf 2007277))) (node (node (lf 7822230218758660702340) (lf 83570400493592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 136351925076026) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070629994644) (lf 7969732104954111623176) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260711) (lf 7453376403172240179226) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 981870486714122268) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 8043735291414593568844) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (node (lf 918817895927611416) (lf 972867685371740196) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820090991050763) (lf 7453376409769309945894) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 8486511165991677591580) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 125358553464916) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 101164465258508) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 1105992) (lf 130854232637520) (lf 1269899)) (node (lf 10847144907794593103878) (lf 8412553066105004310580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1103478675124649996) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 101165002129428) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 6862963498122637312024) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8486421108292781178934) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 666607517010395144) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 909828289865531414) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 8412697165899917639704) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 125357211287616) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204568) (lf 792708306576998408) (lf 136354006204568) (lf 136354006204568)) (node (lf 3162439) (lf 107764488110112) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 918828887084204043) (lf 7969876238833885413418) (lf 7158066364012550996100)) (node (lf 87045020344130017658339344) (lf 9150404810258172526636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 9150621005030519259220) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 8191120057635816423436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 1026937269984591883) (lf 1071961172301447230) (lf 112711552835717)) (node (lf 12416508041) (lf 112162266251316) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1103490771363348516) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 855785094202769428) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 6051225685288554807304) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326223) (lf 1071939182068891670) (lf 3326223) (lf 3326223))) (node (node (lf 828746454143238280) (lf 6715425576528734748700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 981896874993221704) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 8781505937789120135176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342681) (lf 999907975236206624) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 954862086377865268) (lf 7969849220534656024624) (lf 11074117765)) (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 16643981424) (lf 5033746499) (lf 5033746499)) (node (lf 16040878283) (lf 7453340366678639755276) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 16643981323) (lf 1071975465952673872) (lf 1187979)) (node (lf 10994466657705893576714) (lf 136351522422836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 134703329247300) (lf 14698520779) (lf 14698520779)) (node (lf 8121139288) (lf 909808493958610964) (lf 8121139288) (lf 8121139288))) (node (node (lf 99516339658901) (lf 8043645190834743672856) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766673) (lf 9150449853951027707962) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 74772159660040) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326235) (lf 855785094605422618) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 7084387479601361141788) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297241) (lf 917576) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332689952801) (lf 666609712812425228) (lf 53332689952801) (lf 53332689952801)) (node (lf 9060614155) (lf 999900283352629284) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 40133852209157) (lf 981886979388424203) (lf 891820490707484740) (lf 40133852209157)) (node (lf 12148121765) (lf 8412697176895033917484) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 1103463281693196296) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 828744804740546580) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309580) (lf 9150422830154240180278) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871693) (lf 6051162634893771505672) (lf 130305886871693) (lf 130305886871693)) (node (lf 7919747134) (lf 972859988789952534) (lf 7919747134) (lf 7919747134))) (node (node (lf 30238650343447) (lf 8265060162915189489688) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 9150620990736868098106) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 7010510420318724866056) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 972862187813601306) (lf 3195179) (lf 3195179))) (node (node (lf 15944663597068) (lf 918820093407363100) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 9150539935839179931724) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635)) (node (lf 981868290979348504) (lf 7305703377987562766374) (lf 981868290979348504) (lf 981868290979348504)))))) (node (node (node (node (node (lf 90117) (lf 1035911486507892760) (lf 101166210482214) (lf 90117)) (node (lf 10537353356) (lf 8486457122796149047324) (lf 10537353356) (lf 10537353356)) (node (lf 104466155454634) (lf 9150566957436944203852) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859779) (lf 6125012663782550487052) (lf 1859779) (lf 1859779))) (node (node (lf 9740205143287027277830) (lf 1116994971498381370) (lf 1071964475802632260) (lf 9740205143287027277830)) (node (lf 15369281669) (lf 9150593961442522431532) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 1103478674856214536) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503521126143398363182) (lf 7969669061156398088212) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473609) (lf 7084252369413516525592) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 8412580088802280210486) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 7231754255613330292744) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248821441) (lf 828753600967917590) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615582834835) (lf 8043735262827291246616) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140413874196) (lf 1026926274868215872) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287234073) (lf 7969741112153366380552) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244337) (lf 90165322481696) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 981870490002604060) (lf 828759099868315690) (lf 1597573)) (node (lf 14966579355) (lf 9150620974244193681436) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 8486484175180238897236) (lf 106115691405471) (lf 106115691405471)) (node (lf 65427854647335) (lf 972854491231813644) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 42334217805837) (lf 13691314252) (lf 882809985938522174) (lf 42334217805837)) (node (lf 12282290339) (lf 8412580087702768582708) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106338197510) (lf 1103489670777962516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 972858889278324756) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 8264916047727113371672) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 7969849206241004863510) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 9150593950447406153752) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 8412697187890150195264) (lf 101717107957911) (lf 101717107957911)) (node (lf 51683154083914) (lf 909828288926007304) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342663) (lf 122058139484192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 1116987273641295879) (lf 8191327239711350259754) (lf 4630585349)) (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 14630649946) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 792710505600253964) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 14630871130) (lf 8191246189211708604484) (lf 7527046286980976582794)) (node (lf 1450149) (lf 116560312827956) (lf 1450149) (lf 1450149)) (node (lf 48933703852041) (lf 1103478676869480486) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 972878684514615316) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 8264961083723387158552) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 1008906379606097974) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 7305604282303086018568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293461) (lf 792718200034033690) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 8412526031313100505116) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1117004865827602504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 8191237149027105013768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309935) (lf 7305658340891777351716) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 864791193341919286) (lf 7969885249331675054128) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 8486529214475047567450) (lf 13624729795) (lf 13624729795)) (node (lf 130857723248810) (lf 891789697402585100) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302667) (lf 119854284357643) (lf 1302667) (lf 1302667)) (node (lf 12550774955) (lf 8486511179185817124916) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 134706147819630) (lf 1679437) (lf 1679437)) (node (lf 17249018073) (lf 693636808134836246) (lf 17249018073) (lf 17249018073))) (node (node (lf 99516339626117) (lf 918817891968155672) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 6493992579054663139336) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326241) (lf 972878684917268506) (lf 3326241) (lf 3326241))) (node (node (lf 8043618172539944263818) (lf 105563585773596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 1117015860944044104) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490649) (lf 828743704692031500) (lf 141302345490649) (lf 141302345490649)) (node (lf 810731504870522904) (lf 8191210142822503530532) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 548871) (lf 774704900767711243) (lf 7231979452087373643814) (lf 548871)) (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 8486529206778466173004) (lf 1564735) (lf 1564735)) (node (lf 6778798148) (lf 7305604284502109274124) (lf 6778798148) (lf 6778798148))) (node (node (lf 684626317392527492) (lf 12885426187) (lf 999907981276201030) (lf 684626317392527492)) (node (lf 125906229436549) (lf 1116987273641852972) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1103492968507588616) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 6493947549655459119124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 8043483061248158040088) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 12214403126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 7969624018563054534664) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 828759098526138390) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 9150539907251877609496) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973625493) (lf 918839884616663104) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 7305676339897124077576) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277119) (lf 101166478606368) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 85769423388683) (lf 891813892698193962) (lf 1597575)) (node (lf 999903581552459926) (lf 9150395803058917769260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911309471) (lf 8486511196778003169364) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007367) (lf 828753600296828940) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017453136398098442) (lf 1026932871938015243) (lf 7453376422963449479230) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 918833285130944564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457193447558) (lf 134700241387542) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 7822230218754297856024) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434573) (lf 7305586267904576503816) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293453) (lf 891795194960723990) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 9150620972045170425880) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260747) (lf 104458973855776) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483200005) (lf 819754097556504628) (lf 909828291610361904) (lf 2483200005)) (node (lf 3422904355) (lf 954857684640268332) (lf 3422904355) (lf 3422904355)) (node (lf 1153027620231119024) (lf 15033303136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2040037) (lf 891813890684928012) (lf 2040037) (lf 2040037))) (node (node (lf 90119) (lf 15301640203) (lf 8191264204709729747014) (lf 90119)) (node (lf 12416589961) (lf 954862084565925940) (lf 12416589961) (lf 12416589961)) (node (lf 12175202411205714526218) (lf 134701315129382) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130791) (lf 7969849205141493235732) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 9150404799263056248856) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 9150611981338590085174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 747672307484590088) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 84667764310042) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 6863008536317934354460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107974297) (lf 1035944469373550664) (lf 101717107974297) (lf 101717107974297)) (node (lf 123160269373598) (lf 909801896888844296) (lf 123160269373598) (lf 123160269373598)) (node (lf 83571943604235) (lf 7010555471708161441828) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 319495) (lf 100063074762763) (lf 882809992917844030) (lf 319495)) (node (lf 10773348927598900822020) (lf 119858310889516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235375299) (lf 1117012562409291866) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 8191264172823892541452) (lf 1941733) (lf 1941733))) (node (node (lf 1433735) (lf 123152819290119) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 9150620987438333214772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 134703462613062) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854497302812229816) (lf 7305604289999667413014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6641530511650192507012) (lf 1008889885857742872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109380) (lf 7305649318299359805448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162407) (lf 7969849208440028119066) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184537) (lf 1117019159478976584) (lf 136902151184537) (lf 136902151184537)) (node (lf 17181712606) (lf 7453151215494289850380) (lf 17181712606) (lf 17181712606)) (node (lf 837753102903230488) (lf 891802891542118436) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 286739) (lf 837755296490422283) (lf 7305793449980110340134) (lf 286739)) (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 1117004865827897420) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789637) (lf 8191048000041778364428) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 105562176880704) (lf 999910180299456586) (lf 352267)) (node (lf 56628540137507) (lf 819754095744565300) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276495052932) (lf 1103463281961631756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7583957040) (lf 693635711844433940) (lf 7583957040) (lf 7583957040))) (node (node (lf 96766755176584) (lf 9150287705672744402968) (lf 96766755176584) (lf 96766755176584)) (node (lf 1062946280693858444) (lf 7822338321638029361206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 828743704423596040) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 9150539929242110165056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354476007636) (lf 7231916385199915925512) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195205) (lf 96762392346656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 810742494416699403) (lf 999900283755282474) (lf 1335443)) (node (lf 53328528777241) (lf 8043600165833586163756) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144299262110) (lf 1026937270790029396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16577781959) (lf 7010528436916257636364) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 1117004867103031372) (lf 7969903271426765963326) (lf 112711552868493)) (node (lf 12416589991) (lf 98963563282484) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 1103478676735262756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108019663920054450) (lf 828759098391920660) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 810731503327019032) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 8191029983444245594120) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 7969903249436533407766) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 94568469331996) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 1116998268758130752) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 855758701360300040) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244369) (lf 107757508788256) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 98960878764043) (lf 1071957878195994672) (lf 11074084997)) (node (lf 11476983971) (lf 1116987273641525292) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (node (lf 15906660555) (lf 999900281742016524) (lf 15906660555) (lf 15906660555))) (node (node (lf 647199) (lf 1106032) (lf 999910174259544138) (lf 647199)) (node (lf 828759099600830600) (lf 125356405981236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893214411) (lf 1103490772168654896) (lf 13893214411) (lf 13893214411)) (node (lf 2039929) (lf 891794095449096212) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 9150422813661565763608) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 105565599039546) (lf 12953460911) (lf 12953460911)) (node (lf 981901281160872082) (lf 882780298318970888) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 765696604417376282) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 8043600157037493141532) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184567) (lf 15033172040) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 8191327221019652587528) (lf 1843297) (lf 1843297)) (node (lf 1105931) (lf 891813892295540772) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1368199) (lf 954865381221548043) (lf 972881985465417790) (lf 1368199)) (node (lf 99517413499043) (lf 11543642156) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 9150621013826612281444) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 8781623033578455236620) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 1117015860944044043) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633050636) (lf 5534653800828964536328) (lf 43985633050636) (lf 43985633050636)) (node (lf 17181868268) (lf 882787994900365334) (lf 17181868268) (lf 17181868268))) (node (node (lf 7822230220957683957892) (lf 1116976278525247512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 8486484160886587736122) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 6272640657369000624136) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 891797393983979546) (lf 3309863) (lf 3309863))) (node (node (lf 144131132739452940) (lf 1008892084880998428) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34088820293674) (lf 8265096220299510841420) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778806339) (lf 8781316788803793485836) (lf 6778806339) (lf 6778806339)) (node (lf 954846692946640920) (lf 999889283538616356) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 891803991053746214) (lf 1106053)) (node (lf 6375596055) (lf 1008892085954936860) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 126458065109076) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 855760899175350284) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 589835) (lf 999917876880851032) (lf 1400971)) (node (lf 10847144912192639614982) (lf 9150422829054728552500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56629748359235) (lf 134702523580428) (lf 56629748359235) (lf 56629748359235)) (node (lf 811091) (lf 855765297221861396) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 774702703623634968) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 918834387058524214) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 7969660047360073564168) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 101165136740374) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 981868289167409176) (lf 48930482233367) (lf 48930482233367)) (node (lf 65424633159703) (lf 126456722931776) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007576) (lf 7969786148149640167432) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211591) (lf 108863999754272) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 11543830572) (lf 7453376411968333201450) (lf 1089541)) (node (lf 87046200935750735069642768) (lf 7084387488397454164012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 1117009263874408532) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 8781415867995595816972) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552966797) (lf 1026937272601968724) (lf 8191327250706466537534) (lf 112711552966797)) (node (lf 1515687) (lf 8412634130898297126964) (lf 1515687) (lf 1515687)) (node (lf 48933166964745) (lf 134701180911652) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007221) (lf 882806691967041556) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 819738699897421848) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 8412697182392592056374) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 6125012661583527231496) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178773) (lf 8191327228716233981974) (lf 3178773) (lf 3178773))) (node (node (lf 972861642219094152) (lf 7084360458003596869660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 1008918473160097864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (node (lf 3244383) (lf 111056043720736) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221601413) (lf 98963563118603) (lf 7305793455477668479024) (lf 13221601413)) (node (lf 15235113123) (lf 918828889500385324) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 16040878251) (lf 855760900383555596) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 16644137080) (lf 1187975) (lf 1187975)) (node (lf 10994520702000933650442) (lf 8412697181293080428596) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198019) (lf 134703463465030) (lf 13893198019) (lf 13893198019)) (node (lf 991320) (lf 7969903248337021779988) (lf 991320) (lf 991320))) (node (node (lf 117108525703317) (lf 8265006119719660945432) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460881) (lf 12482838586) (lf 12953460881) (lf 12953460881)) (node (lf 48384216547348) (lf 972852292208558088) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178785) (lf 882806692369694746) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 837755300114546716) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 16643981384) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617)) (node (lf 136348502523915) (lf 1071957877390688292) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 40133852274697) (lf 981886982677020730) (lf 909834889216999492) (lf 40133852274697)) (node (lf 11611185285) (lf 8486484153190006341676) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 1103464381204840456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584211023) (lf 7231799298206673846292) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 136348502524016) (lf 2214731789) (lf 2214731789)) (node (lf 24741830492172) (lf 864791188845625398) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886822541) (lf 6124949611188743929864) (lf 130305886822541) (lf 130305886822541)) (node (lf 7919616062) (lf 828752501456273430) (lf 7919616062) (lf 7919616062))) (node (node (lf 84022336846697872777953286) (lf 8412634115505134338072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 1116994970223247418) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 7231871349203642138632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 999883785980477466) (lf 3244331) (lf 3244331))) (node (node (lf 17594132365324) (lf 9150503880653881835548) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 119860458373196) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 7453160222693544607756) (lf 15369789603) (lf 15369789603)) (node (lf 1008889888475185176) (lf 855785095410728998) (lf 1008889888475185176) (lf 1008889888475185176)))))) (node (node (node (node (node (lf 155653) (lf 83571944325144) (lf 972878685722574886) (lf 155653)) (node (lf 86321998758028) (lf 954848890426392604) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155454618) (lf 8412724216084984234060) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859747) (lf 6272586616372495335436) (lf 1859747) (lf 1859747))) (node (node (lf 9731907717) (lf 105562176553024) (lf 909835988728627270) (lf 9731907717)) (node (lf 99517413499013) (lf 9150611975841031946284) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 134702523547656) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911055) (lf 6051225691885624573972) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 702645109585575960) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 8486367065097252634678) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131000460) (lf 7305541231908302716936) (lf 129756131000460) (lf 129756131000460)) (node (lf 141303889002688) (lf 7305658333195195957270) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 100615985504407) (lf 8412670144302153367576) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557064724) (lf 1116998268757803072) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769369) (lf 6494019600652427411464) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260721) (lf 101166210138144) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1138823) (lf 1008892084880637963) (lf 7305703380186586021930) (lf 1138823)) (node (lf 12819095703) (lf 1116978477548830748) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 981901274516242516) (lf 106115691372719) (lf 106115691372719)) (node (lf 531485236082262086) (lf 828752500785184780) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 80999653353768227677749252) (lf 13690830859) (lf 7969876249829001691198) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 8486367063997741006900) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 1103490770289606676) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007267) (lf 828752501322055700) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 9150359763266782461976) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 6493929528659879837704) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 7305793441184017317910) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 8486529178191163850776) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091751) (lf 981890279399964736) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154083866) (lf 101164197216264) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162443) (lf 130854232637472) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 1116987274648551468) (lf 855785096081817648) (lf 1409392645)) (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744825) (lf 136354072559706) (lf 141300197744825) (lf 141300197744825)) (node (lf 16711999717) (lf 7969786150348663422988) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046286980775231620) (lf 15033491552) (lf 972885277557784644) (lf 7527046286980775231620)) (node (lf 12416491657) (lf 8265096207105371308084) (lf 12416491657) (lf 12416491657)) (node (lf 396360752573218824) (lf 134702523793446) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 974951) (lf 999900282278887444) (lf 974951) (lf 974951))) (node (node (lf 46732801122309) (lf 8412535036313332006936) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446957) (lf 9150593966940080570422) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 693629114774667272) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 101165404782618) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 8486313007608072929308) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 14227767368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 891787498379329544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3252619) (lf 828755800930730020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 12214951990) (lf 8191246178216592326704) (lf 1105927)) (node (lf 55528894275589) (lf 8486457131592242069548) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161600707) (lf 1026940569324912730) (lf 14161600707) (lf 14161600707)) (node (lf 130857723052202) (lf 7969885229540465754124) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433739) (lf 119856096477274) (lf 1433739) (lf 1433739)) (node (lf 11745452195) (lf 8486529193584326639668) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 1103490773510832196) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018041) (lf 6125012669280108625942) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670533) (lf 954846689523990552) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 8265096210403906191418) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 828752500516749320) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178789) (lf 999900282681540634) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 8043645193033766928412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614280857) (lf 1035953265466703944) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589668568) (lf 7010429357724455305228) (lf 140752589668568) (lf 140752589668568)) (node (lf 810731505138958360) (lf 7305793448880598712356) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 155659) (lf 774704907143184412) (lf 7305766428382346068006) (lf 155659)) (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 1026932872743518284) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778798116) (lf 7453178237092054122508) (lf 6778798116) (lf 6778798116))) (node (node (lf 1138699) (lf 981890277923356683) (lf 1071965575314260038) (lf 1138699)) (node (lf 8412526040113556504708) (lf 7822239241346715402292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 134699301863432) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202832) (lf 828747003763834900) (lf 7584202832) (lf 7584202832))) (node (node (lf 9731940489) (lf 8412417942723020161048) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907620) (lf 1026920777310076982) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 5534689829625983565832) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 7305703369191469744150) (lf 3227907) (lf 3227907))) (node (node (lf 819742003801809030) (lf 119856968712216) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296319140) (lf 9150503900445091135552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622493337) (lf 765686708812726280) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309887) (lf 891806189405683744) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 1116978477548142599) (lf 909828291207708714) (lf 1204363)) (node (lf 35736342749213) (lf 6863008545114027376684) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084410014100092207262) (lf 1008922872280514644) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16577847527) (lf 7305658327697637818380) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 112157702848523) (lf 891817185193279550) (lf 95117487743109)) (node (lf 12416508069) (lf 954862082686779444) (lf 12416508069) (lf 12416508069)) (node (lf 126457663250566) (lf 16443179040) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859795) (lf 7231871355800711905300) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 7453160220494521352200) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326221) (lf 7969885235038023893014) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462601) (lf 1116976278525575192) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 1026926275673751616) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7231979435594699227144) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342667) (lf 972881979022753824) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 837768490630152203) (lf 101166881570864) (lf 4630683653)) (node (lf 11476967587) (lf 11543314476) (lf 11476967587) (lf 11476967587)) (node (lf 140750441922744) (lf 136354475212896) (lf 140750441922744) (lf 140750441922744)) (node (lf 16644882660) (lf 909828289194442764) (lf 16644882660) (lf 16644882660))) (node (node (lf 253963) (lf 15301959780) (lf 972886377069412422) (lf 253963)) (node (lf 1515697) (lf 9150539922645040398388) (lf 1515697) (lf 1515697)) (node (lf 12175256455500821782538) (lf 1103512761730449446) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712130743) (lf 8191210134026410508308) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 7084387477402337886232) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494649641645491191824) (lf 9150620988537844842550) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 792708304429383688) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 972862187813208090) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 7084369465202851627036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614297269) (lf 116555749425224) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008928926708908190) (lf 972852292208951304) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 105562176487435) (lf 7969786163542802956324) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 581639) (lf 1116992772475125814) (lf 891817192172601406) (lf 581639)) (node (lf 11611185315) (lf 123156845821996) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 1026943867859796064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941709) (lf 8781559983183671934988) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 123154362925152) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 1116991671688364084) (lf 1417261) (lf 1417261)) (node (lf 43985633099844) (lf 1103500669249847366) (lf 43985633099844) (lf 43985633099844)) (node (lf 2105589) (lf 747680004065984534) (lf 2105589) (lf 2105589))) (node (node (lf 7822122132367603810436) (lf 1026904284635660312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070630109332) (lf 7453223270889304653832) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211559) (lf 8191210137324945391642) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 136347495825480) (lf 16711622809) (lf 16711622809)) (node (lf 17181712600) (lf 666609716033650700) (lf 17181712600) (lf 17181712600)) (node (lf 864774700399067160) (lf 7969885242734605287460) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 882796791798988838) (lf 548883)) (node (lf 4228112411) (lf 981870488190664732) (lf 4228112411) (lf 4228112411)) (node (lf 4362592311) (lf 119860995244116) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 8781343810401557757964) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 105560632983563) (lf 118759604551760) (lf 614411)) (node (lf 56628540203047) (lf 9150404814656219037748) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1103472078054785036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974947) (lf 7969687075554907602964) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 6641602569237720039448) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 7231790284410349322248) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 10201464856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296204436) (lf 119859653066816) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159866671256) (lf 7305703361494888349704) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227973) (lf 972874282441244704) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 819749693805658123) (lf 1071957877793341482) (lf 1597587)) (node (lf 53330676293661) (lf 8412535047308448284716) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 9150611997831264501844) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15503777959) (lf 7453250294686092181516) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 14227767307) (lf 972881979022901310) (lf 95118293049477)) (node (lf 11879637129) (lf 1116991671688036404) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 134702523777060) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 7231916391796985692180) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 9150395792063801491480) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 12214730806) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 8781325793804024987656) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260687) (lf 972859988790345750) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007061) (lf 8486276978811053899804) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322663) (lf 954875276826345544) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 7969849198544423469064) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260753) (lf 108857020432416) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221568645) (lf 918833285130780683) (lf 7231979457584931782704) (lf 13221568645)) (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 15435956326) (lf 4765294659) (lf 4765294659)) (node (lf 15906660523) (lf 1071957875780075532) (lf 15906660523) (lf 15906660523))) (node (node (lf 647215) (lf 16643981319) (lf 1071967769371213898) (lf 647215)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 134701986218032) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121139288) (lf 7969885233938512265236) (lf 8121139288) (lf 8121139288))) (node (node (lf 117110136283283) (lf 7822284261949826400280) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 8412580091001303466042) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 891787497707929608) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 8191120065332397817882) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 819740901605031964) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639129) (lf 15301640264) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 5534689831825006821388) (lf 53332690018385) (lf 53332690018385)) (node (lf 123154362793995) (lf 101166076264484) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1630343) (lf 12482723851) (lf 999903583229689918) (lf 1630343)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1117018059967430756) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480301) (lf 5682272796012252938260) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 125351842578443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 8412553067204515938358) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 5682227753418909384712) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449862207) (lf 891795194289324054) (lf 7449862207) (lf 7449862207))) (node (node (lf 7822230220957885309060) (lf 7822338305145354944536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 981886980865081402) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 6494001586253917896712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 8191246166121964421146) (lf 3326247) (lf 3326247))) (node (node (lf 17594132414484) (lf 1116978477548503068) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 8486457149184428113996) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504023779) (lf 5682272791614206427148) (lf 15504023779) (lf 15504023779)) (node (lf 954846693215076376) (lf 828755801064947750) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 7969885243834116915238) (lf 1138821)) (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 14227996756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808365607) (lf 891789696731185164) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 1138760) (lf 1071975470918910040) (lf 1663115)) (node (lf 10847144912193109417990) (lf 864790089333997620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 134699570298892) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 882786895388737556) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 7822194189957278826520) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 9150503894947532996662) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 8191020976244990836744) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 972878684648833046) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 9150566928849641881624) (lf 48929945346057) (lf 48929945346057)) (node (lf 531458844581576742) (lf 12885819456) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1117015867454554264) (lf 855785093397463048) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227975) (lf 111063023042592) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 11543863340) (lf 891806190077001770) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 7822257251347178405932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584112) (lf 123159932829786) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941383) (lf 828759097855049740) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 1117009263874179083) (lf 8781650082664010203198) (lf 6346382602072256233604)) (node (lf 1368201) (lf 8486421107193269551156) (lf 1368201) (lf 1368201)) (node (lf 48933703852101) (lf 1103500666968145956) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 7822239225953552613400) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 8486484158687564480566) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 828747002958528520) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 738675003700281370) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850667668) (lf 810733699665920028) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 1026932871938015304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338139) (lf 7453367386077380771848) (lf 6510338139) (lf 6510338139)) (node (lf 3318163) (lf 118753162035232) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 1116991671687872523) (lf 882802289357127728) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 16040681643) (lf 7969849200743446724620) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 1008926169741606923) (lf 1302673) (lf 1302673)) (node (lf 11745468587) (lf 8486484157588052852788) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 16443179088) (lf 14698537163) (lf 14698537163)) (node (lf 17249018103) (lf 972858889278717972) (lf 17249018103) (lf 17249018103))) (node (node (lf 99516071190661) (lf 8412580072309605793816) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544912) (lf 1008908577555415098) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 396363501956268052) (lf 999873890375434248) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3211553) (lf 891813891624452122) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 9150422815860589019164) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703129) (lf 1008926169741606984) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332622901328) (lf 6124985642184786214924) (lf 53332622901328) (lf 53332622901328)) (node (lf 702645113813434392) (lf 7231979450987862016036) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 9739988966106397196292) (lf 1008908580441292858) (lf 107764488208452) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 981879284283686956) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 134699301470216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584210991) (lf 7305586274501646270484) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 136347495825419) (lf 3288473613) (lf 3288473613)) (node (lf 26391299260428) (lf 7822284278442500816950) (lf 26391299260428) (lf 26391299260428)) (node (lf 129756131049668) (lf 6272523563778688778248) (lf 129756131049668) (lf 129756131049668)) (node (lf 7382745150) (lf 7305649325995941199894) (lf 7382745150) (lf 7382745150))) (node (node (lf 10256524826167014998022) (lf 8486421091800106762264) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 918839882200711232) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 7305658325498614562824) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309867) (lf 8191327230915257237530) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 116558702215196) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 123158993305676) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 675616915288408076) (lf 1892579) (lf 1892579)) (node (lf 1008889888743620632) (lf 882806693175001126) (lf 1008889888743620632) (lf 1008889888743620632)))))) (node (node (node (node (node (lf 286725) (lf 83572212760600) (lf 999900283486847014) (lf 286725)) (node (lf 10537304204) (lf 9150539909450900865052) (lf 10537304204) (lf 10537304204)) (node (lf 104466155389082) (lf 8486511192379956658252) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 828747003226963980) (lf 1876069) (lf 1876069))) (node (node (lf 10268778629) (lf 105557948629003) (lf 108863999836230) (lf 10268778629)) (node (lf 125906229502117) (lf 1035922479812231212) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1103489669972656136) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911023) (lf 6125012668180596998164) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 7822122132363240767512) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 9150449851752004452406) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 7453115184498247565320) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 747680006884605974) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 8486457120597125791768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 7822338327135587500096) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426767385) (lf 828755799051681800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309873) (lf 891803990382395424) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 1026906486276390940) (lf 7969786166841337839658) (lf 1204359)) (node (lf 14966579351) (lf 7822230229749414133804) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 9150566961834990714964) (lf 106115691372703) (lf 106115691372703)) (node (lf 531485236082262054) (lf 7010501415318493364236) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 81000833945388945089052676) (lf 13691347020) (lf 8191237178713918963774) (lf 81000833945388945089052676)) (node (lf 12282355879) (lf 864790092018352180) (lf 12282355879) (lf 12282355879)) (node (lf 113263053914246) (lf 1103472078725873686) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 6715425574329711493144) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 828744803935240200) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 882787995705966614) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 1026904285441196056) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 9150566950839874437184) (lf 105015777091735) (lf 105015777091735)) (node (lf 51683154018330) (lf 972878683709308936) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195211) (lf 882809985133166624) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1116987273641295883) (lf 882806693846089776) (lf 2483134469)) (node (lf 2885984291) (lf 864785693971841068) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744817) (lf 125359358771296) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 855785093665898508) (lf 1892581) (lf 1892581))) (node (node (lf 139275) (lf 15033171979) (lf 999906875724660804) (lf 139275)) (node (lf 1515685) (lf 8412670159695316156468) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 1103489671985922086) (lf 1663051) (lf 1663051)) (node (lf 974903) (lf 1071957876316946452) (lf 974903) (lf 974903))) (node (node (lf 83417800140907063963435012) (lf 8486322012608304431128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 8486529194683838267446) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 7969687068957837836296) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 855768595756744730) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 810733702350274588) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 1008922871206674504) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269373646) (lf 7969885227341442498568) (lf 123160269373646) (lf 123160269373646)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 981884780365135883) (lf 972874282441506864) (lf 73735)) (node (lf 10773132750418740527108) (lf 954857686519414828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235342531) (lf 9150612001129799385178) (lf 15235342531) (lf 15235342531)) (node (lf 129757540335786) (lf 8191246158425383026700) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 12550791339) (lf 1026919678603984948) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 134703328395332) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956054201) (lf 828747003898052630) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117110136348821) (lf 10201137176) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8412670162993851039802) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 7010501413119470108680) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195173) (lf 7231979445490303877146) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 8265006121918684200988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 125351842578504) (lf 12953526425) (lf 12953526425)) (node (lf 15101313240) (lf 7231790286609372577804) (lf 15101313240) (lf 15101313240)) (node (lf 819738704393715736) (lf 882795692287361060) (lf 819738704393715736) (lf 819738704393715736))))) (node (node (node (node (lf 286731) (lf 810733703893778460) (lf 7969849215037097885734) (lf 286731)) (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 9150611993433217990732) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531914428452) (lf 693631313797922828) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 106507) (lf 1008911876090232843) (lf 111063023091786) (lf 106507)) (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1103500665089097736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584202800) (lf 7010456383720266088468) (lf 7584202800) (lf 7584202800))) (node (node (lf 11879456909) (lf 8486204919017992585240) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907596) (lf 1035927976699035702) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 5682263782215928414216) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 792716003158392854) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 123155503644696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319124) (lf 116561118134336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762026649) (lf 7969759126551875895304) (lf 136903762026649) (lf 136903762026649)) (node (lf 3350935) (lf 101166881308704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 1116978477548142603) (lf 101166478917674) (lf 1335435)) (node (lf 53330676293663) (lf 7084369473998944649260) (lf 53330676293663) (lf 53330676293663)) (node (lf 864796144299327662) (lf 9150593983432754987092) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16040911047) (lf 7969741114352389636108) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 1117004866834595916) (lf 7969885257028256448574) (lf 95118293082253)) (node (lf 11208532105) (lf 12080185396) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 16442327072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 747678907372978196) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 8412526029114077249560) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 123157516910646) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 675614716265152520) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507017) (lf 6641602571436743295004) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 9150611986836148224064) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178833) (lf 999903577189629984) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 837768496066019380) (lf 972878686393663536) (lf 9463472261)) (node (lf 12013838499) (lf 1008900880974020652) (lf 12013838499) (lf 12013838499)) (node (lf 140750441922736) (lf 126459138850916) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960227) (lf 101164465651724) (lf 16040960227) (lf 16040960227))) (node (node (lf 385035) (lf 15435874315) (lf 999907975236288582) (lf 385035)) (node (lf 1450121) (lf 119858847760436) (lf 1450121) (lf 1450121)) (node (lf 12175256455500754599946) (lf 134702523875376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781943) (lf 7305793440084505690132) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 837753098406936600) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678096) (lf 1116992771199991862) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 101164196823048) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 7822239228152575868956) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 1117009263874179144) (lf 12953526455) (lf 12953526455)) (node (lf 123160269275294) (lf 999873890375827464) (lf 123160269275294) (lf 123160269275294)) (node (lf 9060286475) (lf 855785095276511268) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1122439) (lf 864793387331960843) (lf 909831590682116158) (lf 1122439)) (node (lf 12148056227) (lf 125355869110316) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 972854491232206860) (lf 1941677) (lf 1941677))) (node (node (lf 1433759) (lf 123152819290123) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 837769591081353270) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633099788) (lf 134704670638160) (lf 43985633099788) (lf 43985633099788)) (node (lf 2105581) (lf 101165136347158) (lf 2105581) (lf 2105581))) (node (node (lf 7822230220957885309074) (lf 1035911484024619032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 738665111048454152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227943) (lf 7305793443383040573466) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 954848888547246108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 7969660049559096819724) (lf 1859683) (lf 1859683)) (node (lf 83571943997464) (lf 8191246171619522560036) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 7969876236634862157862) (lf 548899)) (node (lf 6375596059) (lf 8412724189696705167388) (lf 6375596059) (lf 6375596059)) (node (lf 4362592303) (lf 123159530176596) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 765688905285763084) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155211) (lf 1116998269764829248) (lf 122058139484240) (lf 1155211)) (node (lf 10846928735012479320070) (lf 8043618184630142189620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839556) (lf 1103473177566429196) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974931) (lf 765693303332274196) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 6715389545532692463640) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8043699250522946633782) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 7305577260705321746440) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 891813891356016662) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 136349643374616) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554264) (lf 7453277314084833198088) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3342661) (lf 104465953177632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 864785690750451723) (lf 8191210146121038413866) (lf 1597603)) (node (lf 53330676293657) (lf 819749697698054188) (lf 53330676293657) (lf 53330676293657)) (node (lf 860289795624386718) (lf 1035944470044786772) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526599) (lf 7969759128750899150860) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 14228217940) (lf 999903577189777470) (lf 112710479093893)) (node (lf 1450151) (lf 7822338320538517733428) (lf 1450151) (lf 1450151)) (node (lf 48933703852103) (lf 1103489671851704356) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 792714903646765076) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 6863008534118911098904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 693629111553441800) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293455) (lf 999881586957221910) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007049) (lf 9150359765465805717532) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322647) (lf 13690830920) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 8191210127429340741640) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342673) (lf 972886377069330464) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 954862086109429812) (lf 7305766433879904206896) (lf 10000375941)) (node (lf 15235080355) (lf 8043699245025388494892) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 136354877866086) (lf 5033730115) (lf 5033730115)) (node (lf 15906463915) (lf 7231979437793722482700) (lf 15906463915) (lf 15906463915))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 999917870841004112) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 12080513076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 1103512762401538096) (lf 13758980291) (lf 13758980291)) (node (lf 991350) (lf 8191246162823429537812) (lf 991350) (lf 991350))) (node (node (lf 86321931657349) (lf 105563317338136) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 8486367067296275890234) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 909801896485847048) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 7305703371390492999706) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 9150404801462079504412) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 15435874376) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 5682263784414951669772) (lf 53332690018337) (lf 53332690018337)) (node (lf 126452897726475) (lf 972878685588357156) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1122313) (lf 12483387450) (lf 1071961177267748926) (lf 1122313)) (node (lf 125906229436579) (lf 8265123224305089069100) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 1103458883646619656) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 675621310113693716) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 26391299309604) (lf 8486340043499488362550) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 630578716770140168) (lf 112713566560397) (lf 112713566560397)) (node (lf 7919747166) (lf 82468741054486) (lf 7919747166) (lf 7919747166))) (node (node (lf 30238247673875) (lf 112160387203096) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 828753600028393480) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 909811792493494298) (lf 3162411) (lf 3162411))) (node (node (lf 17594132414476) (lf 8265060165114212745244) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 954875278705459276) (lf 34088820228122) (lf 34088820228122)) (node (lf 1876195) (lf 828744804203675660) (lf 1876195) (lf 1876195)) (node (lf 10201653272) (lf 828759099599880230) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 8191246172719034187814) (lf 1204357)) (node (lf 10671579287) (lf 1026906484464451612) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 136353669906516) (lf 106115691405495) (lf 106115691405495)) (node (lf 56631493189671) (lf 909804095509102604) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 123154362794056) (lf 1071978769453793374) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 105565196386356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027628456416746422278) (lf 1103472078591655956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 679987) (lf 891794094777696276) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 94568200896536) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 675614713043927048) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 999900282413105174) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 531458844581576726) (lf 136352327729216) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1794139) (lf 882806691161735176) (lf 1794139) (lf 1794139)) (node (lf 3260743) (lf 12348686368) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 7969885246033140170794) (lf 1409359877)) (node (lf 87046201075363972919787536) (lf 9150422824656682041388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362584096) (lf 125358956118106) (lf 4362584096) (lf 4362584096)) (node (lf 135805726941351) (lf 7010555458514021908492) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 1117009265149542484) (lf 891820483728162884) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 918833287546896436) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 1103503965503078436) (lf 44535120437257) (lf 44535120437257)) (node (lf 991351) (lf 909828289731313684) (lf 991351) (lf 991351))) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 981884781841825846) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 7010456377123196321800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227925) (lf 747682203089240090) (lf 3227925) (lf 3227925))) (node (node (lf 972878684850667656) (lf 98966515908636) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 1035940071326974024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 882780299124572168) (lf 6376087631) (lf 6376087631)) (node (lf 3342687) (lf 122052099571744) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 1116991672963498036) (lf 7969876242132420296752) (lf 13221666949)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1008926170815397978) (lf 14161584323) (lf 14161584323)) (node (lf 15235375275) (lf 8191210129628363997196) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 1008926172627337306) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 981883682330198068) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698504387) (lf 134704671424600) (lf 14698504387) (lf 14698504387)) (node (lf 16712130777) (lf 999880487445594132) (lf 16712130777) (lf 16712130777))) (node (node (lf 117108257235077) (lf 864774698855563288) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 7822338323837052616762) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 6125057697579801018376) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244321) (lf 909828290133966874) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 864776895194464284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184565) (lf 1026940568519524424) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332622835744) (lf 6272559594774731063308) (lf 53332622835744) (lf 53332622835744)) (node (lf 702645114081869848) (lf 855774094523088932) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 79791760533807327459983364) (lf 102262098051083) (lf 972885284000301124) (lf 79791760533807327459983364)) (node (lf 12148056197) (lf 9150566939844758159404) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 1103472077786349576) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927759) (lf 7453160227091591118868) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 6346382606463792283672) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 105565330604086) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713499443340) (lf 6493884492663606050824) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249018081) (lf 738672807629848598) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856673923078) (lf 918817894384107544) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179428) (lf 954868679756546112) (lf 3557179428) (lf 3557179428)) (node (lf 66526426865689) (lf 7453232278088559411208) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 101166075904032) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 8043735265026314502172) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911211163) (lf 125358016593996) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 693631310576697356) (lf 15504007363) (lf 15504007363)) (node (lf 1026904287253135384) (lf 891813892429758502) (lf 1026904287253135384) (lf 1026904287253135384)))))))
set_option maxRecDepth 524288 in
private def p36641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaae03982aa85d7026c17550ef813643ba2b6c6b90ad9061e0388186831f01c40c740bf812e02fa05ec0970179030e04b80c2831301c40c446198d6e18622b8c6b90ae115ae35c856a8adf1ae42b7438f8d760e3a1cac6bb07290e3635d838c8dd71ad437550e78132439a0f0c09903c1077e04c81de83cb02640f244ab80ea12aa256c0750959441635d9104a44f118c88050df80e6437a3bbc77705b1489636486a0a447064490f51cba39601f2910c6030071487e092818b80e2062a8d0c10323410636038818ca3070c6c083843b06911de68c18778a43b085439791bf0471471633a84fc8e5f085403583992389035e06b850d0bb21cbc3e3875b0f5e08fc1a28540895f01d4257521b85ea099a90cc6e90b35485e07085ce8f1b19bc18747898f7a1e323b7c76f0f8a1e2278cd00107323c6290ac21922c51eb63c787ac8ea31f1c3a84773811e03f417a804701491c4600c87110ee5484e08b819302f5484601a801f0925483e17a80fd229d0a660358298811701bc04540d78216143406b47358e6a035a906c06b073245f24ecd1970151272e4e5841513b1482e1a980f48e831f043a052098d1614fa903c10f040d48163cc87168e2b019c04a871523dd480e1ea83bca40346fc11f51ff88b2133a8bed17d01ad454618f91508f4f1f243d351f981360cac07a479d80ce035c39787c70e2e020400391e28e67035c39787330f8e1f1438b879d23f2127a8fec3b3086d47ee25f853ca3f3002404049df8876277a8fbc39922c547d601e80a8a3e71c6c3bd51ef8a12019c22c91eea3e3019c8f7c4b909411ce639c80d6a3db035c39787c70e2e02028f5c067033205f28f4c40d047143e62ec90f8a3cf1c6c3d951e58e5e035a8f1d15305312bce20a8af2a3bb019c8ee51e18e361e0a8efc1010107019c04151dd808201f28edc19902020c648b151d98bb2231a8ebc06722e9475621d834ea31317642a1516380ce46243de8773052e004c0039162a313019c38f874d231145f68be829c8f171f043c5516b81ae45ac11f51d3865e46e28b7c01901ae45bc385477d8f7a1df28e8c125239f01c411381888f2b1f143ca51cd849a0c3a3d1c78f0f45465e8cb80d68e631cc406b50f981ae150c87c872ea397469c11c51c980ce03e4052807f238f1c6c39351c5823e05ea8e1c22123830cbc21942d781260b5a8dfc7490ebd46f63db878f0e5946ee3be87bd0e55467e04b810f060a467a389c7130f6d1c463de87108e6f1cdc06b510f86c60e023bbc777221e0d221fcc36307f146e61108436a36f027c10351b586ce106c1fa473d8e7a1f2438c51b386c60fd28d8c5270b9945e60869178a29303740719148a35f0d8c1bf51ad85b2035c8b78778a3571f1c3bb51a98f8a1dba8d3c75f0e371f1438d51a180d646828bfc1990471060603480d722fe06028d2c0f1086d468e163830ca34300fc03e47258f921c928a6d14d0695467e02c80bca317024c035824923160b643b6919d8f921de28bed17d0edd466e035918aa333082c0f680d7014e465e39787c70e45465607e82f5069545e604b804f01791dae027805104091c563d1871381ae1c5439c47098ed61dcc38487130e2e1e848bc51938e66035a8bcd179010146463e2879ca31f089403883a7031946363b987bd0f41462e1248298a2f7047c8bd518980fa00140bd5187814a0d248c2c72523071f243c05181a2fe035a8bdd17b01ad1d263e28748a2ff1d248bec7c50e6545ee39a910902f51e1e3898786a2f3002425047458f8e1d128b3c06922cd45de0348041020206648bac07d2297035c8a587168eaf1f043ab515fa2be1daa8b9c21302f545c63e3876a8ea71f243a947998f8e1e62387c0d70e661c3c3ce849ea2df1f24398516d8eb608ea8b5d14b0eb5078e04c81e2a2d310dc1978450a2cf047c8b2c0d70e661c3c3a4817c8e971d2c3e08770a2c705ec03e91618e8a457e3e38716a2bb1d748adc7c90e79456615b8450a2af1c4c3b95155821208e28a9c77301ae1c4c39b41e78132079a8a8c249052d079e09681e6a29f0d248a6c0d70efe452e3e3872ea293015c05e51478ae61b528a2c6c50df1450e04c81e6a2831b0436b44318d7e1be2217c43101de10ba89fc0f10865095e12a82570d6544f629c85dca2770d6c2285139811206fa89bc0b10a0907d60e281f4a26b1afc37d51318d7644c2899c33f087944c61b4838ea25f08a4219912d81e6173a895c6cd0d6a1c041e986eaa253094401c512782b60802892c235087d448e36386faa2431ae41b58161071d447e19a82eaa23b19c424284fca23719b426c84fca2331b1c20a839ca22f007c01a848e9cc3398417a905ea22b0e24094816aa1eb118c87a5113824a05aa888c76b221f1f1c3bf510d81ba03842e4510b8a46089c2e444a780ea129a884c7c10e9512a625491078c5618cc359510586d60e32881c0e701da00e2128c24f04a21aca880c0750a3a129a87fc52701e943f62848540a1f704940b650f98f8e1eba87bc3310d1143d604e851d09c143ce38186f28b9701d422d84a88b8f172c07885c6a1e30a2c13b8038a1df094c17550ed8cea1bca875c12b026a0802874c6bf0dad439e09a81e08db31b0c36c50e58a96153401c50e3868a1a4a870c367081a0fca86fc25306660aaa86ec34505ed436e29a85391811) (ReplayFast.packedGroup 6 0x471c0525263809a498a9c6c09b066a03d29c5c66d0cc54e26081807ca70f045c08f8dd6a70b04cc8a153838e161c628b2c06922c947ce8f982d6a7030bc49bfc24905ad4df60308038a6f717fc36786b2a6f30d6433a80b3061d1de618b83490ef20b5a9bbc317048e0bbc16c53758d160d3a9b9c21f025a063a9a1c51d26854606106918102fd4dc611083ff066a10b29b7c3ff223d4db636683cd0dd54dae05184f2a6d3102c9b3c2d508054d961839363821e03029b0c41f06e2100a9afc32f086d4d7629390f6a6b717c430653598b2217a29abc35508a10f961f2935582b20e3a9a9c27907194d460b083dd071d4d3e38086f282eb049c0ef416f82ea007c0b7534d812202542d3534b866a10d29a4c5490ad54d1e2c59334a68b149c344534388c612ba9a0c5750ac14cfe0478093092f098c17d448d891a008c24b533d89ee125a99dc05b09ee4ce622e848ea66f1abc30c53358a9215b2999c36b08114cc62a4856ea65f10441fb532d811e024c982532b850e0e4a994c36b07254c9e05d8206a64b0f741ca53238d7e451a990c28107294c7e1b08415073d4c762428618a6370b8c20453198bee198298bc4d90b614c560ec85b2a6270d7c1c045a78b7a169a988c6bf0da94c3e19a8432a61b05942b7530b8bf617e401c53098a9216c2983c16707254c161a282f8a607050c0fc530185020e3297fc6510de54bf61f38450a5f70b8c33152f98d6e1bca97bc1b504014bd635c86f2a5e70b8c20152f1812a023c97652ef86aa112a976c53709dd07de048808f046a07da2d4c5470b5146e619a83ff23711e8603587a12322455c8c9800f05314bae04a85150f794ba602d80bea5cf1c943cd4e43820a03e40818e42a5cb1284971d20501011f26022806901f64b8c3e487450e454b8e0f880a4a5c30c6c21d841ca5bf17f433052dd863610ec39b878908394b6e02184b509424b66902807ea5af013c05f52d5843e04b40ef52d38cea140a968c5ab21cd4b3e07085fd24bd4a3e052928f04754b36099836b03bd06a60d48186a59708641cc817aa59303fc02484eb01514a163359284a58f077c0f181350b611c463888298a58b149423652c3844a0622910c04101013cce30292208c7b167c2e446378c6e18f43594edb8b3e174273fce7f032a068c7994e7f9cfe067476d52c188ce1194359515fa2be0a62397c3990e5e1d2c14b4f199e3241ba914c125034e06223c5c78b24514afe2a385a2a57b09148ee915f052d4aee1b4838ca57314343de52b780e2089407a52b5807a12fc275807f2567471c05352b18cda199a957c5f10c1d4ab607c803d00f94aae1f883210ea246ac955801305b54aae1f88215038d4aa621992a7886a4a961b88408a547108c07a52a1845243fa94fc16d02ea04a41c6529d8d124a6e2fe8666a533176c29e529788aa127a94ac125031d4a4e01a84a6a52308ec053928f8e4a1d72946d22f09254a2e293925ea513148c25750ff867a43fa943c52309594a162fb8666a5071cfc3935281844a47d293fc4c30bb6020c93ed1a7047549ee22d92798a46129a8ddc2f3237548de91b8716a4ef13ac0535275891e124c939c6710a0149c62ed823aa4df0d8c1f9526d81be0374219430986121bca222c4450de549ae22d84a6a4d300dc248526786ce0fd28dfd1bf02f945b63de916ca4cb00cc14652638aae0522930c1e902e5497e19e8688a4bb0bb4060525b844a063292cc2510519495e38d8080a4ab14942e5525388aa1282928c66f0619493e112924d824a061a925c33d086549263d7853ca48f19b43795245806604bc1c7828ca487102c21f52418c2e124a91fc3ef087210b291ec71b010548ee38d807ca473082c0f5803f239548de3a287c6a46b185c919c45b092546ee0238247014a46ec16c523181260bbc1238776a45f118422f86b2a45b085c3de522b80fa45848b95213867a10d2907c36106fd47fe18c918781fa011c17a9186a3f711d4276c53509d947d60928188878746a414b43bb87761aac1e151f185da138c06051eb853a46368c684a081af042c06b4777862e1dda8c3c08f230d4796047920e93b3023c4ec51e380d6478a8bec06b22f9466607d9198895301d425447158a221c52384c06d0e1145de1069176a3b704148fd51898a1a46228eac31b23a9472604a91fea317023c8e447c9841a484a3e3c20d23d51f1610691da8f87142c8f847c1811e47d23dfc31f23150206033808080fb019c03e407f80ce01fa0e3c091038d0a5e03582968153023c05442d981260b620e4c0910391073604881cc894301b425040a5811e0292265c0950995127e036849e894701b425141cb8122072a14dc06b05350a7e035829e853b01ac14e417d80d205f20bfc06902fd05ee034817a8993025426444cd812a1332053c08f014d02ae04780aa85b7024c16d44cf812a133a00cc7c500311cfe3e2873e8f7b1f1c8f247078f8e1c1a3d2c7c70f491e3e3c787be8f731e3c3dc47b78f1e1eda3cbc78f0f2d1e4e3de87c28ed31ef43b447618f821d82385c7c90e151d9e3e487928e1b1f243b340198e1a0062385c70b00311c1e3838018a397040403391caa4530fc410a8321083945460359150a2e7047c0349172a23f026c88f511580ba4452270c09d09c1031604b80c48183025c06043918d760e421c9c6bb0725)) (q (ReplayFast.packedGroup 6 0x156267accf51a2233c40f68d0e99eb33d467b81ef1a6d33d60f881eb19e950861318610a507029c94181488fa301bc04780950fa2340427b8da2a83f1f4c8b2541da8323682972c017000e4b92a0dc4770ac1500e03881b89a2b01d468a84b9097e3b3a68ac07500de345c2588d1491a701c403794028f9722643e588c50a72234a0bbc17902ee45baa0cc4b9097e41e2a0bd2e7014d5056015801b0c2a124aa08c4b92115503e0a08560a7fb502496dc07500de374c25c90d0852b477438b82950f79200622a92da8fdf01d4039806f096e130c6be47cba81e0fb49fe9411281e01d4039807100de0b341638649282a373479a9021219a3fc47de906703321fbc18c87cb100212748bb54158fee23142c18898a8271d9c23d541187d2503ea049096a81b1b14a05c6790ded502607680e90b9d501e6d3819b1a4d4ff607680e90b9e4ff2a01d4012806344c038806f280b064c693540380e250040378d4ea80350040cc819f1cf1500674c81951ddd4ffe69781931a314ff63749096a7f706647d153f9a116188484f489f882a448a442c1d904011fbe44f87ef046e22129fbc11722c9203e0cc819f1d011cf60a4873d00f91f7640787dca7eb01d4038806f1e2e36840cc8f9aa66f19cc143933707194fce038806f1e3636940cc8f9ea7e31c743cf84b9093e002403f52e1841e4b829f7c31923c51c263848298a7db1ab4358825ca7d70dc420253e9843e4f9e0d78188a7cb1154259849ea7c709149f0c3270531495e29e92570f654f7e027810d01151e5628484e5099211ec3ca87a8a7bb440c25753db8a4a12ba8fec33923f94f6627b877b88ba138216cc0470646091c17980190ef60b629ebc5ab22854f562d081cca7a7024c0488d8d07fe35129e8c06904361cda235c46b0d65270e06d80d908ba017c01c492f8b5a43d214fc31f053d215e0fe81749037080c103812722851fce1e7844c8fc71f8c3f9890d028228023f9c13d028626123f1c92f138604fc56347dd8fba1fcc0a187e2901f215c40781411035215e09f813d10ad4a6e36683d70dd549ce23b855d0d36183a8afc3cb22613f2e23a860a9e87080c100805701813a2e26c85029d0b17c43054e3f8dde134c2804e318dde1412473c36f02aa0e4a464c415087d230e02d80c4916f027404d929a913b112c43bc33f0d1d21666bb8ffd096a3ffa2e4c8590b9121b604b809b0ce60a1c1884859812e026c1aa82790615207e13c83948fcb457c04045c990ee21b42e4889d278e207c3f287031d0a4f1c45986eb0b162162459c0e701ca027404d86a70d96236a42cc02d003a16440b693c301ca038c21b8858914f0d9c1f9489da78e21b471f87e5109220c444e809d01364a1433686670bfa193244ec09d012e026c04c88b301464a14453889d11cd229e47c88b301ca038c04b8031003a207445f8495086e11e420d8e56913b0714703483d85ea38c22e4d3c711921f9441e881d0b92207a41ec83d103d172607380e30132230c2e48e8a907b1f9404b8031003a20f445b889d1c02229c0518473091e3922464c09d013216ec2da88c89e7b14d434648c9918616f44644e97813a02642da4e8d88b245ba745c1c51ec93a2629c868c9d0b03940178649055539d604e809724e521b671f886d0e021f9407280e3086e113271fcdff10c9380604e809b250a025c018801d0cda380270dc4790c15236e3448668909719dc37c48159d323a340f68de28fcb0fa446d87e5102a212c41e4e0382820e02700c4930a05212e1aa884a90b321649df83f11c05212e04b809b0616097c1ed86d70d8646bc4254dff8d861b5a6fac3611be921861b08380909f025c04c82048fcb1f9440ac86107ce0f6c3f5884f06c24f1c40a8df5827a0e023f2d3c70fca207a3ffc263235d1f9601683e7003a0f6c0b582ed2786027404b809b005e026442c8e1b1c7e39d46fa8dff03261f94942828d0ffe098c7004e1b87ce0f6c016801d02d6216407280e3012e0fc421b8e1a9ceb0bc417981f11e860afc79e4e3f812e02646eb82f105e63a2c15f8e849c07025c04c8e03277d389e17982ef1c7d385e71382f11f95216604d8e8910b207b40f78e9690b33a2404b809b1bbe07ac70b481d813a026473a47f5903a21643f281430fe9216609f813d10b120763ef8811028220729e7c143070139d62a485b69c07380c1cc8e751dc607c46fa46298c521aca743c1c51eb1380e04b80991e7e3a1c0f88e029d13025c04d80991c0a3d040f88e8890c7106c2088862a79b09e418853bf812e0264747ce1b1d1d3a6e361839e9c374efc74d81ef1c353a3e7478f46a7971aec37953c98b7a16929e3c097278b026410153c3805a038c0c74e0f83e207ac70753c18a8e156a747ce8f03e238229dfc1eb03da3792711c1ef1c4521ee2de887aa77b45840bd53bb80b603029dcc25904b61aca7d3c093062e1cda383c06b048a1c1a7b3cfa703da3d9a9dbc325043a464a9dac24504cd4ece1ee93b182ba0e529d7c4e509d639629d6c10f05fe03029d5c22107fe077a9d4d07f097e42529d3cec1097e3aea9d2c52509594e8e01a937b21ca05b29d0c05301154e7e2a385a4a73b4e3407a809908114e6e1a2843ca5b34b6424f53998cd219b42705397807a139c05353958b4213229c9c05d02e14e46109811f038d48ee91d8726a71f) (q (ReplayFast.packedGroup 6 0x23ec73e8d6b112d39f638180eb01d201d473e8fb7033a47dc95e8ea9a15a0e5c21a4e7d80ea01c477a4d6b8632040c38180eb01d201d4038843b215a10d41cb87c5257a06947964897a1d2225a47dc6ff0a5e43a447d489385b21f2c03a807100de36f473e8dc70fde371469582c71ad609142f687030dfe0b346aa8d95033604247548ee108763b5429788929dc301bc03a80eb01d236bc1ea84349cfb36f40378e7d1b9a142c1638d710bda01cc0378d83048a01c469880eb01d2019438186ff059a356c6cd820d02120c6476a8db5086a0e5c14b91a923261f6c3ec868b08613b5618c820d00ca0e6421d82970f9a454a73ecdbd00de03ac0748071096e12cc6978dbf1cfa1c0c37f82cd1ab236640cd8ea921d2225c21d83d5086a36ca754c7ed101210ec89a4e7d80de3234015801b0de6370e30a866d092136f603a806f1b42369c25b8da49ae7349c6d38d4f037e50c23c0c70d0f0135be17a914c99470c6412282f513b202a424e8727115f46a414c462380e601bc18c83171ae5187e015801b0d721adc24942d98c3e328c037862305b2373c6d484b1036a1ba46e185690b310b6665187cb0c3e188c03785e305b212c445781b50b1a3214a158d9e915f01bc015801b1ade22bc7978d9e9adf01cc037802b00363cbc6bd48af80e201bc4578d6f1a52354c10681090dd2142c0378dbd1b12024c33594289b7b01bc3358657285202546de4d6f8ad25052457d3cb004e006c97a817085b31f2c2f1861f00de3234379866d0c46187c0378ca31b4a3aa42b48dbf08aa1ba40da80711a5e036c032801b1cfa22bc0b3838b017e35bc684808f1daa372c2d68d450ca2195c08f8dd105b2363276ac4e9114522be0378027003605ac4578ed50b5a07f46e584e91a113b5606d866f1e8522be87488ae9d531ba40da85989cfb03b407485d08c47187c03780752876368230fc5730f96328c311807500e2187c25f84b51cfa16342c58f2b1f6a0664a1e4e7d896a12fc237807500e2009c00d901f1e5606d40b8816d1f6a0e2c0f481010332083476a8fea8c3f1f2c651862300ea00ac00d8ea90bc6187c0da858d1cfa124ca0a92f884d700ac00d84930c0e040403a807300e2009c25c8f171ffe08347a48fd3008209148ee87190e3a1c343b0826b04760df4930461f8f96188c6518ea90bc601d4015801b0c3e3cbc73ed41920f9187e65187cb0c463aa42f1861f1cfa15cc770810100ea01c4013801b02e205b435d838b03d21bcca0a8ff309723c947f78fe49fe704040388f271fce3fbe1068ed48c3f01d4015801b1dae3ee42b48493091e06d430f4fb99f3e12e47cd4ed79f6212e47d94ea980ea3b5c7544f2f8ad2124c247861f8ce2187a76bce7d00ea01c4013801b02023b5c861908b1e5e15a40da820d02e205b41c581e91daa3fba76bce7d09723b5a770c58b28793b5e0808071004e006c86390971e6e15a40da820d1e9205b47f981e91dab49f48ee4e7d80ea01c4015801b1cfa15a4249848f0d6e19c437985e31d52066479784b91e6d3aa67df84b91f7139f603a80711cfa12e4a1c8f249cfb3c9c0cc8fb29a2f1a641c047ef80ea01cc80e87ef203532967f684c31fd5328e31188c5194601d40378d171da6130c76a8d15194a3b5c2f1944100de01d468b80711cfa3b5474f81991d7a1ba4a1e4d1d8fe214d44024ca39a3a188c65184b900e23a047608ea90ff606647504ea99d520f9c1668ee11d6d328e68e84b5194612ec25c80711dbe3b4476e85e31d42203c3fb94418b1a50aaa1fc6470925347668e806f00e234346898d112862346ca1dc6e9286743a446b439b8c420c9c8c99191094600540c0839b0da950c60cd87f69a3b01bc68e807118f206ec3e585e30b1a346468a942ba82a1bca3e5c62311891e7e3cf91912212464c006817c8c47174c3e5461f804e006c9e5817082470b346cc41218632019439893ef0e16188c30f812102461a828ccc09123314ff619291f6a5b70b3483347cb8e821f2ca1985dc9d530b1c7544ee180e63abc18c8103048a01c474080e91d42203c10687c523ba47dc1cb87171d9245c490982990c423b82422c6db1089328e015801b0d721adc2498ca29e7f083479f5283807a45d2920cf1503323e62832cf1d03323e8280fd0871eeb12d483e4f498056006c92047418f9601d4037942b0e823684261941921123d2475e85690b253d263a0806f00e204e40dc943a9ccf05242aa85928e8350ac03a80710e8250247974741a8564b6c07680e900ea1d042e78ed68e831f2c29d8533285650c4a1f93fd0b2615540c884bf01d2036c03a8027003600fc08b94091f72430c2b18f491cce1d040f481eb017e3dd427b85b103c11d060398075203e00fc0a487410e3a47748d08fef057e41927a4c1f12505382e7058f4903de3872705c1f103d6382a9fec4c327f950fe96d9431098650ac3e5807500e2166c7968ed5032a50f636d8808a5b703b40749431098650ec0da92daa87750c426187cb01da03a42cd92db8b9e4b6aa1cc1991f6150de03a80711dea065474f543589b219828c0c399064a4602a19c58111ad50c6a15806f00ea50246e4542f8b5a1732a16c67501761412a15c5390f9612dc36d88faa853193416682c70c36364c6b49427848a4fbaa12c1b50b35508e22c84c8a2cf084c8b34d0f8a8e) (ReplayFast.packedGroup 6 0x3ffc7169013017e02f416684f709f63fe480c80950a121f747f783ff1f86403418d91768fbb0b348d1452d80f2045c0f486e7097e3bac0f8819f00ea14b472582cd1c821f5691b91a08a5b03a401381e10dce01d403780790272036c038801b017e02f433a852d233e0b341ca8d6b19b606e46ca94190de61f742f184f70ac616c2296c52d1eae036c00d80bf017a19d4074802703c2083425f819f020201d427b85ad19ca416c86186f30f8a176428691f7072e3d448508ff30fa914b67ab80db003602fc05e867501d2009c10681df0986067c080807509fa187c3798f6f1ea2143429685090a5e432c86485e311d93dbe049809520760ffc8fb90aa9eaf01d40138319064a0c7c82b93ab20493d46106819f020200fc03291749dd707ac0f4819f020201d406d807300e2019400d8e0b1ea23d747758f6f017e083427b8f71059a02542848f5723420c648a54ead841a3ab26cac6e700f2067c09c807500e201bc84381b91b161fea6bec20d02023ab26a1d1c723411b9e03a806f00f21b9c6e38d551afa37142e9806f00ea01c4695820d022e064c0be87490ebe1d3c3c78c8901d2036c013801b021208ec0f481f103d634146a180bf017a078433a859f0de6178c6e4850d0b8135f6037807500e234ac03c8d55041a045c0c9817d0e921d7c6e281091b1608ec0f481f11afa34126c5c5d90e8135f6084806f00ea01c4695820d022e064c0be874d0f0e44240398d7d01b6019400d80bd05da41946c5901f05fe14e42978d950faa0c6439a5065821201bc03a80711a56083408b819302fa1d243af8747233a01cc6be80e9004e024c18f824922ca0b5c29683ef0476077c0f58d42a03f036c00d80bd05da01cc03a806f1afa0bfc6ca8319020e0d2a3f7c1f10fdd3fbe06d801b060202f27f3c09304921c2a68ac0450fdf03ec05346e780de01d40388d2b032e15cc09c81bb83761fda135c1f1252106d6356856e80f301e4135807500de1b9c135807903690b6603a806f1aa635642588d54836b34543f781b505b24862681cd090962340a7f2cd93096236627d8c2cd1a990b6603c826b00ea01bc16c86e79b42367c2588da485b30b642dd86e71d9f1bbc2f54ea980e201bc6948c79896234ba373c0790fde31e437986e71ae534560378d151a3131e6037802700361aec35c8c79036a05c26bdcd7d00f735ec2588d8080f301d4039807900f612fc80d807b097e01e43f782d90b7601d403890871da63cac0da821b0dd20b34830859b0632040c03880751e5603ac0748fb50bd606643e2870323ee3aa2756c199100b49f403e47ed85ea02a203dc07904d61fbc16c807520f23b3c03d8fb100ea41e437490bf1d9e06d40388f250b76066440485eb0e060b343f6880520b639ee345843b086101ee374942480f309ac03884b51cf6490473d807b097212d416c851704d601cc0388f27202a086c3e982c7059a01e273dc4b904d601d480f82d90fde09ac25a8e7b00e61fdc0da8ead059a3fbc75a4e7b8ae601c478a8e7b0dd206d4a1e4dbd872e45f203ccfe720ba091403c849b27dd09ae3f7943b04d535ce2b986db11ad1f5e18c86210fae478a149c07100de084410d8d1e824301cc0378d810212352a03cc319020601947f2919300f2464409084a300260a4c0c04ca58e26150244bc245052d189633c86248fa319e420a914484d71fbc03a806f04d615a41cdcd131d7a12e4760426b80de0b64039807100ca09ac28b839b1b4a3c6c801821b1e923f549f98f9f0082040403e87170f321d140bf87c7001a005414a84a287370b6413585170056006c24784e300de1fbc2dd807300e212e46bb8d270fa2086c6a781090bb223142f586e30b3215cc032819123020e6c46b426b85b201d475e90871f36176403780751b424fd41358f9a8fdf0b642dd807300e201bc6b98d6b0fde329428b8dbd1b3637346988d8302160c643e982c727a235c48ab8245052e0e5c1cc8db5112e3fcc2f24dbd994a16ec03784b70bce36f44624ca580ea01bc2dd8dc51b8e17542f388c48fdf35ac2dd807500e241943f784c31e5606743fb83ed11ae179c2c088c48fdf01d43f785bb00e243348318f2d0a1a0c641638ca50bce3edc2ec87d522ed41966b5807300e2145c25d84b920423cd483382c70436040c7f78ff10fa601e412293ef093604827f9c0eb01d21c0c21a4fef8a2e019410d87d31fcb040c18c87bd22ca1c5c002807c9e5f1bbc2f4439b873610c26dec5d71ab135ce038806f059a35cc03a807100de36f48448f17033a06fc3fb4dbd80e201bc25d81bf20ca1fda6b5c0751b7a35ac25d8ee189724252672cceb097e339244bc06f1ab637342ec88c4912709248f1483b84c60e123e5c2f510750b663e582d91126225c2f64ed5863e466a73ec03d2455225e03a88971cfa35ac03a82cd20c2130c8314e7d897212ec96d9094912f01cc44b84b90976408438180eb01d201c47de8f350f8a0e5c1cc84352169225e03a8d6b112e1fba6b5d08911f7130c8434897912e0c6447d810300ea35ac1638fec9ad706742618d6b043247da6b5c6ff0e0603ac0748075215a10d489a83d51011225e18c88fb02061bfc38180eb01d201d444b8d6b1f6e067426192bd072e0e6421a90ac9ad70c648bb90e90fb523ee03a80711e5a130c79548978632040c37f870301a6)))) (q (q (ReplayFast.packedGroup 6 0x25403780731a960b346a6831900de01cc6a580650c9a186c16382911a91048601484b900f601e43ea806f013e011407f81231aae139c090866d0a01048603780731a960194015801b09221fc430b8d4902423ec2091c0290faa048c25c82cd058e01bc6a6809f1a920c4c3e541238056006c27a866b0921048612283190fda328c3938179078501ee01480790faa1c1c03d81230a1601cc037853b0242352c6bf8ce5012a188c1668d748c4701bc0398d4b041a064408b802702fa45943a4831b0c461d7c6bc823b03d207ac9d58d3a8a7706ec29d85911ae514ee01480790faa1c1c03d81230a16064408b806f1146355c04a88c50e8214ec10d916506323ec2451c07900521f54383807b02461c4667288c485230914388412380de3564091806f1b96144404a80731b02064408b88d680f701ec38381bb032201e408b8029027203b406d807300de00ac00d8291091e13842aa858d114636046ac820d1bf2366467d8319020e342405f82010b5a373c28b941e9147228c299853511d933ee022859f022e356410681f102921cec3a2875111e207246e785ad1a890a466fc87d300f613dc27187070faa00a403c813901d201bc01382911ab2353467b850b021633ec10d82131aba34dc2d6820703c133ee022806f00e6352c18c806513b20bd43a1429180f613dc2718707032201e408b802900e601bc1488d0919f633fc28588d7863210b23c4c5ad03c10a46106819100f2045c0f88d150e4a0a423a1c2c71a9110b61068e1c85231d1c0be407b80521c1c0378df91fca1f5416c8107041a064403c8117052201ec67291bf047d01ee03d831905b2041c1068191022e03a40378027085a4b2c1cc874d0e921e243af92e104720fbc0f481eb03be3512216c06f1b7e013422a82d900f606446d983e7041a045c03780650f9a46fc11f82390ba6235c3a18d8d1fce1cc2148c06f0e0e00a40dd82910a32142c28b85111ba232346e78dcb0e86178c97f429180de1c1c6fc80291fca06ec3ea82d908760a44681807b0632041c106819100f203a406d8065004e006c21684b119ca36b4708823b03d207ac05e8d4105da077c9d583ef1b1209243bec2d70efa3e9a708c20d022e46fa402c39726e110b616c843b00f60c6408386e9041a064408b806f00ca36fc6d98455009a10b48df87311fce363446b823b0ba6201246bc06f004e07a40f593ab1a8910b621c80eb01d201bc9e983d50859201608b87bd0e76399a148c0290e0e01ec0378df91fca0c6416c8107041a064403c811700ca023c02281f1237e08ec2e98ce51b7e11543a187bd05221cec23981488e8701bc07680e90a2e173c6e7407b80e601bc03d4707805201e401f87d503221c1c080880500f91c1e25a84b9007e045c03a80731dae3e243a18e21058e1c1c7c147438e860b1c7c1474380e63e2401f8065048a1d0c27b82cd1f763e4c04a845927064682383c245011e03e48ee87170e8a45c4383817d0936034414c48d383e207ac70841bb80f206ec0ca87d511a606ec01484bb0db5234e46b83ed0fed06ee03c88d3032e04e4038806f0375234e03c813900e201bc46981ba9c3b041c8b24df9859a1f52469c06f00f2064c6ad47d580f204e446987d49b2b16343fb4291808a023c08b820d0fde03ec39387230e9200643de829102f51f56037807100f204e40dc87f68e87036c015801b092203043ea860705da1d0c3b482689b1708346b5c11702f923c610d817c900b045c91b47d581b600ac00d80bf091e07a46b546e785ea0292296c21b02f5046e1a28440805301d408d8f9b00520b347c842418aaa123a116c21927f900a603c807500e2046c77a811700e63e1c09c86e7286e03a401391a106321c5c8d5874525963ea401481e9045a387470593ab03be3e341f79380845b01e4373811b00ea00a40f480711dea045c09c943700e63e1c8d087170e8a4b2c38f87870632040c06d801b017a0bb421f8348805301d40388ef5022e04e4a1b80731f0e468438b874525963ea438c870d22b61c9401f81490aaa3ed403980751f0e040c06d802b003600a425f8ed71e92123c2498f8109c6181c12280a704d2387417682ef017a3e349b78200823701e4373803f00ea01cc0388101033e08b429687d501a2034c106820f1e2e3c147958f0d097e130c67291a11e4a3cb438b87190e3a1c84374917122b61c343b087b7048220142aa81490026046c14b8e9b11e21634404480580e201d40398f050056006c7a4848f09263bf42718607048a15041a282688fab1b9c03c819f00ea01cc038880520363cac83081170fa920163738079033e040401f8ce5100935ae2aa81488a5b08b4373810100f200fc03a80710a5a33941668ead1e2d33962e98d8a8fbb08348e5452d80ea0b34843422d8dce01e40cf810101d2036c03a807300e2009c00d81e903e207ac116901b1e56398c7b9820d017a077c17683ef0a5a467c17f8feb207a4774122831f23e514b601380e903be0fbc03880751e5601cc80d90611eae46848fb8717215a46ac9d5937f207908b603c81f103d21b9c0cf810100ea036c039807100ca006c25f8eeb0a5a3c5c7828df91e4a02fc05e84f705da0b347948f0d1eae025428491a10e2e1c7c3de8787045a0d22296c02703d203a403c86e7097e3bac0ef81f100ea036c039801b0a5a) (ReplayFast.packedGroup 6 0x98c907446b88d211aa91cc371083e101291bc6cf10a9489605184f0a433016405f51fd828639ea8fbc25f06fd39ee73d855ea3e711e42ac51d584fa0c32798c45d1e6146fe0f092a6a3470dc42158402a34310248cfc403044207828cdce091c2a1bd4709518b8c8619324cfc2350462267a8c4c09d21ca15ac2b6845d02a600e28c0c2330bc133ee04e803902d633ea786cf0d13d1457e0788434a2a7121c986514b879e0eea89ac56b0ade163c88ec12702d543fe18082ff05a543be8a18202a1970cd4864c2210865431e09c910ea18700d4011817087e710441f950ab8afe1b52832c6b50055418636384150df1416e2bd9310a0af050c887503d88161be281dc3bf204b087c09681e0a03f070c2025019846a07ea806c5470abd3fe63748d4e9e1f0d547874ff38be20d849124fef88560efa7f5d3a71a253f9e8268f8f0bb241421f5c3eb08993f962de8c149dd715e47754fc38b022f127ddc1430282240a7d8c06109253ea62de91229f4f4ea46d34f938a8e4f227c8c7d9037d3e3611082029f0f1ad49a74f8383b2080a7c0c46f0abd3dce205926e9ee30d541894f6f89120a2430c4f579d723b1c37a8ec49ea328940a18c3a9e9b19e48a24f4984be0e1279bc14307093cc613e86189e5b1b743594f29859e0c4a787c27d06253c36119895c9e0b3b0474c85d91d893bfe2ba8aae9dfb049c0b94ef58aea15dc5ed4eeb8aea259a76bc1430ac13ab620891b29d530d5c1894e9b8ab639ee34f83809ccf08d42f04e41820a495a716c0fb251d389e113818e9c47041493f4e1d824a49123bbc0930eed048e083812282f303ec0bc46258d8a189270bc10527e11e5622b87949c23389c70b4dfd88ea3a126fcc10b26e9374603593b68e5f0c943974715820a1c523a1c0970e8503b633780ec8fdb011c3f64dcb842e4f526cac0412769363607f92769b1303fc95a4d75833e48e26b9c1092311357608391d49aaf14448e44d4d807a462a29dc5090a750a4e11182929a87088c3c4407b821e01ea3f7c0450fdd350611291fc9a6b04b49f44d3387b64c823e0c0f90f81348e1b584029a3b19ac98c474b84461d2a68ac15922bd226e11192d0908b0ccc87742fb913619ac47a88450cde210413182fa9a07016414642fb811e024c17d884099f711742b74cf78c421c22679c1d90b6933960ec8ca38b661ac420448ed8122024c1fc48ab8a4e228e19b80f4913721144558095011e228c44d48d782720e12469c1d90dcd22ae33588d30cda22aa469d33f0cde19b441c485586e20ef2429c6ef10a921164298844918b162c3754853812a023c429885b114714d427748558ad61aa437548458cda2152404d3990cc51fee0cc93fc8fef1ac41e047f1a2c201fa3edc36b08091f660c6929503811c269728708853f092414f47d780ba05ca3eac907120a15ec48947d391a6388c7a647cda802369a3e5d4011a4e50040cd8d4e8ed330e423c8c10874700f41d1474b826a4f5a3a1c06f021a43fa3a0c74b02fd1c461228325052d1c1e08692d68dcf15242d946a1844605d2311c6b3245e187e30080388a77115c27284c889eb102421b43c38c5e4f6a1d1c0f9271e01f216cc1350b5e450a149c51f285d0a46336860309ae1982135c03f271106a609283a303510486112843481db0b8c18640eb8cf21be206dc70d0ed901ee17f807980b602f2039c055011501961b086a0805318849f0401b803601ec014807100ca12ec25c8f3480cb01c40378d31096e34ba015c6ff0de5006e038806f00f600a400d8d1f097201c477b401b81d601c403d87d5005201e4039826b007e12e40cf801b09c600ac7838dfd059a1fbc6a18f0e8057006c271819f020212e403880ed01d201cc03281211e0e13dc1668f311e1e025428884590632468438b87a50f7a1324108859f0b9a3cda00dc19f020212e401f807101b601cc015801b02423c1c24886070c2e0b3477f8f0f048a477438c87250e1a048c134925d1bf909ae037807b00e203ac3888d2e824707c437340eb8ae601c4037807b0faa00a4015801b0242048c37482cd1a4a03ac30a849109f619d41638cf31a420bd442240eb80e201ec03781231a5e1f5401481210c3e1ba41668d2500e6348c1638d21048a1bcc085850b00de01c40398d230e06178c68f8d33052603ac30d93ef0fb61f3473d87d881d701bc03880731a4603b407586890fae34d2091c02900f604842b980710faa01e409c802b003600fc25c86e91dee203c08081230b1a123c7a484e31dfe477438b87190f4a1c943f78dfd26763cc428881bb88b2132a091c07b005201c425c87d51012048c1668f0e824701ec0388029097201cc78387d506320b1c77f86d9257904860388ea9096a12e4793407b80f204840ca807a8243048403c807b03260b62090c07b037615cc090846f00f20654262407b80f61fda090c07b00f204840c981231a3905e6022826a824706ec3ea86e900f6048c2428598824701e4090819300f606ec67287fb0056006c6ca8492824301ec0dd87d524320484014807b03761f5403c850b0972187c06d807300de00ac00d8d4b19ee0b346a6810b0632048c24880c10c0e185430b82ed1a921bcc02582450bc609a46ae87690fa64f42091c4b900de048c0258742824701bc25c8cf709ee355c22c86e9022e048c88e85988247)) (q (ReplayFast.packedGroup 6 0x413c1788e50a04f393c2ec8e189f9b41ac84086f521053be604e8ef89f8f17341498e3784521012714ce29204e39141798fcc9c5338a417782f51c6d38a671482f11f8d28b620a841114590fd620883f4a547075c95155458b9e16d2aa1c32b0662198aaa0c32b05d554fe7eb8e5105ea413aa9ec21f03113f3e8228e4705ea3f3a6c6c0491b1954ee1b5838eaa73087c0968186aa6f08848a14ef988ba00e2741c0f305d5346e77c8ea31a3606647414ef9aa6a34c40cf8ef8aa6b064c0ca8d5aaa6711a4270553187824b0c1de4f318bee3cc2a97d3c9188954b68148d87096a40aaa59c0dd296554ae0e78200a63f1b1c98f5529882210fa7dccfb91a9d549e839909b0dea4272a92c1d30b65548e0a9952183aa08023e2cf1d1b4e413c80287c51f41547e87895132a3d5436367950f0d6553eea7d950caa3f05441c74aef88222bba7d7c45b2a2516162c28faeaa3b0f04a8dc1310d6554668278fd705de40c2a8bc1510071545652785771495544e1b6836f0071542e241950aaa1f0dcca87551194a62a0c2ba8a689e633cc4331550f86ea00e2a85c1672a15388e0d28e22aa1b2d6420d8b069fcb3f9460b55078b8e541c2e7550b91ce0e4c1b68038aa13059c1ca550783a6080277fceff15855416872803902a615b2a81c0bb0a0154060ac8394a9ff1ac41de4af388222bcaa42d073209e10ec7d0546ba90a263a775ceeb28d553f636886b2a9f710542088af8a9f31b34a7a54f7825204ac35954b98d7e52e2a7ac375077953ce09382029e6317dc33786670a4209f479854f188223d32a77c5350d2550262999408a54715442d94f31861a191c87b4ca38bee19bc171866325463cc40ec8ca3080e0cf411492a895672afc2998ab2a81311cc2ba90c4a54717dc33782e30cc6199c04e86b729da5024798cf3105c619bc05d83110c2e1412798c2e30bee19bc33386630a423cc4270442188424a8aa04d4eb03b2328c2039409254153b633790f2a9d702bc1ac830ea9d32e3c2bf8956a9cf307c4cb857d17b553962bd858713013c9e52f857f123d3c967938d2909723c92a71c7030bd9538623a9420a9bf4dcc10054dd83b216daa6dc2f50745536637785eca9af1a2c65254d58b6e1742a69c6ff253553461fe8f42a99f037c06e8434a99b13f406054cb85460f02a64c4e51c81531e22d84aaa98b1c0c3f9c41f0fe5530e1978434a98352941c654ad88f252b2a5fd1bd0a8139867308fe8a97b16ec2f254bb956e11d455654b98d8e2cdaa5bc89f165552d61ef844ca96703842e854b18c92308aa57c415273552b623b8bc2977311e423b8bb8a957151c60f461f8bfe187a80fc40b203d18063008038a95311fc2b754a78b3615b2a52c26f04fe00e2a51d1bd0a7952863d28722a93f09fc1c9477d862e1df2a4ec10b0d160c748a6542583865092a4dd39b12492f0623c84771781526623c84771775525e2be8d0ea4e705049395495816e081aa49c5bb0df5499602e9264a92308dc464548f85620f022d2c6970b4952362bc8e9b82823a6aa45c5bd188552260ad94878b1e15b2a42c5bd1319345e68b86faa9070f64375469f8b4a1a7c1bf548184c651fe1bf869d0c1951f60b38206a8f711dc687547982822182a3bd2c1095d51d602b8170a8d751ac5e2546da8da2f4aa39d44f0b6d3e062a383930c3204e47c044ef8bb213baa38c131031551be1f09354a8db15f44c7546b8b062602a34c5370a662f32a33c35f23ed4d2e204934b080951963628bd6a8c719e434754618dde1142a2fc53521c551761f381c0a8b7008401b848ea8b3120430c476f8d861b04593441d8ede1072a2bc097013a1402a2ac099004a5122947d44308053f0ea2a928e9deb4a3c77a8fc3183d4a3e60b928f189948561928399032a040c90a54559dea161460f545383120eea44cc5fb04e2186200dc01b1131514629b853915554f469e8856aa89f147c2e7544d8b7a2b3aa25c0c1040d512620284070136510aa23c0990136101a2c2c5850b02259a7d7c98f0b0e2f4a7d5cfab216e176c7d74fab8bae17547d554459f5a42d42ec90baa8870ddc1bc8038a88350ec36a543d8bf60972a1dc6c3165d50e60a4915d047545ee034917aa86f056c103501fa03e1692930c6cf24c150c63228c5ca85f19e4346536786e24d9a617d0e9185d50ae8748c44a7c3163c9f054298d2a1be2957c345255d509609c8200a83f19dc34753b5868a4ed2a0ac3450d214ff61a2868ea7eb098c9ad53f385ea0e129f8c05701794fa62de86faa7c3056c2b853d78a664daa9eac26314f54f4e2de8c3ea7a315bc0ad859a8c031b3c30086b2a79316f462652d786e24b5c0938408a76f121c28253b5846a11029d4c6af08054e9e237856ea73315242b59335271f11749c4c05f09214e0e09c8860a7030f5491b537f86e210a42015375820e509a311c6cf0c454d3e2a4933f80c24c8602e856ea633105421e530d8d6a0dc436686b2a5ff10d420152f98a8e311296dd31125b54b9623c8d0ea5c315d423b8558a46f0aa491b52dba782319a96bc3710812468c0f052d18146394a8dfc1e1237e101a939c57d24e54ad636683d307794abe22092af05f944ce2059132a55f07c41c252a78d9e0f02947c57b17a549fe2d786b2a4ef098c79b52618552480a92ec263255d495e02c80c4a48b) (q (ReplayFast.packedGroup 6 0x33e667e8d6319f20bbc67f4d6385e20bcc6b148db81ce039404e809b11b555660f6823aa66715a42494d8581ce55626b0c09b01324cca67eccfd1ac20bd46c2565fa68614021bdc037006a0deab2ec2792a0106d624281b52639596e01a854f2bcb16dcaf285b0acb30bfc1978409044203d2b2bd65705be4a3ab2bc03903ba5122b2ac5f7006a0b8c1bc92fb250a102429081dd09c1594e04d809d2509594617180ed2c9f0c4408780be86cb09e4186413b86ca04ec1c0564d8b8617aab25c2112395592635b86a50d461ad432682b70c85471e19e86629973148492f47c1a38e1f02493c4b919712406493893d02862402b23c4d30cc15916082810319a90a6e122829aac871a741bf564183b248e2b1fc2e326c158f615b844aac770b3c2284ce78982130c6734cd7864e0c6466b5639848a58de18c8298ac6b08440bc5633858e3212a0bc0ff2b32139ca0b56318e4a029ab17d0e91899385e0828e16ac5b1adc35c9232ac5724d413189a8ac53281c0a089c8ac4f2b640a08996ac4b24b44848143130110761928399083a0a721e2c6cf0789588e363841b0df15886337961f8bfa198ab0ed4f70071586e1de83c1044a54740c456198b6e1a842d85269804249a2b0bc10323b9585602b80c4ac2712fc82f5611890a15aa679c4d919e538de293851f25bd1e061118e368c47543c311424782060c5c123804105de0d243c08266ac1f176411e560780ce040c18b8734a30f10ec18d9186a3c347848ee56058b1a15c2a1cc117041a50e2ab0c04f2ac149fe02f856a914f106c4534f45a4fe10222f9d6071e8a5812238c2f5002e00243b687250e1a1fb413485f308e2182ab06c127025616cab05c3c9257558261058211041e3db2b03c1f12c0953fe192829c96af1aa4a7f4b0596ae106c5824cf78a3233da751c0f901013a7e2de85a50ded3a467488de89d2b37bc74a81ed1d453a4674f81ed1d21581670c81eb1c0d3d160f78f44909323e4424826310bd1e163b08784a80f501c0d281991e39349669281a503323c42692cd250336366ab01c03302d558060188490abff047c0e455fd832206229dcd3b905d557ee28f85ad0ef557e611083ff258d57de28f877aabeb00f46be55f38b3e0782af8c2f1062e0d22af7c6172b7d57b69dc911ea3c347841a455eb8e06113a8b5c31b22d53ba61078ee8abd300f403f55e78d862c2aaeec01f2bb9370e01a801f1b85579611181deabc7089c0c655e187660eac22455df812602447024779848e0bbc3bc55dd806a1242900c20d2401576e10695d9240348040bd55d98326378a8a7c093062e0bbc8a755d78c36091414c55d583da011c05347978f2e1cb250cc66f20c927ae50c890f046e27aa4f8c9f30b7a27c2ae9c6ff0bd949c60849270a88b3eaca22553d825a54f2889c051222557460288170ab9f06340c580dd2b9b007c04555cb8f421284ae4c011002e478a4f1c9e3046e08d448449e392ae08cc4f15299896e4a62ac9c66b2b25571e377830cab8b4f7c16955c389b216da2f2c5c30bc957060b083948a7f142429f55bf80c20a32aded4f702e156eea898039029a0e3aadcc167226156de28f84e0aa971aecaa555b58cda3e1aad9d0e50ad549be16a926eab5b109c22449e7ab5a279a44ec679113a3d32ad8c35501d956be26f85b0ab5b286c8748a1d0c92286433c88772b592276205889cab5b43a450e864907d21c0450c844b08163d3450d55ab87a21122ad4c3c72261569e1e392baab4b042c286914eab47018477c550782b6541aad0c071289204b401c50d58a26143428d90d4ab3f16847a7520982164822acec1fd03c147b603391ecab3754ec88f4d6b843635aa9f2c50b27c956662888459093d565e08c820b0391096e175825b0cc156560968d42ab2717dc3315591a00a0e64839558f82724cc2207c40f087956362fe92faab170dc41e04e7d81f239f2ac4c3d507754fee78f93fb1b51561e83b862120d9463628c8245231956162638660a34f040411c91a700fd560e1f381beab031abc35383c0aaff35dc3108da0aafb0d9c206839caaf71ae43598565072555e697d82e327514bee33792fa87d71c041f54123808a048a6fcc31d1bf1362e0c98d8aa5a702ec96955778e0617aa7b7c6751edd4c76338931c8e8708a43a147ed81fa1fb2745c66d1d154d6637f9358a7471b3437f83d92ad94b7601b93a2852b01ac14a417780d205da06bc21101ad4b6610792dc8f3f01a43cf518d8c4246340144e17897e010c03f47c78332385c25c91090f8e005400292d8aaeb02448b3405380a644a29f9d3f308810f96a8983e4aae7017c88b816caae31ae42cc8cdeaadf0144045556d8b221baaab5c05f091d55a61b7838ea3ff413c7eb8e5123fe4012ab3c4110df1559604b809d0a05558e1d486b2a8ab060c1e052a98132026c07180e525525152ab0c10d0181557e35786a7077d17ee2fd82712abb0a8c12e555b8ea61c62aacc0e30b9d555e2e885e88c7f18fc3594937882224daaaac2290865542e245950aaaa715242a691429f1b3e349875523aa4600e2aa8c05f02e1553e1ba9142aa9b00e40ea9448aa3f0a2ca8f5023840e080c0a89022aa970da49bd5405971e15ec5c05401a802353ca028d12aa93120c2a5856ea047026401c4fc58132026c204483da04620f47e25547a062) (ReplayFast.packedGroup 6 0x85408a800d0ba2173c2cf85d3039a3764208823e8c7704c40978c930bfa1aca15cc3ab026204bc0198c9305560ae46f4863b0c821aca15ccc93026204bc01982ab01aa37cc15c8cf11bda0e9615b968a8567082c6ec40c9862a18fc6f9803301920acc31882aa856703241598de106360e9231fd6bd019118e66e58dea86b312e4b6640d58c7218fa064cddd063e377c1928de506b20ffc06483271be6003406a8df10f735ae42a885d081ab377418f8ddf064e37cc32e8deb064a37941ac83ff1bae0fbc06a8115006a16846e587590f5a133c22c83c31bd10d666ee83191bc20034016831501920c946f2802701ea0c7c6ef8033223e0d6498740c99bba37b418f8ddf063237841928de5064e37cc0648315022a003464985271be21ee421b8433072e0dd46ec84390886196c2ec951d076e576c6ea47b9864e37cc2908deb0a4a37a422c85271be20c7c6ef83251bca035408a83ef07fe375c2d08dcb0eb21eb4267479f842237623cec21121f11d3e287832923251c4608081a500fd16263cf849e801b5b340068ded0e2237a407884bf2d8d00366f6800d0a1237ac38892271bd100366f696e32d0e377410496df1bb20034678879d0fe237941128221045237549c38df10bb24834b4a8def22ca05f4193874f0f7210c42c45695801a33c4b4a800d19e21c446f480f101ba5b4a906c79d1bda5b8cb438ddd041203740c895d927420b2c6ed94271bc11fc66f696e32dbe0034678879d1bb21c446f496871bba01ac10480f101ba0c9439a87610fe237541138df10bb2483411f81912da7129cb50c0230115483621d96a08fe35a1c6ee8ded2dc61e74104832524191e763888de901e202546f58463094d00366ec8ded2dc65a1c6ee879d0122000c0068dd7043e08846ea8de503321fc4965479d9bb237b4b7196df2d0e377410496d30f3a37c419283190bb23794b6a80830e3a1d8421e823eadcb1edc29e56e3820a5b32b6fc61b0e2237a4b6dc0f109595ade03f800909411c46b438ddd2db637541128de5064a37b46ec81090e2233c425c850b0e1218846f980f101de5ada388d6871bba01ac6f696db1baa3764084850b043e375c0488209044a3794192919323525b7c0d78711072e573ab70c4b1252d5b7e6f696db1baa37641138df10bb237bc2f384b717a51c46b438ddd01ba4e8438856dd85a25762b6dcded1bb2142c08487c72d991c463888ddaadb306646ec56d78586376ab6ac2251bb206646ea56d3ad0e37741048227045237546f287fb8ff63762b68c1032d995b3e9358de8874b0e946f256cd9d6233c2b65c6f51be15b26232856ead5f146428a96aead7b0c74b5e42b38566378ab63d26b1bcd5b1608291ecad8708940c756c18a125afe22b84caad7b0adc6f042b98572378ab5dcde1059a378aa8dc12f2a3548fe6f593431bd1478618b82ef23c248fc16b50f98a1a43e2b5cc22929ab1974a6a42ad9bc60ab46ed56b78c361a22b5ac06f022203d2b59c20f06361ef2b58c0930642464ab56d6ad1bd95abe6f492271bd55ab628585090a1e37a46f58df32d5718bc9a1537da45e4df2b54c3190a1601b408580e10a4e14846f88deb012a376410891932322566425884b71bce37bcb4a8072ad4f06bc6f756a580260a5ab51c10501015a866f082cb1bc50eae1d58de2874b0e946f1569f80d61ce48f187ad002e133a449c09311255a766ef969ba6e2375a162d69305895a663108519232246a42509697802e00a2b4ac1b71bc54446888829cad27042c19384b919ed5a4617787bead1f142c6f6568d863201ac39b87930d050b1667882c51bc51f96001800f0fc95a2e6f0831d021612e467b96899bba5a1e15d8de2a3e308948bfc18d1bc63e2e0d681b119e212ec6f74eef9bb2082c9b98dd69d6b00a46f44eb185a2378a753c10b0a1e1a2c2a091f1069518a631686289cef02bc1034b5582b605d2582cb051b8212e48624b05896212d46e64b038bb23e2a40ac38d226201740b645f38be6205257bcea71d620bbc75a4af595ea2c0c20d8b5495eb10542088af494772c1420a841115ed28b65168a2f083628ea513cfa11a9e067477749b1833a068c0d28e76935f04048bf4915972627b40a18aa891ff23fc48a89b1028226ba48ac13d027e289a47fc91d11fe050c48a5241a482367a76cd6871db213a46f6568789d613946f5568592f62aee0a08aba8ed31da46395683841a05fab40c50b0bb612dc2a1567f80ae05ca99ec05b0d6e1ae499e567d89ca14fc3d887a7099559ee02f81728a7f139429f5679842644240be472f848a1cbab3bc1050986150c8f3807eac5b016cb16567588ba124ab39d1650f3e59c600a849e940710241108402938b243c5018141138924de49b8938acdf11d49b5566d84be03b2b35c5cd2a8a03d2b34c13303bd2bbe20a8aeea3d352941c841c7823e1c9c39187290e921d443b0917323d2071ab33c5910b8d599601093cd806e124a811c167109d3c3e3388f0e9d2b025c04d93cc8fa71f4c74a4f0f890a559240ec6731e1d009640e8025012e00c4016801d005e05b48118170acc7025c04d878caa8b039c071809d01325512b30c09701361bbc18852a58cde22da902c03d240a3a8a2e4cd610b913a4694e86649d1b3e5c0cc8f129c17065475c4d638a223a3267fc09b01324a9267ece0b1d21))))) (q (q (q (ReplayFast.packedGroup 6 0xc642908deb0a4e37c41ac80952dc6141cb548cf100821e7c8f641cd84aa0ec415541818bee1862098c62f0b960f0c32684670cd6186206ac1891ba903269d58dd6802f083c00b402788b60f0a00bc43b047d003e0078de92d1e37b400b8df3056618ec0078de90262375406481151bb208343e391652dba33c200bc00f1bd2005c6ee86210c7604c46ea80c905b6009a00bc1cd1be203541998ddf012603241968de12da204c46ea80690672379410c87390f5a005c079800d0ba1005e00b8dd7001e37a42cf85ad1aae37aa06ac0171bae04d409981311baa032408a8033192618ec1658df301aa0acc155839705b60602165cded057a33c400783a51bd10736b448dd9039a37840078de9067637cc31081311baa03246f1834f02020b2a1a7c21b004d0cee1598dd9039a378431d81311baa086c064811522ca0664aec82cb859633c20e6d6cd2da204c46ea821b001e37a406480270c4237cc0e682b3812602546ef865d1bd507360988dd50192086c08a96d922c9009e3d095c90945005e01380171be604c46ea8091001e37a4064802d001a0cc431d81cd2d6a33c46ec8ded0332142c8b341cd802e37cc0988dd5042602440078de900d2032428385210e7237ac6f687a30399009e00b8df3026237541098091001e37a403480c91bc25b441a787390f46009c2908deb1bda073622c8359093d009e6f081311baa5a1c6ee82b3073237941cb81cd038600d400f8027005a003419d81311baa00340e180171be637840e682b3072e5a1c6ee83991bca12846f896d1042603240488069069e1cc43a98115001a10dc32e83ef0c7112860168027006a007c21b94430f7210221a7c1311baa5a1c6ee82b3073237941cb8de1039a005c6f981c3001e37a401a801f004e00b400685111bd6197419dc437288613d2159c00f1bd25a3c6f096d1026237541098091019204540c041cdada2005c6f996871bba04c46ea8213001e37a40648115001a03cc19e83371bca377c1cc83f105660cec0e685170b3e17446f840178c76003c6f485192d0e377431081311baa084c048806901921cdc39c91570f4600a400b84a2867704c46ea809100d20fc496c8dd8801f128400786351bb9003e0988dd505b604c46ea833b0732379406484a10c3612a431b8397001a378c0078de1088610d2007c03507860324b6884a90942186c4498ddf0262375419d83991bca0e5c6f9834f2d1a003c04884392d350d3e6f9868b1bd9003eb68968d069e003c45787828c6f0cbc19a8de11bbe5b4444944a9806a141c25344a1806a12aa19dc03509564a4c2918df102623754283821b1bda5b8c064851d1bd60254034873722ae186c31a829d1bb90cae6ea82db841a3762159c75523520924156c399052d04c601a82ad1be60acc31f8131055a37cc1988de1067637740968dd7067a379419b8ddf07e20924b6880c91bc60b44678832b03223e2c041871723560b6a195c131055a37cc19d8ddd06560cdc6ef9151072e00340c6432b82620ab46f9833b1bba04b46eb833d1bca0cdc6ef83f1049203246de42b382620ab46f9833b1bba0cdc6ef833d1bca04b46eb861b1b950ab609882ad1bc20cac1968ddf1bba0acc3b684a10c363b52250c2b30eda04c41568de1065a37741958ddf04923ad409880f3006a12ba159c12d1bae04c41568de1065e37941958ddf07e20cb46ee824901921fc2156c2b31bba04b46eb8131067237941998ddf07e20ab421d8dd8855b5b443bc82ac85675abcb6882b300d604b46eb80910192464c09880f3006a00342538de90c425a648be839722fd0ace09681ad8566375a098c131025e00d464984a1035a12a46f442b99bd6186c9a141ad8c6e37cc0168027001a128407a80f7035a379415c8ddd025a375c06486210a321e4a31bc4a10d12324c006812d025e04c40d68de50c8237ac30d86371bde37a2320c6590cba19043594def805a009c00684a101ea03dc0d68de5057237740968dd7019214443c9c2b3012245f4ae5839723e11a0e1d38de28c830edc27a44a18c7606b46f284a11bc60e9c77744a18a0e0ae46ee806b025a375c04880c9003e1cdc8c9873922ae46443d686411be61a0c28e8de91bda1884b4b850701c212843e184b719e25a9c0454683825a375c04880c90a0e0ae46ee806b0e721eb43208deb1be6141c04880c900d61ce43d6919323221cdc3c98d1d1bde16846f885231bd237b431084590d06128429a84ca9bdf141c01a801f099e133422b84e30922379a320c5070a4a149c2908de91be237bc6f541ad85723774035812d1bae02440648215035a18ec32085070a4a149c29087391bd237c46f587ad1bdf16848e44641835a18ec0968dd7042a0ae46ee8091026204bc064800d1926190430d86371bd2372c6ef94d50cba37c46f585170b425a7a6e5c0c904920fc476a8dbd8eda1fc68ce82da8c831a240d6463fa7b637a20d6c1ad0c775b8c6f641ad9be618ecb65863f006a4a246f48de305723774310806b025a375c04880c9042a464c38d91910c82578c0c881ad1f165adc678464185723774310812d1bae024406482151b7918fe28c8515247d18ee6f982b91bba01ac096800d0c761a9c367818d2d5e37cc6eb8215081602440648035003e009c01987350eae1d8437a8df10c7e147c71b86690cde5124175463f8322) (ReplayFast.packedGroup 6 0x414a385ce8d1b3911c67d28f21033236aa133c08f00ce03e4941413b848a01ac17a8047011e1db423887250e1a1c2c3b9813b04cd47ae28c862123d50f2e1e595bb02ba44c295ac0a305f94a4e26c96190aa205b402f80571d15498e333866124a70cdc3444eeb8e064f2a5e2d4e512ce15fc5e24c179dd651b460b523f8ad23e2a8d6c0932359483602f9332a3e30dec96051e985d209728f0c05f0ad2445c0b851c98cf2189a8d0cf851e0606646bb517f85a60ce619c82aa879b0f3495d517787be45920fac23103e945961c686ab0dd543e62f88e1a97ef55840dc41818cd60602525ca4b0aee2fdc87c8a74a2c31f4451c50f98c92294433c868d0baa5032525ca4b17ef15d452f4797809211ec3cb80a68ddb2fdc376916521f245841018229067a52cc0ec8437079e44ea5fbc33d0452080c293917722c52f065e08bcd08ea2fda8bbd16521f2080c8b08527083e1d2c399870325161b3c96786b3074244ea8b2d4330c924a2a8b1c5d103b210da8b0c33d0452080c293843303b217423e3c50b0f8d4576106823aa1f34f1495047dd83321f724f0c13d028227827f7c70129693ebe03a8fae9f17017c86184929ddf027c178883c9ad300f402380491ad13b6696084a69dab0084019816c955b2aac23c8aac9d6b017c94649c587164e4a498c9c51d6a04fc0a189309d6b261c09e8ac89d630f741c64df395e62e3a5aecb5d046e2d426f8c1a124e245749314def8a264e526f6c20300ae08026b1c0951ac537ae1f081610ada1ac42a5854d23d137a61719655194646826f3c66f1f0d18061b4954b0c01379698582870ef1378e09381e09bc3015c05f4ddf879a44c26eed2c10955376e5798afe9bb3199c188852127b1375e2e295249bab19b4a1a4dcb806e0bac19b82909b7b0f84a804d578cde0b8c188493782c624da678c18506e23fba649d5130725289e243856e87230da41e5815d07212816118843e935f09e4b05494d8cea0c4a49bc285265122be01a802302d5224e449813f0282271a449ca05027a2b2a402ca8b150614dc52e47fb8dde112a3e6c3712a9d1f2e3e587cc8fe31c0c22647e5960a12fc6e347cf8bfa17dc32647b98e0258f495a47a1863e224a3cfd407144d1e4e1b7815126551cde1b887368ef319cc30c4739a9be06e239bd31529ba1e04a2747338452173a384c66f05c6199a341c0390c0a0ba4320c4d9256118fe1428169072518ee37784fc8c7319d4a8146378d5e1a9c1de4589832205bca0044f5824e567216dc10705b512a649b841508362532250c1f1230d110e11081fe86630cc41ae43ab82124ae2199c6750a090ae602d8ef8853b1a242908666852b025c05b954c835b134c064c66d25bd01c627b93ba801b0034b44400fa75639dc9b7400d9bc6003418c82cd1bc10036b569689057206b46ea807101ee037c7588cf1001e00342218ddb048a128438b871d235645c43b08297072e0a741998de123c2377c14a84391bb208344d7917703d2024406442959d6233c400684431bb6091403880f701be0ae4250871722e20a5c1cb829d23560ccc6f091e11bbe0a640d68dd507564dc414a82131bad12862218ddb1d6233c402081ad1baa01c407b96d900f9110e1638de2875706b46ea807101ee3ac46788093012203346ef8dd7100a458a199c2b9035a375403880f71d6233c46ec820d22c6378c1cb84430666024c048969c866706b46ea80711bb208346f680f701c23ac467880670f7a45d438b80430106379c25c96ce85730ae4b44432b82f645848ee42b9835a37546f2821900e203dc75887fb19e10a760d68dd51d625b6467841ad835a01c47588112835b003c006818f035a1a0c6f241ad80e2003c006818f031206441cb80f71d6233c40d68ddd064a4af4b6b41ad801e00341d5818e80e301c46f482b9035a148c3cf8df0835b0ae41958ded035a01c46f496bb2d0e377418c8eb119e2003c006818f072e128438b9171052e0a74003861b2686172c6f583331bcd12866f680711bd23ac467882b32d8d0ae66f681ad00e237a4b5d96871bba0c647588cf12da212846f38043097e47b43f28095057112860388de908b601c46f484a71bda06b40388de92d765a1c6ee96d10a4a14746f98deb0d160254255861b2d190ace02184bf2d4506b6b578df300e237a406ac62f274901c66f684992d765a1c6ee83191d6233c4b68800d2d260acc25c850b1be61c2430d80d51bbe026c19b80f500e237540d687cf094106b610c84f51bc90356b438ddd1d6233c4b5d83190a165b4425c87090c365a4c6f98499056603546f2833d095213d46ea92b7013206b227ac21b251637c2254d6871bba024c2858eb119e212e4b5d83192da21286033873281ab5a1c6ee82490126142c7588cf109725aec18c96d100ce003c00684a10f7a464c38b91a901060a5c0c8839901a912867588cf109725aecb438ddd06325b44007800d04323754250829722e21c5cafe8082894308646ea83971ddd0e9602080810e2e0d668d59376869f0bb41a5433b89725a8a199c4bf1db2115cb51832d8e2e1e9426542db863a464a165c50b041a066c25b82cb002259ca165c19b096e08342c442c58a1612c492942b39bd237741628ddb056637ccb4996cc858b0c6403696e30a0e0b146f985210a4e37ac6f8809508b20d643cf870e8567)) (q (ReplayFast.packedGroup 6 0xb0cad356d588aa11ea8c6c45523195b4e1ee87f0ada30a1c18956cf8cda3baab56d6ad071d5b363818450acdf59bc1c9569f82ce5a7a983c1672d5a4c1ab65cf7f1fb217647ea56c99a9e36a42ec8da4ad8f19bc33156c1ad5a0e4ab5ec1670add5abe08f96aead77142c24f56b78b3e1382b57c59f03915a7e983966f8d6215baac8c0c103fd50ee0b38570929b02ec4a65403842208ea9ebd5911e394e9e0b393518ade1ac41c753258be211dc30551478d961baa637c6b12c3a3136174840896630b8c98d84070d5e0dc4114921325f52c563598401277128c61f386b926a24c94b5b86b10d560dbc51894a500a6500a518c3e7103e4d4435894a92d3e5abc2c7858d14622c546378c0f150a2fa451093a727ad2c569a886b129520f9c40f969f2d5e16342c78a1114ea2f6c600966f189928c61f3881f26a21ac4a54969f2d5e163489891470d8650ec5988b0b162a28c44e8966f8a6659ba8a3d1472d5d5ade0b083dd22621722b57c16126a25ab6358856cad530ac48c556a78cc2199c19b93b8ad4b03cc21b569f82c20f748988bf78402081c9b98bf6a6df1b349b74e219c4207bc0f68ea09c4300340f58e20ad3b1c1ca26d1c522f1434ea268ad09c4b3894727810b1c79389607e80ff20991456287851b0a2a434a177c2ef1c495a6e22d80e1094d5016a028b9e9c1b023c04a8e0ca2f702448bd5699812602447aa56979f46394c0f68f64a37b038c6b0843281531424273853d237a02a2b4ad0e50add459e0489166aa970274aa583caad1f1accb0ec5510a9e00e2aa5c4692a95581e1ee8448aab7143c3458542a403047c90052e78fae59ec30c51838e12148497d4f478bee581a79fc58713291c7e38f878723053bc621d92309ddb50d4aad96809dcb3b9410582131dd93b9679f8ee49dd319bc30282e10cc53b8e7718213041a08647a34ee39dc6082c10a8ef09dc73ba477152c984365692705ce0b1b3948b6171878c84cf065413351758aa204da3a0d49d25ce4b22156c21907321d0415648ab813622aa605c09124592fd611083fd2cd12efe0818067063a14648ba4a4f977e2fd423b8c0a8aef15ec2bb8a4e80df01bc028961cad1b54ec898842ead173d3454456898c06137c3344933912624440a189328ca71ab432985b6aac7543cab1568785923692b41c703089503a6b34955901d21354a895681807e04040cf807cace70b241ca565d81260c5c8c9422fa13a3f5c84a9089045e4012b2dc3c9226158f6358854b0a9a529498345838b0a265c5ed8583189958a6280807909f9581e13e8778aabb0b84302955cac03022416955fd9db2190aaf8d6110d5a4c728cac6c527d146163f69185232957a600e9600abbf148427055db838a46d2686c19b1a194efe9df8830abb300d40118172a46b1a1c96f49cb80c248d249ac93513952736136827b00711e1608383490f0a08fa49ac41108362732489c9132c5204fc09e8acc9227262c489814312691a6620886fb0d320fd283bc40d24cd380e1b18e02a08b41c4822868b20ed575632f86b286430c941908ff4ab97091409d82acab9326844af823512210e861d0842eab3b07aca945597846a54a2abec12f2d85556609981e480eb489c1e1807504b21abc3344075a44e129c07080f301ce12ac1e1858f0b1a15cc35786ab0d621ae403a95350cc219bc06486692ab24ee4200856f040611bc988957d17c631c45418c09143a436c9b5557d97b6316453a8c01142214e49b55559a7764f44061554fa64654baa9ac14f02be00e2311c1830c4542fe10590bea2730f9c89c42ad864a0ab2165c109059554960cd9682aa3b0424b4044d589aa596aa81c0fd2be1539e0499606a9bf03ecaea54d58206020a904c50f2411508e2889422a96b1394b6053878d4a4e1aa4ec50b2dc1520e0d9956ea8db0f84b2e5113834e444aa24c0f92bd13a8e01e8ea2a86b07acacb543387a256b2954c0312551507604795de83cf087c0f352dd80624b72029c06f00a53f1e28f8fc6a2cf145c8b3540786ea54729ecc50f29394f362c694e29c3b007c70e53c5832e54d2954c01d25512f165e294e6a597116cb6451eba44e1402451c6610cce1494451512980ba44a285fc0fb2ab13a9e0b5816f00be4d221dcc03503160ec41dc92c09bf318ec2f64dc58e9246a4b5292ca845f37141178e509b8b091401491710e2e011c19d8da702760d3e167904e845f091401487750f461884162907f23521e0c193825f051e08bc84884f71b8a413c169810b0d160d3cab0422f848a00a43ba87a30c420b1483f805b23d646a43c187b7064e146422c91ef217e369c827810d021637e475391e3045e3e828f5c24500521dd43d18621011e02544678e512122191c84a82c520fe430602d845d09ee12426e2c62127c645c438b90bf00120cec6e250bf8c424f8c3ba87a30f8637161678da69adf03f46b74dbf84424e326ddc4470de52c1619391ea8fef1aa43fb47e58fca2c1425d84b7096636fa3f2c7e51b76130425e8dc49b7742fc2618dba8fcb1f948605395a83a421a9c3c6a70d5e37728bbc70122ed4dc636a86951f954dbe2c79482a6671ba47cf52d98b1615b2967c3cf0fe14af6154914aa57319d497a52b7aafa1efc87047e58fca43328eac67306aa4752941c33921be100a81ad3cd05193a3681a8e5505e2) (q (ReplayFast.packedGroup 6 0x2cc7544bef88ee11d45f74f0994064bfa780cf231e023c447848d310636091406d8d94af6748bc24ac05f0929036e06d829892eb11dc23a897496bf11dc23a8b5ea93f02dc0314eb58d763ad4a4f928c9adf023c6b757b18af6161c4c451bd81ca46f21d3c2a9077a0f0411283a69bd709fc02f839490cb21946f58b1eaf5f5d34a528394af5b0db4ba68a272a250a2e1f09513051515361ed86b10a9a5dc62a594c0ad3f0374bb8428bab7600cca60427782ce5a7c2b7828b04ed4d8ebc5830526c55eae0c5921f0a9a15b24a2c1bf128a5b0ab77c3e12dde54eaac1c3e12da63e441129582a76709fc9d942a5854a439295ac345256925761aa9740928b070409281be85bf251420a895c854b0b7c15257a99e2606746ce4741a0e241b483587411c8d5e9e1109212a7a74f4c6234d238fb6348c8f9c1d105ce03d258cc21f03fa06e23b7c1db0d8616d435887808d87076c2db46c18f024d2a34bc6d50d2e1b0c360876f163247cc5a34c41988216f462457a582ea0e3abd1d7a104fe09bca8b57a1871a0e540b19512aa2f545ca89838eaf3f485c9844ed586da3b52bbcd779061909de13b90e4a60f120c01c50f182ce5524983856d0a9a43c2bced76f26695e6ea5985ea9b7b0a046de579989060db4ba65797850257025fbc15b17ed5e5611185ceaf27529499457918b0e15ec4c2578f81c20d72bc6d4f702d95e2e02c805d040d5e262a68f7caf0f107c2245785ac3a16c2bc1c2812c155b461aa96cc9efb0a0c13880389e7719ccb684e7d8a4e17aa2e2c5c50bd539c63cf946b1ce2374c79d8e7d1ef95e060c2842b07755dfe1e884272efb06141dd577b8442492abbcd219061d5dde245930aaeeb369c761819f1f4115fe60d857f13255dce00f80c0aee3074c7a1425b84b61992bb7c5492c315db61d383c0aed74394359521781ba485abb4c6b90a921acabb3c0510add5d9609e8a0aaec710a421580f4a5bb008c96e43a786d20e9c0c48125071d5d360b4974caec35d7c2b6856b08fe54d2bafc54b21ca54d42438570aebb173c11185b6aeb73c6c0cc8da48bff1ab42ff927f092215aab87c3712e1e1012bacc22101e95d5e0ab81b8a4ff49fc2b657558ba217aa9a7c549269d5d4e0bc82fcaea308a407a574f824e079281dc371083e40ec91c574d82aa00e21eac41f08990e4636782a907aa515435d83910c0151561ba9454ae97170cabb517583ae45d29a7c6b9269e49621e2d53d07895d2620f83cf246d5d1e09283c0872309fc1c85469824e05b25dad46917695d1626f8708ae8714dc9b5574187ce5b32b9fc231119150e60c99438926f0dac49b931b03aa5c2ab9ec41b1f512f4e26f866097a32f442de8bd2ac7b408cb1e573982ce408cb9c5493a92617a2b9dc0bb04055ce6b1e856cae6f0d54ae28f70ae474c9cb91573587b6207ab99d5e717b55cc68748bda96a31a1434380f495df2bbc5a88afaae5f10bcb96cb0b16a241cab95c0411af92d46577841b16a15c1eb8392de9bd716346f54a3182c228c2af3d5e70dad5ca6872856cae4f0d441ab80f4ae4b016c9b2507bae4a41ec27384e51c9141ee83d84eb1c995c96727908f09d241f2b91c56d0ae2152cb90c4912e3f016c1034f9582ce54ea692cd251f295c76a8783c0ae3711fc9e842a5854a4fb2b8cc11101155c5ea9e82008e730b2439c55fd8d5a1ac4afe5715a7be081ab89c22104012ee65dc8bde9dab3b541c9520b86b6482a637c10f0185006e00d8c6ead2b006cb4a48ab803622aab47c01b2d1d587600d961caa97006caa55129803644a2b1ec01b2c79273600d89ccaa6b006ca9a55638036558a311c01b0c45228e00d88a29b7f006c6df43cb80360f2a6f5c01b1bd5324e00d8c929bcb006c6f2461f8036187a300c01b0c010a5600d82948573006c15c537d80364df2ad1c01b2b45596600d9658acaf006cb2b550d80365432985c01b261559ae00d966aa417006c90555b3803656ca947c01b251d0f9600d83e4ab77006cadd554d80365532a91c01b2a453be600d8ef8aa3f006ca8f442180361082a82c01b2a09544e00d9512aa17006ca85550f8036543aa52c01b2949510e00d9442a313006c8c44cfb803633ea8fcc01b23f14b7600d92dca71b006c9c6539d80364e72950c01b254143c600d90f081eb006c07a4039803600e2872c01b21c95c4623c8962ae1f54f41df570d86d60f849a9570b9e664beaa12cbed178656bca128be2ae132fb45c2939b14a55c1e9138642ae0b54042ca52c7a58e16d2a12c537218946cea1291b2ae071aec87657018cea02ec1885469a8d22f1a528ce8514a2508455856ff8b422f42b7ec6b50c99077623f848703b94ea617193a90e115bee32f8408adf3031446180570add5bde1f09104abf357e41ff95c2abf319b426c86410cca17f49455315a62e33cc35695f8910b006c0ec8885262a058c63755f989b21904afc85b4ab5f2f3ca568be88d07006cb0e95af0071077600d84912b86077434156f59e661acab79c0a3046207eab78c37906d605aa799c01b1e655bbe0a694c180365302b76c47916fd5bae00d826f294a180cb4756e98cd61932b73c0af24595b8e33786f2adc3006c672931505be5872b6fc47f0ad50cae081832aadbb0ffc0f155178036058ca8b551baa36062280ac4b520295b669b28206adaf) (ReplayFast.packedGroup 6 0x186ca20922708ba136c26f9733059e1124b66911f0e663bd471482bd212a253c76a87bf208551061e38f7107b625cc35d838d0d5e1aac88286b12d4e1bbcb1d4f7187b625cc1ca83c70d760e3435780510d565e340d98d7b2b4e44141b786b10cde0d544ae83651ee2112477a93ab0e0e570cb529733212a426c76ad48b0a725104a97497385920f1a2e2c09d09ae0a2a1eec421223e518433343c78b8a0f741ed83c712e6569c76a950b22ce5f560c0864cac0f0a04326496f92de4d6c4b6559b8b8e5f8a7f7c48d092611743368291006a180c33383371fdd25ce14083c70b8a3fc432643c78b8a0f741ed85fd0c920f1c2cc89732a160b4cb9986350fc93fe63378f7092e70f7432485fd078e191c1ed827f04de09e47fc89732e653fe62fe848d0926117433692b1006a48d47f7c2eb02da54ea4b9c27904de09fc1ee86490b3217141ed87e5244e17f435d862f0c664b7c334978d2b361fea2e2c3db07ba0d541a982c32b4e3b54a85838d220a0e540c086af2a824a7c01189731ff2193438091770b2a17147f753b3ad8a47b407c8e4e9ff319242cc8eb18fca5cca4b9d227078619a249dd5e712e520264b8896f0cf224ea2e2d541234a10dc92f85c510110f761ee95a71d620db41ed8ff92c0e459e380864922fd3fe69d983dd1d621abc1b7836d07b644141aa95412faa552cad391672e6619347fc87e52da7489c31786689ff30f741ed910522ce569c2c98ff92da55f560c08ef925093fe63818ff8ab07489c7ba516787ba0d549d9835b017a0f6c8828eb106da5504ad385c92a260dbc35786b10c92192cac18fef2faa459caa5846d09b6497aaa5c48d1df24ac28b3c2910cd25a2424684db0e663de67ba8a4d17a2390e7298fd905e640ca6e3d3a50cd10f7613c826f05020f6c1618d470f9e193422484512c0e0f74377954b223e199a6a3c2c31fe134c6bf18d831c863de46a38dc71a16366c6988dd301fa0c648b34f7989724222721d0671b9a3cd48668f7921ae0c647219166afd32f44a3286faa03b436c6098c3b281231c24a7d01d202e12c4810493b929e588c49d4ee1a1123b846d357e79ffe12e480157e58cde197426b964e87bb0f74bc39606853b0a7433157e397a2426abf0c33705d55f7ebee90f7053a180c88157dd8cc6199404e8f329fe30f7cbe04fed80be5e326b8cd711fe212e47f652e580be124a4b4c96d12ca258c9728968ac27584c833501587ba405422657db81f2040470c57d99dea3e9abd6d7ad1f3d5f5e7e08e2b05e63fd2bead1a50959360e6c1901d09724082b33d66717a25f0e83a8f1f0732401a809d3a508d935ee1ee97c2902b404c6bd43c7878e2052be9c035004605b2be8d29f07295f3e3198ed8ac0f0f74b6696070b262512901c6cf24055f3625387e4aedb0da436783bd084e0da4367976caf9718cc80dd2c122063b6240ac6bb102940561c7957d0371404e80a84bf0972404a80ad01520355f2601f803d00195f1e080823eaf8b12fc25a8f2aa2ff45fc22557c3859245dc0d98394af831c042285419a742022c0b48394a72b1c0c89d4f75a72a50647ba8da4af7f15a4b6ec47f2db95ef62a6856b0ada11fc0aa96b3ad66530247dc8fb1b4a12dc6d048fb897623eabddc245027658daa45d48b18955ee6357846caf6f5d341c74815ab52205436794f6af4b5e9483f558387ba5b3438193a30b2245941609582af6b14cc6095419a83212c46cf51a581e64692b52c2292d4a1ccabd6c4bf1f315046a089096a1f70e341c7805d21f55e966d384b521115e5e943846caa17542c1ca51818a724602acec4770ab3156434d860a9ff34d7c756c2290bd5356e7fc8d5a9643187ca864afd9d5a56748874af195fa273c5788b21038a0fd2b70cf0f036a4c740a7815f26150a1e649886d050e4cdc1c6815d2dc14cae2c6932aa8b3164c8024c93850e19d41c98c930d5e5162649c28710da0e4c64986af1edd5d7e96697a4addb11d4b7656f785025bda995c6711e1e1214b0888992ebd1de643682870ef24cacaa4848b2a255bbe2048a031bc55b862409512adbb5acc1c74fbb8906544a4f0cfbb13c22552b5ec18b280158f60da931d2b8b05940a9930aa94f04e4a535195a85a3be431c493396462c9c8ca8b20912724cc4498988ab2306349b9921f01ba5642a95d63d2d7909de14082769e1b0c3418990df2b8937960c5952b0319267e94385ea8ef3239c6f287790d5e18fa2c0c581133e3c345d456b9895611942b556b38d625eb2b3ec36b2ddd24de6b08936aab73a5cb7048859d2e2212a88c10b2ab54a6608492989e230424a8847c782021f1a13bcf11204609da878d02321e159e611096dc9c1b0244706557d875e55f2a54c54b295137666ec86628f730f4c3dc56598a1259f2b2bc3ed0379358e0368d628c031aec30041318a4a04c240ac3691029594608f9678ac1f149cb5c4215812e59620e3c215038d3bbe19f8eeeab43041cb5943ab84220eaaa8fc66f2ca115fe2bf8c5699ef0c9c67b52998a164a62a88c2112c1d107610c841ca88f511cad04f318cde3cc22bbc5772a2137964368de4aa2b511cb2b528fa88e4a3a4f4d51f2f4116064f4890d046e285a2bbd5150aee16045314a3187b65e5c518556985865b32a85c05f253d4bfe90f956903153c46811950a9d530b344a640b38cea)))) (q (q (ReplayFast.packedGroup 6 0xe545169799030128b61c68395025244141b6974d25ba05a4037842f0d5e1aac9b180df01ba038417581870b9a4b440628a2d28d6245c2548e5f206e0bcc7f14a2d82d2031488282eb00de10bc516879f2d6a290432486eb0dde0a72520d7330b0638a4a428a4114ea4dc45224a2da20a0bac0b480c500de10bcba692dd0b9a166c2b4864905561a2425693952d6a4f8c8228a3b145a19e474653e3a9165f0c59a5395a7f63dd45e8536380de0e341ca910506da5d3496e842f26c612a42e3946b20e94d8ea0c838d072a44141b6974d25ba1abc90f85c70f3e4fec2cd856917a219247ba8e83895a3a0c6e352ffa5f2156a96ec4df2edd4b463578c692a25474e26a95450071292e5258a80a34b25141b5840526e606fa8bbc2eb0539459e26f95e4a2071c0c28f85eaa1e31474334506984363d9282ec561183d248e2e389229fe3171c87489229f535a2494586829f4f180cbee91030d1131a626b92b09847180c3344933a8e616ca491d52f2135248661993c118c924664998c2b1f52308a211c1d108451f6e63493c11871108e21187da922f245c48c89232e7a2482793d3a1011601441ca4ee18cde0c4a76ac66d05390a16bd08273050a545a705ce0b1e25390ea4c8bc6980b30a42398c0497e711d423b8bf29b37135c9424c67812e027427f4a219442319c5bb95db1695366631a82d29b273c6c83883992005351e7218e6e97772eec6a384c1098641726a3cd99097a364a5ddd6131b3528c635d815102c60e1c98586b28fbb15a4ab947d5a16a12fc85244378bee19ac45143dd886e0f7425a84bf215910de8518dad097242821efc7d50afa161c50343db89ca2eea123c77b24c506f67938a690afa2492037c24700de0b3c7f8406f87b6091c03781bd29c65b3416095092a0216620dec7dd07be0f6c123806f2b520e541c782c106de112410396c3037a4f7a1efc3db048e01bc0ac81630116037c06e835b08920b24ad39105086d091e03782471462351c3808ee107be3b542ca956907be1fc4b6693c70e02569cbd09105071a1ac4357906523a6080c27d84f90c925e5c2f54ed5a0465efc9d34d4780de28c41ef8d471daa5b341ca9363040d3b5651883df1a8e5b34b6b806f02c628c46a383df2ad20f7c3f896cd220a41949b291d30405351e0378a310e023b8412385950e020f7c0b393cb274e37acb6c8ff09463091c03786bb07b61f749e387032d9a3b842cc8167274e081c6f590f32f7e4d923eec5931462166a123c2471a8e45da2e4d02302ce5b72123cfa700de0f6c3ee82470c2e120473a97a0848f1f74037906907b6538c2c18fa71bd6193476a92ff0b925ef4bd19233048e09e44d1c46108be00d401b86bb0522552c314836b1b95091e336879f20d24f2c12382b7088e4f5c874894a848f4414b9994e320d210e41be82d3129a21146b8904121d2091c4d6853913451f76037906907b6538c2c18fa71bd6418c8788617222e123cad3818b08b6459c4b381e9087235c44a78dcd1e6a01043ee8fbca2cf3e9c03790f120d2569c88b818b0f3d418eb9c848ca083366c83384b920c5091e6e6824720813e9e7d39159850206027d3c06f1f4e41a60ac945c9f4f0f6c3268fa70dde3b5483484fd244e3ac2834cfa70c9a0f6c0378ed528761c0c77a97d9202b579ca124fa780de50ec7708bc50c9a0f6c76a8fa72e652f8e5f68bc30a6e2f8a770c159202901be1ed806e92e34f8c14c831920d1258e4b889630a6e25aa2a6c6b10a965d341c943dd9b5e12c46d9406f80de28c41ee941901b20d6c9ca854d1fe2166c2b681551dc200dc1b694c09dc301bc51883dd283203741ad80d90892021406f89731dc210dc7b8c2c922093b860378a3107ba50641ad80d90a9a4e547f8859b0ad6120c2b686bb06d24b743264d7b8c2226a2699cdeb013a11744b947cfa472107c328d53d07750f760378a310d7619446f58ee10f9e0f7469988e72b4e0e34882839525fe172435886ab06da5e64bde8ef90c9a5dbc6bd96a70dde5ccc2f685830f3e3bae2e3894f28d6435a6bdc66f06aa4b7c318c63105a534ce03786511dc20f7451882811af617242a6856d0ca237ac0378ee114620a046bd85c904de25cc22e854d0c9a0b0c35d83890c52518496f43dd8f9e28c42cd85692d9e1c0c7759395072a56a4b9a953b1a6657a46e1826f0586568c22591a507b93b86328806f1a8e0e542b491769c87130c25c8e6492f323ec770494f929e268429a89788ca301bc72187cf22b20e340c086b10c9a15ac1c6836d072a05a4ad385c912e61aac35891051462166c775866f1ee20b4caa096d308da194432151599c8601bc51882811af617242a6856b00de28c416196cd0b35390e03786492b6a351cad3838d220a0e548bb85c90d621abc1b681690b1625cc8b38de71f0e4d94aa08dc708da3dd426f8a4d17a2171c7214dc7a44e371a8a3d227274a347248dc91b12c64b444824f718e064562792d7e71aed31e679297c518f13b56154976c9af71934158976c98f331e4695497f8b8e1f94bf14973aa265eda4a7c5330a7225fa1e3c701228d01be35d83db078e25ccad3838d220a0e542e486b10d561abc1b680512f1a01bc6bd8f71129e5ba4b53845d2fa9253e1e38f7122f20f6c4b983950d760e3435780510d565e340d98d7b2b4e44142e4836d00de) (q (ReplayFast.packedGroup 6 0x574c012836b00de54ec882827f0d8603a42c5816d024e4d2c9a9914908121924be984ab05024b9435d86df29ee195432f85050ff341ec7ba8bb681d300941b5953b1222441413f828100de03a43fc816d2fa64b94093934b01e21e7c2538bc52f4a24ea3fcc0252a7605546b091050d7609bc1b586c301d209fc872856b26fa34cc14085ed0dde193431692de8fd727d43ef8a05170903a62cc80e92e651f7eaf38b85082a2c42074c0252a7615a47ba953b1ac24414137974d06d61aec3fe92c0804b1b0c037842f01d2007401680e301ce3d9c012816d0fbe162c37f95568fbf03a4037842f1ece00949e1809914821e7c25487eb0fbe3a1c3fc4a4181d200c4073801d005a01bc2178f6702da129c2b48f752e65129679f84a881d303a436184a5071e1aac5208e8f8dfe1baa698d733085e062c5e287cb1dd512962528d310502542c0c04d31894a5f4c03780e90d864b9452086ff0c921bac25586bd292612a457797a50afa37ca520c06f094a03a42178953978a43a469840e9894a03a440f8279253e008ca85806f0b32192490f84ab1eea2902431d0e929f503a60378573094a10bc3618fab072a0e3c12f826f050209fc1b7803912a6062c3249401095229047f7886301d211bc832861109f63a3c48648638dfe218a7f7c6b124ae459caac89911d1e56744834fab8d761b0c4a986ff248e254c324921f00de3eac520c42f14813eae4a9864b0c92487c0378573094a10bc5c3870b132256744c04b8795ea2d7e51d85f10c1637f423b8b5f162610345c34953894a166243dc6db29f5129636184a504f221ec70589529e7f53ec797c6bf0b0e1b52705c6ff22c9254e03784a510f6207c9a986b102d215ac7d797ab0f3e09e4481836d2e9a5b7c72b836f1df21abc1af9733095210bc3378dd90cc20b5433b8e0b12c20fcc4a94e0b90fa3cfc79e897690f71294361806f0b16207c90f842f21d253ec3858996894b129443d96ac9af73cbc333487da16a36d425c90ae90f71b0c252815510fa15ac0b4887b1af6124422e846124d2574c32685ed0dde199c91a82ea9af75e64980487d8d625dc243dc47f2d651296361806f0ae6162c2528395071e4d4412f828106de11bc0c5842f0db653ec7058d7a894b15a48ac84a490c7267c7ba44a58d8615a42b281550b165ccc2528389294a1aec7ba84670d661ff631986d0894b1b0c1c6858b02d21934a8986af0d565ccc2b4856526c612923f3c6db135a526c4b044a580de1aec7ba8463094a3664b5390370dde5d52361c06f0d8603646b091bd1e4e3d9c01293c301ce038c2e687e70e164fec431887b10f91f9e3f387fd0fd65cf43fc4f67a786025c04c940109523a3c3ef4eeb89521f5272bd3992edd34c6a7d90729807300c9d78a4498072d8460181f5171929167b38e5692071ac4bcc856a901303ccbc746c380de1b0c9a98279103e0dac5168903253e542c0118595243e1e7c52297330c922022522c79f095210bc52284ab1ee929163248fc30fab1f546da49038d864d4c1b586b106da207c0b4897326c609e4516806f085e0dbc33789030316171c927879f0c9212a4a358f0d148a0adc7d597c3128528b679393df02223b82481c6c30cde01bc9e586e30e091b0e516827f120625bc1c786c302da04ac09395c3006a43ec336826f00de16547f786491dd64d2c94180dd01e21e0481b9149274212bc60b879f1a613bae324827f02da00d477592dc9fdf01bc516826f050209fc3618fef120625bc1c790fb0b2a05b4093803525264d2c06e80f127421e7cbe6893aa5271b0c0378a2d04fe240c4b7838f21f605b409581272b860b249274a4195de1c2c404496f86d6544c6e592d0920729043618a2d050209fc1378fef04be01bc949864915f6305c4819513007212ac1c7812725ba4d2c06e93a10f3e1f944b752dd982e0a0413f826f1fde01bc217972d1c3b0b243f24903818a00d40b6838f2a765a343588e1d22ce240a949c6c30b292df65c18b7d2dda183a775c4af27b64d0c079825a94831b0c7e1859d145a0a0413f826f1fde40540378a2d05021b0c13f80c504de3fbc57d8a410b3a1aec32685fd2f1a0b2431987e494833f0c2ce953b2d1a38742548a409c3b0e3c35586b12a761aeca008f2705820abc06f948527ae4ee4aa38a2e95f738740c5491ba7ae521457d47ddaf5a353a361ca2d04de09fc4b98603006a4394140825f00de1aec96e836b2a761acc3618f2701ba485c34189168d8700d40c5860321ca246c26f86c30d06485c2e785230a4e03cc2368291086a0d7423787dd0f3e3bac3659283127223ec308896c927352149eb89389dd7160ca42931112c1246e01a818b0b8e245c07780f122924dc494986cb28d61a2425682910dbe246c47d8eeaa6e300d40c585830b361e7c49d96df1dd54b7613f806f05924d8c01a818b25ba52a4a0080c512054d8e01a9166a5bb00d40c586030d760e2496e86b30d7a493c94984a928d61bea949c6df0f3d493e21785830b361e7c2548a44a06f03bc06e835c922f07849a54911aa72493c2024903895210bc0f289171d1e240c4828911129e438a746cdb5096a42ba516ca2d2a1606041ca929f00a201bc882842f243e165460b879f095242947d68581148a4a4c5f78963216929162e3946b21752906b99859d1f86253c85a4a2d871a) (ReplayFast.packedGroup 6 0x4d4c13c881f0d621abcae081390262191c339886d266e192c14387fd051611bc22e845b05aa437c68e926302da19dc07080f10a4e5d3c6f08313252a0b3c48c806f0d2a10bc500857b16163d6483a96ff1e3115ee037842f14765014432857b18b222cc3e88b36940301bc34a842f140215842188bce940328ec2b0886590ca3d6478c85a1182924662c98f9082db05b468e4695a9f62bbc26aca05262104c6012865502ba246433a8e950516207c9a9836d04f204c450084d52b8201bc357842f0b8a31a414882dd0cee1924503926321be11bc91980f10a4e4a5434a8a21288a31247428c468d2b10bc0d982d3067e288452096670d2a3a145874a41885e28ec347948a947736dc85884b9216d288657a8e8514752466012815d04f204c45008918942f36e485484bf217128062c88e0a9233009432a815d04f219bc3fe93530d5e57040988e950516192486f82dd00de10bc24689191402281c33084df08c6285c3838f28942f1f942e38bd11fc642c485390bd231a4042503c6af0d6219749628688940319bc37193ca92332bd46f98aef264a28ea47cd4fb117504c6037802502ba09e4ae0881f027204c4b8186552cc20a2cb9981c5052222ee33b874091672de45d890e1169904c6037802502ba09e4ae0881f02725ccc0e2848d26a610bc32a866f1d2a0a2c32688b30cde04e4b9981c5091a1abc358842f02624b7c23182cf07b922ce18987071b320f72098c48d2fca04c23fed64f06191a762c98ef50b8e54bc85d41c595ea37cc502941a82db498c07885272ebe16e2098c13108d90576012816d038a1ff432a85c51c020574145826f0c06300a0e2c0250caa1aec0e28281072a0e340a686b10d561abc1b68902838b00940b681c50d3a1bfc2c886eb0d7a01bc57a86fb0b764d622f4c6ff0bd121ee5bb8c75175e53c4639469dae66009432a81c502da1ff434e826f116621ec47c905b117522ce50088b32622288234ec02502da1ff432a81c5072a0e3409c869d123228065b38a011842576c5924919a5b622ce2bd8c5290f7396c14541c5838a2464012865502da1ff4246887b0dfe382c375825f04de1aa435388b31d060a2c23684c70c2218345e085f117ae47ec5274a05a9f615ec6f94919804a05b42c8887b838a19323fec58d12310716012816d0ffa246432486552e66281413781c51c620a2ca6c88b68d3b1ac41b78a40838b097c43d860d0d3a07142bd94ad0c21281603787fd0c925ccc01289190caa0e541c68139029a1ac41af8a41140a07142bd94ad25f2157a0e2c06f15e201bca028b631bfe41dc61381c5140d28162469733085e4c44a7d8be3214924660b096ac8ffb00940b685912e6616342b987fd04be21ee9888be30c211ff6012816d0b225ccc2c68573072a04e49888be320b9195613f93b08ca72e1c577416d804a05b4620815d872a0e340ae86b10d561abc43d416d940a00945af816d0c921ff4255891904de09fcadd8099013600b407288db0caa194c7d347fd940a05b43248b5f0c961ff424680370c063a0c50b89210cab097c50286490c961ff4246806f0caa387434a4a1780de10bc5af8023018a180c01a8025140a05b432586490ffa123435d838d22ca1ac435586ef14825a9c2e381e5098e51146258b1117c230145228a169623171c5888bd11c86429a588d1fb17e63a146034919872a0e340a6815d0d5e0db446d803882db2d7c502864b0ffa1234012806f02da3a1c137827f2b76039c25395450c9224620b6ca0516be192c3fe848d00de00dc301816d0c923a0c48c892189be153c236491984be10bc32a8b110d2b2f44586889f1705195630686950ca905b65af8023140a192c3fe8035004a15cc1ca838d02721ac4520816d0c92313c7a6892082db192c324816d0c162f047a689191c36293a5afc7fd140a192c0378aef15ea19245af4e87872a0e340a6815d0d5e0db401c864911b538c601a80311c61396e01a8e3189be5874af244d5a3a6135401695ba96230b241ee4a0580de43a4a7d8b1105025ccc3fe842f004a31042468a05203a428c699cbe318a5310613f826f0b8a19b4601860328ae56ea601c66d25625f843304be388ea11dc5fc4b11940a0e341b686af0d561ac4012839502ba05343fe86bb21d2240c037973329f610bc43d8a41091a0314510901d1fbe42d472d90a30aee0bd43498bc09483579404e84df051528163fe85929357436c5f14903830219ac77c96a690f71aec2e2866d2d4d1ff6037842f004a0584ae0838f04de1ac41b787fd290e53ec9df97af29524d8c92b95592a5e171c7b68ecd1cbe07bc50847fd804a058499196ac8fcf26b47a689aa8e8352e437c46c3af5241ca32ac6fb0c1a17c4620416d8d3617c42ad891881d31ab446d90e4804b0094793808502da1b0c0128f2701d2179c070808501ba03641648395071a441435889032a265b7c72b85d081d30094793808501d205b616497d081d300947b880251e4e4f7c08880e904f23b82074c02501d20b241c640e9804a59cc0128f270d6201bc9ef86bb0d560364042951301ba5d7c36181110712037c9dc80e90952162c2b987e681d30374070856902da04e4a67858b01be03a423196190ba217ac377929d21d253ec8389045180628920b6c4d51c625d52074c5690b1615cca67887b1f9e1d02012c6c301d2))) (q (ReplayFast.packedGroup 6 0x1b0c4a54467804a191c324973302b2119cbd1801d01b2039c8118f27094e166424987e482b3056439c950088cf19241b7806f004a119c2e4845b0c6a18bc9d385990ca60e241648d308ca70db435786ab2e0e308c33782eb2a82037c7938d9888cf192432386af0d5601bc0128467103e0e5416496a90cee0dbc0c5802300625ccc358896f0402081ca0080c109523dd406e845d228616c42dd86fc88cf0094324806f02ce10bc2cc895287cb07642a784df0b6d05761f2802506d63584bd1815d052254ec9aa910505023e5403782c305920ac42338649091a165460b857b0b8a12b4399888512fd1716079915e88cf0f9488282c9004a0dac6b097a302ba0a44a9d815104fe0a0413793551f2a119c326457b92221e7c49c44678d765f2c246859d1f86119a0aec02507ca15ec1b5953b1ac201bc35d86490cb617142028d2302ba07f471f92468b8b497c19e915e82bb00941f28f950af64414140848d0c92196c15882c9058635841b5953b26aa24440378d230a4a3dd40ae8c17123515ee01283e506d64d547ca8fc30b3a44141408d612f4601bc35d82c90c9a1c143178629248e117c233c7e502d90f96012857b08ce0f941484467804a0f942e285c908b64e9c3298467006e19843378e828ca7116c037842f0c923bd42c9973321d253ec80e90b48bcb1ac4bdc45c5804600d4018803707ca009430185c50cc2308c33782eb01be03bc07980c121de173c34145c58c061714324845d22b2137c01b80250bca194c164950122ca3c9c51686ef01be45da329c025274e01bc21787e515de194c34e825f0ff91a76a808c168ca71f942e38bd12175179622e8025274e194c2f2455b87ba156c4594653804a0b24b8245e588ba45642e28649004a4e9c26f806f085e194c1ee97e88b8b009422e915907ca193422e8603274e191cb9985c52d52190ca8082bd0b3a1f922e2c6ab071a164c2e243e5804a0f942bdd3c72f450f961f2857b0a4a1924256457b804a0f9422d93a708ca1724037842f21d253ec2bd869c8b93027423197a287cb17941f2802510da192c48c8deb0b92124c01b803508c2465460149198cda559496997a30c06245e6e58c6890db01bc1f286558d761c1492345e587ca009404e84d72f4515ee2d885b70a4e5e521f2c5e50c9615ec012886d0caa4d540ac86b10d5e5224246846d109e0f92436c5e50c9615ec012864910da4d4c13c86d92a121232436c5e50c92196c325802510da12349dd947c90db179432586490cb63c9c037857b0cee00949d386d902ba0e343f2825f15de50a448c465b81be0384344464f9e66196c32780e51f4d1b6635886af0db1171683185c48f03184443d46d988da236cbd145e5804a1b64a8082c902b236f42f2848d224e4dcc0dc46d98db209e42cd8025145a01bcb9c8fc3085e1a56b97869510f91b6603780250b365ce42bd86bb1f865cbc36c82c91e4e0e541c680d901be02140a886b10d561abc1b697a305d6240caa5846c8db301bc217886310f915ee36c857b004a51b40ac809d2f46008c29086490d12037ca2546d9804a15eca80809d2f4611742e28025013a5e8c22e93a70b251796b9982c91ee915ee2bd82790a42179487b866f1e191796324857b004a0274bd1845d04f24e9c2ce8a2d1d61171670e97328af7009404e97a3004615ecac8865d08ba4e9c037842f182e5cbc03787e527be0b3c15e82c9290a4f5c7148a2e8af7009404e97a308ba05769d385948263376c20d8af316a500960988d61004a59f401a85e5031e057488282c9037d05762bd815d0b8a04c46b080252cfa01bc01a836b0bca245c2a785b10d76178c92345e5804a04c41b58d612cfa17142bd953b2e1a1aec07891490cda0a44301850324c6117c314415d8b8a15ec0988d61004a59f4882806f0db217940ae46d9806a0dac48b854f0b62173c29382908bcb04c401291210bca1b7c2c945e582623584012967d2e1a15ec2e2836b2a76452435d922f09fd17162bd80250caa17122bdc57b0db204c41b586bb1ac20094b3e92c1006a01bc319886d0da21bfc25687810bca245a436c5910da11e063c085e68db3009409896f7224212342bd910504be01bc16486d90b2219243f287fd916628045f28be7161a1f445c146d98262441416480252dee4484246970d0caa097c6b0967d006a00dca9d836b00de1aec32686d90516579c52989f517862e1495a8bec8db304e42b9848d0db1156e301855b0ac24f042a2846d09be2ee236cc6d91eea4c445f494ad0ac11b662468f75179e1b64584457b804a04c42bd886d0ff92806500861090db01bc88296f71ac259f41b586bb059221b496086df095a03c47c8486da2421234a9d8139220a097c43687e51166246434d855f17aa28069ad8479149d24665be860d17ca2f9c3e88b0c91672f2c5e68b7f0fa22c22436d1212a7604e4882825f0ae612344368f750ab61a6c3068bd490db12347ba8bb516fe27bc7338bc690cb137c23647fd8af601bc01281310caa44146b0967d006a0dac35d82c90ffa1b44b7547fdaa7604e4890836b0d76180c36891a50d6615142b9855b1fca4c443fe457b8c9215ea3fed4b7172515ee0988d61004a59f4b7b8655006a00dc882912106d61aec24685931dea05b4145c2c9050f5f2c3f2416d891a40520aec2c9234904c6012865502ba) (q (ReplayFast.packedGroup 6 0x3245f7855c82bb05440b185fd0d7624448f497cb0b322f143f2893b2bce2fb45c28a53068a3492062c06f004a0b1c0ae932907c60e3412e80c5057659bc47c839487bb53ec3a043958ac64ca435d82a50d560e4a152c5fd054a190a1c6d32301890a962fe862f244e49acb83866901e60a9212ec02507c60f842cc80c483eb02e401c415d818a0094163806f07c60f841c385990ad20574217973321d253ec1ee862b0c6655ea0aec02507c203141f182cd058e0aec2cc85650ad205540b483870ae6186c35d8d610c52187cabd86bd0c6605720b6ca39129608c408d415d804a0f840aa838707c601bc07691e902da0a4423684c70daa1a5c1f7921f0272205463c815d073210744eb8a39163a5bcc4a5415d872a316453a91fb27362e32062c02505760b1c166806f07c60f8406296c102b907166da900f20b23f847658f2321663dac857810300820c6408b82131ac505760fa93292e6605740e241f5a6520e4c35786ab0d625ccc0ae842f0c361aec3368e0103ea0c4c05c951304ba0a44317838c84bb3ebc21841f58cda5a9cb99815d085e07d41ef94e50ca907d680790591fc20c6412282990276397486087d4818b01bc2c3802507c60f8406282c705760e1c25281f50bfe395cb99842f04ba1534934856b0d5243a4a7d838d0c5e5364b83425d8136027407180e70ba235ea0fac1390d7617f4923866d116e1a7412e863f0ace18a46ea90e9132e2e7c5b88a1103ea311231fc56b0c761aa4913865d0c85161e037802507c60f8406282c7057612940b488e7070e358430f91e902d2239c6b0861f0a9b1aec2a6974d0b0e18a422e863e8d3b1534b6f974c8cab06f434e89ad27362582252c64f094a195434b469d8afa2cacb9f8b928d2f1fac49d46558bfa1f9431792270c7f536433044a5abce539436d40c5804a0f8c062864c854b19bc9dc40c5804a0b44062416d9ac25d34bc940c5804a0f8c0378655004a0f8c1f080c51f861674246816d0db6407469990c4818b00941f183e10d2e031401282c711ce0aec166861b07c601bc38283e10d760df42528d6106d64ca431f90e9054a187c314859b0b061acc5ed86330d3a378437980df06063c22252c2ed11ce186c1be842f2e6612942cd858303163c046da90b51f5a06644a740c5804a0b1c15d82cd00de0f8c1f080c50d2f166cb9c40c591ce186c35d837d0bfa1a5c6b0836b265205a42cd8583018a47a42a697cb0c525ccc34ecd712082360c12289710eda1c3434e804724351a766a38d0a8d2f239c35d842f2e661a5c93495e90a9a166c2c181310ada49fc43e83872f951a5eb99842f0b06166c09887d48d2b59d42804657a61251aa329c9652e2225b2327d7d325c90a2e302828a8b0f05a4ad9438d8b0e0e347464587a14236b425d90a48af7122c7dd44a98ace53f2233c59908632f1443e438d898212cc6d741c5891a0e34b99415d926a37cc0ae81c4871b10bc1c68599178a42921c6cd33071a5e44988438d92ea11d42c38dff07190e566078c75150a517c5d7438d8db62c721b7c0e90add0db623c8bb685173ccc327809b2fb9057609f84a882b33a5cb0e85b2804b05641b5953b004a4d54488806f02ba3584bd185d307ca0a2c1b686ff0ca610c42e28ead2ea90a2e01281592a760544882827f1ac23cccbd183e505160dac9aa815d05023e5435d840b08060db437f9065248e194c32b836f133e123437f846d0d521bac2b98f7512d10dbe0ae802502b20dac9aa953b0dfe194c488879f1f2a4414140848d081610140fe826f02a209fc35d86df20361fe21b6c159220a0a042bd415980de10bc145802502b24d541c78151031604c41b697a301b20dbc793870a86db00940ac838f02ce05741b6838d05024194336848d04de4d4c14586031d062484037842f004a05641c7816702ba0db41c6828120ca0a2c13793530c063a0c9aa81310d7605440c586030cda123437f82c9072a11b435486eb0ae61c2c1ee8968872b1bfc23586df0bd90db60128159071e059c0a8838d05024d54037828b03160e54bd18e0106d90e560a893550da2059c1c6828100de04e413f825f0d7600c4b7590e910f60e549ad857e872b4d6c3ed436d86da10bc16483950d8643a43f3439586da10bc2b9870b06da1a5c3f3436f900e3d34401436da9f61afca7d8df3215612a20acc02502b2009414586af11b65e8c011836d0d6205741b7827905020e24233896f09be0e5496c8e83091a1b622adc7a70eb90e56145960706df009414586af11b65e8c011836d02ba01bc1ca950906de286432586ff1c1625bc741848d0db2137c098855b0ca75e6c793455b891a15cc09c842f0ab50dbe012950906de0a2c35788db2f46008c1b686ab0d6201bc21786bb0af6240c5e28599228e28b434a457b85161932233c38904f20dbc103896f0402030406e914285170094233836b2a763e54324864726aa487c8828d612f460f94145857a8b931f7cb84457b85922f142cc879f1352262c4ce947b127510c60f4840503fa1722145c02508ce0dac9aa953b02a2441413f826f0c8e3584bd18f950c9201bc35d82c305920ac45e285992bce15ec218829120c60a2a218c40b0cee10c22e4cd9d1f2e3c4cafa8e4688cf0094233838f02ce4d4c1c6864726aa2bec037842f0c920b241588bc50b324f5c874842f29f6) (ReplayFast.packedGroup 6 0xf2e1e782d32bc206e21e4c2270dcd0e9e2529094872319ac1c6c6b721e50e1eb34893286cf13646ea870924c6149c07892c6854b0b8c6ec42818f824ab213fc31b08761e12137d51f00b6355a0b6c4d91baa196cb144161848a04ec014415596a20e520a8c6771a3903163568660804b1aec03790e9004a05446b0836b018a0f2436782a9254e44c4b059237024a09bc13f840b2a625304300861f03564b042e486490c8619dc34283df0bce54bc37e415182da009403786bb02a203141b486cf05524a9c9018185237a10cc1c880f3067a57f20a8c16d004a03141b486cf074d05362c5929a804b05341f18025018a0da43668d152cb60f340a88366804b0314140815502c20e1c0a686cd06d20f8c325802500de1aec95d83c1077a09bc0d591bd07963ad49b6846b0c750586062828102aa0a940a64155829a1b341b483e302aa0584a9882b107990a9636683e3070e15ea140c14d1bbe03120b4cef521d2171ca9785932135053606297830c9903a617196ee804b05b4074814d06d64414a9d946f02a205a41c6802482d305b4074814d1f2a441414090e906d654ec09c825f28de0a940b486270afd157e19e83dc88cf03640454169a5fe30e49ad8c34829b0534074816d21d201bc01283692f063454b2d960b0272054412f8169071b1b341b343878562582a0a6c0e902da56e406240e9871a05b401280e9220a09fc6b0855f2a760dac35d85ff0d9a5bac0a68386871b157c0b680e9220a09fc6b0826f2c3a25cc26f85b7224254ec0aa836b004a0e3415884668abf03a41b5816d2a7617fc01286cd0ca233c46f18405081644141378d612cfa180c13f863f0c9e1aec960846b05025ecc2af936d1c3a1bbc5e886610cee1bf2328c16d01d244142ff953b04de09fc31f83870049193e9d183868c7f35840aa90e51e664c340624627a6b6314a2ffc16d01d2581c88245c9ac3a46f45ab457b804a0da487d83c08abf06aca4743659a6656ba0b4c55f10f503a62bd80e902da00944d7806f06ca09bc13f8169070e0ac40a686cd06d21aec1e083bd035646f488f929b07963ccc377846b0ccd0e1e366836921f6523a0b4c36504be03a40b680252f0601bc87487810ed24d6c43d40e98af605a4037816d004a05840aa83871e665e0c1b486bb0bfe09bc07485c90d6517feb0580248b931b34326458785460a9c8bb457b82da44c4012455f8af6183c34d85f10abe30e2218c4310071161629c853513ed15ee9ad87688abb1ab430184910add153640793fe89ab198c332860309c112a6a8f80571aad12964a7896288db39cc7228d0b1cde3994b498e2e8677010419d44678ca21012218d61d10c910762e38e7087e71ab41ee955f25aa473c2d943e5854e0f721f0cf33122e00e21efd4b30ba24a84bbe43dda19255542d94395afba026c7998bd300710e4eb0080f4871b0ffc7d4438781c646f446d81892abd0d9e158953086cb582c06242a59ac20f94bd14287851e09e62f8862684ef149c93141c58cf24ff20c3c5850db505b61e480c482bb4e64bce40c5818a0a04037802507c60f848ac82cd04f210bc0b690e9135a2ecc5a794fb16f60d9ca948231144a09dc0c38a8b02ba0b541f94187a1c20b54708933b250905b6037802507c609e487494fb018a191c8ac85f705020b4415d82cd2ca60f84152818704ee15ec143877902d9061e15294fb085e17dc33581632ca60d941c38f3b0f26253499d80b5091e3474931845f01e2149c0c385b122860e342cc8bc5038a403c1228fe0871b1b445184387a7365a2a1b2c2a529f617dc35d816d1e764cec68e865b25d2324c3688fec82db4e6c544816d136d0a96a7d8f4d17610a1e35d84a884f303148ac846f00de00941f183e104f243a45f689ad17662d3cb9f8a25054a09dc6359497187509e601283e3018a191c13c90e9050e0d949fe802507c60314323827921d20a1c8b08a8886cb19e41b2428780de00941f183e1018a191c8ac82810bee0dac14390e92ca619ac5d886c50cf20e1c1528277174e3e045c94387a652017c1b586f908161014093930728d105b63e8816c86cb2d34a578a88854b0dac0ec86c1110909e61b5806f04f20b8c07683511e110a1e8f482e905423c2212ec0a305f106f66eb80f4818b00941f180c50c99059e2b4864e82c74d0c92a866082bb19bc1b240dba70e371a064c0f30555031601282d10192036c062827902ba0e4c3559329004a01bc1f190e929f61abc42782bb040e02d47d788bb0c85057606d82790192031401281671d52123206dc0c9018a00941f083e300de0b1c15d80db26520e4c0ae97390ae61aac35886bb054a19dc36d83dc82bb5ccc217848d21d253ec42794951f5e119a06dc16702c64b944d1848c819301bc01283e3019209e40ae93292e6610bc06282ed2a56186c1be82cd0576253487494fb1a6636b47ee900b20aa3654122831901b5057601280c501920f8cb99866f02a2058c1c3952b07c20f8c35d82cd06ca0b842cc828681930574062952b004a0f841f1806f059a0b1c994825d0b321f943179227019210bc0de94fb1a661f5485184c31b5906f65dd842f09aa1f5450b97b129d206f434590e284bb579c2e4415d818a00941c3838b027254ac03783e307c21aec16682bb02ba10bcb998599178a1f943ea862f220e489c57a8df30a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c5798b5306b60b3cada8a4f01863dd45e890071b5240cc7298fd92d2e0c7c07c91ba96a71ee41e7912b0b2a1b3452081e30b8e192421c82d327be518414e86af2b0254c4889801f0be6022c4f380f72d963f9c918883d13652d3615b83cf2f812bbe1e78aee96234c3c8e0830e961f148c2f5424984920c7c8d64a1b9c423d2c7108e0f1d2527ce2de8a088b0b27cc2c28a1a94a312346238c1917aa50245ff438d8ce60e32512c27d21d219cc3238355103a5cdc52895ad016a0a8cb0e893303ae17dc57180389447056c242960493eb4d0ca6384fc918b1b34462469793ea288c512869713f506f6a7186bf037a1662586c25f030111fe32382838bee1214b70889905064394b4a847f2a692c2602191ca95f71e04af897892c212bde2fb8dd48c035ddc3004af58c26180251dc45b1ef91e761188a0a87cb1ab41e4955f07ca56021f0c845054e1b3437586ef12720a7451d955f0f3a49fc2b6812507c12bce366893914620a34adf93208b931b3449c828d1a061722578c4dd04b52bbe380844c95d7550cbef40e98c065d1407449718d9e25c2571c66f09be09dc46d4ab794d2050c4db48c58dfe23124aad59d12a9190e2fe8b5101ea43c43214ab5a3ea081a543c8af25951a761b892f3263610a43ea869d06ae5b9a4d5d1f52e2d1f5630181d51e66273405a8d56837b1c0c9ab95b503790db689585730faa2a24ace836d0ac11f56895858b0c921ad401289ab067e2a1c3ea8a5f04c62b2ca318ac8935744ac2c587b9004a05bc36689390c9256b454487d514be26ac88f884514952a2635a8a878e06491a4d5c607091a097c13194bb15ed16767e1859d06ca12344d547d58c2218342f887d48f730dc420f87b8935f0e1c4d7817503be007c2ae4a4f8b8e57748f0818928021294a358fbf1ef63b7c6ba8dce948329041c345cf9272293c15b953d07821f342e7843102ca5c7a542c8af2951294e13b9308933b0dcc4ce4a518b8e54bc0af85830b36435a527c35506b63d0a525d4f928a52916381964d24152906356958112eb54f44994807aa7a16ca1eac66d01c2134cb1441bd8e065b3489d897507aa0d4c15b857f146206f235fc6bf0e060f543c9880694771ab42c38a3092eb109c22645cfac82236cb4f92870b9e149c21880f312ea1242403c7032d9a1fc489d8353084e201c2bf4a318d9a1ad4517c6ad0d62586a1e4d53d079226ba516c477156d10c6998816502a63ccc21841dd8a9225fc98b95c30d5e54f41df81dd225d288626b92d2942f454ca914a078f02541424381650ae125ee1ba812512f5281600f927f0d6254c2500c37125e518fe012863f17821f542f88bef0c1a518c52689f784c60d1454e463f8c0e1234012864d14a21b3437586ef13ee38743f29561059e2804742863f28423bfc5714a019cc256747428a6493ef489c9c393a50cc126ae0af90c48663196c19847d58c0e293c23c87d482bf26ac63897b517d9053e0a7815f2a6a2734a87955c933b09b4aae497fa62e375432095c3242e088c4554609933a25fc4ce935b0c12297423a8a52933b26747428a888c13098c3048ac11f962ad24d7c549126526b635c8a270ed126a6243949e9347060c8ba499da8423a14575498b8a7250ba4bfcbeb08ea30424bdc2a9254d25d6175968892e701741464971a54e0494a98496f96a24e2a4b4d20706b9258e4498f4d1261258617088da92a702e4b4a494bac42199c34295329277181c2468653094a43121a4d111069111fe23f829109ae404a2f2d0e50d7200e4b7a847f0522135c9d285e48a071e1423f84d70602140a49cc03306e60a8ca984935a3ce020a490c0550925246e023891981f64a4248bc2e12e012446ac184fc920719b42808661256202c4455427784ee198247cc4d70071239e91682c31aad236e9518682829707540a58200917719b426984fc916745a42264885894e148cabb4739a1ca5bd210bcebb1d663b0475f8ec710fa1a2c39c4213842641a477342138426085c78f487d8216040c6d2487b82124872436c1572929219626c94dc8b9b19b42e691b12c8d207ea758420903746cc8874815a4d2577415c480f844617aa403c549037915fe7a1857f2285200e17180ed1aae1e1404b80b928864a3c2e282148ffb0b8c78441dd8a92077488d47f98f4a492236ac4d90e124ea435686d48fd70b8c979918326f21082343c2e32b1a1a1c78447e7a5e644cc07647df8bfa54323edc5f123911f5623a8bca8f8325ec4c2847312d9194e4ba86528f3b15b493f856b2bba05aa360c54926c510deb29843687330e6436047938d72491a3c2c60318d11e062a596de8ef301a49644769804a49623a0c1090f391ce622b96588db31bbc75646839d2e1a0a36ad5f926291b0e109917a8d830c946e243a582060e9210ac10f042906f69e3974b037912a6171951f04de12a400f802326621b04357919f26351b06384918309c11afe35c94ec8d3b19bc17192fb14062d4414e43e391865854061933107c51a5e33c8f3c8cab359425a8fd28ca30c74a6b464f9df25e1231fca4b150d02a607f80a88c77055cb8f44ed9e7a13b433b95848c4f03cc89f43d187a21142300c6ad2b8a15ba2ffc56d24fe44721c3c549070e5da22e4c165040d15febb9881a8af753dc97343e38e065e6a1efd4f5239e0eea1e6c3d12d99) (ReplayFast.packedGroup 6 0xf84869946b13c65d921f0d4111b510a56a00896682bb0a540da82a902ba165431f8a50852b0aa432686cd054606d415e82b7056205742ca8c170dd63f5c6d3904f0dde040c02083e103d227d413590c31f165e9452680812a3254fc38b8845052a07f43a883ef07663d8c9c88f1c84d75c5c78e826b041a3e821f0c16f2eea3b0c7d095c90fc623fc4fb834512a90cae1cd83971f7250042528da5209a3f5478d8117041a0caa0f2c6551fa1057615882bd054605742a490e503ca05941f084312e2e50021f0c165135107962a486b90552193436686b11bba152c15882b7057a0a9c15181b507c2179417581e487c30a8c87282a90c9a121c1f0856500ae214c28243e1890e10742b8415d8552193436682bd0546057498683e10b021cdc301970f0862548c1d98165280116061f082a90c9a4c3435c86cd06e2377415882b7057a0a9c30185e507920efcb7c842b022624cc07a83ff09ba1604a00813927123dd483d8a4d155620ec5de45e58b8e10c42f28f7517a236a48288fd91f464fec84b806702060104040953d07661c6ca3286f71eca582483a80910e9d1796218837127125004a9e83b3080910c62e384a528d6425a1f0c2a90c9a4c3415183e10c06285a1f0c2a90c9a1b3498682b1056e0af415181b503ba19b41f092d70cbe13f40b3c5c7072e059c24385e5022a0494093879f042651ac6d490511fb20cac78f43e18c9a0e96336856d0dc64bd20aec1b507c2057415382a305d60aa432686cd01b60e9421883e52bba161c37786eb247e081c9dd82b92f3d0e9615382a305d60aa406d864d0d9a0ac415b82bd0b8e1afc0b281531e66161c37786eb247e3dd45e88da920a240cc1d28fd88d7f0a9c15182eb055215bcaee820727760ae402d865b0aba19a20aec1b5054e0a8c17582a90c9a1b3415882b7057a1ae406d81e502ba0f2436089af0dc65be41f283dd01e208243798e250d661a241af950f00761604238870b28020ca409c81671eea293467c82fb070247b433f8ab08b03129448f904d1dde393a0f2c5c703ca22bcb0a93891ef107962e381e51eea2f446d48ec51f46425c0cf84a483cb11bcaee88c303ca17cc2c08fb913e23e8a2c0c5811d0a27aa1f0c3e1055219341518a07083b1b8c3c943e1836a0aa454284ab0c9a1b3415e82a7072e07743c985c70dc60f842b6926d219235049f8879f083a51ac47d9697120906d687483cf02ea1adc0da831f0f06192c35f859929c51e0e32583cf0b36160c1dac3e3124617dc4bf41b5857a06d40ba864b079e1e0c2cc8bc502de538c1da90e9079e538c154864b124659042fb866b0b0d1e0e87486bf82ea0e4432583cf0b36160c57d83e382be42520dac1750c960f3c0da8599178a3b0c36d864b178a166415482a705460f3c48994e3037a59042fb866b22ee0ed6512838d86aa09f44a641b5879e05d43c186bf02ea1e0c1c682a3056e1e2c1d683b50d6e0ac40da83e300c6184c245976a80c7018cb4a478b879e05d4b4187838c960f3c2cd8583266a3fc2321c13b112d06f62e381bd2135173e8038fd9213e422c8c690808b8736a47d19007213e422c0808cf6869358ac492431f8d5228ba135cf1d1b4e0e5c3e58ec304d6045c9de41bda8d6434c0a08fe482eb0f3c0de81750e064d5c154831f084e10943678939083e447c1a4835b0c850d3e87489b6837b06f43264349879e5b3218fd2cf02e90a7e7ff8517200d05d60de83cf0872166c2c1817503d20c7c213841f0c9a186c36782a912720a7c9ef8ab5254e0dd410395d102ca022c1ad82c923fd0a7e1e78fa1069240146d3829f02020d54aa0920b2062141c3d04349841a082c78e953d1ec50a7e1cb89ab0f8905d60de85830b360f3c21c839702ea4f7c72885c3084a107c7d080fb0c9a186c36782a91272401414f82ed06aa413c18c8348853f0f3c21c839705d640c414f91a90f06540c1a745c38b06166c18fc31f0c9905d60de85830b3605d4326436da1d2244a0bac3cf19be0e5c36782a92e9224e418f842702ea40c488f85fd06aa546c3e24175863e109c1e782a9200a5d246d3839722a245c438b8fa12d023b0c4bd91f502ea05ac753805708390c7e1e782a9200a1b3c49c97490c3610e41cb9073257a1124a7f953d06aa55043b88f630f1640c210bcfeb042d06f61e7831f037a23140b786cd127219243dc8aef081610946f3911f06da4f7c16782bd28c20a74ac0953d0be628341e788c50c92173a1b6c31f15de0f3c36689390f72379c88f8427084a2594518896d24160db42e184dd0b610db61e78de7037a2a245778425084e1b3449c87b9223e259432480db12da31bc462848d02de078c2f98f7506d91726449867912610db61e7912b1bce23142b985c9125227bc4de814106d925b61e786cd127219241699461051a0a7400f81892b0125963248aef079e1b3449c87b91bce447c06d8d41079e06f4462816f15121234a008f751251258ea17893092530f3c4628905125225b44b2814306d9173e4b1836c8b932f243f193c117bd0c7e1e78701225616545778b4d14620c7c97a913b14821722124c06b04911726213912b0b2a0f3c36689390c921ee4ada866f0b92447c16980db0b9d0c7e5a6831f15dd290604580732ecd0c7e6f387b9084e0f3c89585950d9a29040f185c7084a24e43248439223e)) (q (ReplayFast.packedGroup 6 0x366c947944319724c6c3f58a030d0e439c3ef426f8ce617dc65182e303020a94320826e883b0f5c46240eb8d4219545eb80eb22822f6a075c0eb0c962f52075c65517ae519420e8b5b0d822f6420880ea8d831954a328b810d821954a328bd70e022f6433c935b04c60fa4526903d25dd1b0636b8bda883b10745c0865517ae2f6433c93fd149a21dc32a8bd701da097c9078f4d16161afe2058a00883b19545eb935b04be098c526963f083a03b2350c025155d19661eb923685ef4da417b46558c925cc2315c4b90c55119e00e84668c870b8c8df463f851209d401c452d822e14b2315d7c900fd094635982510266568a301c1991c2d1796310851927dd173e03680950a22464a2c0c319112d159614a82068abf368c238cda90b4234f2126c24d004a0a321b3c421080905b6336836702d9118698d86af0e1110c626c886519e61dbc3568902883b0b8c337835106aa0a743578f0887e7098c1f943fd8c8e17dc33884d90c720d9a1f9c02515290f9625c906c87c7142427291da87c30ff49c243df9f3e04141228041004a32b40138fa5064e531c30d862b0c660a648b887172d46477426181911f420f7ca8d80f124d50f7e0828077195a0acc8ee8f990322500491f856900be184cade43dd8e8a1e6428b967111e10f26021807f1c2e04047c443b99a3626c41dc93c50342347a1dcc9b11a1a34421d3c943082a256a1d2c9e3131d0e6e16e8310870f2c3c76c43499b1e40fc25a9038865f11ac270432b9d4235640ca8ef6853712b425580e12d4109ae3668e8e848f392c68084b51c91077654384aa830f019c0368da082cf061c031415d8632190a031c063036a0e5c0b3815d0c361b3c32489390b0640144918cdf063e07744bd89711d4e0dc40f482471f1605c49c9947520fe00ec7eb8e5106ca138c13595d11b4d09ae14d80f92c621db2123d27f048e4f420eec6490b06248c761933512265c54324858312461b3c49c864919be0f8c38290ed03ba340cadf8e8a83bb3f5cbba834882bb059c03181b502ba19340b38063036a1b34518893903ba05bc13593df052b53ccae8426b874a1b3449c81dd182e42247c5907f08aa40140b78397052a5e94582909d0d3a566c2af83bb07be201a0eec6cd0dd61bbc502856b037a281c0a99505231254c41b881dd048f0f24327912f0775077623082470cce03c49878a4a837b22bc0b5950f2e8d05760de858302ba248a0dec6cd14621bac377856d182e3b0c0de93df059e0b24103953f062623fa0dec56d182e3b0c0de81dd2e2e09ac39b83bb209e0cbc1ee41dd982e369c76181bd0b3e1f8c7d097751dda24ec7b1897f2a7a56020b3c59b0c92018c2cd86cd0b2a06d40b381dd2e2a01440a9808b2a62037c06e8371073507760b3859b0d9a018c0da81dd22260144457971c83bb166c2ca8a310d9a1ad42b7805501161b8c06e8a4b24da0dc4a9892472bb9059e0da80630b3616540b381dd052a1ad419541dd8d9a24e451886b50ade5c5c1dd958107825c4c9869407040244bc8e087cd2612568c1694167836a018c2cd8a31074a1b342ca81dd02ce48fc4578295070e273488a9746870f16542e3859b05a61b8c95c84311eea2f442e793fb21ee03c48fa42958d9a24e44b982d3206e292c8fa958b2381077636683c9077656041e08bf5261a44bc2d94167852a06d4031859b14620e9436689390b2a171c0b38a85144e00e4a8794f9078254f4112931b08660cf40ee4295836a018c2cd8a31074a1b342ca829507924d3cac082d3261a40dc1c343a5a70e12b498680f301e20e6e2198a4a852b171c0da859b0d9a018c518859502ce26b4169833103bb0e6c5e885c282bb4cd47619627183d018e0ae80630552193436681b5057a0adc15881dd052a0e942ca8c170dd6425437784a5062651d4092879e874b06d4154864d00c60af415b81dd052a0a8c0b2815321ca00e41d2873707ca2b8a1d2c2a3036a0aa43268063057a0adc0ee829502a6059401c86b508620e9419595b2874b1b3435a923f245e0ec43cf4295852a165460b826b209d0a5635a9717052a4cd4195c6e32dc5077615882b7057a0aa432686cd0d6a0a9c15181dd02de22bc25593891eea259c19583c9074a485c6f0830b074e03b40b5803b242e3784457938902de4d241e485491eea04e436686b507e6579435083dd0d661974771870b06be11c419483b916ba10441c08a9c87733e6c6a78e192666142c04793b2874f049ca7b8b3107c90e960b78549261258342d993fb19f6015c185865d275611c437a870a86573dd42e38bd1095236a47d19081212e422c9fd90512e9e019c08080430102142c1d98f650e2e41d404895a083bb07742ca8c172eea0e9a0eec64d0d6a07749a1928709560ee49848295a80210c20eec16707920cac14a41678b8e10c41cd8bd11b523b140cf8fa280c706d415182a9057a0adc158894d00c6059c45784ab02de19d432686cd0d6a0a9c8e285051eea015c872816b226a543c09294f7077e196432f80ed03ba10ccaaa8bd1041236a48288fd927f6422cb4c909f00822efa0b3c16f0c9a1b340ee816680c70adc158894d057a0bb415480630b2a305c7d08ec32eea3f5c6d3904f1262224c025810300fa1c7c7a6406385620af415183a512a6018a1d2c2a90c9a0a8c24390e507490e6e2e38fb90736) (q (ReplayFast.packedGroup 6 0x434036850b09623fdc7158f851ffa023c27487250376402418e87310d23082c10683599e9e34d478141bb82223fdc801850b1f0a043471584e90e461e948d580550d820d640dd900086b304447fb865d1fea0d6434846c1a006138c27390010d4f117432e84911fea185c9bb8fc089d3015434b84e309ce400422e84e9091e15a475546978fda1a461648fc089d313a409186171f8118ee18b86398cba3fd2318c24d1fe918267fe927b1ffd17ee0f481ed1e9e049c3c445dfad5640222e6c1ab23e914666bb8f8501ba14622c3c1912342067c8e88eaa8aff35dc7c2855da89214660c891a1033e146228ec191234214668fa8eaa89d3124490684e30fde3aaa26dcf851aee46840cf924d1d55111e3248c2a884f136431c43d183b20b8c1e8426d84da236a212c66f0626494405a8960883f3d4457643fd898639021f2d73b264e049c1f285f71ede594c31f891700710f962408a20854b328c15243df8dea177a0fdd3f303f50f465988ce4879b431c99343cb8ffa4bcc19e8936876b22dc5a8438d8c2e12321bac9d702862caa1a9c5ad2b6d0b960f78045023202440368519063a1cd439887570e4a0724053859f09c61382150c45709d237bca5080a6826f1ab43578136851b06cc141c5692aa1095615082551e11078e2b1849282db0084b01416387ce03ac0b182c3056e0b3c3ee8fb91efe353c1ef8f8482c70b3c1ad816303c605b41f3835b01d625e47ba83552c920a349dd943705050a36b248163088e491a141c48d0c961854879859282c70f9c075819103d210e414685070a46149c0b1806702020b94107823923961d6c00187bd06520a0a172c163051a148c1f380eb07ca41c20b1c3e71b3a0a34291843907ce058c2938353021206440f4820f22aa1d6c0c38dab1b460b94975435387ce3692172c32706520adc6bc428d86a60d6c1f3844d0fe259ac11381bf2a0e1c042c94283a13236ac25c908c82db4f1c0b642718e861bb20f1d2a1012e1bb20b6c16307ce0d541ad8523241608a41118227089a5d5c377820324f653320b1c3e7013a147c9058229044e1fc41f5950702c601dc2c981be82c70b3c0b14169a1d22d3a0b1c43903d20f9c04e851f241608241148223044e1fc415b819102d205b469381631a6e34fc69d915507321d7a0b1c16322aa35443978d4a82db36046d98d2f0e5e35120b4c3e7013a147c9058227087208a411182b7032236940f482c31ace357c6908d3910f635220b1c75d0ea6047c0e4814f8b3e171a059c0252ca606d40b48f47103a016c4ce864b2ca6085c1e780b30072117c241859321d23bd41da40b382d20d54a1981911e8e17dc335864702c6475416e881d04fa192cb298217079e028c1cb81150306053c271838d07fa0a0c05985cd09ee078c77a859301ea424410990891ec63c7484d85070b421164264817b22121eaa0a7c375006a05a47a3881d06aa09f43259653042e0f3c88b814f02da268c38383ca82d3594c01281b50c9619ac2fb9653042e0f3c05184390c8e161c146977f04e20dcc2fd82e5072619ac1b985fb113217dc8a381912ca60f340b6828302d105b62e390e902d90f3617283cd15e10e4e9058392879b167c172865d0d1209dc52985071dea164ca2d9089212a3e84848909b09c604242ec8459042213242ad823e851b191c33585f7014645dc21295432b55096e01c950f2995085e01283cd036a0f34012801d005a4f1cb29816b07a2598c05192cf278e594c00e8025079a00b40b583d1005e10941e7828d04b619b420f809d013619a400e802d02d6594c0188467092215743fa8216883f039c1e7868908ce18c212dc0e7013a026c94e825a87a3025c04c83cf004a0d542f988271022203413190e926b620c43248828879b009405193a312ba0f34b2990e9110621248d7885e879b1c0c1e892cf084e482c1e6895d084a1c0c051841f1cfa096a20fc3cf259e4f34213920b06b60f344ae93a303221c0c2e980a3087219ac33694e30bd629142b985230afe123406181e320f6107c0d78f7521d22f0a1e6c3cd259e109c881920a883f123420f86db06c9107e1cb907d1eb63e6478a81092401028e20f83cf0fe20dc47e28025083e1c7c051923903a20dc47e2920b09b6028c1b88fc52e9200949b082e9083e1ee40da886d2a9a22ec240864c89b743a43dc841f2e920f3c26d80a32c821134377851d0bee09dc0b6451d8f725d2432640a3883e0f3c051844882db54bc0af909681471ee426d83cf2e9258fc91c841f014643a428e816d212631bc729860909ce425a304cc11281a304a28ed63f0f720094874835b09b65d249ae8d1d0a3a1824629451d8cda58a20b6c6c109b60f3cba4851d02d9170e55b8a2a814716ec1ad833f09b60f3cba4936105aa58fc20f87b9089a1bbc28e86610cee58a463790e901462a2c40286908147170c8138c0101461a5a2e1ca1d04ba302228ec6ad0d4e16c481d44db8a3a0adc28e84db079e0dc47e29239083e1b5a28ec3cf2f0d136e1b88fc5004a107c38f923903a20754b2083711f8a1fcc381829326c219741e782e90f72482c28e84db00720adc16787cf0c76055c7ba81c12a9e170a38fd5ab03691b5e3e783bb2f02409426e920a8d83409415b914a8d430594872467384524e3232ac6ff2ad90a962fb8f6f0d6e1b5417192fb0e12) (ReplayFast.packedGroup 6 0x1edca8883e320124004231862f251113a62849000881f3e140048d77007a0b9480280110376400c2ed8711034a1c6438e87210e4a1d843db90bf1e9e161c7fe84e909c6139c20744e98376400c07b80dd0fde029c29e8eab0a1213a22c3c0091aee0b94802803d03761c4439087b70e321c9480185db002203742758d8d07c61fbc36043538bf63aaa004c2e5200a00440dd900301ee03740868e2b1f0a176c1a98ffd09d600240f481f103da3aac7a785fb1bc640042cf85090ff214ea004c10d1c56400c1a98ffd09d600247ff81111fee06ec6c6872d0f6e48242a1c0d520110d4e004969b1ffd00260868e2b011e3e140888ff705ca4014008900301ee150c7fe800909c6139c800845d2bee0d4c2cf8f4f03da082c2c3943503923aac08a811f1e06069c8e745878a1601b42ed87590eae1d443db87350eb654741a1823c8013400c2858f8505ca401400881bb25321ecc3d891910f4e1c942c38009093d18ee9148f028b0f04347158f850fde3aac07b80dd014e161c0f481ed0b3e15fe6f18f4e8a873e140868e2b200613ac94c87b323224f92172c011049a3ffc2a18e2b0afe0b947fe900309d619f2172c57f1f0a04447fb85431c56023c801824d1ffe142c036801101ee038402a869709c6139c800845d2bee0d4c247859f1e9e15a41058eab286a0b943ab90090c761cd234bc57f0a8638ac1268fff002219f67c290030a1606ec07b80dd242e52cc2e9859f0a7a1ec43a987a70e4a161ca1187ef000a400475585ad0bf606cc8e88f4f1dca07222bfc0110a8609347ff8f85039738ac6bb803d2006142c0dd80f70676044c18b87270eaa1d7c3d487b3067e512438b857f1ffa072c29e90bf09c6139c31ccf4f081f57ec80041cb811e400c285806d01ee174c886859f0b0e139c80085ad1e9e07b410582390396103c3de458781ee03743f780a728461b022bfd4490abb1c5c3cc949c8a8700440dd810d1aee3e1418b91df200600441268fff0a1606ec07b87170e421edc2ae85430ba6485a2aec7990022093408683170a3a3ff47c2810f1fee35dc8018fff0a1601b40dd8cc50d16402429f8ffb2516186c31491ef0ac64cec800453f881610ecad08449110d14767c2810f1fee04346bb90031ffe142c03681bb01ee010c400807f0c361c5c390871b0f4a1edc28e868b20124a2c7fd820f2d6252d42bf8ff48a3b400c7c2810f1fee142c03681bb01ee14fc2a190010ba60a4c7a7809104160b6cb2e8638862f3e142c38d76849b00440708cc52f9e4a1a008c0112006401c2ec8f848023401c28e8fff002238ac7c2824d011e01b4801850d037603dc10883170756464c39887af0676467429e8d7709c6139c275811120023ff47fb80550d4d0c5e12690030a1a06ec2ae8d7702223fdc18b8ff50cfa1ecc8c8865d2b32400233ec1bb200603dc29e84e70aff1974800455d8422400c28681bb01ee038419d87b30f7614f427184e709d640047fe877b0b3e170219dc077037603742ae424da01209347fb81111aee3e1403681bb2006037419d867d1ae61ecc2aec71b0ab90cee7c2808f200606ec06e83ab0e2e15fa126c08f00da400c0dd831d0d161d047c240118a3a3ffc03690070376400c0878ff71f0a00448008095049a402418e868b0e810936800810d1aee400c80381bb067609347fe433b8a1a010ca64424da0023e14108810f1fee04346bb9003049a3fd418b86970e29093602d9001021a35dc801871f06760c0430b824c867735dc19d8fc08e3f400c38b87990d2e47ba2efc65d201100467c28211021e3fdc03690030a1a06ec07b85df0a7a544427190090cba3fd418b965d0022464438f4011821e3fdc03680f7002211543988ffd233a016c353471f8376400c0878ff72a2240240868d770f861a5e30d865a8bbf3e140868d7700da400c28681bb01ee1ebc38f872e8a3b401c2ef851d20021a5c715871f821e1c7a34bd0070bbe147480086971aee044438fcff7063a0c5c31cc63920111a5e06881bb01ee3e1434b8eab033e07c493e94488d2f400c28681bb01ee038438f87210f6e14f427586968e3f01dc0dd80dd0eda512228ed0030a1a06ec06e871f0f661ec438d87a70e4a1d3c7fb810f022238ac7c28d7709ce1fbc28e94488edb06448fa91a08e9f400c18d83171ff63fd43a78e2b0eda5a6c7fe476d8a7636342cf85a103d259e47a7474f837604346bb8f8529aa5a040c891a125023aaa38fc1bb200603dc29e84e709ca38ac7fe810f1fee0c7438f45dfa006401c0dd800b1c5604340878d771fee1d3ca8885df2012400401383e31ff91d3e6bb80671f0a400c28681bb01ee1ebc397c72f181606448d08737aa7a3d3a397c0670f661ebc38d83ab000601fa2efc1bb200654442ef400b80163e1238fc0272011002e0479003200e143438f87a50756002c913900109ce132a38fc1bb200603dc3d7853d09ce1b6e91390008377400c07081bb200a12f425b8ffd24d63ffa36bc0691e051b0675584e98bf640020ddc1bb01aa06ec070900909d21a5e9358ffc89d313a480390030a1e03dc25f8d77022204347fb8e2b1f0a1a2c27586970bb252fa274d0030a1e06ec07b80e101ba49ec9138ffd2002129c25f809509ca00d46bb8111021a4f9c7c28ff71c563c0c34b831d00d208348cb41bba00603dc7928fff0222)))) (q (q (ReplayFast.packedGroup 6 0x1ebc3da87250ec2005c78880a70002011c01e83ab1f8235dc1608ff7068202aa00bc0171d563e1400580dd03d207b42bf4011a00613ac0088ffc802f400c00390071f0a176428681bb01ee01140f8801b1ffa0044a5180a68023002c80180e109c6139c3bd90008017001c00486b10b3e16cc00881e92006001c803850d001203740998bf503be3fec2008371043a3fd40058e2b021a043c6bb8ff71f0a539c2ec843b0ec25f1c0c884da8017002400881e917ea3fec09980dd03be10047fa8007200e0874801850d01ee002c7fb81111f0a35dc033833b2d61002e004801103d204cc06e81df08023fd40498bf51ff60c840039007043a400c07b80171aee3e142ec800b087607c411f8eab03220144b784017a006001c803850d037600f4b6240119f0a003c7159003000e401c2868009037603dc2ec8211002e3fecabe8f0300363ff42e087bb0f1e1d243b18d8b04763aac8d0819b0022401200dc4eb2946363200bc007200e084480185d9001e38ac00480f701ba002c11d8f11032210ec7fb8111234204bc0c4400b800e401c10890030bb2023c28681bb01ee1d6c3b187b70a7a1bd4273900920021974190800b0f7a01b47ff400fa006001c803850d001206ec086810f1aee3fdc7c28067001e55f47fd843b1e2214fc3ad400fa006001c8038f850bb2043407b8f03234245743af871b0499001e00481bb200603dc7c28353000e3ff400b8d770a320f2402187170e321c743a887250ec202947a7800f1b1a469c11d8e2b0ba6043c8868ff70b3e10ec0e48ffb023e0b6a007d4b3003638ac7c280a51e9e07ac7558057001204a40038ffd002e146428e81bb1aee0f2438b87a5001e400c06c859f0a76400423195132cfe05ac03a9348814b001c7fe81bb002e14646bb83c90e2e1e9400780092006037409981e11a860b2a00dc0071ffa06ec00b85191aee0f2438b87a5001e3e14004900301ba07b400d8f4f200204cc0f0859f0a75005e00780071f0a002406e810d1c56005c0f681f11e9e3aac0999669259a078402881732de206cc9a44017800e3ff4801810d1c56003c0048f8506a636343918751002e55f45fa94b31e065abc7a740178222003c0dd80a8801f003c00b8053821a080a00bc00f1e9e07a40038ffd00123e141a981bb200603dc6bb85190792010c6c487170e3a469c71587510ec2043c11d8ff70ba610ec8868ffb0b3e55f40e4811f1e05003e0f480071ffa00247c283530d5e1aac35881bb200603dc06f8cc5001e35dc28c80670792362438d8e2b021e147405780b11fee2c544978ff520021424b2e400f83d2001c7fe80091f0a0d4c35786ab0376400c07b80dd198a04440868ff71c5601242758d8d051a1ca4395872d0ec21e1c3db9209201209c47fd843b063608f411c834d032214c4a8d86d713b1001e0048f8506a606ec80180f7001e35dc088810d00aa3fdc715808f000e401493d8fff00da142c029801700223aac0ff8045051a0294391853f0f7a3fec18e86ed2011005e7c2800f1aee01540868e2b000e40140298111001206ec054957d1e06005c044890481533fdc7c28ffb0892277a029c00901ba07a40f681f11e9e3aac96685691df9001e0078d77021a38ac0888ff700123e141a981bb200603dc06e85db00a607a40f6801b1e9e400414696690a1202a41f784010002001c3be8ff480a7072c0078d77021a38ac0048f8506a6400c93887630f6e093c029845b08ba3ffc80084e72531093e80181cb1f0a00241a992710eba1c942ed800f1aee043471581111fee03dc71680a7049e139c22e900086a7083c1068ffb05b755f47814053821a38ac00486ab0d6203646628047008a3f04755812900a5072e7c280090d5e1aac06e8cc50322066ca8d8f02803707c41a9400f9f0a103c781820d00ee14640338009200603dc93d8fff0a16072c0878ff700361c6cb2e8ff504b2003c04a809120023d3c09982b8801f002403b8f8524f63ffc0e5810f1fee019c2078f03041a400c28580f70a32006c38d965d1fea096435880dd0bf63fec16d900907f6583c0998857001d17ee03b8f8524f63ffc0e5810f1fee400c285851900ce568438b824c881f01dc28c80671f0a00240dd900301ee0374abe812f031e3fec1b9840f1d5600fc93d807f1ffe1c5c28581cb021e0ae47fb8587a0020254ad0440f80120374097818f06d20dcc1b8957d1ff6473c7c281ab1386401420781e92cf65e74a59440f841e388c80142e5998a0644a8d91a0849f002406f80d905da0bd41788fc11fea093c030944305d50b2e2cf82ca851b002435786ab0d62037c66282ed05e20a32165c53b20010a3658a8ff4849b35dc00dc1bb23bd005e00483171f0a064c7558011804a04a414640098b0e3ff41729005001235dc2078e2b1f0a069480185db021e3fdc0338011037603dc06e80d9198a09347ff850b002e402418e868b2a220b2cb3b87af1e06000c01f80412b421ef43ec8eab1f823fec1058125076e3d3c91791290b5613d200bc2e5200a00246bb8f85034a06ec8ef9003081e38ac2c38ffd00b60b9480280091aee3e140d285db021e3fdc00880f7198a1c743b0801b002e3fea00dc0e101ba0364a59873324be17b43148703249616ac00d458785ca40140048d77081e38ac7c281a52006176c0878ff7002206ec28e83c90e42) (q (ReplayFast.packedGroup 6 0x477a07dc4e309ee13a429e40d3814a38ac7c281fd1e9e082c02385d3000e07a4801810904761d8426190050ad204ba052c04703d2174c04f80d31ffa02946bb8f852006078407d8f2509861bbc22d90050ad247acab541e181f2001ca2481e10e3a401c3b0940281f717ac93d8f24814b3e14801804701a63ff407d800102e6401404f81e90ba6001c2f38203044602947ff84b70a1618ec0bec20d22ba05f43ad40a580be02940ad808a81a7034c07dc0fb1f09034e069900503d2001c00094831aee362480140d388de33142b982391e06034c1268d770016069cbd5831f0ad509367a780470ba6001c26094490e3a1d8411ed0bf1f09034e11c8f0303d2034c7ff84b308aa08f4024800703da1e5c6bb85550015034e7c2809904723c0c092804903d2011c2e980070002331406984e3014e1ca43b0823b0422083c8038ffb0a464dcc940957d076e5d8c0ab947725821d2c59040d39f0a01240f480470ba6001c11e80a70e461ca43d287610476034c1089007125e5afc800423d89d6400a11cc1e904721ca46c69002847307a402385d3000e1d848ae8f8483db512407c92b282fb1e643a2849f002a05f20f0c109000e00f4a2487190e3a1c943b080a7272e42fc27186388397042400389348017049402881a7001507266bb8007247906f600084e309d637847154047808e03aa03ac3890fad011e0de80471ffa01d480141bf8c924a1a0ded005008e3ff4088d00301af12f40754047808e401406b81111ffd011e02385951f0a06ac781800102e635dc06b8fff0f8e400a0b9c1b300e5035e02f8047198a48cc06b811f298e17d4a7b86cb1dea5162004c12b0252116c6628008823f0094b3d40d7808e017c22d848f246639d406b804700be48cc309845b198a53dc31984aa81af011c02f923308b627a424783e5023e3d3c04884e3000e05c40b99005004e40240de81a7059e3e1432592791e063fdc2bb900700d20c7406b9002837b28ec0138fc1200a116c2718d770082191c93c9343200e400c86a85d507f905ce023811f1e9e001c0009483035635dc7818f852ca204be4e5871d0202001c8ee8fc0823f011c052c05f24660264093930b08b6123c33880a503fa191cb2f40a580be48cc22d848f0ce200949734047800e400c0239005023e3ffc0978f0302b205cc05281bf12d5029608f8fff014a116c8018047200a175493c9006814b05cc6bb9003008e401408f8fff1ffa02940ddc0070313385c39087b707c61b6a0b9d003008e401408f8fff025e3c0c0ac80691f0a04242ed820d114206247fe817308c61e041ed90008313400c0239005023e3ffc0978f0302b23e142ed88a1041a0424034845b02e70b3c1e18ff720125444287831d0e2505660348001097a130c7fe8d770ace0b24167802714823f047fb900902b63e14085850f063a1a2c2ed820d1ade38ac97484e309ee329404a9000825f011c8029003000204bc25e84c31ffa35dc2b381a7148104be02390052006047c7ff8159200e1754003896b02b6489c0974159a4f64d24885412fa002401c9848bdd204a567a08fc047200a044680180ab896e03aa054d44d09fd02962ed8f84808f02942718046814b400c2b48ffd00ea155400380a903660292054d0030ad23ff403a8555000e0004ab780a59aee010c70b87190ece5b5423d8fff08ae1b6a03ac001097e520c6bb40478ad23ff48018555000e00040238fff2906489c6bb9001097e010c70b84e508ae01d2023c5691ffa400c2aa800109621154023815b035606cc6f08f031f0a35dc71580430c0613ac03ad4130e31011e00384a4803712cc0754007800e3e1200bc4e30919003e09282828013441c2554007832200040038d7700123c0c0c9956f1d5500260c8953d000e35dc0c880010012003a008c001001f573475580011e9e07ac9d093df1f8238ac1678ff7230e4b0c7fd40098322001c6bb80510002022a003c19100ee067c8d08eab024a001c004818b031225c4b6d400980ee06948028317033e3aac8d08191004a049403b82831ffa216414f8fff008604049719296800f01dc0d29005062e401c0cf8eab234204940808191000e38ac01e800f06d20a0c7fe8011002e3ffc14f8737007a401c08081ed0542400404e8008802f54f47a781ed05421b6a008c12505063ff425f9002801f01dc0cf8eab24464682005c02502e1002680380091ffa017c2b481712a26114c22e849f20021e6c2d087a7099d002622a9205093d001e03b81a5200a0c5c0cf8eab234204040338191000e487c10f8f4f012208947fd80ef00ae025c8038211024a0dc41b983692a1e05c422981590ad200247fa832107e22dac2d0900108c63ffc14f88590e1d002687f82ea800f1abc35582e48003036406e80090d563e140008e2b021a35dc00781e9000e06440cf84db1d560da402b81bc800f0004715810d1aee019c0878ff7000e401c7c2821120061764005850d001206ec07b80dd002e3fd400882ed23be09fc38b871d0e423fec3b087b707c208fc6b98f4f0686302a00bc06704221434b2e871b23bd00460008e2b021a35dc033810f1fee001c8038f850422400c2ec850d00121abc35586b101ee037c662825905d62c541fd8f4f1ff6024421d916a801f00040078e2a8003001c8038f852006176428681bb01ee023c008853d0f62) (ReplayFast.packedGroup 6 0x35dc25f8e17039635cc38b879902223ffc1ee82c51e063d3496a86bf26e50446801801303763ff2068c17300263ff43af807fa3225272009c0091d56004c0688e2a8027400c00084f72776016c05f845d091e4304303855500123aac0888d77007e07a49138fff05da027400384b9020a01fc38c915b0e1a052408a80130c7e09a47e0411180b6000427b80ff08ba01cc247858d0b1e43a40af900281ff40140de900281f7007c1bc931b017903e60048eab01a303447c240d380123aac068c1f101a100462b7801081a303ec7fb80f91aee034c068806100123aac08f81191e9e045c78180070c2e03fc6a682ed05e218c207fcd7700c202648018cc51e4a130c22d89cb200a12aca9e93730ac6188a07dc2c301a103e616480d181f23f040048eab023e04647a78099022e3c0c069900301fe01140038001059e01cc7fb81af05ea1dcc8028f850e56176c71684a10f0e03441088ffb0696401c950818881f303e46bb8007074503e607d8d7700123aac08f81171e0604647a7821f01a6400c07f8045013e001c00097d723f201f438c8725272e4004088851f200e03e47c2411fa006047c8028159037b03ac25b8173a44e3ffa0acc11f200a034c80180ff00123aac02280072002139c05387270e5a1cfc3db814902b235dc0b984b70aea3ffc87e82cf004e3fdc0c4c68b201105ce069800700123aac0229003200a400427381591aee01542aa809f282e3ffc22d927482b3130c0f6411fa00603fc0048eab008a001c08f8d7702b2400491d939682b3047c6bb8573200603fc0048eab008a027c00392271ffe3c9431587170e321d448ad81491f0a400c0048eab01a611bc07c81e1200e174c1498d0f286a3d3a08fc0d3200603fc0048eab000e000402a80731f0a06bc781811f1ffe142c0ac900108ba05cc106804502f250e4271824082e7027480180ff0ba61764803851f05263d3c0b9817d8a6603aa0b9c06900123aac02280070002029c8cc81c7062a5d447fd415981fe011427380a70e4e1d246c5411f81a63e140008073035e3c0c106900300123aac003927b200e489c2ec900109ce05e2069d00300123aac022809f000e3ff46c48d8d1aee1c9c39f874901d612c425e8fff200a047c913814909fe1554008894f035e034c7c2412f84c24d6a08fc0091d56045c08c83588223489c79240fb9aee3f0400394db1fed03e60048eab03e217640f040d39b163c0a054cd6b1e0502960048eab000e0004250843b04fe38ac11f82ed00e2161c3ad40478c8e531a008c01108b6489ca6384a70a4603c40008047014a10dc24640a59d9e47aa023c45b00b650fa008c0471ffa174c80180071f0a0294004922701523c0c69a81af002102a67fe90032002139408485d300123aac003820d02f238acb4e81e922ba1d743d394b4814b06246bb404f9c2e479c1f1404780123aac7fe804d200640142ab84bd008e3c0c08b8f850bce08342918df103d63d3c111804e808f3ff48019005097a00247558557009a179c2918227008e0804027c5d10b3e16b43ca9000808f179c7c28ffd2006401425e80091d56155c02381c113de0024755800103e207ac7158f4f009e02fcaca80a8808f002475580072a7a241c0f58f4e801300247fe80d302224012004d00300123ffc06980ab2009002602f80d3200a02940008009008e35dc045811f034e3c0c801815901d5011e80180fb1c56002422d804709ce44048004047800e034c80284c328921c843db871d0ec203e405280470ba614f42868509200e40046a1823d1e9d03ee0699005000e400c0978d77020a130c49a80fa825f0294801845b00be002404b800101a640140238cc50116047c0d385e72ba6159c781928902b2187ca86973281f7029480180011bc2034c80280470ba6041426180fa81a7034c8009227025d034e8018001014a520c6bb812f0a12034c7fe85690012047a097c001008e520c6bb85d31ffe400c792850b020a034c7fe8569025e138c29e81c90f6504be0698ffd020a029402385d3000e0004974956b1c561174a2490010e42139cb7240d3814a011c2e98007037a385c8f391da814b011c2e98007000207a40528e2b03fa3e147a7820b01a63ff4801810904761d7c38d8e171aee04bca419004825f011c0528e2b025e001c0698ffd20063e140fe8f4f0416174c0f4810904761d7c38d8e171aee1d8c3db91910eb615cc25e85e702fa05cca4e8ffe82e705cc87a853d09ca40020bec00701a63ff480180a51c563e140fe8f4f0416011c2e981e9021208ec3af871b1c2e35dc3ae87530b3e4d24aff800b1e0505ce2878509201205cc800412f800e034c7fe9003014a38ac7c281fd1e9e082c02385d303d2042411d875f0e36385c6bb87630f6e1d6c271812f200a179c6fc84bd0a7a143c80481738e8619747fd92ab1fe904be00380d31ffa400c0528e2b1f0a07f47a7820b008e174c0f4810904761d7c38d8e171aee0004a4140d3814a38ac7c281fd1e9e082c0f480470ba6001c801810904761d7c38d80d3025e35dc79291de825f400c0698fff0a163e1402385d3000e07a4084800102e640142f384b702fa3c0c0d391d081a702947158057008e000422d80d31aee05cc2f3808b2512056c323923281a702947158f8503fa3d3c10580470ba6001c0f49003021208ec3af871b01a6))) (q (ReplayFast.packedGroup 6 0x141405b833a869743a41b2429f853e2b421a3c09b013a03940738e90865725e4075405380a6022a0b5c54d0655011e0b28153008e05ac189d1cd06250d0e01b83418cde181417083208677027447c43218cc6577c333416b80724f1c0b5431fa09241b421d8f9a862f43a453a430f913617fa162c3e9058902f648080bd139e05044dc42db8c962b4a162c2db05890bae6fe80ea858b0b140128ad6858b0b1416d864b18a10b1616d82c522560bac172883b146d0b6e18782db0cf221da187c70105b619e437586bd207a1c04225427584ea5772182d0cd21b2188481042f18c96311a175c2c510c1032625584ad006e032216dc3c705b644ac162886116650b96380935685b70f1c165c02515a90b1616587010dd604e435483c7058a15b460d42c58e021bac3558139071e0f1c1658ad502820b144c942cb8e020b2c37586ab02720e3c354856d0e022b0c3258c1d18323d3420592ef27ea297a165d4e30e021bac3558139071e0b2c5688ad705af262c07542cb828203ac162898f13162652162c70122560facb1d89448543009411e429fa21e2db2146cf070c423caa0cacef31aa6065474e428b80c21da2144c1411cf509fe0128ac884eb00cc0169761242109c6012856480c71b4c1eb864b00c509a61eb802502cd096637f86b521d9093e21e91af067e097c937830c849b16f437e424b882a4c6421f834703c1090e293807e809f594c02741e388be078a120c66f073504a633a850280eb04a403a423f9e1e2bea11ed0e915d906b634281ac84734844aa542278082475a10fc5fd0515082e2c894e283db18741ce41eb85aa43720f0c36120c2227c90791190a360844a1341cb879e4bba0e4cfcb08ea17bc27641c7ab3a001a0dec69907ea4cbc2df824b235906ee13192ae809f013c13741899d821ba476e41738ae656720acc9e113750526b36837e81f303e451c4147945629a42e18e7a825f24ac907893c823f503c08ac47301d504461ba8a9481ff17e430c400f8356003a07cc3f31695034e90f8de481a3009454940c396a2563205ec13f027a2a32054c22922c502969ef856480f716bc873404f8bee1c2413a82892caa137c01c404780ae049c0fe816a802701842484011816a0c3a004d57f1b55001e617800700222e42003c439002630bc0048c2b004a001c56240138c9230ba008cc2d0e02111c1f4889c8013192c6144007985a2e44a3f825f04c6298c0038b2329e22d941b887e6800f51fc132826304be0d843648861000e2d942069267087a10fc1cf834703d650e2003ca630fce03b4357833f283e4bea000cf8500123aac00380010022084480180d302121764715804f1ffa004c27192e903d208ec3af8749008e0294054404781a638ac0278ffd0026138c02d845b008e1242009c0d31c56013c7fe8011200617642dd801300d2019c0368f031aee3ffc9ef81af0bce0b3c0138ff720121a2c47540138022400c2ec8109002640042898211012a0024755800700f6464c398916d0e9246740f481eb1e9e02f405293f71e0502f60278ffd08b602f407c8f02817b00040698e2b009e3ff402d80bd05da025c096902525aa00e4a8a83ef07fe090c16b8ff480f7013c7fe807b1e06030c052802720120c740688ff6814b034c71590031ffe03fc79284b7014a4f7a07fc013200211648c896bb2005030e0698e2b009e3ff402d80970022400c2ec8109042216ec009900100123aac00380010ebe1ecc11d823f21fa07a40f58343017a3d3c7fb82ff060a04b4812864f27da16c203dc0d31c56013c7fe8011200617640848211000e030c7fb80f90e921d7c11d823f03d201ec190843c81f3002475581170022001c47840d1862a034c715804f1ffa016c0008cc506520c8c7fd8ff5275a0bfc27d8dbb06b9030e0048eab022e004480185d90212004c8008513000e03442a080c30f6503460048eab022e004480185d9021208440038343047e1d7c061c74911e1013e0698e2b0022400c2ec8109002640042898211012a001c272804f1aee4f7c06184bd096240147ff81af059e3c0c7fb80690ca2150a061c46f021214f43da8761047607a4b4e40a5835e4012008c011200e400c0759005097a12dc3044011a00e004c800809500123aac00380111ffe01b428880eb2006034c79284b11c561a447fe93df059e0b240d78ff71f823c0c08b80a51ff61d0c804831d085902960848013200202540528539009b3574ad0877e8023002493d8523094e119400892870c92013203fd75d0b8d013629184a708ca002493d856f0b25004e00980f91c55004e0b98f850186400c27180091d56004c7fe800701fe3d3c0488119041607ac026807f01a20274000831501ea08a47fd83290bbe0c82026c4b10a1611540368109009a1ef48c9916f0e761e448c8814708fa04bc16240ff80fe030c27c80ff198a1bcc2f1829280ff030c80180131ffa12c42858f850212138c80385d90a7a01fc3d940d18186400c0098ffd0962142c7c2810909c6002475580070a3e134480380d10422176411d853d03d207ac3d78f4f07ba409478140c382e6030c07f8cc5022235dcab081150bc65b8a08ac1111aee1c1c061800905260802088d00300263ff4003855d1c2d030e7c290030212004c7fe80091d56001c000900704221764068823b03d207ac38380c31e9e) (q (ReplayFast.packedGroup 6 0x231a001c0c7008e1ad43668371002602340aa800308d6055a001c013008e017c1ff80cd05ce032c001809512d20f5c8378f9d0876412a02fc091012a017c0aa86b5008e0dc4366846b011a031c00981578cbe154c9864155819a5484023408d808e004c17483710d9a1ad404681552a4600d439c415582aa023402d805903024f841344155808e033406385c700260254047820507fe0f5c7268e531c8e197437a8e54819b011c06380cd07ae024404a808f1ebe39340e884f4819b011c00982e906e21b3406386b5011a11ac32f930d29ee1a842a94013808e031c1eb8371012a024c8168fc72066024c00988c6818f011c35a80cd0d9a0f5c06340cd808e000c21880cb019a20fc47794af10d10336066883925e22102066c095011e024c982886b115a105436386fb09de2322065c047111e032c446843111124bc444a40cba69a223a063c371011a024404a81d91ebe1024174865f1bda5a3a02fc3d71ebd011e43a80cd0122024c1fb4013960640ba001c0470026000c706808f012a024c71a80c700be39649368dbe80bf0254001808f0026017c73681bd02ad017e009808f012a000c0638e0d2ef60552023c0c70026000c047809501e638348648154800706f406380030026017c07980f10866011a02fc0c70026017c065941d011e024cbbd80cd1c65032e009941d018e032c8e1878c8197023c00980931c7606f40b2405f837a031c001801300be1b34217804680bf031c001865d0d6a017c98780cb270a0b64aea40cb837a004c048808f2335017e0de80c70cba004c048808f01963e348cd82911dd2004c04681cf040e00e402f942c819706f4063800300261ad4270832f006a074ca9b804783ae032c023888e83af023c72f88c70b7a23020e9c1bd018e004c048808f1c26385437a8e090742381a0dec0030b8d059671c86f51c65055e37a8e6a818f004c063808d05c6460c3ea941c818f023491682e3283a0744b93400380263e0c21380130122023c04981e7018e000c7028f8d1c12055c978826c82af104443f404788222db2001c003242e038433781d7008e004c04681bd0b62137c0ab816505c20d5c1a941658622059410341578b62137c33786b5040e055c46d831305c23ba487b8229062106f600981d30cde2c4404a808f0b5e055672c80cd9116104443a40038026025404780030b5616bc7358e6923b2387a001c08d002603340018157040d033633781d703a6087c066803906260b847749543076a0a72066c66f03ae087c0e9803702aa2b8a001c66f03ae074c023801303d202344ba820704e2000c9c9978b02ca09cc341839509be090a001c003019a02340488095011e090407a84dd1bf616c470f8d070b7606648e586990fd105969c9838b0509011e009808d0a92522410181d303ae06f42d884df09ba0594a3e804682cb06f410181d701be39dc2a485b109be19bc35a81650d06087c1708311053a08a63659128808f19bc07a820702ca011c10f9542837b19bc10181d70a920a4c03f85271dd2081c0b283948027024404981bd0026032c1a0888e8027004c05780b5118e02340488093263619bc17183792fba3d4c20392a11e8217647aa41bd802602ec0de8251112a22b407585330452102c20a841110d64fac43f4229815e02d4048809501263ddc7a98f69066a0e7caad851f045259aa128c0bb0122024c1e881e704a20ae47a98f6906020bfc19a955508490ae604880930a6e4cbc43842518176094429b826d882221c2128c6b50122024c7a983030de61b947b041e78122024c43783f9004a21420dec3d1111e031e04880930681004e1cd86ef0026031c0e981d7015e02d410f86610cce0b8445588da819f0244049932e818f0bb40f380c701970244049934d111a4cbc43c40c7818e032c06680cf0122223c46e81bd16d9079e009839b0dde02d40ea8133843e1c22009c133052602d413688c7073604cc1808f3104be07f405a80bb0572079c1a190f506020a4c37786b5011a024c00988cf0d9617f44a582512d2a0d22009c61b071e0dbc22e8012857302ec1a181fd015e02d404681d103aa030c15c88cf2d2a4d6c04888b91f2623821a0d32f16d904ce1cd86ef011a04cc190c0af016a02ec1e881d103aa0b8c07680c30686087c5754133811a0e6c1d180b502661b7401284df03ce00d48a19537011a11a435a96f506f60f5c0b383bb057a2c62099c08d07360e8c86082930dde07f405a80bb0266571c1a088db21ea079c19085fd06de024c1a44341815e02ec1a08ee903a613741da90f6826702d435a82e10cbe00e487581331e590e8e05a80bb1e620604170845d0dc65414247439f8122024c9788895265e21fa1a4c3490dc6595a1a4cc1727be16541a48bd120850e6e35a96e2871f232c45290f911690bee01282fa8713192c448437f8c9623d21b2c36511b201bc17dc2fb20c904fe09f892c86eb460c1b4c66f05c6207a1b2c8c706ca4d34460436586ca0da441788f306ea10c445892f111f90dd6012837510b90da61b4802510b90da6048808f06fe211c98188bd03f20da4ac7437f91e6025404788fd25da22c404880930daa0fe4440437591da22021b4c46f012a023c049849711ee489424288b086cb009417d8f8686b30b8c33793a908c25e9c3324353884a5e2c46d434d86d60f2a05bc66d09fa) (ReplayFast.packedGroup 6 0x99e35b86b50c9a186c01382c903320c9416882bd196a338c6548ce1199e000428d821b05fe32b2125c0270d461ad415e824a8487009c1688cde833306640d8c2d1004d06660758325199e337408580270d6e1ad432682bd0592186c3178001196a336c18c97bb048a142c25b8c9b0486337c9ef81af195a0834654409383fa5762040d0e91765009e075808104e61adc35a8027191a32040498c87033231fc32682450c3658dcbdd877518ee1e8cb16933d1912322c28584590945066601396328127009cb198027191a12c464486b70d6a19343178c910a1e186c25e8c8f0102042c1398c81064a0b4c63f81b107420a12013c08104e60c9435b86b52c8a009c665809319ce33bc326861b19ba0b1c0d88cbb195658e48b8871723ba06646574093804e024c67584bb19de099c1638cdc84cf1adc35a864d0c3609cc66583252c8a020435c8cbb2c7245c438b91dd03221662049c6b70d7212341398ccb01021bc422d962d1f62597c64e8cbb0c365eea013c08104e61adc35c84bf0972024c6638cc9091a58b44e5802709c6325c6588ccd063a1a2c8c24093897212fc04982c719b21ae44e58cda8127020418c84c3097e09cc19286b70d6a1ae4169864d01260ed465b8cbd08b658b4013927b03624b9464a8cc1197e329c64f850f0436099a049c61b0972130c25f83252c8a1ad435c963922e21c5c8ee819101261664674409383221ad435c80830b3233b2041c6b90d6e123437883a2810309cc19286b70d6a1ae466a8c8319865914040871722e203ac25f84b919a2334c4e580270c9a32cc66b95d681030c9435b86b90d760acc66883b724423a8c04080831966326401f81911942333c04990c302de02ec24a43b7864a0acc66886b70d721bc425c848d19a60e8eb1691ea874331ec1068c7c84e70e841d18635057609ca1dac927197509ce13980ea875743a454143a3857632120d8c6b50d7206c42cc43a18d6e5bf21cfc4b501d50c96192839f0de2489c1d091eb2c5a13f21d0c6b70d7212341668cd901d60b3425f8cdc873f0b3466d82cd01d612e466e439b8d6a55c21cad0e9132d0c9616682cf19090b6627187ee84e7337425c8cda836b00940da411d8d8a17c4032906110c2105498f843f26320474340867f032609ca13cc6790d8a1be434686f7043a09e4347832505b102be05780b514020dc4bb1931b2306075479941f383e62b421c7d227114617f49c340038fa2000a1c5c09b013a4ac21c4c37718990bbe1528012851b0a3479c4095907a02541778e3c82c7058c97e437faea60e121bdc19105065af21b2c9f314150d5e090944683c30d4c0adc36506a607840ad8c1b06ae264c9d18c49019b0334075435783c20f5c0ad8c1b004a2b54a468c4904d605cc075415b83c20dec62a93a318920d5c5cd80eb0a72056c5078235224a0b2e1ef868c82b70dec2c781e1274631240ad82cb11a21a720adc3571736181c1658b6f08224494507815b2e450dee0f080250c0e23441eb88c502cd0dbe830889f0a3610541b0843d087e483c88c810704220a120f0c35717362ccc20a802515aa10f421f810703c10b2e1658a7106de5204627436f8c960d4a1abc35306ae0d963258c4e86af009456a8357290229c21abcde706a743a462b434987b2515207fc48301fd0d0e154926107890d067448006865f1adc2bd424b8d4a1adc8c540038006092a0f0c00303c10136001804c8627000c2f242278006089a188c00322d90c06001877885ff000c9ba42fb8006475a170c00322dd0b6600195a48573000c9ec42858006509a139c003085905de001817684e3000c6e8426d80061cc2128c0030f79093e00191928033000c00c42438006478a120c00322f908a6001914c840b50040dc899683ef121c87241f3a8a22aca0f3ca7518b2079c62980030bee0d1421e811b041e2354075869327fa53bc084852f0cee0ca460087312b26347457b872505aa131c62290dd05f2097ca6f931d0b52307a0f3cc5914ea0d140dd826314220e1417e81d7827246da0e9d61f18ad073e2e28732837b2ab423a8a2c82eb163c1624165a7aa2b720abc6e91ee905561188a08819f192c4cc40cd8aea5672065c58b0589031e3248adc812b20f477782f31f91024e4e2838b24c902460128174811f590c307408da8be03aa02fc411049d013e205970e808f1274075402b89f6080c10381270505000e87480028027013c6f4400386ca000c009883711b2023c049802510a2125c1c44003802600ac00180251065000e01580130006011c0fb883e808f00ac00988410056000c0098091011e017c3f08231008d017e015801311b24e8c41a86490fa2233a023c13d03e500ae01588d9011e024c996849706fd00ae012932d10b5000e1b28003102e004c405932d1055004e00988c714322362009c0130006024404a802b0b4e2082015c1f700260d9404880950b4e2232009c365111600ac0fb802b0006025404780130daa2064976882a805719bc46c86b506ca011c015888e808f19bc46c8003008e1b540279065115223a44128091012a023c27881f908de11e409c9331000d011e33788d90006033c4098b6d0dfe4f2c4268091011e4c0c43981f902724d1a009c00306ca02440498813265e205a001c8d906ca0bec00180c70196004c4338649119e1f444714013a69a))))) (q (q (q (ReplayFast.packedGroup 6 0x5594b4a43d18b62031a1e5c6e7018d055e16280eb0196082c0e980a502ad0f26191831083f708c409e81fa878f4fcc80c43c59bda00e21e1c5bd0b4a4fa20dfc56725c9055e37f85eb037e055a042d3df010a1a5428243b78fca03aa1dac0eb004649e40ab43a390c205721d0ca0d13a249144d94285850a4e2212cc90d1d0a243a0a6cb9d01d605345cb8539051619240e4d42f03c1053614586ff004a2a7c0e48b8907422e640a693a315fe49140ba8a42829b0a2c37f80eb004a2a7c0e48b8907422e644ab82591486098c922927315fe05345c7425984b20a2a0e4c3a11732009454f80eb29c207243378a428743192c145d0e9173d009e013828a8737009c8f84387804e0e1a1bdc0270fbd0d9601396e286b3009cb7a4351804e37721a0c02708890cbe0139562864b009c9234309804e36ea177c0271e890b9601395ec85b3009c94642cb804e53da159c02721e5095e0138256853f009c9bd4287804e0c22142c027245d099601386f28497009c359424795b204f450841e5804e4cfc3b441d3804e00ac87941b187ce1fc20b2c70302c617aa0adc02729d9033e39282d8818f031c0678c3d036203ac299942b0c92056ca178c42819f033ca15820b1319033e067942b07d25b440d884e30e0244ec7a18165101e22cc0ea87f12372082c16280d30b1601bc05280eb28020dec861947527264904442824708e654b40f282f314c1072e7ba80ea836350acada8bfa82cb50ac06387b9004a192432581b118c62b745b981cb02ca46ba0e5c0c728560f4c17241b1a856031c1e9864b0e0200940d88c6515be4d5c9fa8a7c8363031ca15864b0e0200945678c3f1e9a4fd420581cb14d5031e5ca81b1004a031c0e98ada818f00940d8942b15be092c33c80c6849706c4a1580c70d8a0a1c0d8824b151e50ac56f83d71e9a50ac36681b10816104442a8a96849700940d88adf049652bc514424b804a06c41258a9715be0bb436387d1256d092e1cb84390496099435792fb0cee4182132c2e30cde100c78485c5067a1352125c26506ee0de41cb843904960cec1ac4265819e02ec1cb84390ffa0d44916424b84f6200a0d8c29f1886092c59681b1050a09941a2942b274603ac15982cb0c161a6c17792e118790bbea58942a8597033c237847508ee2fc4a168a60856719e4742847706810a16a1580cf27c211bc3248e8502b650aa132d42b049606c459693a307b20644220843d0d261a3c084841708321bd433c867b04820004a3f826505f6171c82882b51b51092e0d89481049630f44c6828529222cb2142c24b06fa033c9e380632855092e142942b0dfe092c53d8a7d01d6009c33c8f3d248e295a14fc00318850a16013942b0dfe5b8a133c4111035092e324942a83a7192ca1541b1836250aa0e3c47501d505ce1b89763080647cc20241558cee19e40e941498a6a03aa067d0e9188a099c0e380cf02924e8c0b98b3f13a61bfc0aa864b167606ec07594ef049628ca133c1c7019e05249d18173167e1bfc1a28a330c962cec32480eb167a37f4125c175162d05ce0a480cf02aa0d840b98a15279e3094430813925b20fb4354865482e7071c0018155804a033c0a490e915c24e8c13340cf82aa43a44cb80cf02aa266c012817302aa24b44ac824b00062502125c15521d205244cb841d02aa260c4858025125a47f40dbc47701d505560758f2f188a28240a48155036e534c6fa8b2c82ab092c0b981551729092e0db81490b16092c0c8802502de1ba474c4267951e05cc5508adf0c921f4456e4229820e08a208ec11d06dd05260a48267050a2dd40b98ba52b2e2852142c173172a099c504823504e710fc07585390595099e0128ad102e605245b68ba115fa284a0ccc66b08fd05260cc814918be05cc5d0802500062b420ccc267029205cc1398b948293099c0cc8b39004a2a3c0b98b01167e08d489293b5081628cc979844106be0cfc0a44273846a2322133c199142a00944e089d302e6000c4f24199941206640e3c173172906668748371038e31843668273004e310c0e390e9033229dc46f817306e2102c214842b2636190c873801f006a1f7c7a68c5c838f43a4621819906e2099c0e38cff05dd071e53f8607038d099e11a826714fe29e4366843f08160f5c32c885514f60a3c36287da84e7101481283d7077d06660b9802503322b449da8aa0833305cc139948103324ed40e2943118b509ce5d393b518c1099e11a92431401071e3258a788333192c5d14175804e43b20b9d42b004a2b3c0b987b904e605d40cc8b75221e050c50a417584ce09cc0b987b9033205d4509905716d905d613382730b8e03ac29c8173058a15cc0ba81c703320f4c36680250bba0d949e981430bee19ac1978f04838f56740e38fe5227909ce0b980eb036e099c16285730f72192c4c68273050a208c1344285804a04f48c0829e84e723941344267842e05ca125c13d028227fa121c861027a265a0b9d0e902e631120dbc025159d05ce0b981b18c9630fa0ccc175182905ce0cc8175182a03ac0b982c4833300945678b2d141237d44c640838c0a00cc1748377071219048cf4027836233740758027096e12f466d808319b1009e013819905a2090c0d7839a8333090c0db8199049506de13380270d6e1ad435c86f124f6489c07584fd0b3206dc8748d3319b1) (ReplayFast.packedGroup 6 0x178c26c8203040237b4ab080c12a9a00e4a67812502960cbc3cf8394832b1ab435796fb0a6103160ca84dd02ae14c429380c483a30b9c20484070d5e471a0cac111071237b4aa69443007210241f092170ce5044628c84df0a6102be0f3847e802304440ad80af03a207540ca83e30a0a19bc95494c3242600420cad2f302220dac23f835f015e056c8fb866f25520c846ab40af8406080409c80af0222056c98d834d06be0e0423f411182220764171846106ca101c04e84dd06d21c12088c48f194612f40ca866f05c64c6c1a3840702aa1abc1b5837108160dd423f824d02210656b1781c3032a070c20583c2832b4ea426385a680230044b8541878a82423a0abc1d90a65044623d811d084903e60e980d312ba009425e80a901f2085c069895d004a0d4c0ab83f5015212f408890f9279a091a0b2c16501a5055e05484bd01a6257421c883b093a09e2088c473107611aa07cc42b107608f2069d577004a021408883cf0b76034c205815701f2034e06995ea82af448c222411181a65b3207cc40b0b7602a468b40d3810a06c4042835501a602a443080a9221e0e1432384bd01f220ecba4841881b713441c040d38722021432640a589de1f02042c64b019619241f4802501521c0c2e9808503d24f1c05296cd0fe244ec18481b502ae1b64069935f0a06123490581d52372036c2838e7d030e044475d8f991b3e3c549209083205251d410697db07910446012811102e24e4ca3a802100760ce400081951b0e00246b28d0105e61efa0cac39f1f3635f478b41119a260e7c75e4085858a15cc065864907d20094054816f010a3aec0c484b1097e3af414d8d12810b032c012816f07d202a432482c50ae61234a638ebd031212e468982cf00e6518404240a9832a02a4381811107d21924105802512621b1422685c92079044608881b1804a11fa088c243036206540a183f7032a0094054836d12ba12dc10b81110836229c36382d50df219dcac984bd036e50820d8c025015206541b681b10816531408887030d8e1bec2dd85ea848702a40ca802506da257425b849713fa11041da833f06b6107c17c94c50362044421082430cee0f5423b814904ba4dac16a959306950be60548195004a0db44ae84b7088227f41da833f0e0610042a681ef05fa0be41318e7d06de43da2a6c195004a02a48da821702210be625b82f905fa0b54131959309790ed601280a9032a5d041b641958e0617ac0ca870302c60e1e9e381b4832b04e43818163040206541ca953902b6081c0e99561077202a42cc42478882491421841d38e060c920cac70302c600940ad820707d20b1489d815727be03049dd83b4815304e49e680cb072a02a412380cb040e4f349ef82012a7a0812054c703015217aa0b5d42f06a502a61f380a9079e578a054c70302720f9c0658395015215bc35486b1070e0b440b581d3032a12fc2588d5483a7067c0c98d29096234aa054c1390e060f9c2f680250a9a081c100805b02b61c0c97a81d326ca0304af580df01c20f3c054454d81960f9c1ca8247804a091a2a4ce4f209a0bd47ea43efa48a0fba2a1cf1b03263e7a2a0d0970b423d8229fc3df0ad913161ef83d081d71314075449b893603aa258c4b101d514be29780ea897312e407544bb897603aa25fc4bf01d5130626080ea8a7b15f407545398a7203aa261c4c301d514ee2ba80ea8a6f167c2a945358b3e450a063c5b3018d14ce2da80c68a6316dc063451d8b72031a26cc4d9018d137626e80c683b7076c06344df89be031a0ecc1d9018d14662a780c68a27154406342f185e258ba12ac25304a90666b298198815f025c05740c3a54a030a282ccff0d39140e0ad8f42837f117c0df43498d9a0d2227cc66f068d13d62a5971a84ab0a8c12a44f19f8a1faa277c6070ca50a96b2982a489db3a1425e44e988de4d0407544e1838a0d4a0f5c26327fa19dc0f5961e80bf017c1fb44db88ba248223ad24508e913567cd86e91f6d13461b1836108190f4e90c84a881f7020c04e80b909ee00e41e9812701f507e62058371081210f40e183fd096607e2227d35b06a5110e221844e826f04dc79943c791a6031a1b7c647097907b611a83c680cb1054363806506de0d840f686f8899f191c1a944bda1d2314a0aad0e902a9091e874824683cf43a40f34205a1d20812088d0e9022103e687480f8828f43a40a344b7a1d2170a20fd0e9083d12d6874859c82bf43a40af44b3a1d22452251d0e92955128687493c8893f43a4416449da1d2210a24bd0e9117d12568748c1e891f43a462c4487a1d22cda241d0e916e111fe8748ad888fb43a45ac447ba1d22eaa23bd0e917f111d68748b1c88e743a452e446ba1d22b02234d0e91801116e8748b8c88af43a44fd444ba1d22aa2223d0e9153511168748a94888343a45664437a1d22c1a218d0e9165510b68748a68885743a45454427a1d22922212d0e9168910768748b60883343a451f440fa1d22dea206d0e915f110068748b6887fb43a44f643f7a1d227721fad0e914550fce87489c887e343a450843efa1d2275a1f5d01f2245090e87486c70df2102c0d8824287c70ffc86543e1a546031a1efc549018d0f7648880ea87170dc412542ef8496460c38495330e120b8c17742dd8bfa0e2c06f80ef05ba25ba14fc29f06f50f6e99880c687a7)) (q (ReplayFast.packedGroup 6 0x2e2046c0bb0362002c4fe8013085a06ec04640bb880200945c7800b13fa2bf4220400b804a002c06c848308fe099c00580d9091e109c23e8025089646bc12f910f027219bc10081c307f20b54186815510ed002e005814c811b074c25e400b8102123c0058345087a1044046841c80170094088802500160f3423f400b804a123c05d800b0832002c23e844709c219b407440bb891e0f9425e80bb06a619e49ad825f10ee253205dc00b088e02ec46b9326817702ec00584470186097cb808f8d264e04e4b9d93130685002e336800a8187020443180c3103606c2061c1b10186103a074c1eb06dd030e23e8003081902fe8fe83f0815b02b41f840b9836e12f2056c14303d901c68d780710709020e0af868c80f712ec7da40759ab635640558d5480bb061c02bc55f0972422c7ae85a12109009e30b802700c20094377867526de40d2013c2b10692018410f805d0c2e0ac41a483732b461b343588057004d017630b806107b21b3412581bf03c6070202cd5b10025015e33a85008027004402c83712636004c6ab8057024e017403a4057802648b46ab82bf002648b46ab82c1040a004c6ab805906e24c6c008812d04f601d2009c05905c628043378011013e004c02b913100f602e405683d32ef20cfc0fc407b8022016402b801306e24c6c171937f0cde0d1c03a8135025a0a7c14e9581040a0ad415780ec80eb0dc498d82e326fe468c33783471e6604cc14e807b053d015e1b8931b05c64dfc3378347024e03a402b80391e66020c14e86cf05dd004e337834700b201d401a8371263604d400f80130cde0d1c1bd864c80eb0b8c008807501061e140fa407580220dc41718a01075219bc1778f33015a0b34bbc4059a97201d405f94cf0022004c171866f068e12f406180ed2ef2097c02c878528861a1c22740c380ea02fc2e2840b05c60854357884b2d8d01d605f801103ce0b8c6ab922d2986280c11282c1057e01d410240bf8022239c171840306ee0de4abc93a90a42101c337834703de030c0ed80bf01720cea05fc0bf00465ada061c2e308060de4abc93a90a42101c33780c32be643dc26c977883df0b8c2018379080e085c9d441e785c619bc1a381e70d5e0de43338203080e239c0f7821781ba02b4af984df2885080e17181e70d5e19bc33394cf11ce07be33780fb07a5079e171866f0ffa4bcc50180df29860cf4bbc922d0cca03ee26b80fa80cb27f423c8456802706c41be847f054a004c355806483af0e0c12f84e9030105a629c816883ab36740ea84bf097203c483585cb20d907567cb8d9d0e16067c9268eb882a7393c7b081ef1d8104362618da081ff03fc68284c31cc503fe05584bb1a11039612b82d2818f41f46d2839f210d0316453962305aa0552040c12b0cd6002a038c3f702861002032c5f705de519c137400b80ca0acc03880ff018e002c0e180c480cb04ac0a9807101fe031c9e38065010210dc012844b28f20e540a580e508b604540a4900d03ae13ca072c5f7021a191c26b848101c9019603880ff018e054c2a381d502d2019415041d5825603640e9c64709c10656145939b091d054e01280110146044207fc12b03a6097c07f93c70bee1864245963d00e2075410081530329075609581d304be03fc9e385f70c32122cb1e807103aa06520e9c02503a60acc00581c300e2128434f847e83a7074c97a812b278e1c142428a2315ea44dc30c93a1058e0f720e9c0d903a604e41c2844b047a4e6c86e840b26ce06a20e9c07102564f1caa481d3040207542fb819483a7007c24586012f161862095c12b0146121c25e80d9248a06c20e8c06f08fd06a622284150895065601c82e92fba199c0b8c5212d6d055e270823c825700940088111815e0532086c5f71efa1864244803928860954174943c81cb22ec93140d980220c5a063c011085a00942208c1d018e0d4c06c82b3171e0d1407284bd04c6483c218837105ee00449cd842c81cb133c063c011085a30743628679018e0acc9fe8b8e81b317f403880070b7a036426386610cee1bdc37e8e9f0d8e102c0e193eb0861036603880070b7a0362063c00700e216f4a0540c589424e7a038c1d90189002e91c80110712031400580e1040237b47a18071080a0d040d693c7029e128436880b702a6052c2cb8fc3213502de01c835908be22ea038c1ad06a64f1ca2188bb08de1204276400ba472004406293c7040637b400584c700e20374058810d0c7a5adc01a80b7080a0d04250818f018d036625185a2816f00449e382031bda002c038810d018a02c4b5b80dd0c7a043c2639239016e0d04250957d018f4afc9fd839517ee125205bc45d08c60edc22492f70b3501c61c4807101820d9c1bc80b6801703140a793c7040237b41018389018a002c08680c706820364350812b0a6e117c2328593076d03660e88e9107f637b410080c5278e0364092814b072a12849fd40d986b23ccc931862d0cc1031e10182011bda002c05880c50942031c2cd815f0b06435a063c40504020374101810f089206a497b9138801700449e381d1018a03d406083670842108c1bc9443045613d40b8800b09fa06ac240923309423bd486890d70972374a062c0c5013a036407180e501ce4aa40ab82b32cd5031613280c505660e2408880c70a260f12063c19502220e2400880c70a62) (q (ReplayFast.packedGroup 6 0x192c00582c50b1e247c00582c5016a15a42c780cb14de11bc05f8e85150102fe00585730a72062406d95e32b9e4ccc0cf96c8811f002c0378649015a0b142c780cb087203ac48f80d9027a279c16b89b480df002c05a846f015a0b14037858f017e1b343dc864b127257bc07580c3011e24b44a887ff1321030e07480c5018624b2075c00b058a02d432494c70ad2163c7608ebd036a12e42338d1281d3287c4e387ff13b5023e00582c5016a15a4056806f019615cc21c80d9011e03a429c89e681d3002c32582c5016a15a4056858f0ae606247ea81b5027a098c41340d980160b1405a8569015a01bc2c780cb15a214e406d81b52a7a054c40840bf8016192c05f806f015a036456b8c51248a20ec09e89d481cb2b445a1924518d9036e00585730a86062206cc00b058a02fc03780b50ad202b40658573011e0e844df408f811e04f4760883b0a720bc2047cad10466023a062c13d15ad02fe05f800b058a163c05a846f00de24b424294211321030ea1089a6817f002c162858f015a02d423780cb121226544c7974312ed02e6325800a816b002c16280b5059e1ba4be040b58016192416286e9015a01bc2c781dd0395028e32480a2815b002c38082c50dd24bd432480ad0b1e44ec05a846727be290416782c9057a022c14d956f036a110c2a5947107be1fec3b581c32aa60c9421083ff00160c2c065814f0c920b143748439012a000405c817101760c9c05f8f17210e4124180908a817f18840f040bba1064264258908c817314a483d86771d3e296205ac00b016a0b1405686e90c921b7c380913b00de072c255835107360c94226935729a102d600582c50b1e0e1a059d287039502be0ec8530815b002c7c3800b0c920b1436f86e90ad2213c2b1806f0b1e1c0489d81b500e602bc056820700565c92057c00b058a185436f85631bce0792056c00b0e0203948bf40a38956072a050c6450015027ea63906b097e41c2048d6650395023e29c85e0811b2cbc3e88c4a810716f44c740818c92002a032d0cf21ae12ec6e740138016162c008d5d300170194005801300220d4c0a6848f29e2120a032c025015e0192008c647002101fe91384c480e3045c39e4011802201c40d8800b04ce0532038c0110256120a008c00b0022004c032802508fe0fc457e848280cb002c0a64011897a002c008831700ca0094a40844a80cb009425e806529020fca032c4bd00ca0e5403881bb091d01c6208800b081606a4223938102ad0196118811b03f608f202fc31b0216173a008c317032a002e032807100160044b17973d090d0046040848280170044005805f011a020c008848f0c8e01fa046c00b0022017c038800b02be0f7c9e8846f0102009423484f308fe027c06d9437294d020e008836f010611a40af81c709e6184404f825f1ff1020e008800b00bf06b402f40818022002c0408083011a19d4a2b86750bfa0b8c38484f10f0a4de4a2180fb276d023604180110bfa1c24ac6867709f2002c04084a900e252e400586f70df2128420583df09be4bcc99f9442810701c40088025011a020c1b7408d804a023425e807108fe0c5c1318611012211bc09c808e812312f441d81d0811f002c2b7857107b61514358857309420fac0b485dc8107002c56884250756098ca10883b0c1a11bc09c869b0ade0f6c35884a107d501fe01284bd00e2020c18b807f08ea11aa041c025097a2b442129245075501fe01284bd00e20c5c03f83ef07e501fe25e81c72e8501c605180710cde00940088647097a11fca40831680e301c40af80110016020c1ef808f098a38dc03f408f8016004403883cf01060234367809d036a0aa4bbf9455011e513c1e5408f87be2d540ef856f102a50da041c3cf010502363238010810712840a7909680e3004432394570122002c008945705520f3c038977f0d9e51540d682dd072604a44e64071897a0c5c012948108fd019600593cd01a5017e1ef84d900fe0192008c00b0022017c038859b047e1932038c01100160664326406589b2131202fc00b01a64cac07c4011801600449e6815f00c900461a980d30022123a02cc0ef2259002e0d8805f001601c424a83f102863d2402c4071862e01c412f8263097a1254005818108de02fa038c49500163cdc1f8405f8906002c1b18495279e0fc2008c6790105002e02f80110906017c1e6805f091e002c0ad8071097a0d541768439096a02e41a5848d02be1a4c1f382611f66041c3bb8f73089101c6005815b091e0f9413e881d016a0604041933902a1017e005816500bd01960b5848e80bf01941b1848f00be07a400584390cd602cc0468539011e075c29d8e03028a01c42ee85e104be08448e5818108de03aa047c48f018a10c2046c0c5084901c68d780658102120a02fc0bb0171002e247805f00ca109c0d8800b07fa2e3c8fe92771e6e11bc58684bc80cb06c41be800b00be12cc887801308f9017e00581b100be0194009807080cb017c046800b036202b425e80a11e6e023c3368064815b19ac050c00b00be06c40468f37070a127c1a781410236437405683452736083c16a82fd082e0dfc0aa80a1062214aca0a40b9a8fe12f202fc1b104be017c05c80bb897a098c18b40b9801606c412f805f06fa060423781d3028d017e0d8800b002619bc02f81b1011a050c73d846f0302) (ReplayFast.packedGroup 6 0x12c325801b1faa369402080290032163c0e5848d008e3e7a025c2cf00950136078835d0cde0e3a025c00b003600640d78f1b03663b0408b8fd500963e7c1068029211e00e4122806b209a0c6408386491ac6421c9d292870956426428a845305c1011e2718da5211e421c22c8511001e0404196807c8053006400d9227210e3f5401c8245051e0204014904d05a606bc78d8f9f041a041c1899099197219748388ef1205d00a600580230032006c91390870b1e003c32582cf1b4a072c860848d1c9e138c14092ad05da1c5c19891710052426201cc001057a002c7ea80190036163c0078da500ce1b7c15b86490c96413443e96170e2e1c643d28725008e421c0e59211091a599427187ed1c9e025c02d90c10072423c22985110995011e9d2922701920d4484c908f054e07341d6831d25d63c6c10c90708037002c32490950036011c0388da4808f008c00d82bd00020b247ea8047072e12b425580f10b8a00d40c78d92808f006c02380e921320c9c44b84ad01e20b3c826804d0276393a074c5250d11013604b801901124d0c255938705220e3c33483032ac1011e07984ac8037002c84a90870976006c6d2907d059e4134023864b057a0b2486080011faa423c02680e90b0203b4838833d066a426481786212d2103a60059087212a12ec6d280190c960af41648fd5003641f4860908f009a03bc000824504ea0b3c82683971f3e063c08380011e36364c106833d06264262026c02301f20e5c288909509763694167904d00020c640078f9f020e013478d8d932aea10d41108f60809b008c0838511048a0c64036812120e203a402680290d1903e6011800b212a12ec6d2801b20fa0b3c82680010632015400c85810ee246a488480ed20e23e7cae981072a4a173c78d82090422069c0908433212e1b341b8814f01ef14fc16c40ed863203a4075c1071f3d03a68d485cf01b3083c7cf4047a12a12ec6d282cf1c4a393c826806d05923f542a482bd00020c6412297bb0276225c01480472132036419b833d205e41c4124841324610366011839700020c6434493450b8a425c838821d23ca10ec7cf40198032425404080d9210e12ec00d8da520fa4f7c03982cf1c9e0af4164865b209a00047ea81612131036604080d90536369206cc08100324254038c4c1298e41f2029c4fb04c90066005801900e2036437f85eb01d207a42e98f9f00a63b0400780250c964844b32848d239e138c9938f1b2bde08347ea81792e56393c9ef8da481d3002c03880810dfe03642f5928700a65c540e540d98032014c760800f004a5892067c00b020200fc325807d091a033c38c40718b2a006600580230b16003c7cf801903d20e9200cc0191b4a3e7c08080531d8200fc2aa800f00e23d8408c873c80e3003c7cf80530aaa00646d281011d8200fca9e80711e350066005808101b2421c036858b00a63b0423393df05920b3c727864b057a3f548268f9f008a09a400081232b9e0914bdd87271e36126c08b801881c705d405240d98016489c2c5800f250e195c84b405380160094028907d00a6003c3258649250e4d0c84b80d90b16195a06cc0a50cda13f2029c139004a003c496805103964f7c16482cf1c9e0af47ea904d07460002028c283247e002c36f86130595003e7cf802500a236940c881a5033e5d6c84a8ec1001e04940e591cf244e54f42e6818701e20f2c86184a680a3002c01280e30a863b0402880d9032203a42c595d102de049c02940e98016064407185431d820144b8c904d27be393cab780f71e3603642ca856920fa012432482bd05920a6c0008fd5210e0914bdd8319027611540238177052d038e00580e3004a064406d8ec12a7a4f7c0ff88930c92258a071c00b032203642c584672b9e192c13440dba3ea0374ab740d9801600947cf8191212a066c0d08f1b1d8247d490f95d301c6018a069c2bd000101fe93d807e819b531cb5c40cb89aa002a062c5e9001501be012806e816b008c5c7811d164e0bac589406f80de000c054c3d7001501be011800b171e01bc0038ac300064e8c0b78981027a08c474c406f80462e3c11a82731839000e0118b8f183a2c7c0018ac28047002c1f4802300de06dc062808581723142037c0850152002c037870126ae020406580b48047002c380935700de020405a8023018a032e61b8a6701724fd461940c5810a02a604085390391008e042800b016a0b142b98ed70016192c01180cd14190216005864b00160214037800701520b142b98561036e311a061d4c71d7612fc76040c19fa2359425f8fd4815302a401180b500de10e4003814313cd02fe7608ec5250e023a056c1b71d09028e36281e08047002c38084510586002c380845106aa002c3808451059e002c325800b0e0202b40b18191017e1924228802303d201bc21c848d03964d0c83d80c1014639247cc90811ad2592a051c4bf014503066d48d651a9e5b2468082111235028e6d2909701863e7a011c00b021e03049dd80230145030e1088b08817f56d400540b58016009403780ad04162b4456180cd05b502b6056800a810b021400540ad80de02b4162408584160212056c0d30b29023e68984b91d7901be00583e9001602d4056806f011e230c27d8f86811f002c03787011f0e0c1c228406f80161c049ab806f14e6002c0378649011e)))) (q (q (ReplayFast.packedGroup 6 0x24fc08780450fa22682022c2d71329010e0078081005e012c021829b27be0af416782c90002389402280490162027c7c78f991c323dfc03981610cb63e92058c02f00964f7c78a8df71e163bec03981610cb63c8204fc00f0a1600bc025829b27be064c04f90471c923aec7e881612906196c05d409f841a00bc025829b0ad201cc7598ea50162196c094958705fd01260178f1720f23e6c2b481931d79011603584b11e2e3e6c72590491fa60834275804906320bd48c2852f13b1010e012802f00960204a00923f2482003c0e584bf250e12b49d28da91b56051437a81d48057296429c8a5a80470204011802f024600ac14d84ad028a027c6ce402b808a0394015802f0086048c01285892c49011601781230086009401580e5017a008c06f800101ce00ac01780430246174c0228f1681bf4f7c01290df055e0ad404a830b11fd01169ef807720da392c094804501be3e6c0c981f1041a241c08a891881cf24c43109061021d03960118025005e010c091802b02de3ae473c8145095a3af474c820d01ca4f7c16482cf057a00347528eb3000203f492f824506263b1a072c025005e010c091802b02de0392011c025005e048c021802b004605bc73c80b101cb50044968861127d02c69ef800d05920b3c15e8ea51d66572c0004023817a105409e8023027e042a015c02f008602c405c848d004a048c01581628163020405880cb8232267a058c1cb005e048c9ef8043004a0a5401781232e2902ae83584b120d9022e2f88e8508de189424c83b6805f00bc007406d82164e0c2b64063800e018c05680ec80c710540568b4080ab01649a2402f80c602e4040802501620044a63802f00aa02ac26185db1b420b3c15e9049000201ac087831f02ae422c108806d028a497c846406d8d16039415c4055810202c4a63802f0212018c05c908900da142c06582cf00aa0b2415e904f1fae08bc00082450cb6022c0c8827501ce497c9299073290a40c4107914e81cf03c40a2818f20e60ab478e40b180c60204058907f0962422425692870a4a0514a9340b180c6020406b80ab20f212b40a2811280c7020408880f700c6035c0559079095a0d4407980f102260dc4080406381ee018c04080b10112049c377907f096242242569343270e039c07888a281ef020405882bd000201ac088806328aa021c16482cf0172049c3778397298e00bc08480f70a1602ac8278fd7063216048d4813b068e3ccc1278e510422430413b909a81ef0424035814d02220e5c8248fd3063216048d4813b1c9643048428509049e083c108820d20da422c78b83af029e069c07b40b182d2032ca63810d2111018e0a68081004a018c0738467016105a60b480d70986367a0b4d07f097e369a095c11502fa001a089c0ab20f214942918fcc81bf41e40398da0819702ac25c8da6816302c46d384bf097241fc2e590888163035c26180ab1b3e172c6d04037816200dc26180ab1b5d02c66d990ad097642d201bcdb5097242ba017cfa101563e6a010c58502fa14e44fc401981c200dc0108081095e0064335866d0161006600c82e9004200bc0198f330102037c14e40198032008401b802f2a1e044405482a302560ef200cc0e1006e0204257802101720064058c491076d006606e80b9019605a4019818f004a020400880b102da14fc1dc8083003102c605880e1006e02042578113059a0caa0b4c0391f21032e0708037010212bcb3283b68017002c26184b90195019603281691b9202ac6e94169898612e48684159802219dc00780390d1a01ec0878995046e312a03dcd5900f63ef203ac1e1060a066c146402380460562005c07500150596011835682c74194005415f8046189a0adc02307c5055e01181ce80c7018c0054155918a002a0a9c0230749054601182de829b09ac005414780460cc20a2c0230b8904c60118130827b008c4f041359432002a099c02313c504b601192a88257008c93641298046533a093d29b00150496011912e8247164400541218dca002a08cc6ff0015045e370800a82231b34005410f80460532085c023171d040e0118b8a8203008c21940fb804610ba07cc023175903b60118ba881d7008c4af40e980462a9206cc023154d031e0118aa280e31ba400540678046291a026c6e30015012e2c7800a8087162c0054027801e0b44005800f0dd2002c011804b1d6e3464081800f07ae0fb476e80271d02067415d86491d5e010c11685c51d91012e166800e804f008c76e800f2bc6463c75080271dbe179c76485d7074d011e01188088087002c0c484c109763b442e58ed2808307a4037403987da002a014d0b520ce408476e8dcd242a3cd2013c1a503463a8200dc1a31a5d00664ca940d03c1003e00580250032006c2c780290082003c01c80c70dc6192c1c696652b7e0a1c0134039859200a2007c0292d0e002c023904d01d600e400083190052006400d858f001e19244e584ad250e41f4283909700860bec1088f9e808300a4164800b008e010401480190036163c01286e30c92192c25681cb071a59940ba95be808f0b0c01440418046141c82680410b8a41c2020c0eb0072000418c806b0036006400780d904a2093c38b83991e3606bc0d58da51d825a047cf4039856200a6005802300720a3c02582d30c9200a425680e701e6038402640298016) (q (ReplayFast.packedGroup 6 0xbc09180150326007c1a28f0b2a7a07fc4fe401f8006055452f401d800a000c0aa8a5f0013001400e800302aa042c05c8081068a364416182b7008e051c6b284ad0012098c618401d8006055460e4017800605540cf8c1d002b02040018155021600bc0918111023654a45328a3d009e3d32006c10f02a604cc3ce400581020012003c003072e3acc006815d1d4900160018397005e00740c8804b000a02e4003800f0972041400b94c7091a3c5c271801f211a015484580210a1a086c03e82fb0e2e0c543a287a50d1205ec29080150996421200fc02f003a001403b80b90096001c00b92112cca531c00784b9004a007c2dd814f004600ec01f803d0926078c77c80bf1c96024c2984023803a0014001802f0172001c00b94c7003e053c007850f0096123427184b91e2e04140c8839700fa48ac38b8f5d0f4a0a4c2669084803f003c2878003005e12e478b8105009606441cb908b0436007c010922b05f63d74191815b205500869089665001e12e403b802f004a00ec01f803d0926078c77c808f1c96024c019401f801e143c08284b90322000cac4906d05620ca41138fd2802f003c08284bf000601dc0c8811103963c5425680d506a24a1c283908306e242040af821b2b1241ac1588329044e0302003c02f003a06ac00280770006044400784bf020a001c0e58ebb1f3212b41a892872d02141c1d8957d21021c6c000827120d5001e002802f003a003c25c81ab0006060c0c280770172012c0c88111298e1234005808f09c65a0406787171c961e9402d84f70926078c16c908508a60dc428484c9029e007a002c02f003a012c003814f250e015400780170a3e00846d080b31b46013405c848d09c6508c3d487ad0e921cb400281ab1a26353c3f780531a01001605c8003072e064469391731a7a00bc025848d09c600946a781b90212083497295d902f607a40fe8005014e3402010c007003a00bc0018111035e00840228124804300bc00e81af006a000a00bc003242e003c6c28059032203d439981850446562415e8003072e36ac6a78d9d1a4e34f4287810906521b0a003c003005e00740258021274a008c6d480b9002e06ac689802d000e1a2492990f703960a9c16996650c6e018411c40079b52353c1088da10a2e00bc0258191004a148400781cb2d92368c084848d15a2001c22c84e30286132c2ad823a805b00bc9d2804b00060444abe81cb091a0b64271805b0059005e01793a50006368428b80b9009606441cb8d27043605fc0f087470e92126c3d380311972368c0e58017099500c60018d9d2b120a9c15b86891b22003c290805f1b45008e0018111003a00bc0d782bd2b021fdc1dd838b02be497a010c0210592008400e8da91b560ac41618d910046000c000831900d60444a2a8dab1b52146c1cb81851a9e041c108826d04821e9c0049227298e12ac1a88da31b3e114c1b8800f09ca132429a84708043000c1cb8021059e35946d48dab056e146c000806b048a0c9c14b91a91a9e08441278109001d0086001802f003a06441cb80211b56414c84f8fdb035e06cc7908ec70a5a1d348ab858101a5008600180211b520b4c6c8802307661bd46ce4023803a0644693821b00d20c7428d8003072e05fc3a4887d049d008605c80210062010c18182ed012e007401781af00460af400180012b020eec035866102b64304109800f0572411c258904880870084018801d005e06bc00182bd2b025b1a018c097003a02240178087035e000cab0917900620af40214031800604440158253108a0dc40a580b702e500ae00181112b021fdc1dd838b05c9008600e802f036606bc05c8003009600ac1768095001e00c401081ff02b600d2018c09b0112021c01781af00060444024402b817200c400e802b005e06cc025800f00ae081c010c02503e6008403785f30286056c7ab40578cea0ccc26d85008057026c044802f0366021c0d780030222012c0158049809221146e5945504b501260018111005e012c1b88cf105b20efc27f842909a64e72022c371057a0f02018c01d005e06cc0d780b900960c2c018802a806b0af4ac4402b891a00d4007812b005500c600e802f035e02e40018031054e010eac0938a80630074044802f0366021c0d780030062319c76a866d0cca557c09b84d32eb100d600183971e2a3aec72487c91f3100c600e802f00961e14490402d801e002c0c8802d097236a4b6496351a0100b68458e4b0bb258d200fc0330a6a0f4200ec00f0086181c0018111004a24e400f8167006a026400e802d0062027423393dd00ad010e05c8003004a23340b34035805e16540018025079602640b3401f800600946c28166800702040f08003017200bc00f804b01020114021800f039648440c780f101de389cb618689001600d400081232b0e4fe42ec8062806b0204001802f003e03240258043017200d40c780ef01220aaa01ac0b9005e007c064804b008648440e5401f803e003a019c05d0a39007e001818b006a063407884a7003e00cc077802f02ca496c0268131017202ac9088dc325e9010e0018043005d011625584ad006a03c40c74023804612b2021c1af2b9d008e07080f1071d000e05c80230102000c0f08043008a314429c800e808b02b40f04043811a043a001c043004a000a021c081004600bc025804303c2) (ReplayFast.packedGroup 5 0x7c04080cd0002003400440038026003c00f8081019a02e4000803300560c94001938f037e00440a780ae802300cc000801f01020334009802b0006008c00780b9064a0a141af80090272002c00397ab002a00941e380650022056403a808280230e040f9400f8002007c29f85710ada004406e80e100325ca40fb800f1db60312007c01f0a7e03842b6854b2d6e15c402d80dd0102033400580072f56008400a8017000218f403280270252196c016801b003a139c00740278002007c04080cd00ca002c0414011803e15b42a58571017200ac00883252e41007600f8e7f0039006e0138029032e006a008c035003e004201ac01f0a7e0204066800b000e5eac0008025077200d4187808300c900d6005801f000e5eac00083b90ae211bc04080cd017200ac01a817500f2096467a8cfd09761f4a01ac46f094a4ba450d82588067001c00f80350066174c09880fb006e053ca22403781f601fc0008036806b00cc2e980fb0ad60f7c0a78131288900ce0098b2f004a2b445b6802b006602841b28c47248a29b2019cc4b021e53c40f0402f800e00bc33c8b34805f00bc012867915ad00c605c8ae6805f19fc33c8681006a00cc20a802f00d600c498f403380663fcc00f854500da00cc33c81b7007614f401c403b8ac2050401cc00b01d500d692280338cf20212018c43f087a0834114402f86c21054362839c805b16f45fe400185a20002015c1210001008e08b800080430b1c000401f80e2000200ecd971ada36c46bf8d072b9634b200bc2cd0001005615d8000801f03fc236400b80720002004c00b00f5001e0548000800b05d451a4003800201c41db4001800e00240018001000a2954012883b1571001600080b900122ffa000c02f000600042b981150ac1000e00180050172002401781550002048c0128015001e05040178573004a1564569400f8002003c001802f000a02e40aa8009004a048c00a8081002e00bc09185730ab2269a00bc1490391003e012802f000a048c001815501720004004801501025a140078e8512f9003e012802f000a048c00181550172000400480150102050455e8abf0146003a00ac0a5036e045455d400f800600bc0918111004a19e474280c72ace1be40278a988013001408c83248003000c0028155004a2b0c0008007826a0012000c003000a05540858081005e048c00089871312071448e4001800600140aa801514be001404080010012001c061808f001d001e040802f0246009402880cb03950006017812327be0b3c16482bd012a000401580db000d0056001800502aa00bc0918017003a4f7c1678c1d0272000c0aa80410216))) (q (ReplayFast.packedGroup 4 0x160018c308003000c05c8007001200ac000800516922ca42f881b71c36497458d8175146d0016000802b01720024002800d01f249140ba8066800b000c00480050002004405c800f1866047c606400f800600042f8800d0216386c081400d805e4182002c00f000300140008012800b000c000802b0172001c0058009025e26141318e8501c62472000c00900020014001810b0172001c30d80b5001900160088e9b0011000600f8001011600bc05c802b021e4ff400390610009004600480110a7a003c008853d002702e4003800b015a05447a6400f8172001c0058009001e2522008c003005602e4003801118662ca4922836514cd0046001810b0002007c05c8007011600363e88b248013020400680030012002c05c892d0a7a2b1c5658e8501ae50ba006c003001209fc005853d1259002604080b9000e00440048a9100621f4457240098102001c00a80130012003200ac00300560c940de40138006008400a8017000202e4008802b003e004c192848c8027417c6e090171fd20d1418c82451b2a1d948b88e85053100460088ad10232036400f808101d252f4a064011800602e4063810b036e000c085800b125a15e405c8559018d003e4d3811d01d50036574802f22890026068841501b1000e001812d0065000e00580130006) (q (ReplayFast.packedGroup 1 0x2c0008005021e0024003811d0005002e003800b0012000400689a528f22d1a006c00b001200040db800d0512251a006c10f023a0022001c003164d) (ReplayFast.packedGroup 0 0x1280b90102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36641 : (runProg 6 (evenMask 217) (s36641,get4 s36641 0) p36641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5015,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1490,(R (R Z5723 u43 43) u107 107),Z1490,Z1490⟩,⟨(R u121 Z2548 121),Z6918,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z164 u20 20),Z4415,(R Z7745 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z5293,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨(R u63 Z2843 63),(R Z7048 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4736,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z5435,Z1108,Z1108⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6721 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3303 126),Z7211,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4859 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5589 u43 43) u100 100) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2259,(R Z6813 u104 104),Z2259,Z2259⟩,⟨Z3546,(R Z7404 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4091,(R Z7623 u104 104),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5762,Z1581,Z1581⟩,⟨Z2632,(R (R Z6941 u80 80) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z263,(R Z4487 u100 100),Z7769,Z263⟩,⟨(R u84 Z944 84),Z5344,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1788,Z6126,Z1788,Z1788⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7077 u80 80) u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u1 Z401 1),Z4776,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1143 7),Z5465,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6750,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,(R Z7256 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z559,(R Z4886 u120 120),Z559,Z559⟩,⟨Z1368,Z5625,Z1368,Z1368⟩,⟨Z2310,(R Z6841 u28 28),Z2310,Z2310⟩,⟨Z3649,(R (R Z7449 u28 28) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4243 u120 120),(R Z7678 u104 104),(R u1 Z38 1)⟩,⟨Z784,Z5236,Z784,Z784⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5791 u43 43) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z6985,Z2659,Z2659⟩⟩,⟨⟨Z296,(R (R Z4591 u43 43) u107 107),Z7799,Z296⟩,⟨(R u84 Z1008 84),Z5371,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1833,Z6398,Z1833,Z1833⟩,⟨(R u57 Z3020 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,Z4805,Z456,Z456⟩,⟨Z1184,Z5488,Z1184,Z1184⟩,⟨Z2054,Z6771,Z2054,Z2054⟩,⟨Z3417,(R Z7295 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z598 u80 80),Z4944,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1391,(R (R Z5660 u100 100) u120 120),Z1391,Z1391⟩,⟨(R Z2423 u43 43),Z6859,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3823,(R Z7491 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4316,(R Z7713 u104 104),(R u65 Z71 65)⟩,⟨Z873,Z5269,Z873,Z873⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7012,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4627,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1056 117),Z5395,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,(R Z6558 u28 28),Z1919,Z1919⟩,⟨(R u116 Z3106 116),(R Z7166 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z482,Z4836,Z482,Z482⟩,⟨(R u57 Z1239 57),Z5540,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6794,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3472,(R (R Z7357 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨(R u84 Z1434 84),(R Z5687 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6890,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3983,Z7535,Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4042,(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨Z705,(R (R Z5021 u43 43) u107 107),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),Z5736,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2570,Z6923,Z2570,Z2570⟩⟩,⟨⟨(R u84 Z184 84),Z4427,(R Z7750 u28 28),(R u84 Z184 84)⟩,⟨Z909,Z5305,Z909,Z909⟩,⟨Z1757,Z6002,Z1757,Z1757⟩,⟨(R (R Z2876 u120 120) u127 127),Z7056,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4742 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,(R Z5444 u100 100),Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z6726 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7223,Z3318,Z3318⟩⟩,⟨⟨(R Z541 u107 107),(R Z4865 u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1322,(R (R Z5599 u43 43) u107 107),Z1322,Z1322⟩,⟨(R Z2267 u43 43),Z6821,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3609,(R (R Z7418 u80 80) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4104,(R Z7644 u28 28),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z5200,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5768,Z1590,Z1590⟩,⟨(R u116 Z2640 116),Z6955,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z4527,Z7775,Z270⟩,⟨(R u84 Z952 84),Z5350,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u100 100),(R Z6194 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7090 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4787 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R Z5470 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),Z6756,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3376,Z7272,Z3376,Z3376⟩⟩,⟨⟨Z575,Z4892,Z575,Z575⟩,⟨Z1374,Z5632,Z1374,Z1374⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6845 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3665,(R Z7454 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R Z7690 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z5245,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5797 u43 43) u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6993 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4596 u43 43) u107 107),Z7819,(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5377,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1893,Z6422,Z1893,Z1893⟩,⟨(R u57 Z3033 57),(R Z7140 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,(R Z4810 u120 120),Z462,Z462⟩,⟨(R Z1203 u20 20),(R Z5496 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),(R Z6779 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R Z7300 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨(R u84 Z1422 84),(R Z5666 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2449 u107 107),Z6866,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3868,(R Z7512 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4343,Z7729,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z5275,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7022 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4651,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1067 117),(R Z5409 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z6614,Z1931,Z1931⟩,⟨(R u116 Z3117 116),Z7179,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z486,(R Z4841 u100 100),Z486,Z486⟩,⟨(R u121 Z1265 121),Z5549,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨Z3495,(R Z7365 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R u84 Z1438 84),(R Z5696 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6894,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3995,Z7542,Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4060,Z7602,(R u1 Z14 1)⟩,⟨(R u7 Z714 7),(R (R Z5027 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1557 63),Z5745,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6928,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4447,(R Z7755 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,Z5321,Z928,Z928⟩,⟨(R Z1761 u100 100),Z6026,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7061,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4748 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),(R Z5452 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6733 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z7244,Z3325,Z3325⟩⟩,⟨⟨Z546,(R (R Z4870 u43 43) u107 107),Z546,Z546⟩,⟨Z1338,Z5610,Z1338,Z1338⟩,⟨Z2287,(R Z6829 u28 28),Z2287,Z2287⟩,⟨Z3632,(R Z7437 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R Z7648 u28 28),(R u65 Z30 65)⟩,⟨Z770,(R (R Z5213 u43 43) u107 107),Z770,Z770⟩,⟨(R Z1602 u127 127),Z5774,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 Z2646 116),(R Z6972 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z288,Z4547,Z7779,Z288⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5358 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1819,Z6350,Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z7110,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R (R Z5475 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,Z6760,Z2038,Z2038⟩,⟨Z3384,(R Z7278 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z582,Z4927,Z582,Z582⟩,⟨Z1381,Z5645,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z6850,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3690,(R Z7461 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4263,(R Z7694 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z5253 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5804 u43 43) u107 107) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u117 Z2748 117),(R Z6997 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4604 u43 43) u107 107),Z7827,(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5383 u43 43) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1899,Z6502,Z1899,Z1899⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7147 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z472,(R (R Z4817 u43 43) u107 107),Z472,Z472⟩,⟨(R u84 Z1209 84),(R Z5509 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R Z6784 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z7325,Z3441,Z3441⟩⟩,⟨⟨Z628,(R (R Z4957 u43 43) u107 107),Z628,Z628⟩,⟨Z1426,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1426,Z1426⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6877 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3931,(R Z7523 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4379,(R (R Z7736 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5280 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1718,(R Z5850 u120 120),Z1718,Z1718⟩,⟨(R u126 Z2815 126),Z7031,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z5421,Z1079,Z1079⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6713,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3204 126),(R Z7193 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z490,(R (R Z4846 u100 100) u120 120),Z490,Z490⟩,⟨(R u121 Z1274 121),(R (R Z5557 u43 43) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u110 110),Z6802,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3503,Z7377,Z3503,Z3503⟩⟩,⟨⟨Z663,(R Z4994 u100 100),Z663,Z663⟩,⟨Z1461,Z5709,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4006,(R Z7557 u104 104),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4079,Z7612,(R u1 Z18 1)⟩,⟨(R u7 Z722 7),Z5037,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),(R (R Z5755 u43 43) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2611,(R (R Z6936 u28 28) u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R Z7762 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z5334,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4770,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5459,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6743 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R Z7251 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z551,Z4877,Z551,Z551⟩,⟨Z1358,(R (R Z5619 u43 43) u107 107),Z1358,Z1358⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6834 u104 104),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3642,(R (R Z7445 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4211,Z7663,(R u65 Z34 65)⟩,⟨Z779,Z5220,Z779,Z779⟩,⟨Z1606,Z5781,Z1606,Z1606⟩,⟨Z2652,Z6979,Z2652,Z2652⟩⟩,⟨⟨Z292,Z4567,(R Z7790 u104 104),Z292⟩,⟨(R u84 Z1004 84),(R (R Z5364 u43 43) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,Z6374,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4800,Z440,Z440⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6765,Z2047,Z2047⟩,⟨Z3390,(R Z7286 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z593 u80 80),Z4937,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1387,(R Z5655 u100 100),Z1387,Z1387⟩,⟨(R Z2347 u125 125),Z6855,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3732,(R Z7471 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4276,Z7701,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5814 u43 43) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2757 117),Z7003,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4615 u43 43) u107 107),(R Z7845 u104 104),(R u71 Z318 71)⟩,⟨(R Z1046 u53 53),(R (R Z5388 u43 43) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),(R Z6538 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7158 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z478,Z4830,Z478,Z478⟩,⟨Z1222,Z5519,Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6788 u80 80) u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3449,(R Z7353 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z635,Z4966,Z635,Z635⟩,⟨Z1430,(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),Z1430,Z1430⟩,⟨Z2463,(R Z6886 u80 80),Z2463,Z2463⟩,⟨(R Z3963 u120 120),(R Z7528 u28 28),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨Z156,Z4391,(R Z7741 u28 28),Z156⟩,⟨(R u84 Z901 84),Z5286,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,Z5958,Z1729,Z1729⟩,⟨(R u63 Z2830 63),(R Z7043 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5429,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z6717,Z1960,Z1960⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7198 u80 80),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z499,Z4852,Z499,Z499⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6809,Z2255,Z2255⟩,⟨Z3519,(R Z7388 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5009 u120 120),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5715,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4020,Z7581,Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4032,(R (R Z7592 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5016,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5730,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6919,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z166 u20 20),Z4416,(R Z7747 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z906 84),Z5296,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z5986,Z1746,Z1746⟩,⟨(R Z2848 u53 53),Z7049,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),Z4738,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,Z5437,Z1112,Z1112⟩,⟨(R Z1975 u110 110),Z6723,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7217 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z522,Z4860,Z522,Z522⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5592 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2260,Z6814,Z2260,Z2260⟩,⟨Z3547,(R (R Z7406 u80 80) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4092,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),Z5049,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z5763,Z1582,Z1582⟩,⟨Z2633,(R Z6942 u80 80),Z2633,Z2633⟩⟩,⟨⟨Z267,(R (R Z4518 u43 43) u107 107),(R Z7771 u104 104),Z267⟩,⟨(R u84 Z945 84),Z5346,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1791 u43 43),Z6138,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),(R Z7078 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4777,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨Z561,Z4887,Z561,Z561⟩,⟨Z1370,Z5626,Z1370,Z1370⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6842 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R (R Z7450 u28 28) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4245,Z7682,(R u1 Z39 1)⟩,⟨Z811,(R (R Z5238 u43 43) u107 107),Z811,Z811⟩,⟨Z1637,(R (R (R Z5793 u43 43) u107 107) u120 120),Z1637,Z1637⟩,⟨Z2665,(R Z6987 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z297,(R (R Z4592 u43 43) u107 107),Z7800,Z297⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5373 u43 43) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1836,Z6406,Z1836,Z1836⟩,⟨(R u57 Z3022 57),(R Z7133 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,Z4806,Z459,Z459⟩,⟨Z1191,(R Z5491 u120 120),Z1191,Z1191⟩,⟨Z2055,Z6772,Z2055,Z2055⟩,⟨Z3418,(R Z7296 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z599,Z4946,Z599,Z599⟩,⟨Z1392,(R Z5661 u100 100),Z1392,Z1392⟩,⟨Z2429,Z6860,Z2429,Z2429⟩,⟨Z3824,Z7494,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,Z4320,Z7714,Z87⟩,⟨Z882,Z5270,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7017 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4639 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1058 117),Z5398,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R Z6566 u28 28),Z1924,Z1924⟩,⟨(R u116 Z3114 116),(R Z7173 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z483,(R Z4838 u100 100),Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R Z5542 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6795,Z2164,Z2164⟩,⟨Z3475,(R Z7358 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z649,(R (R Z4982 u43 43) u107 107),Z649,Z649⟩,⟨(R u84 Z1435 84),(R Z5691 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2486,(R Z6891 u28 28),Z2486,Z2486⟩,⟨Z3986,Z7536,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4055,Z7597,(R u1 Z11 1)⟩,⟨(R u7 Z707 7),(R (R Z5022 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6925,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4435 u43 43) u107 107),(R Z7751 u28 28),(R Z189 u100 100)⟩,⟨Z910,(R Z5310 u120 120),Z910,Z910⟩,⟨Z1758,Z6006,Z1758,Z1758⟩,⟨Z2888,Z7057,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),Z4743,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5445 u43 43) u100 100) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z6727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7238 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z543 u107 107),Z4866,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1328,(R Z5605 u120 120),Z1328,Z1328⟩,⟨Z2280,Z6822,Z2280,Z2280⟩,⟨Z3610,(R (R Z7424 u28 28) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4111 u120 120),(R Z7645 u28 28),(R u65 Z27 65)⟩,⟨(R Z754 u80 80),Z5206,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1591,Z5769,Z1591,Z1591⟩,⟨(R u116 Z2642 116),(R Z6961 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z271,Z4531,Z7776,Z271⟩,⟨Z969,(R Z5352 u100 100),Z969,Z969⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6214 u104 104),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4789,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2033,Z6757,Z2033,Z2033⟩,⟨Z3378,(R Z7273 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z576,Z4896,Z576,Z576⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,⟨Z3666,(R (R Z7456 u80 80) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R Z7691 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z828 1),(R Z5248 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1654 u94 94),(R (R (R Z5799 u43 43) u107 107) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6994 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4599 u43 43) u107 107),Z7820,(R u7 Z307 7)⟩,⟨(R u84 Z1013 84),(R Z5379 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1894 u53 53),(R Z6430 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3046 121),Z7141,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z467,Z4811,Z467,Z467⟩,⟨(R Z1205 u20 20),Z5497,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6780 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R (R Z7302 u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z623,Z4952,Z623,Z623⟩,⟨Z1423,(R Z5667 u100 100),Z1423,Z1423⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6869 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3895,Z7513,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4359 u120 120),(R Z7733 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z5277 u43 43) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5835 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7024,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4661 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z5410,Z1070,Z1070⟩,⟨Z1937,(R Z6634 u104 104),Z1937,Z1937⟩,⟨Z3120,Z7181,Z3120,Z3120⟩⟩,⟨⟨Z487,(R Z4842 u100 100),Z487,Z487⟩,⟨(R u121 Z1268 121),(R (R Z5551 u43 43) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u110 110),Z6799,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3498,Z7366,Z3498,Z3498⟩⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨Z1439,(R Z5700 u100 100),Z1439,Z1439⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6895,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3996,(R Z7547 u104 104),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4067,Z7605,(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R Z5750 u120 120),Z1559,Z1559⟩,⟨(R u116 Z2589 116),Z6929,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4458 u120 120),(R Z7756 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,(R Z5324 u120 120),Z932,Z932⟩,⟨(R Z1762 u100 100),Z6030,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7063 u104 104),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4749,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1128 u94 94),Z5454,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6738 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z547,(R (R Z4871 u43 43) u107 107),Z547,Z547⟩,⟨(R Z1339 u94 94),Z5615,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6831,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3633,(R (R Z7439 u80 80) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4191,(R Z7649 u28 28),(R u65 Z31 65)⟩,⟨Z771,Z5214,Z771,Z771⟩,⟨(R Z1603 u127 127),(R Z5776 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u116 Z2647 116),Z6973,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z289,Z4548,Z7783,Z289⟩,⟨(R u84 Z1001 84),(R (R Z5360 u100 100) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1820,Z6358,Z1820,Z1820⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7118 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4796 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R (R Z5476 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6761,Z2041,Z2041⟩,⟨Z3385,Z7279,Z3385,Z3385⟩⟩,⟨⟨Z587,(R (R Z4928 u43 43) u107 107),Z587,Z587⟩,⟨Z1384,(R Z5650 u120 120),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6851 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3691,(R (R Z7463 u80 80) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4267 u100 100),(R Z7696 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z5256 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R (R Z5805 u43 43) u107 107),Z1659,Z1659⟩,⟨(R u117 Z2751 117),(R Z6998 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4610 u43 43) u107 107) u120 120),(R Z7834 u104 104),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1900 117),Z6506,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3071,(R Z7153 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z473,Z4824,Z473,Z473⟩,⟨(R u84 Z1213 84),(R (R Z5512 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2131 u107 107),(R Z6785 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,(R Z7338 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z629,Z4958,Z629,Z629⟩,⟨Z1427,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1427,Z1427⟩,⟨Z2454,Z6878,Z2454,Z2454⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7524 u28 28),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4383,(R Z7737 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,(R (R (R Z5282 u43 43) u107 107) u120 120),Z895,Z895⟩,⟨Z1723,Z5855,Z1723,Z1723⟩,⟨(R u126 Z2816 126),Z7033,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4667,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R Z5422 u43 43) u107 107),Z1082,Z1082⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6714,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7194 u80 80),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z491,(R Z4847 u100 100),Z491,Z491⟩,⟨(R u121 Z1276 121),Z5561,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6806,Z2242,Z2242⟩,⟨Z3505,(R Z7378 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4995 u100 100),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5710,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),Z6900,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4010,(R Z7558 u104 104),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R Z7613 u104 104),(R u65 Z19 65)⟩,⟨(R u7 Z723 7),(R Z5039 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1566 63),(R (R Z5756 u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2613,(R Z6937 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4479 u43 43) u100 100) u107 107),(R Z7763 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),Z5338,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1768,(R Z6062 u28 28),Z1768,Z1768⟩,⟨(R u57 Z2945 57),(R Z7073 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4772 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1137 7),(R Z5461 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6744,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R (R Z7252 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z553,(R Z4880 u120 120),Z553,Z553⟩,⟨Z1361,(R (R Z5620 u43 43) u107 107),Z1361,Z1361⟩,⟨(R (R Z2293 u100 100) u107 107),Z6835,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3644,(R (R Z7446 u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4218 u43 43) u107 107),Z7667,Z35⟩,⟨Z780,Z5222,Z780,Z780⟩,⟨Z1614,(R Z5786 u120 120),Z1614,Z1614⟩,⟨Z2655,Z6981,Z2655,Z2655⟩⟩,⟨⟨Z293,Z4568,Z7791,Z293⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5367,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1827,(R Z6382 u104 104),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,(R Z4801 u100 100),Z446,Z446⟩,⟨(R u71 Z1174 71),Z5482,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,Z6766,Z2048,Z2048⟩,⟨Z3412,Z7287,Z3412,Z3412⟩⟩,⟨⟨(R Z594 u80 80),Z4939,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1388,(R Z5656 u100 100),Z1388,Z1388⟩,⟨Z2401,Z6856,Z2401,Z2401⟩,⟨Z3753,(R (R Z7474 u80 80) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4303 u120 120),Z7705,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z5265 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2758 117),(R Z7004 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4616 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1049 u53 53),Z5391,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1909 117),(R Z6542 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7159,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z479,Z4831,Z479,Z479⟩,⟨(R u84 Z1225 84),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6789 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R Z7354 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z641,(R Z4976 u120 120),Z641,Z641⟩,⟨(R u84 Z1431 84),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,Z6887,Z2472,Z2472⟩,⟨Z3967,(R Z7530 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z159,Z4392,(R Z7742 u28 28),Z159⟩,⟨(R u84 Z902 84),Z5287,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,Z5962,Z1734,Z1734⟩,⟨(R u63 Z2833 63),Z7045,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4722 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5431 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1969,Z6718,Z1969,Z1969⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7205 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z514,Z4853,Z514,Z514⟩,⟨Z1282,(R Z5584 u120 120),Z1282,Z1282⟩,⟨Z2256,Z6810,Z2256,Z2256⟩,⟨Z3521,(R Z7389 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5010,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,(R (R Z5717 u43 43) u107 107),Z1484,Z1484⟩,⟨(R u121 Z2542 121),Z6911,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4022,(R Z7588 u28 28),Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4038 u120 120),(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z5018 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5732,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6920,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4422 u100 100),(R Z7748 u28 28),(R u84 Z179 84)⟩,⟨Z907,Z5301,Z907,Z907⟩,⟨Z1755,(R Z5990 u28 28),Z1755,Z1755⟩,⟨(R u117 Z2863 117),Z7054,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4739 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u110 110),Z6724,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7220,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z525,Z4862,Z525,Z525⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5596 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,Z6818,Z2261,Z2261⟩,⟨Z3548,(R (R Z7413 u28 28) u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4095,Z7636,(R u65 Z24 65)⟩,⟨(R u71 Z748 71),(R Z5054 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,(R Z5765 u120 120),Z1584,Z1584⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6949 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z268,(R (R Z4519 u43 43) u107 107),Z7772,Z268⟩,⟨(R u84 Z947 84),Z5347,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1803,Z6142,Z1803,Z1803⟩,⟨(R u121 Z2951 121),(R Z7085 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4782,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,Z7265,Z3373,Z3373⟩⟩,⟨⟨Z564,Z4889,Z564,Z564⟩,⟨Z1372,(R Z5629 u120 120),Z1372,Z1372⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6843 u28 28) u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3661,(R (R Z7452 u28 28) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4246,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1639,(R (R Z5794 u43 43) u107 107),Z1639,Z1639⟩,⟨(R u116 Z2694 116),Z6988,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z298,(R (R Z4594 u43 43) u107 107),(R Z7808 u104 104),Z298⟩,⟨(R u84 Z1010 84),Z5375,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6410 u28 28),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7134 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z460,Z4807,Z460,Z460⟩,⟨Z1197,Z5492,Z1197,Z1197⟩,⟨Z2083,(R Z6774 u104 104),Z2083,Z2083⟩,⟨Z3422,(R (R Z7297 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z609,Z4947,Z609,Z609⟩,⟨Z1393,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1393,Z1393⟩,⟨Z2431,(R Z6864 u104 104),Z2431,Z2431⟩,⟨Z3854,(R Z7502 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4336 u43 43) u107 107),Z7715,Z88⟩,⟨Z884,Z5272,Z884,Z884⟩,⟨(R u65 Z1700 65),(R Z5825 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7018,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4640 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1062 117),Z5403,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z6602,Z1925,Z1925⟩,⟨(R u116 Z3115 116),Z7175,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z484,(R Z4839 u100 100),Z484,Z484⟩,⟨(R u57 Z1245 57),Z5544,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2166,(R Z6796 u28 28),Z2166,Z2166⟩,⟨Z3488,(R Z7359 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z650,Z4983,Z650,Z650⟩,⟨Z1436,(R Z5693 u100 100),Z1436,Z1436⟩,⟨(R (R Z2501 u104 104) u110 110),Z6892,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3988,Z7539,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4056,Z7598,(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R (R Z5023 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R Z5740 u120 120),Z1554,Z1554⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6926,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z194,Z4439,(R Z7753 u28 28),Z194⟩,⟨Z915,Z5317,Z915,Z915⟩,⟨(R Z1759 u100 100),(R Z6010 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7058 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z361 71),Z4745,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),(R Z5448 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z6731,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4868 u43 43) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1336 u94 94),Z5606,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2281,(R Z6824 u104 104),Z2281,Z2281⟩,⟨Z3611,(R Z7427 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4113,(R Z7646 u28 28),(R u65 Z28 65)⟩,⟨Z761,Z5208,Z761,Z761⟩,⟨Z1600,(R Z5771 u120 120),Z1600,Z1600⟩,⟨(R u116 Z2644 116),Z6964,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z285,(R Z4543 u120 120),(R Z7777 u104 104),Z285⟩,⟨(R u84 Z998 84),(R Z5353 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z6310 u28 28) u80 80),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),Z7099,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4790 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R Z5473 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z6758,Z2035,Z2035⟩,⟨Z3380,Z7274,Z3380,Z3380⟩⟩,⟨⟨Z580,(R Z4901 u120 120),Z580,Z580⟩,⟨Z1378,(R Z5640 u120 120),Z1378,Z1378⟩,⟨Z2336,Z6848,Z2336,Z2336⟩,⟨Z3670,(R Z7457 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4259,(R (R Z7692 u28 28) u104 104),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5800 u43 43) u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z6995 u28 28),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4600 u43 43) u107 107),(R Z7823 u104 104),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5380,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1895 u53 53),Z6446,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z3048 121),Z7142,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z469,Z4813,Z469,Z469⟩,⟨Z1206,Z5501,Z1206,Z1206⟩,⟨(R u121 Z2119 121),(R Z6782 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7303 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z625,Z4953,Z625,Z625⟩,⟨Z1424,(R (R Z5669 u100 100) u120 120),Z1424,Z1424⟩,⟨(R Z2451 u127 127),(R Z6874 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3923,Z7518,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4364,(R Z7734 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5278 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1706,(R Z5840 u120 120),Z1706,Z1706⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7026,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4662 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R Z5415 u120 120),Z1076,Z1076⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6638,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3200 126),(R Z7189 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z488,(R Z4843 u100 100),Z488,Z488⟩,⟨(R u121 Z1270 121),(R (R Z5552 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u110 110),Z6800,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3500,Z7367,Z3500,Z3500⟩⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨(R u84 Z1440 84),(R (R Z5705 u100 100) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6896 u104 104),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3998,Z7548,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R Z7607 u104 104),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),(R Z5033 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1560 63),(R (R Z5753 u43 43) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2598 116),Z6931,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4459 u120 120),(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z5325,Z935,Z935⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨(R u57 Z2939 57),Z7064,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4768,Z387,Z387⟩,⟨Z1129,(R (R Z5455 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6740,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,(R Z7249 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z548,(R (R (R Z4873 u43 43) u107 107) u120 120),Z548,Z548⟩,⟨(R Z1340 u94 94),(R (R Z5617 u43 43) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6832,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3635,(R Z7440 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4195,(R Z7651 u28 28),(R u65 Z32 65)⟩,⟨Z774,Z5216,Z774,Z774⟩,⟨(R Z1604 u127 127),Z5777,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2649 116),Z6976,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z290,(R (R Z4555 u43 43) u107 107),(R Z7787 u104 104),Z290⟩,⟨(R u84 Z1002 84),(R Z5361 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,(R Z6362 u28 28),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7120,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4797,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5478 u43 43) u107 107) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6763,Z2042,Z2042⟩,⟨Z3386,(R Z7283 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z588,Z4932,Z588,Z588⟩,⟨Z1385,(R Z5653 u100 100),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),Z6852,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3692,(R (R Z7469 u80 80) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4271,Z7697,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R (R Z5259 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5808 u43 43) u107 107) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2752 117),(R Z7000 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4613 u43 43) u107 107),(R Z7836 u104 104),(R u7 Z316 7)⟩,⟨Z1023,(R (R Z5385 u43 43) u107 107),Z1023,Z1023⟩,⟨Z1902,(R Z6514 u104 104),Z1902,Z1902⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7154,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z476,Z4828,Z476,Z476⟩,⟨(R u84 Z1219 84),Z5515,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,(R Z6786 u80 80),Z2136,Z2136⟩,⟨Z3445,Z7340,Z3445,Z3445⟩⟩,⟨⟨Z631,(R Z4963 u120 120),Z631,Z631⟩,⟨(R u84 Z1428 84),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2459,Z6884,Z2459,Z2459⟩,⟨Z3947,(R (R Z7526 u28 28) u104 104),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4387 u43 43) u107 107),(R Z7738 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R (R Z5283 u43 43) u107 107),Z897,Z897⟩,⟨Z1724,(R Z5860 u120 120),Z1724,Z1724⟩,⟨(R u126 Z2818 126),Z7037,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4683 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5425,Z1088,Z1088⟩,⟨Z1956,Z6715,Z1956,Z1956⟩,⟨(R u63 Z3231 63),(R Z7195 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z492,Z4849,Z492,Z492⟩,⟨(R u121 Z1277 121),(R Z5563 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z6807,Z2253,Z2253⟩,⟨Z3506,Z7380,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5000 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5712,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),Z6901,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4012,(R Z7568 u28 28),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,Z7614,(R u65 Z20 65)⟩,⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R (R (R Z5758 u43 43) u107 107) u120 120),Z1574,Z1574⟩,⟨Z2626,(R Z6939 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4480 u43 43) u100 100) u107 107),(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),(R Z5340 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1771,(R Z6082 u104 104),Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R Z7074 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4774,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5462,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,(R Z7253 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z555,Z4881,Z555,Z555⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5622 u43 43) u107 107) u120 120),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2294 u100 100),(R Z6839 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3645,(R (R Z7447 u28 28) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4220 u43 43) u107 107),(R Z7668 u104 104),(R u1 Z36 1)⟩,⟨Z782,Z5225,Z782,Z782⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5789 u43 43) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R Z6982 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z294,Z4583,Z7795,Z294⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5368,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1829,Z6386,Z1829,Z1829⟩,⟨Z3018,(R Z7130 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z452,Z4803,Z452,Z452⟩,⟨(R u71 Z1175 71),Z5483,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z6769 u28 28),Z2052,Z2052⟩,⟨Z3413,(R Z7293 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z595 u80 80),(R Z4940 u100 100),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1389,(R Z5657 u100 100),Z1389,Z1389⟩,⟨(R u63 Z2404 63),Z6857,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3756,(R (R Z7479 u80 80) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4307,(R Z7707 u104 104),(R u65 Z69 65)⟩,⟨Z859,Z5266,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2761 117),Z7005,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4623,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1053 117),Z5392,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),(R (R Z6550 u28 28) u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z3102 116),(R Z7163 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z480,Z4832,Z480,Z480⟩,⟨(R Z1232 u120 120),(R Z5525 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6790 u80 80),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3470,(R Z7355 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z644,Z4977,Z644,Z644⟩,⟨Z1432,(R Z5680 u100 100),Z1432,Z1432⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6888,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3974,Z7531,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4396,(R (R Z7743 u28 28) u104 104),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R Z5289 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1735,(R Z5970 u80 80),Z1735,Z1735⟩,⟨(R u63 Z2834 63),Z7046,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4723 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5433,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6719,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7208,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z515 u43 43),Z4854,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,(R Z5587 u100 100),Z1288,Z1288⟩,⟨Z2257,Z6811,Z2257,Z2257⟩,⟨Z3524,Z7392,Z3524,Z3524⟩⟩,⟨⟨Z683,(R (R Z5012 u43 43) u107 107),Z683,Z683⟩,⟨Z1485,(R (R Z5718 u43 43) u107 107),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6912 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z4024,(R Z7589 u28 28),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4040 u120 120),(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5019,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5733,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,(R Z6922 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u84 Z181 84),(R Z4423 u100 100),(R (R Z7749 u28 28) u104 104),(R u84 Z181 84)⟩,⟨Z908,(R Z5304 u120 120),Z908,Z908⟩,⟨Z1756,Z5998,Z1756,Z1756⟩,⟨(R u117 Z2864 117),Z7055,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4741,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,Z5441,Z1118,Z1118⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨Z3317,(R Z7222 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z540,Z4863,Z540,Z540⟩,⟨Z1317,Z5598,Z1317,Z1317⟩,⟨Z2262,(R Z6819 u28 28),Z2262,Z2262⟩,⟨Z3550,(R Z7416 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,Z7639,(R u65 Z25 65)⟩,⟨(R u71 Z749 71),Z5198,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,Z5766,Z1585,Z1585⟩,⟨(R (R Z2635 u52 52) u179 179),Z6950,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z269,(R (R Z4520 u43 43) u107 107),Z7773,Z269⟩,⟨(R u84 Z948 84),(R Z5349 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6178,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),Z7087,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4784,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,(R Z7267 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z574,(R Z4891 u120 120),Z574,Z574⟩,⟨Z1373,Z5630,Z1373,Z1373⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R Z7453 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,(R Z7689 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z5244 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1641,(R (R Z5796 u43 43) u107 107),Z1641,Z1641⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6992 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4595 u43 43) u107 107),(R Z7809 u104 104),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5376,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,Z6418,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7136 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z461,Z4808,Z461,Z461⟩,⟨Z1202,Z5494,Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z6775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,(R Z7298 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z4949 u120 120),Z620,Z620⟩,⟨Z1421,(R Z5665 u100 100),Z1421,Z1421⟩,⟨(R (R Z2448 u107 107) u127 127),Z6865,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3866,Z7508,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4339,(R Z7723 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z5274 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1701 65),Z5826,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7019,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u117 Z1064 117),(R Z5405 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,(R Z6610 u104 104),Z1928,Z1928⟩,⟨Z3116,(R Z7178 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z485,(R (R (R Z4840 u43 43) u100 100) u107 107),Z485,Z485⟩,⟨(R u57 Z1248 57),Z5545,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6797,Z2171,Z2171⟩,⟨Z3489,Z7362,Z3489,Z3489⟩⟩,⟨⟨Z651,Z4984,Z651,Z651⟩,⟨(R u84 Z1437 84),(R (R Z5695 u100 100) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6893,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3992,(R Z7541 u104 104),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4058,Z7601,(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R (R Z5024 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,Z5741,Z1555,Z1555⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6927 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4443,(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z5319,Z917,Z917⟩,⟨(R Z1760 u100 100),Z6014,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7059,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z4746,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1126 u94 94),(R Z5449 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,(R Z7243 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4869 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1337 u94 94),(R (R Z5608 u43 43) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2284,Z6825,Z2284,Z2284⟩,⟨Z3613,(R (R Z7434 u28 28) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4115,(R (R Z7647 u28 28) u104 104),(R u65 Z29 65)⟩,⟨Z768,Z5209,Z768,Z768⟩,⟨(R Z1601 u127 127),Z5772,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2645 116),Z6967,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z287,Z4546,Z7778,Z287⟩,⟨(R u84 Z999 84),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1817 u107 107),(R (R Z6330 u80 80) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7102 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4793,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R (R Z5474 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,(R Z6759 u104 104),Z2036,Z2036⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨Z581,Z4921,Z581,Z581⟩,⟨Z1379,Z5641,Z1379,Z1379⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,⟨Z3689,(R Z7458 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4260,(R Z7693 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z5251 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5802 u43 43) u107 107),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u117 Z2746 117),(R (R Z6996 u28 28) u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4603 u43 43) u107 107),(R Z7824 u104 104),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5382 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1897 u53 53),(R Z6494 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3059 121),Z7145,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,(R Z4814 u100 100),Z470,Z470⟩,⟨(R Z1207 u20 20),(R Z5506 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z626,Z4956,Z626,Z626⟩,⟨(R u84 Z1425 84),(R Z5670 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6875 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z3927 u100 100),(R Z7522 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4371,(R Z7735 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5279 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7027 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4663 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R Z5419 u100 100),Z1077,Z1077⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6674 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3201 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z489,(R Z4844 u100 100),Z489,Z489⟩,⟨(R u121 Z1271 121),(R (R Z5554 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u110 110),(R Z6801 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3501,Z7370,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4992 u100 100),Z657,Z657⟩,⟨Z1447,(R (R Z5708 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2507,Z6897,Z2507,Z2507⟩,⟨(R Z4002 u100 100),Z7549,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,Z7608,(R u1 Z17 1)⟩,⟨(R u7 Z720 7),Z5036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1562 63),(R (R Z5754 u43 43) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2602 116),(R Z6934 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4462,(R (R Z7760 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z5332,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1764 u100 100),Z6050,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2940 57),(R Z7070 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4769,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5456,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7250 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z550,(R (R Z4874 u43 43) u107 107),Z550,Z550⟩,⟨Z1341,(R (R Z5618 u43 43) u107 107),Z1341,Z1341⟩,⟨(R Z2291 u107 107),Z6833,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3641,(R (R Z7444 u28 28) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4203,Z7657,(R u65 Z33 65)⟩,⟨Z777,(R Z5219 u120 120),Z777,Z777⟩,⟨(R Z1605 u127 127),(R Z5780 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2651,Z6978,Z2651,Z2651⟩⟩,⟨⟨Z291,(R (R Z4556 u43 43) u107 107),(R Z7788 u104 104),Z291⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5363,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1823,Z6370,Z1823,Z1823⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7123 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4799,Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5479 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,(R Z6764 u80 80),Z2044,Z2044⟩,⟨Z3388,(R Z7284 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z592,Z4935,Z592,Z592⟩,⟨Z1386,(R (R (R Z5654 u43 43) u100 100) u107 107),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z6853,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3696,(R Z7470 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4274,Z7698,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z5260,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R (R Z5809 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2755 117),Z7001,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4614 u43 43) u107 107),(R Z7843 u104 104),(R u7 Z317 7)⟩,⟨Z1044,(R (R (R Z5387 u43 43) u107 107) u120 120),Z1044,Z1044⟩,⟨(R u117 Z1903 117),Z6530,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7155,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z477,(R (R Z4829 u43 43) u107 107),Z477,Z477⟩,⟨(R u84 Z1220 84),Z5516,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2151,(R Z6787 u80 80),Z2151,Z2151⟩,⟨Z3446,Z7346,Z3446,Z3446⟩⟩,⟨⟨Z632,Z4964,Z632,Z632⟩,⟨(R u84 Z1429 84),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2461,Z6885,Z2461,Z2461⟩,⟨Z3955,(R Z7527 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4388 u43 43) u107 107),(R Z7740 u28 28),Z141⟩,⟨Z899,Z5285,Z899,Z899⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨Z2825,(R Z7038 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5426,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z6716 u80 80),Z1957,Z1957⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7197 u80 80) u104 104),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z496,(R (R Z4850 u43 43) u107 107),Z496,Z496⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6808 u28 28),Z2254,Z2254⟩,⟨Z3517,(R Z7383 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5005,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5714 u120 120),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6907 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z4014 u43 43) u107 107),(R Z7578 u28 28),(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4088 u43 43) u107 107),Z7615,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R Z5044 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,(R (R Z5759 u43 43) u107 107),Z1580,Z1580⟩,⟨Z2629,(R Z6940 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z247,(R Z4486 u100 100),(R Z7767 u28 28),Z247⟩,⟨Z943,(R (R Z5343 u43 43) u107 107),Z943,Z943⟩,⟨(R Z1787 u43 43),Z6114,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2947 57),(R Z7075 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4775 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5464 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6749 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,(R Z7254 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5623 u43 43) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2295,(R Z6840 u28 28),Z2295,Z2295⟩,⟨Z3647,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7669,(R u1 Z37 1)⟩,⟨Z783,Z5233,Z783,Z783⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5790 u43 43) u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6983,Z2657,Z2657⟩⟩,⟨⟨Z295,Z4584,(R Z7798 u104 104),Z295⟩,⟨(R u84 Z1007 84),(R Z5370 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,Z6390,Z1831,Z1831⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7131 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z453,(R (R Z4804 u43 43) u107 107),Z453,Z453⟩,⟨Z1182,(R Z5485 u120 120),Z1182,Z1182⟩,⟨Z2053,Z6770,Z2053,Z2053⟩,⟨Z3415,(R Z7294 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4943 u43 43) u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1390,(R Z5658 u100 100),Z1390,Z1390⟩,⟨(R u63 Z2415 63),(R Z6858 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3757,(R (R Z7480 u80 80) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,Z7708,(R u65 Z70 65)⟩,⟨Z864,(R (R Z5268 u43 43) u107 107),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5820 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2764 117),Z7006,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4624,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R Z5394 u120 120),Z1054,Z1054⟩,⟨(R u117 Z1914 117),(R Z6554 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z3105 116),(R Z7164 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z481,(R Z4835 u120 120),Z481,Z481⟩,⟨Z1235,Z5532,Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6793,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z7356 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z646,(R Z4979 u100 100),Z646,Z646⟩,⟨Z1433,(R Z5681 u100 100),Z1433,Z1433⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6889,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3976,(R Z7534 u104 104),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z163,(R Z4411 u120 120),(R Z7744 u28 28),Z163⟩,⟨(R u84 Z904 84),Z5290,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z5974,Z1743,Z1743⟩,⟨(R u63 Z2842 63),Z7047,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4734,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R (R Z5434 u43 43) u107 107),Z1105,Z1105⟩,⟨(R (R Z1972 u104 104) u110 110),Z6720,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3302 126),(R Z7210 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4856 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5588 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2258,Z6812,Z2258,Z2258⟩,⟨Z3545,(R (R Z7401 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5013,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1487,(R (R Z5719 u43 43) u107 107),Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R Z6917 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4028,(R Z7590 u28 28),Z4028,Z4028⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36641 ok36641)
