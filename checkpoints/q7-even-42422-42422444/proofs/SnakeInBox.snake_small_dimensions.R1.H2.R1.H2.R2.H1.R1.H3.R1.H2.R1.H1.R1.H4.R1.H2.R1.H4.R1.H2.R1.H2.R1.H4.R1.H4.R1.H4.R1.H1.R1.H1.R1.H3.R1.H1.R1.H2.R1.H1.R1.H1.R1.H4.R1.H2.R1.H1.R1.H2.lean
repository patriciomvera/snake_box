import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s18911 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134701583417386) (lf 155653) (lf 155653)) (lf 129205167055019) (lf 46734747664404) (lf 837769595577647158)) (node (node (lf 95118293082253) (lf 101165404733460) (lf 95118293082253) (lf 95118293082253)) (lf 12148170915) (lf 531485236082262086) (lf 918820093944234012)) (node (lf 47832447049751) (lf 4765294659) (lf 8121139288) (lf 100063612026934)) (node (lf 4362346527) (lf 44535388921925) (lf 3195179) (lf 16441835528))) (node (node (node (lf 1204363) (lf 134703328297022) (lf 1204363) (lf 1204363)) (lf 130304007577741) (lf 1777877) (lf 105562176798784)) (node (node (lf 1187975) (lf 828759099599880230) (lf 1187975) (lf 1187975)) (lf 34638307581975) (lf 1071986469458493610) (lf 837764096744439852)) (node (lf 50031738724379) (lf 55531042086981) (lf 3162371) (lf 105559962189888)) (node (lf 2885984291) (lf 1062962225558880396) (lf 3227975) (lf 134699569807372))) (node (node (node (lf 4630814725) (lf 765702099425329160) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 6376054863) (lf 116557561659476)) (node (lf 5435957261) (lf 1515701) (lf 7584202832) (lf 8633895980591412068404)) (node (lf 18143888236565) (lf 98531217821735768159698950) (lf 3162383) (lf 116555078352980)) (node (lf 10773348927599370608674) (lf 16040730831) (lf 3309935) (lf 1103469879702585366))) (node (node (node (lf 145136138895364) (lf 882782497342128140) (lf 145136138895364) (lf 145136138895364)) (lf 11879702701) (lf 7181475939) (lf 9060679780)) (node (lf 1812111379) (lf 35738356211743) (lf 2023635) (lf 98964100399156)) (node (lf 2214846487) (lf 58829174300739) (lf 3195163) (lf 8053882966)) (node (lf 1450151) (lf 6107603027) (lf 94567328825388) (lf 1103500666699710496)))) (node (node (node (node (lf 548875) (lf 1103489672657010736) (lf 548875) (lf 548875)) (lf 8633913990596238000266) (lf 134154915848388) (lf 981884783653765174)) (node (node (lf 112711552835717) (lf 936859778536783892) (lf 112711552835717) (lf 112711552835717)) (lf 12550824099) (lf 60480320979018) (lf 85769960734748)) (node (lf 12282159251) (lf 6644392003) (lf 2105589) (lf 918836586618650682)) (node (lf 4362346513) (lf 43985633099844) (lf 3178801) (lf 134701314785288))) (node (node (node (lf 1597587) (lf 134704670638142) (lf 1597587) (lf 1597587)) (lf 1062944631225090188) (lf 51683154083914) (lf 112156897542155)) (node (node (lf 1302667) (lf 909828290939273254) (lf 1302667) (lf 1302667)) (lf 828762948696850582) (lf 15906480301) (lf 954857684774584364)) (node (lf 85232590957989897410068490) (lf 13758931139) (lf 3260675) (lf 105561170247744)) (node (lf 12013838499) (lf 5436465223) (lf 3162443) (lf 1103489670241091596))) (node (node (node (lf 107763146522757) (lf 12348538888) (lf 107763146522757) (lf 107763146522757)) (lf 11745452199) (lf 14967070879) (lf 6845808651)) (node (lf 3288604689) (lf 34088820293674) (lf 974947) (lf 864790092555223092)) (node (lf 17594132414484) (lf 1630405) (lf 3293455) (lf 981901273710936148)) (node (lf 12148121765) (lf 14966972615) (lf 9060679691) (lf 1103496267982045206))) (node (node (node (lf 352267) (lf 972854491231715340) (lf 352267) (lf 352267)) (lf 11879686289) (lf 6913024035) (lf 8053899275)) (node (lf 14161207443) (lf 11732412989545260630046) (lf 1728691) (lf 864791192066850870)) (node (lf 4228112411) (lf 120410416455883) (lf 3244321) (lf 119853613351002)) (node (lf 1515697) (lf 14698586323) (lf 94566053412875) (lf 134702523777060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443179070) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 26941055131661) (lf 52232775720983) (lf 100064618807350)) (node (node (lf 7527046280383705464964) (lf 828750302701420570) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 3557179428) (lf 131407546245323) (lf 1053928082765594652)) (node (lf 14563942551) (lf 15235326147) (lf 17248936159) (lf 102262635266106)) (node (lf 12953329823) (lf 114912724082885) (lf 3162431) (lf 16442179592))) (node (node (node (lf 1409359877) (lf 1103500669920936016) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 122610245066907) (lf 116557292945492)) (node (node (lf 1433759) (lf 1071957877524906022) (lf 1433759) (lf 1433759)) (lf 1107986675685179542) (lf 62129856897103) (lf 94566053756972)) (node (lf 120407060603027) (lf 13758931077) (lf 3211529) (lf 112158239801420)) (node (lf 15235113123) (lf 6375989323) (lf 3342667) (lf 134701180551188))) (node (node (node (lf 319495) (lf 693631310173995020) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 6376005665) (lf 9329115222)) (node (lf 11879456909) (lf 12550815914) (lf 811059) (lf 954862085102796852)) (node (lf 88521223397517) (lf 1712325) (lf 3277077) (lf 1053958869091172436)) (node (lf 10846928735012479320070) (lf 7583965263) (lf 85770967646236) (lf 1103472079396962336))) (node (node (node (lf 1400971) (lf 828744804203675660) (lf 1400971) (lf 1400971)) (lf 1466419) (lf 15772442787) (lf 128650914381835)) (node (lf 29139004465171) (lf 4362584096) (lf 2023543) (lf 954863184614424630)) (node (lf 6375858207) (lf 129206509461699) (lf 3309861) (lf 119854821408858)) (node (lf 90067113590792198824411146) (lf 14698569875) (lf 98962757812235) (lf 1103500666968145956)))) (node (node (node (node (lf 1335429) (lf 134704134553680) (lf 1335429) (lf 1335429)) (lf 26391299309580) (lf 1777753) (lf 102263642062906)) (node (node (lf 647199) (lf 828753601907441700) (lf 647199) (lf 647199)) (lf 134152768102578) (lf 131407411962027) (lf 810742498980167724)) (node (lf 14496825494) (lf 1613893) (lf 17181884638) (lf 918839885153534016)) (node (lf 12953329809) (lf 114912724033677) (lf 3195205) (lf 134704133701640))) (node (node (node (lf 2483134469) (lf 738667307118723080) (lf 2483134469) (lf 2483134469)) (lf 4228243499) (lf 122060489179290) (lf 1053958870366240852)) (node (node (lf 1187857) (lf 130854232637502) (lf 1187857) (lf 1187857)) (lf 12953526455) (lf 16040943823) (lf 94566053888044)) (node (lf 8043492070650799079562) (lf 1630279) (lf 3326217) (lf 1053954471044661324)) (node (lf 29140078338053) (lf 7449862223) (lf 3318163) (lf 134703328296980))) (node (node (node (lf 1630343) (lf 765688905285664780) (lf 1630343) (lf 1630343)) (lf 11215908654132681342992) (lf 6308888608) (lf 119856096542810)) (node (lf 14027202705) (lf 35738356244535) (lf 2007267) (lf 98963563397172)) (node (lf 10537353356) (lf 1663051) (lf 3277079) (lf 119854284357718)) (node (lf 12282355879) (lf 14027432081) (lf 819749699241558060) (lf 1103489671583268896))) (node (node (node (lf 80999653353768227677749252) (lf 828753600296828940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3557187603) (lf 6778798116) (lf 810733702887145500)) (node (lf 46732801122309) (lf 140750441873584) (lf 7986798679) (lf 1053942375477067830)) (node (lf 10671579287) (lf 8634004080183119200394) (lf 3260711) (lf 128650914381926)) (node (lf 129204361732267) (lf 46734814781461) (lf 98964099989511) (lf 1103496269055787046))))) (node (node (node (node (node (lf 286725) (lf 1103500667370799146) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 1098997070630109380) (lf 954863185889493046)) (node (node (lf 112710479126669) (lf 101166210138132) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 531485236082262054) (lf 954848888681562140)) (node (lf 10256632915856606773254) (lf 5033730115) (lf 991350) (lf 1053942376416755766)) (node (lf 35736342732817) (lf 44535388921869) (lf 3244331) (lf 134700240912392))) (node (node (node (lf 1335435) (lf 134703462531134) (lf 1335435) (lf 1335435)) (lf 792728653582860428) (lf 1794139) (lf 105562176946240)) (node (node (lf 1302673) (lf 101166210334758) (lf 1302673) (lf 1302673)) (lf 65425170161703) (lf 1062978719843958954) (lf 864785694508711980)) (node (lf 85231410240267290920763402) (lf 46734412128261) (lf 3187075) (lf 105561170149440)) (node (lf 3422855203) (lf 1062963875027648652) (lf 3260743) (lf 1103469879031496716))) (node (node (node (lf 11074117765) (lf 792723697592205320) (lf 11074117765) (lf 11074117765)) (lf 11879702699) (lf 6376054815) (lf 119856096297046)) (node (lf 2214731785) (lf 1581241) (lf 7584202800) (lf 819754096281436212)) (node (lf 18143888236557) (lf 113263053914246) (lf 3211535) (lf 1053958868151484500)) (node (lf 10773348923200854310916) (lf 13893198023) (lf 3252619) (lf 1103478675795738646))) (node (node (node (lf 145136608681990) (lf 891789696731086860) (lf 145136608681990) (lf 145136608681990)) (lf 106114751783085) (lf 6778806339) (lf 8053882891)) (node (lf 1812127763) (lf 34638576148527) (lf 2023603) (lf 1053941276905127988)) (node (lf 4228128799) (lf 99739700883462732043010058) (lf 3244315) (lf 8053899350)) (node (lf 1515687) (lf 6107619411) (lf 94567328956460) (lf 1103512761327796256)))) (node (node (node (node (lf 286739) (lf 1103490772168654896) (lf 286739) (lf 286739)) (lf 8633913991695749628042) (lf 48934106587207) (lf 100064618643510)) (node (node (lf 112711552966797) (lf 828753600967917590) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 60480320978986) (lf 981870488727535644)) (node (lf 12282224791) (lf 13356277955) (lf 2105581) (lf 954865383637680186)) (node (lf 10625612834976808796176) (lf 43985633099788) (lf 3211569) (lf 134701583253512))) (node (node (node (lf 1597603) (lf 134706147213374) (lf 1597603) (lf 1597603)) (lf 1062946280693858444) (lf 51683154083866) (lf 1053954470104891403)) (node (node (lf 1433739) (lf 936849888703545382) (lf 1433739) (lf 1433739)) (lf 1107986675685277862) (lf 130307833036972) (lf 954857687056285740)) (node (lf 102815008792731) (lf 14295802051) (lf 3293443) (lf 954875276960628812)) (node (lf 15235063971) (lf 6376005711) (lf 3195211) (lf 1103500665357533196))) (node (node (node (lf 1105927) (lf 108863999754248) (lf 1105927) (lf 1105927)) (lf 16040452267) (lf 122610177917086) (lf 128652189450326)) (node (lf 5436088337) (lf 34088820293658) (lf 974931) (lf 918833285802065972)) (node (lf 17594132414476) (lf 14564335815) (lf 3326223) (lf 981901275053113428)) (node (lf 11611185285) (lf 16040714439) (lf 819740903416971292) (lf 1103500666028621846))) (node (node (node (lf 614411) (lf 999876089398591500) (lf 614411) (lf 614411)) (lf 106114751766673) (lf 7181459523) (lf 9329115238)) (node (lf 12013756563) (lf 1581121) (lf 1108019663920054450) (lf 918834387595395126)) (node (lf 6375596059) (lf 120410282221763) (lf 3277089) (lf 119854821310554)) (node (lf 101166882275492) (lf 14295916739) (lf 94567329103916) (lf 134701180764196)))) (node (node (node (node (lf 1106053) (lf 134703329247300) (lf 1106053) (lf 1106053)) (lf 24741897609229) (lf 65426915254343) (lf 100063611633675)) (node (node (lf 7527046286980976582794) (lf 828753601236353050) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 3557179412) (lf 131407546245291) (lf 85769960947740)) (node (lf 14564139159) (lf 13624729795) (lf 16577847519) (lf 102262635282490)) (node (lf 10805813393) (lf 114912724082829) (lf 3277119) (lf 134703328296968))) (node (node (node (lf 2483101701) (lf 1103503968992739416) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 122610245001371) (lf 116557561380948)) (node (node (lf 1695903) (lf 108863999754302) (lf 1695903) (lf 1695903)) (lf 1107986125593821334) (lf 62129856897071) (lf 981879283612598316)) (node (lf 120409073885339) (lf 14295801989) (lf 3227913) (lf 981896877006602316)) (node (lf 1351717) (lf 7449731147) (lf 3293521) (lf 134701314785300))) (node (node (node (lf 581639) (lf 720652908340871180) (lf 581639) (lf 581639)) (lf 35737416605713) (lf 5973352481) (lf 1053962168901124186)) (node (lf 14026940557) (lf 12550815898) (lf 679987) (lf 981883680853770292)) (node (lf 87971467575436) (lf 1777861) (lf 3326229) (lf 116556286525524)) (node (lf 10847144907794593103878) (lf 7583965261) (lf 85769960259595) (lf 1103473178908606496))) (node (node (node (lf 1663115) (lf 6125012663782550487052) (lf 1663115) (lf 1663115)) (lf 3691421747) (lf 128658095751330) (lf 128652189565034)) (node (lf 46732801122323) (lf 35738289045536) (lf 8121147495) (lf 981884780365398070)) (node (lf 10805829787) (lf 129207314800843) (lf 3162407) (lf 8053899364)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 98965107032116) (lf 1103478676869480486)))) (node (node (node (node (lf 1597573) (lf 134704671424600) (lf 1597573) (lf 1597573)) (lf 24741830492172) (lf 5973401685) (lf 102262634921995)) (node (node (lf 647215) (lf 891813892295540772) (lf 647215) (lf 647215)) (lf 134152768102564) (lf 131407411765419) (lf 819749695953223724)) (node (lf 14497022102) (lf 46734412128323) (lf 17181819102) (lf 954868682172563520)) (node (lf 864779649745649808) (lf 130305886822541) (lf 3227973) (lf 134704670638088))) (node (node (node (lf 4630618117) (lf 765688905285599240) (lf 4630618117) (lf 4630618117)) (lf 7449468971) (lf 120410617757850) (lf 116556286296071)) (node (node (lf 1140957193) (lf 936856486981271620) (lf 1140957193) (lf 1140957193)) (lf 1515703) (lf 16040943791) (lf 1053936878858616876)) (node (lf 8043618172539944263818) (lf 56630687948871) (lf 3178765) (lf 112158240014412)) (node (lf 55528894341157) (lf 14027448523) (lf 3162479) (lf 134703462531092))) (node (node (node (lf 1188959098322862084) (lf 792710503452540940) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124826914795126800) (lf 5906235424) (lf 128649974808587)) (node (lf 936845490254913676) (lf 35738356244527) (lf 2007251) (lf 98964100268084)) (node (lf 10738704524) (lf 50033081294923) (lf 3293463) (lf 119854821228630)) (node (lf 819750800901554310) (lf 114912791199888) (lf 819749699509993516) (lf 1103490771094913056))) (node (node (node (lf 81000833945388945089052676) (lf 101164465504268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3959873587) (lf 55531914428452) (lf 819740902141902876)) (node (lf 10182836931262867980292) (lf 140750441873568) (lf 7986798647) (lf 100063611895862)) (node (lf 14966579355) (lf 8634058124478226456714) (lf 3309863) (lf 8053981286)) (node (lf 102815948431523) (lf 48933972254741) (lf 98965107179572) (lf 1103500667102363686))))) (node (node (node (node (node (lf 548869) (lf 134702523875376) (lf 548869) (lf 548869)) (lf 6862972516324592599178) (lf 134154915848402) (lf 100064618528822)) (node (node (lf 95118293049477) (lf 909834881834975252) (lf 95118293049477) (lf 95118293049477)) (lf 12550856883) (lf 1925227) (lf 954848890963263516)) (node (lf 10256777031044682629126) (lf 5033746499) (lf 8121139288) (lf 100063612108854)) (node (lf 2214830097) (lf 42336231399437) (lf 3260715) (lf 134700912082952))) (node (node (node (lf 1597579) (lf 134703730999358) (lf 1597579) (lf 1597579)) (lf 1062946280693907620) (lf 52232909840411) (lf 105561169854475)) (node (node (lf 1433745) (lf 882806693175001126) (lf 1433745) (lf 1433745)) (lf 65424633159703) (lf 15906726093) (lf 918828887755554860)) (node (lf 85232590831888008332066826) (lf 11953868503918561476612) (lf 3195139) (lf 105561170165824)) (node (lf 2886000675) (lf 1695823) (lf 3293511) (lf 134702523580428))) (node (node (node (lf 13221601413) (lf 101166210138120) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 12913148743045081579550) (lf 9060515926)) (node (lf 3288473609) (lf 1531963) (lf 62129789599792) (lf 837768494790950964)) (node (lf 15944730714125) (lf 14027382981) (lf 3244303) (lf 116555749441620)) (node (lf 10773348927599370608644) (lf 14966972619) (lf 3187075) (lf 134702523662358))) (node (node (node (lf 106507) (lf 909804095509004300) (lf 106507) (lf 106507)) (lf 12953460911) (lf 7181492323) (lf 9329115236)) (node (lf 10403111059) (lf 34638576148511) (lf 1859795) (lf 98964100481076)) (node (lf 6375612447) (lf 99740291179273090748661770) (lf 3277083) (lf 128650914381910)) (node (lf 1450149) (lf 5839151171) (lf 1053936877918584843) (lf 1103473179177041956)))) (node (node (node (node (lf 548883) (lf 1103496269726875696) (lf 548883) (lf 548883)) (lf 1417261) (lf 48934106587159) (lf 100064618659894)) (node (node (lf 6346382602072256233604) (lf 909828289865531414) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1482805) (lf 60480320782378) (lf 85769960849436)) (node (lf 819742003734659206) (lf 13624713411) (lf 2007277) (lf 102262635151418)) (node (lf 10805829789) (lf 42336164282380) (lf 3244337) (lf 134701985955848))) (node (node (node (lf 7158066364012550996100) (lf 1103500669249847366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1433647) (lf 50033282596890) (lf 112158239719431)) (node (node (lf 1695883) (lf 972878685722574886) (lf 1695883) (lf 1695883)) (lf 1107986675685277846) (lf 1957999) (lf 981879282807259180)) (node (lf 120407194837147) (lf 117111747289283) (lf 3318163) (lf 954875279242330188)) (node (lf 11476983971) (lf 7449747535) (lf 3244363) (lf 134700240912404))) (node (node (node (lf 73735) (lf 130854232637448) (lf 73735) (lf 73735)) (lf 16040452263) (lf 6376071249) (lf 9060679766)) (node (lf 5436219409) (lf 32438948806682) (lf 974899) (lf 918833288083767348)) (node (lf 15944663597068) (lf 1712327) (lf 3178773) (lf 116556286427220)) (node (lf 12148056197) (lf 16040845519) (lf 1053928084040663068) (lf 1103503964563554326))) (node (node (node (lf 1155211) (lf 1071933684510261260) (lf 1155211) (lf 1155211)) (lf 12953460881) (lf 7181459491) (lf 128650377510923)) (node (lf 14161240211) (lf 35738356162593) (lf 2007253) (lf 954863182332723254)) (node (lf 4228112407) (lf 129206375243971) (lf 3195173) (lf 119854821326938)) (node (lf 1400875) (lf 14295916691) (lf 918833285130780683) (lf 1103489671851704356)))) (node (node (node (node (lf 1138821) (lf 134703463465030) (lf 1138821) (lf 1138821)) (lf 26941055082509) (lf 48934106488855) (lf 100064887242806)) (node (node (lf 253969) (lf 828753601639006240) (lf 253969) (lf 253969)) (lf 29140413874196) (lf 130307900137643) (lf 6715425585324827770924)) (node (lf 14564139169) (lf 14161633475) (lf 140753999085790) (lf 1053944575440011322)) (node (lf 12953329821) (lf 112713566560397) (lf 3350935) (lf 134703462531080))) (node (node (node (lf 4630585349) (lf 1103512765085892696) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 122060489244874) (lf 981901276328181844)) (node (node (lf 1695919) (lf 111063023042622) (lf 1695919) (lf 1695919)) (lf 12416639157) (lf 13503521126143666798638) (lf 981879284820557868)) (node (lf 120409073868947) (lf 117111747289221) (lf 3260681) (lf 112158239916108)) (node (lf 29140078338083) (lf 6375989319) (lf 3342673) (lf 134701985955860))) (node (node (node (lf 1237127) (lf 738667307118788620) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 6308954192) (lf 119854821228551)) (node (lf 11879587985) (lf 12550750362) (lf 64877763379250) (lf 98962892308532)) (node (lf 10738704538) (lf 1777873) (lf 3162391) (lf 119853479051350)) (node (lf 10847144912193109417990) (lf 12396716465226540220432) (lf 85771236081692) (lf 1103478676466827296))) (node (node (node (lf 1155085) (lf 828747003226963980) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 55531981545509) (lf 9329115248)) (node (lf 29139004465157) (lf 4362469408) (lf 8121147479) (lf 100062269718582)) (node (lf 10805829783) (lf 129207314768067) (lf 3211559) (lf 128650914381924)) (node (lf 90068884532267569981440010) (lf 48933972369477) (lf 1053941275965161483) (lf 134702523793446)))) (node (node (node (node (lf 1204359) (lf 134705074077790) (lf 1204359) (lf 1204359)) (lf 26391299260428) (lf 8120901719) (lf 102263910498362)) (node (node (lf 81605370723245044590002182) (lf 1071957877390688292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1499191) (lf 1071986469458690250) (lf 8633895976193365557292)) (node (lf 14497022112) (lf 55530505150531) (lf 16510730462) (lf 105561170034752)) (node (lf 1335331) (lf 1062963875027697860) (lf 3342661) (lf 134705073340424))) (node (node (node (lf 2483200005) (lf 792710503452475400) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 1826911) (lf 116557293224020)) (node (lf 2214731789) (lf 12953526453) (lf 131407344681134) (lf 94566053969964)) (node (lf 8043618172539877081226) (lf 12027664488512300269574) (lf 3195149) (lf 981901273039814740)) (node (lf 55528894275589) (lf 14027448519) (lf 3260783) (lf 134703730999316))) (node (node (node (lf 1188959098322862084) (lf 101164465160204) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124835161333678096) (lf 1859683) (lf 7517011979)) (node (lf 1204243) (lf 35738356244511) (lf 2007219) (lf 981883682867068980)) (node (lf 1302559) (lf 58829174317131) (lf 3326231) (lf 6845923414)) (node (lf 12416508069) (lf 1728595) (lf 918828887084204043) (lf 1103492970118201376))) (node (node (node (lf 81000834017446539126980612) (lf 936849886958714892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12282405043) (lf 6778552356) (lf 837755300651417628)) (node (lf 10182981046450943836164) (lf 140750441808032) (lf 7986667575) (lf 981884782378696758)) (node (lf 14966579351) (lf 8634058124478159274122) (lf 3326247) (lf 128650914431082)) (node (lf 129204227498147) (lf 48384216547396) (lf 98964099989515) (lf 1103503965637296166))))) (node (node (node (node (node (lf 286731) (lf 134701986070576) (lf 286731) (lf 286731)) (lf 8633859947400709554314) (lf 134154714497220) (lf 100064886964278)) (node (node (lf 112710479093893) (lf 936856480001851412) (lf 112710479093893) (lf 112710479093893)) (lf 12282388643) (lf 61030076604459) (lf 85768752775196)) (node (lf 84023517546408279781031942) (lf 6644359235) (lf 991320) (lf 864793391090106426)) (node (lf 4362346525) (lf 44535388872717) (lf 3309867) (lf 134701180551176))) (node (node (node (lf 1335443) (lf 134704133701694) (lf 1335443) (lf 1335443)) (lf 1062946280693907596) (lf 50033349713947) (lf 112159514869836)) (node (node (lf 1695889) (lf 891813892429758502) (lf 1695889) (lf 1695889)) (lf 101717107859607) (lf 15906726061) (lf 918828890037256236)) (node (lf 85232590957989897477251082) (lf 11953940561512599404548) (lf 3227907) (lf 1053947873974894656)) (node (lf 11476967587) (lf 5436465227) (lf 3342663) (lf 134699570151436))) (node (node (node (lf 13221798021) (lf 792726996127137800) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 14967070927) (lf 9328951382)) (node (lf 5435957257) (lf 34638576050203) (lf 7583957040) (lf 7527136372163099492404)) (node (lf 18143888187405) (lf 14564253893) (lf 3260687) (lf 116556286312532)) (node (lf 11611185315) (lf 16040714443) (lf 3219847) (lf 134700241240086))) (node (node (node (lf 221195) (lf 936825693675880460) (lf 221195) (lf 221195)) (lf 12953460909) (lf 6913024067) (lf 9060679782)) (node (lf 12013723795) (lf 11732417495893935505438) (lf 1859763) (lf 837769594302578742)) (node (lf 2080595991) (lf 99740291233317385788735498) (lf 3293467) (lf 8053981270)) (node (lf 1515685) (lf 5839151123) (lf 94565516541963) (lf 1103478676735262756)))) (node (node (node (node (lf 548899) (lf 1103500667773452336) (lf 548899) (lf 548899)) (lf 26941055131685) (lf 52232775721031) (lf 100063611633671)) (node (node (lf 7526974222789667537028) (lf 936849887629803542) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 29140480991253) (lf 58830449360938) (lf 85769960865820)) (node (lf 12416458903) (lf 14161584323) (lf 17181868268) (lf 981886981401952314)) (node (lf 106113677910173) (lf 43985633050636) (lf 3309873) (lf 16443179016))) (node (node (node (lf 872488965) (lf 1103500669518282826) (lf 872488965) (lf 872488965)) (lf 3288719403) (lf 122610245066955) (lf 112159515148364)) (node (node (lf 1433735) (lf 999900283486847014) (lf 1433735) (lf 1433735)) (lf 9076626847213796245654) (lf 62129856929895) (lf 1053936877918928940)) (node (lf 102814874558611) (lf 14295867589) (lf 3178761) (lf 112156897624140)) (node (lf 12013887651) (lf 5302214727) (lf 3260747) (lf 134700912082964))) (node (node (node (lf 188423) (lf 675616911396077580) (lf 188423) (lf 188423)) (lf 1450033) (lf 6376071201) (lf 8053768203)) (node (lf 10805715085) (lf 102816351084699) (lf 811091) (lf 954862082821095476)) (node (lf 17594132365324) (lf 1777863) (lf 3195157) (lf 116556286443604)) (node (lf 810742502000967812) (lf 1712209) (lf 85769960259591) (lf 1103512760656707606))) (node (node (node (lf 1269899) (lf 5682272791614206427148) (lf 1269899) (lf 1269899)) (lf 864788446912544912) (lf 15772442819) (lf 128650914381831)) (node (lf 945853788618670227) (lf 4362584112) (lf 2007221) (lf 954863183272247350)) (node (lf 6375596055) (lf 129207314784459) (lf 3227941) (lf 1053962167626055770)) (node (lf 58827831877675) (lf 14698569923) (lf 98965106901044) (lf 1103490771363348516)))) (node (node (node (node (lf 1204357) (lf 134703731900490) (lf 1204357) (lf 1204357)) (lf 26391299309604) (lf 52232641372183) (lf 102262634921991)) (node (node (lf 385041) (lf 7674593220167616217120) (lf 385041) (lf 385041)) (lf 3557064724) (lf 131407411962059) (lf 810742496698466348)) (node (lf 12349341846) (lf 15235375299) (lf 17181884654) (lf 102262635364410)) (node (lf 106113677893777) (lf 130305886871693) (lf 3178821) (lf 134703730999304))) (node (node (node (lf 1409392645) (lf 76967156219912) (lf 1409392645) (lf 1409392645)) (lf 3154468903) (lf 122060489244826) (lf 116557293060180)) (node (node (lf 7600842271574581133446) (lf 114361557975102) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953526455) (lf 13503516619794991923246) (lf 94566053871660)) (node (lf 6862900449933387776138) (lf 954875284410613892) (lf 3293449) (lf 112158239932492)) (node (lf 55528894275619) (lf 7449731143) (lf 3277151) (lf 16442179604))) (node (node (node (lf 1368199) (lf 747674506507747340) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 6308954144) (lf 119854821228555)) (node (lf 14027071633) (lf 102816283967642) (lf 2023669) (lf 1053941275965440052)) (node (lf 87971467575436) (lf 118761216065732) (lf 3227927) (lf 1053962166686400598)) (node (lf 88859811120685952352403462) (lf 14027448525) (lf 810742494416699403) (lf 134702523744288))) (node (node (node (lf 42334217805837) (lf 693631312589963276) (lf 42334217805837) (lf 42334217805837)) (lf 3557187619) (lf 6778798148) (lf 774704905868115996)) (node (lf 46732801187861) (lf 141300197630113) (lf 8121147447) (lf 100062403936310)) (node (lf 14966595743) (lf 8043708269824413548682) (lf 3227943) (lf 8053981284)) (node (lf 102816082665643) (lf 48933972369429) (lf 98963563118603) (lf 134701314981926)))) (node (node (node (node (lf 1335431) (lf 134706147819630) (lf 1335431) (lf 1335431)) (lf 97318390292621) (lf 8120901717) (lf 981890281211904064)) (node (node (lf 1187979) (lf 828755801064947750) (lf 1187979) (lf 1187979)) (lf 34638307680295) (lf 1071986469458690218) (lf 819749698234925100)) (node (lf 1269787) (lf 55531042021443) (lf 2105537) (lf 981890279936835648)) (node (lf 2617548835) (lf 1062963875027697804) (lf 3162439) (lf 134706147213320))) (node (node (node (lf 4630683653) (lf 101165136265224) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 6376087639) (lf 116556286296075)) (node (lf 3288473613) (lf 12953526453) (lf 62129856716849) (lf 819754093999734836)) (node (lf 1286173) (lf 12027736546106338197510) (lf 3244301) (lf 116554944135252)) (node (lf 10773132750418740527108) (lf 14966989007) (lf 3285391) (lf 134704133701652))) (node (node (node (lf 1188959098322862084) (lf 76969974857740) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124835161333661712) (lf 6913040483) (lf 8053882887)) (node (lf 1543675923) (lf 35738356211759) (lf 2023651) (lf 98964100382772)) (node (lf 2214846491) (lf 58829979623499) (lf 3162395) (lf 128649974808662)) (node (lf 1368229) (lf 5839167571) (lf 94567060389932) (lf 1103496268653133856))) (node (node (node (lf 86321394720901) (lf 101165136265236) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 61029808136231) (lf 864776898415689756)) (node (lf 10182981059645083369476) (lf 1153027619828400288) (lf 2023607) (lf 100063612010550)) (node (lf 1318945) (lf 1679437) (lf 3162411) (lf 134699569741832)) (node (lf 129205167038635) (lf 48384216547348) (lf 98965375615028) (lf 134702523826218))))))
set_option maxRecDepth 524288 in
private def p18911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c47281069353051c03c49a7806a269619f89a392ce25d24d0c4a90741267e176816300b5267615d810c933714bc4ba497988e225e245ac4230895151e0348239058e151a446c88d11690bde17b850e93330f842144997833e254448d81d0932b0eac2a04993805e0e1c4ba8991929601ea4c7c4a50945260e05d898280170b1c11c855f0afe263c00581f4931f0b1c0b48122931b0a1416b456f834207cc2b781c293170c0419e498987920d0a4c3c55f024926161c3807a930700bc4ba498184ea0b22165c27b059525fe20b810692fb0fec07e497b8b6e12d2185c30b068525ae4ba891b122124d6062893492b70c0419f4959894e08924abc4a50a1d255606983990121253e4ac897486230c4418784ea926b12fc1d683d4926309cc148456f8ade160a158c0bf0072085449842a98552138c158493180ca24c2291c0650a45244e02889128a5b01442964933819a25aa02fc05300bd24a60b0892884bb08cc12e492b80d62552222c3b90889171e11e892a8b8b014c49a45c3876224ca02ec06500b917060b089568b7f05844a745bb80ca256a030c04d00c1048e033812283a301440e8407d80ca01f20f9c06903e5049603381248253019c094433f80a60cfa03cc06500f10d960358364867b014c19e434180a60d02093c067024d075e02881d683ab01440ea4107809e041a082c04f02090d8e035836280f7019403d45b987a60e220fac06903e90d9e03583668a4f170c293456f8b8615ba2a0c5c50a8114862e285208b6b17142dd45a98b8a16a22cac5950b6916762ca859c8b6f16e42e045718b7215c22ccc5bf0b6d15ae2df856a8a4b171c292456d8b8e1662295c5c70ad9004629580108a5314a400845278a4e0042292c52500211486290801080b7030c026805a92230144488492181c6013c49048f380e223ca1bbc07306ed0246036809086f301cc1bc41db80ae076a105c071041508160388204840f01c4103420980e20822202c4ed0809043602a810c811f01b4047408d80da0232049c06d012510262768408880713b4201440789da101a14cc4ef05310a6e277829a827301bc09c413780de04da461c057118524be27d84d480b724bc02d497988de00b24bbc4a90449162e11980c905da09622c0c58b0b0125d6026805a868701641a14947894e089a2b2c9470ac9223645482a1111916c62ca85b08abf17142af494580ca02fc10a803900f115ee00889450af525ce13a84d4926f00ac19b4547926e07d2213c42709a9074e02881d2813b151c04e497187be13524b7c3bf016d148e291807c92db099405b45518b7e15424b5c4bf07a925a6176818a92cf167c297496585760aaa4b1c4650915255618289548a5b14b404e4911846e24422d5c5c70b5525860388243016d0dee039837a8aaf02742ab810486fb01cc1be495f80ae091405b492b82d2019c49541038542040a495c0e3054224aa4aec4fd09a9256e017807c92b314cc2c1454b8a9602724abc04d0209255624383668a83150404e49139226074a4a8c04d12a11636299858c92a7030c031c04d00c52546019805a929f030c1188102923b0134492425d85da0972081c04d020616e42bd81d10016000c48e4103809a14dc2ad81028a5b14b40ea45938b7e164a2bcc011013a15e429245878b72161a2cdc5c30b3525360d382268b4f16542d345238a4602722a1c543013924be497818a80bb013405d807900ba252e299853e92930f8c21f842a83e301a40f849478b7e16124a2c5b90a5515262a4809c928709d4149494184ea0b3249fc1e505f1153e2a785c70a6124f613a82ca92770f0405b493984ea0a4249bc09d0af216022bfc5c50afd24d60d2847f03ad15de2e18576925f15a4299c5c30a6524ae027809d0aae041a29ec5c70a7915ce2e385808a5b24bc2bb45238a82171429d405f8ae615ec291852d0a5e169402f45458a8a027202fc92b00bd16862e185a092670c1420b83408207016c0008102926301e412c853d0b17171c2c5492d925a02722abc557125f170c2a2492d8a8e238c081458f8a5a163a495c005067d15562e285549253013c01989278186249602d890d813a243429749238b7e159248dc91b0ae524860b38102923f17142b945618b8e15822cfc5c50b3d15e62e38542827701bc09d45598ab216fc2bc491d8206016c2aa891b8b8a14ba48cc5c70a9d238603988e0922f14b42bd491588c21222489c57b013a14b42a44911834a0742487c259013a1624486c5c50a81242e1e7839c827b01bc09e490989e6140a483c4ed065e100a482c0830745240e2798500920304840a448fd89de23f2282c41d0a0923fe1ef83fe91fb09f414c48fb8326055247cc3e3085523de0c382f091eb0b4c16a8289040d23ce124820691e30c9400885970b8a1482477c4a506de0e72476c3df07f9236618988d891d701cc1e1831306f923a605180a7089516462e2859091cf147c28748e58b46238e2df8558835706a40d584ea91c30f141be48df877e23760bb844a91b702c40cd48d980e60f0c1bb439180e60c341c883bb06ed235e26d850e91ab0d7c21448d386be1232468c4a90a1d233e1af842c8e8b107420f8744919b13dc28248cb87d60fb401648c9899a0a42463c255098d231613d82d90591230e0d6824903b5230621f88bf87c610a245ec255042d) (ReplayFast.packedGroup 6 0x9722e2c3af125511160b88444847708ec2e24647874e29aa321c17b14b517de01b8a4a8b7702ec2dd45e78a3e191a2ebc17b0c8512362fb85d70cba123425385e703762782536c043039d278603280690436179a4ddc37b06f20fa4186840680bf11fc02f49b9899e10b2336c1330871196e099843709d20b5a315c06700d225022fbc5d70cda175c2fb4629879a092c05b45f7937219722fac1bb0c0d175e2eb848c8be3138c16845e584ce0bf22eec13314d9175e4dd85d70c52129432e865b00d6172c32445d793c2177425384a90bad17762ee84a50bc917b614282aa8bcb26e42f245d7937218aa246c5f100d601941c585f7091a0f4c2f6448d8bae17dc25f806b00d2129424685f48be317b425285f08baf175c2fb45f18bea26e42f845d78c92175c2fa806b0b95175e0328069094e08642eb4a798062267a53bc0d3012529d6107858a934b0f1c125849b0979017e4d2805e846f069411b4a738642280a538c74f06421cda02ec02f00b9190e076864294df067c11e81d094db0fa421b4a6b86060e041b148f3835a23ca534c4a508de0db424e4a6783fe0892532c19514c7147c17d4a61883e10743184a5f84e6135243ac47f10e901e60a3807894bb05440474a5b886604e252cc5710385295e02a811a94ab05bc20b810480f3085403c4a538832141a528c25505e9293e0b68a389497051c5254a4d80d206942924a4b817a01ea2dfc2a10b7d292610a807c948f067c0e84a4583de2312521c1a5122529060dd8296947f04cc4404a3d8832270a51dc5ab0ae928e611e8102946f0dbc24e4a358952022c1d148bb833e22ea519c30506c528c61f083fc934b003c00189a4934f0c044d34a2f8b1a096a157c56d064909f602b805504fa0aba514c4f913cd285602b80550551284629a85a3067a00144ba48bb8462244a02fc05f03a5220614282d290eb08fc0e9486f867e026c0e94653874e0e041b183250b3616b2325c395061a0dda323c4ff0a2d190e218813c820f109409440e382ce038c0834317862e13aa31ac43311b108de11b81d68c6703a40864627878e125c18b83788c3f0484215460988c211da15ac2b511f9181e23c86018992140a2edc36f0741175622f84768b9712bc2328488859b12a404582268393072414d4025804a180430e40a9887a1162012c0a90586172c13d8025059a28a432c85eb00da01bc2ea862f00da01bc03b812110e90b36039806d059a19cc252832f07410b362f581ef14521964036806f059a04842eac1590ba902b60dd8216804b02a42e5827b0c82009405685db0ce619ac301c4fb08ca13522edc07300e21294251845d09aa13ec33540ad80e601bc1ee83e108761962012c0ad013e0f6c16180a90cea18bc3208025002a0f4c3328337064222ea2e6c3d308a9172e161807300de17343048a290c06181c2e5843d0871172e036806f08360f7c22b817f07fe054c2e5814111011736036806f0b9a176a2f0c32108ed02a60548a1505861784466841902351786036806f0bb7172c0ca8156815317840548603145218242e6c1211292181a054c5e101522334055c41d0c6502a651484f70152048405540a9945213dc05480ab8a0a190a054ca29142a176c2f085cd015a02ac054807300da01c4011806f1292112c28f851909be128c0ed84a510de01dc31345cd8c8e09ec27b813f0c6a28a430f86530b9a2524325461f84f602b405481ef08c22844166848b024212b430f86398896146a31ac07300de18e40f78461059a135409083dd087618d2323c4f70a02107432345e1883e233420f850109ea181a2edc5db09ee140420e85e08c03180450cc4f70a0521de139829290e701b4037815890df21bc43982a110ed173650c85cc945b107c3344a2b86be1222514c07300de2882513c0f70525289623081ef06be123a511c1b3127128861f4843a943f0f8c4674a1d8a3e146250dc43d0855286609086529123118423c488180da01bc4488875028e220230fc2d90a3e187a4a5c02f12ea252c2dd4a1785b20bc250ac02101520432509c045012128460f782c8836306bc0d884ea941f01440cf8520941b0ecc182847f0681282e0cf81be94130354503c177016d28161f0842a9407118423d4a0187060e0443049ff84aa0bba4fec9a3067927ee06b80cf10cd07c610781f093f300bc4fbc38300f5048e0b380e3024527d61f088d492fb00fc4be454f87f6153c4ba49f381be038c428454f8a9e03f22abc04f0aad160611782590b0207c24f8c22f0342083c0f949ef82f2039408642218442034404849ed850a0b424f5c08b02b527a61ef841b07fd279e22f84d493cb117c23c49e3857e0a624f0c06500d2277e0dd821a93bb0fa420249db87d2101a4ecc08b13af04cc0ac49d5883e14024e9c1ff05ad27461b78434939f04cc21b45a580ce01ac2d2466987fe132c28046498cd219244e6c4f50a09272e0bf83cf08b527261f484348923124428a414d81ee05324e3c1ff093d271620f89c389ea14024e0c4ed0a1d26fe0ff82d0937b069c10349bb80d601944d949b980d601a44d749b789e214024dac26705f126ce1e9838a9363019c032814b830e052a4d7c461091d16961f0842c800f01442d285a1122e151400381d2935b01b406780b693570114047496f858e0ba2472c17701ae25ba2e1c04f082e)) (q (ReplayFast.packedGroup 6 0x6ec14884d11609086e59c821a89970c64204421b89962d74379873f023e086a39fc4230e861cfc0dd86b107c625c23a1c4cf08c22a043b2473f884624c45bf421b96ba132c37982d703da086c230889103761a7c5b286b08437086c35d46f384a61b8c36d843f07c6235419786cc89972ce45ae82d302662c42235c4f509ee1bca215c4f509ee1bd2129c2530e8611ac20f873f085627143af442b883e1d2427f888113da047c0f689c50a021324265842b0ea91d2620f86ee8e7f04cc44086ef919a270c37a446b88d61d2450c86ef1102047c5ba446b8266220439f8ac10ddd094e3a1874d04a623d408f81330ed625243b042538d6e2c5436f877504a61dac235888108db2d9c3b0446b8d6e1dd4129876b07c21bfc13986030ee5094e39186630cbe04cc44087610dfe106c1ef89e912ba03e4079846b08da0554293817f05e2115c17a82df05c211041298544962b2c543b5876104fe2df654f8948962b09fc5c0442b88562c542454b1196221b725bdc8910986083c5b44b15887a2a62553c1ed095a122a540c97108c225243b7497192ba2df23a1c743154e1d0c5af8971162a2a0420d87650d6206ec50183fb052d2a0658a8b3916222dec518846108ea2a025bdcb1107c22dec498895d03761ac25bdc6fb16fe10fc5a6c11f1646115a58ac6db0dba296c21f8457140a29ce0bf8b7692e31d0c5af813311022dec58a8b5f0e862dec099888108c229cc0dd86b112e21a7a539c13311021d0c53989310dd618543088b8109d22d3421d4b7b8266220436186db0dc613f41ef846109aa09c45c0474396be2dec283841d0d9e1d0c57386a8970304cc1694b7b8e8e1aac36881bb1702047c0998b7a9703220449886f096ff1bec5bec9490df92dee4a4874a96df04cc1f482d308762b0c5b74b79810e056a5a6c13306d62d3459d421b8376086a4aec27312b925c613984fd12e12dde08f815496eb252439f4b7388362b3a5b8c3d308b52dbe1b58b3a96db06ec5b5c29109a211e25b4c46109150cbe1978b3295770f1422543d787ae2aea5b3c11f129128860998a2087130d7c1c44b6584e60f8c4ae4b63816a092c31c4b61879a112a31cc51f0c712d7e13f8b5c92170d644854b5d85820a625adc04502b12d6621f85cc96af0f4c2624b55878a0de2592c25516492d4e1e7843d08a92d46161811c8e5710743954a8586be0e241c6844d04262a142144b4f82aa056406780909657220459589ec93730d7c4dc4b4d810e05625a5c3bf06d20e725a4cb3b05a12d1e03782d2920b035c4824a1380ea0e3a47dc8fb14260562369c6dd083a1b4a35fc6bf0a012d1623284af09151afe27b84f50d7d2d0e16982d500e22cea5a0c06f00e20b5259fc3cd11b92cf659d802d025e0b4a2f6c43d08ad0ace27f82b305a2043c2f64b3b85120a2c0164b39850a23ce27f88f305a123d616a82d300e2138c47a4a6794ce287247ac51f11ea0b54586c24b0a2d0ace14284ff161a0aca59bc0b508952cd61e984c0966710842044b3188321022597c3dd080d2cb616a811f119d2cae08f81ed13712bc6578829096530954576421b84362c9e03a8158964b0bd4591c17f02a92c8612a8b08963f09542624b1d84aa130a58dc255098f0f4c2634b198376279258bc3d314952a06498870292cb2a0428f85f091e723cc4b24a538632294c2044b158d762b943814b1383762c12588c6fd15ca1ad2587c8c10ec12c3647982d09617021c19a83a29613061c17a4b0789ce0b42582c47b16070c642034b0195be0bba57fc42108092bf64668afb8832101257cc41d0e852ba61278ae895ef0f8c3a3469d919a06ec34e4af587c21d6e1ef875a95e706540ad4af184e20b42577c139004e081a576c2f5043a051c14b4aeb80ea0872543c1bb150d17b647985ec95d305fc17a4ae783762242572c1bb12610c5e18a831695c704cc28784db086d2b86021808e8d0710743414ad784e62b5a56fc24f04492b761908adb81ee100256cc24f05e52b5e0d9829095ab0fc409a843695a70d644d74a6789c60b4a200ca6708012b4654a8760959f0f7c566c32107f917c62f88518959709cc1f184d4959301d40a54757883a1d5a563c18715512b1627688e695870cd42034ac1883a2332483c421120d2afe0138029041602d41be4abd823e250214ac27305292aee1ec80b6957305fc1784ab7883a1cfa55ac41b0ec12ace0c680b695630c643044aaf8a3e1452556c4ff0a392aae07b8942937326e42474aa9887e115a360c8cd0d812a9e20f8506954b047c5414aa387be2a8622f8a5e953f047c169414f830e053a54ec45f125f09cc4974a9b830e115a057c01f015e082a540c51f15012a66256851c952f099c1154a9581ee27a2549c41b151928b607b8a2c952313a4169433186620e8a547c0f710ed2a3607b83fe951713441494a898d2603dc3a94a8781ee0a5a542c4cf091d2a0e0c38148835b06b4124820a9503269428d4a7f830e1ca253ec173033529ee4d2851c94d70ffc533c4d30525296e20f841b0db529361ef86029497061c22d4a4982fa04322a3c1690a8d01e606480789423031c50846538606194a2e1c16f0b8525be11c896e92670eb44994a0b894e299a4f0c039149126a60288a4c820f05ac08349938066282a4c2c0c1130924ae01b89a88cbb03044c9425d8192) (ReplayFast.packedGroup 6 0x21525f1c163046615025efc0690472151208ccbdf02322f86087885c97bf044c42e491b9236075208cc109021604625eec1d11236018a5edc0c712e90a9e153885c948701a45214bd988fe0edc2d08577067e003c43a4bd7847e017a5eac43311d5040e081884e9783215c5cec1e310b928ae43a8862943702040ad4a018f1a0bb43c8499d8e3619fc07b86c8910f28044434889933a22241c28866933b0e1c1c08864931b29c43b9494b8176252a423c04509da0c345e0484387022e72420c465145520f61f18a1a823304744ce81188157107c055483b8366088a41cc83b108220e4107883c908308441098842804b0b0c012422780e201bc4c6402580da01c45a0802504ce26d42858226907720ec4208215108d02be114822b015e258209bc43b026e10d25e9c1ff14162f4611480d1011d2f3e13c80f105252f3636883210d992f2e21988dc9793031c062880c978f0f141e6849c8c03180423b496780c2259c5c24bc5819a09620e9c23103a52f0e0f3878e97830e5419b4399873226aa5dfc0f70d992eee27786df01ee1a325dbc4ed17762edc3a04bbd81aa08aa5dbc4ed176d2eee1fd841f0ec217543b14bb9818e09aa5dbc9090e8d2986530864c976b06545a84b7d807e2df2533c17702e6299a56fc2d9118a0bbc0f68ade95fb093c57e4bb38a3e26d25d8c1fb05ad2ace1e68ab285630bb411982b0975f00ac011801f00322d222c6c58d12a12eb625381ff05aa0b4427380eb0c86128a231c215001e00142ba853d0a5627840e18463063a11da39ec4e10e79017e1db805e975712f41e68518975306c41024ba782c2016a5d2c423027116362c68258974708f42a04913860a0ebc19f413782f604da2c0c1a1041e1602189c3c306260d0a004c009001e244a25bc30d16a90ee61dc84b69743142c1124b9f86de10ea517c0c5145e25d249bc047126e073a5cec3a707a92e6e02381ce973323cc14c4b978a02132423c4b95878a0dda5c9c1ed13012e461ba843495fb118457e8478971f011c4e24b8d840207dc10d4a85806203840a080c3024a2a144ba4b8b82de10440824b89876a262a5c3c3a9082a262a5c2c3af060a0cf25c1c0e102be04925bfc0e50c85153e018854e92ff05bc4bf4b7d86020fec1924b7b81a60eec1c9808f00360dda50ac2b914292dd61e9845896df03144ba4b678cce27943304b4d85b60bba59cc4e317012cc606682f4962b126c1bc4b13832a045a588c12112912c3621089dc960b06cc4f24a0f908a11fc425499b8066283c4cd4afd96d206cc0f6822495f7271c0ff8b06938f129c4e34a1194c2106c31e457b833e15ec5374079806e01e24b7c16912dd27f604589a093c302fc4f045db894a176a495c0bd125524b6027892c8b830584082426b806a25d2000ca1111c61704006800113f9098e1358263016d2bde17e826b11e92b9e086828305312b2e06b893a9583145c125825305aa03ac09c42f384aa0bca1b4c36908692ace1238a08950b158429840ef9676232c077802c9503083c17749c580e6271237cc1310df126161218204807700ec4c24a5f84fe0a624efc1ef12812716186802c820b037c082495592aa1a624b8c31506ed1d6e1b5839c8eaf11ac3ad874a825b04b421b40ef8eae04bc077811102a9255636281ef0dc523ce14082830059233602289548ebf10f421a4757919610123aac15b02b2063409e474981160e7a39ec4e90555064e0c98ab28e5f05ec0bb81548a8f06942a346f987e210da379c13305a91bbe25388e68d9727bc0aa46a583da1a92360c13308751afe10a805c8d5f12b45b446a586b2123a34ec6b903761b8234dc6bd03761b9234bc12b05a51a564f287248bbb118452f446b87c22bda159c4af16f5094e58682d08437086c1298775056610743af42b384a6086c3af821b04a6270c3ba42538566094c10d846b050a13a44e68afd0de90ace479846b04360acc12985dd139a1bbc20c832f080a0b4c466872e8bbb1d5420e86ee88d7086c3b0846b09d2094c10d82b3080a10643b58505887e2d344a4446b84360acc3b58b7d0ec10ace12983e90a09086e10d84e904a62bec10d82b308d6177414282710d3a0a422eec46b05661aec129821b09d21cfa235c2b3043609fc37182850d810ace12985dd0566118410d828509d21a542358b130d36106420e86a48d2b0acc10d828504fe1abc34b841d0d291abe12985dd0566086c142827f0da61b2c35f45dd8bba086a159c2b308c2086c14286af0d3e1ac427e85dd15961ad22eec25309d214162ee81330876111c28246af8566094c230821b09d22c4a282c40702b20e544dd42b384a6086c13f84e90bfe17ec37986dd0bba04cc21d844716de26ea10dc50504361d2420e873d0d5e2b9415986f88a0b086c3a4841d08321cf428282530eae1a96599832f11f6101435288cd823e0f744674757883206ec2658a028e93141c10d469b9386233434d474396ee252239ec21b16ba1cf420e86970dae086c39e850516ba1d0c365c461083a2cc419783190d962a1423d474384361cf45ae86ce8e7b2ce410d8b5d0d7d1a5646686948d9f107452d86ce8d5b107420f873c8d53107420f86a8856727b415981ed02b601d44ef450596721d0c10d8b8108d711ac3a485050d591d262838ae70ead1d0e10d8b5d17021b4e36985068e7f))) (q (q (ReplayFast.packedGroup 6 0x75c4318005109e0374121885910be0a84083897e8253002442d8005109e05bc0eb8863082e0c2c06e8247030a155c074c0e310a200a4013806900d62164074886480132fcc003c005109e05bc0eb8863082e038c428830b0052009c003847f10da0024034806b10b2219412580e9878e126c105813506f90026002884f061605bc0eb8863082e03742ab4007800e00241a040e381d2038c4368b9d10ae0014427816700ce075c431830b01ba00740108173048e061409480b701b2219c1d4826b125904a6071886d000a213c0b3806703ae218c027830b074a0f1c1e6854b10ca21ac2d38305082e0cf2074c005109e2e7442b826b10b6217c0748bf3173a215c14f81d710c60014427801d004205cc1d283a9016e27ec41b85bf10a503a65f980e310da2e7442b8005109e059c0eb88630616037401480b50496217c42c82a1058e03a414f8129075e108c43284bb06f9038e5ce8857000a213c071885b17e609ac15340e385ce02d40eb8863173a215c002884f02ce03740b9824310b2217c0d282c70542038c11d886b0aea158445a812885cf075c4318b9d10ae11fc002884f05ce0a8e13582a285cf075c43183b7173a215c002884f02ce019c027830b0a92245c43a883700062492153c1d710c60edc002884f02ce0c2c0338b9d10ae11fc29642a383ae218c002884f01ba0074010817301720cfc05b8867077e0eec43585c310c90a7e002884f00ce059c06e830b125909ae150885e83bb0014427802102e607720ebc02903ae0d0a0eec0d910be257c150885683af0014427830b01ba0e941e483c3077a21ac432886702de01ac19f8557077a219c19f8005109e013c1d283c910d605bc18583c310ca01ac2a0852f082221a41a3886104d620da0e8c97500060742083c559046d03a62b18577034a0a840e84005800a041c436824710b60394428885f049621641638bf301d20c2c42e8837021e018c429852f05da1644173410783ae15d4002810710b6091442b824310b206945158005016a00a41a141d781ca2144002810710b6217c1218859058e091442b81a501d202d418580dd005215cc2b081f502521214243842306fa2192083c10710ae0394428800510be092442c82c703ae0bb442a41d797e616040ee410791d62fcc074805101ca2144033830b0a8a001405a802906862f6443140e981ca21440b4885e800b217c153885700a20394428806701ce0c2c06e802702d200140c28599124603a41d283cb079a0f1c2a5886310d621942d88425020e0c14163858506cd03a62cc8923000a0614072885102d20a9c42b80e901ce03740148027092e16bc14f88650b6e24ec47088590846075a14fc029000a16bc0c280e510a205a4153885701ce03a424b85990b26248c06e80270f42126449d88590a260b1c4b784eb02520a8c14f845d084d126602887a1090a144c27584990a8d16be002818501ca2144033830b02d20a9c42b80510052039c07484970a9616c42cc892301ba009c43585bd10ca109408382c710b224ec2428367060a16ba2dec8510b6e10dc1be45b780a2121424d85478a8e216224bc49710d60ed42d7cbed10c5125e3d08bed092d1666002853501ca21440b4806706160a9c42b8051030a0274010801d02e60e945f280b6892f218c1d78865097a111624b83b98a2613aa0c2c01d004205cc05c833f016e0f04433400581ca21440b482a710ae039c18580dd003a0084013817310da001405c833f016e219c1de83bf0776218c435886508fe1094222840f10d206142de85af077217142c2c485127621620c2c33f10ce0efc43583bb10ca10944918125030a04444294445941a1664222400590da03944288067061605a4153885700a223ac2a585b10a9216dc002886b0b0a11fc4318313069a21941a48867084a191c430458586160ee42428584800b23ac014898910c60a9c42b847f00a203944288067061605a42a285330b42001441b48eb876e0ecc5f3458581ca21440b482a710ae0144073830b004e24ec42c81a5058e16140fa848710ca290c014801d004205cc1d283ad06f20f5c433458580ce0c2c06e85850ae6248c2a18129076e0ecc211886311d6219249dc2d304150a9e153802703b521565f0885281c708fc20b847f01c5171e123893a8ab7030c4ba41738ab6219c19f8173075621ac5fb883682e7156c4338173067f031c41b4173906e05cc185cb9d10ae08f442f417382e6218c059833f0616218219fc03517e900164ba8005067d05ce2ad886702e6213c0ba885302fa114443541738ab6219c1d48b9d10ae05740b988530196171c20b886b02f6217c42889f3047a0a84033892c8b8f156c433817310a60ea40658001106d05ce2ad886707522e7442b817302ee20dc428886b10be031c20b85c68ab720dc42f855b109e05d4429817d10d6113c1aa88688ab72e7442b82a1047a156c5f88853018616fc4cb88548ab7156c48b8b9d10ae0a840ae8a3914de031442ac85503ca216a5facb9d10ae01440ae892500ce21440bc8bf497ef2e7442b815d02fa213c51c885e97eb040c42f4bf3818a20da5f8c17502e62fc442745998b32168a5f8c92110a12fbe063891c97db0f2c1a14beb874e0c0c1b24be990b607a442e41d7858e04a2071c1d70ab2038a5f3c8650626218a5f2c0b900c620da0eec85d03ba) (ReplayFast.packedGroup 6 0x10f42e645d993d6272c51a446389fe118a2e8ca3106321492231c01308c515865bb893c8a1f147c46845018952022c114449595fa130a17dc01305f5124e217851c88af12b459a43f187be28a218ac1ff160e0612187c013026628841ba8b42857b004c1f88b9100590ade249851a855319b457184950cb509f6275823f802625e202fc4bb0a2d016612786d680af129c287405583f6022c025830f062a2682025c0131679007e11f805e8027007c02a80130096099c00f84190c32107443185ef0bbe17d4322405580962854280401f803e015400981e900962c4c02b401f8842007a02bc059002607a402b80550552174202cc01303ca07a414d401380260d5400fc5fb14ad004e00986110096016402b801f06ae0c6415e81eb036609f443189d508fa18da13ec4f104fa219200fc419002618440258057057e07ac0d98a3d172e1912009c611002624242f940138c221884009804b0ac2115a009c04b00260adc2ec85f50c15004e02b8013003e073c0f546219432184602582c300ae07ac0d98b668bf70b0c02545d18c2217ec31e8a8f0ba118665088a608b93247c2978b6e867b0ea419e411785b22a04462404b80960aec08b4367895e109a08bc5c90cc2045c31e866706ce2cca306c0a9166908ee045823a8c0b09cc526411780960b0408b860507be13f44e685fb04e6199c4f386608c0b19342e4ca19022d06fe04a8974822f18144e686108097012c0df8117139a18c222bc9090c1906fe025863d022f108452b404b8c4206fc02585fb08ae015455c811688af015c02a82a90c220b6452f8618837f06fc20f804b10ea270c2f741bf883e1402025c05502361064283805500ae0aa4310866900aa045c08d841902fe115c326883f0886110407c86110b92012c17882f505be06fa41fc05900aa20fc20b884a8cd3295c20c866913d2193243ac9b704f921b620384e90531188e44d847f1139188631189090c410b5e10182d690d707fc16a486989d60b3c5d4486796820bea280c50110cb13d427b860490c7278c430c4e90809217e1ac88c0907720ec26045bb870616ea217c42f078a25c242ec8cb080d216e190838e87e30fc41f7802c90b300dc0a289f690af142c4f68aa70a2d21560c283c7138d1d163a2876708361d4a429c1ff128d21461e38b148c5301c4314484f818a013411a83b71249017e05d805e90770e04244483791de2d4c4e847a182ea04323adc51715661462194c3290eb51d26018855a8dc701a411785448daf147c17e46cb8bae1012354c319165d178627085148b8f12b414f45c5824216ba2e1c17b027516fe03a883a8b7b2b2411145b7878e0dda2d8c3590941071e0e381cb005916be16c82ca8b3308f411c889e8b2729fc349449992ae12622c2c15f150916060588b628aef0ebc519457587022faa2b9c3a91315040e06c81028ae30b040e44561856e2eca2acc40f1711155e0a08b828733034c1cc454b819e26aa2a4c0cf14b9075e21981d68a8f10cc470452d8496126c4de452588aa242c2144427884e1b5a24cc8d1043510c627484e1143a10c416944978586298a231c2b705f5111628f8af6884f273437141bf818a24920a4c0f7029100e60cf8051042a00e4032857508c614f42958525128a2f3c0df4411886a138428e43cb80ee08721dec45f0bc10ed60a0845685f70bec50e43438686107c20d86b086fb147c17c436786321752054c4ad097e02a21a1c6a90d5502a6054851c86830ea41ea417382e613945cf40018752000217dc51f05f60be45598516867f033c049430b81c2153a173c23d17dd0ac60218158854f268c5c242a383de2d1214fc4a5146d082601582050412092c534426b88e205ca124c2c10535091625381ff045108ee254822a846f130448a83810c11082e35e83d30d4d07761dd839306f5076e03983c5140d075e0bd8aba83a31b2c08b4185894e07fc251417386de263a050c0a1120a035c5c7839e82e31294254821a82db12a43a44119875605c42a04107828e0ac2081c24704dd03b6065899481d301144e2400980da0022071c393012500260438b3c800b2fa45ce885704622fcc41b80050012217a002c00502e60464086404f833e00cc5ed81c30ae214da00ec3a912b50026427816d0205001e06c85c6800b1e8401481d710c6038c42880eb01da00141d283b7076a0ebc436886b10ca10cc222837c800b007442b800710d6075c4318173000a0cfc5f9800910ce216c05a81dd048e090c225886d10b211fc11b8a3b020d0016002884f030a217c002884f003a215c027830b0542076c105886d01d21514299857703a220da105c01d10ae075c431830b08fe14b40eb8863003a082c42b41db803a215c0eb886303b601a442c824b10da082e23f864883b7007442b8005109e013c18585450aee076c436824b122221620edc1d710c60c2c23f81d4803b001c435801d04922164126886d00d20c2c122885b17e60014427804f10be05b42a585b1020e02d40b9844a820f038c42881d710c6108c21985c510c90076002884f000e21ac004830b01ba009c083801d030b05b442f4129878a2f2a083c00710d6038c428817300d621941e2843308950076496829d03b5002600e802102e602e419f80b7077e219a003cbc10012216c0eb8863025221b423f8107000a213c1518006820f)) (q (ReplayFast.packedGroup 6 0xdbc18a46878d0e22da4adc33308111a1e09b86870c03294c30049258a3e2382208c44706e610421e5c1bb079522de3ae850284db09b41328025016d0dc6237837090db13b44ab486588de22da0c7c3cd031d2156439892480ab01c402a47a1844e118a3aac15d08951bd60ff8bad0be117160ff86f50b8a006c4ed8b070ddb061442a8376832f07fc18a82d515f60f1c0cb469587be25ca343c50309ea13cc36a8687145a1d02249c49309390bfe0ca82fe8c83005c3aa45c58dea0114122457182f602da224c11d0f42046a195c72d00ee1aaa18bc3c1077e146a179c1d712c90b0639a876b06be1dd215fc70b08361c3215ec4bb097202da141c2830de10a6e55a874c85330dbc5cf843909ca144414f428388361bea140c2810df613e4380428189f613f43b1427f8d1a061c391424988361cc20b9c68508361a2209bcb5f0ae20ad44e28137057e0b0414d81b3136a09fa09bc571026e05cc160895a83930c5c1d041738582072416088fd02e507363b581c596221d820b9c249036604dc0e289c5057e07341408173050627943bd428393ca1a3c38086b905b20bca0b9c6ff02e609fa140c71313ca1c420e2c9c5057e09240d981c5039b1a5439141c58c8207144f2868c838b19044f287110dfe17143b541c18032023209bcb5f0ae209240d989c5026e0b0414c84e915fe070209bc571056a0cac09b82c1138a0afc14c829b0dda0a0c0d9844910da21940e6841905060a040e28b4f057a047c21e85af131e26364f28700865704dc160832a826f0b0452f813691b71d44447c73916e61d92436c70d0e121c445b9870a8cb71d844f4874c8c831c4c347876d0b8a1c0223ec88f0e7504de16088fd026d07060e0898d0cb507063ba87770ee607045a2427f88fa1c8a0e0c27f0ee904de16081370c822c344e281c9057e11240e089f7053606cc23e83210cb511f623e86fe8c8304dc15f82c10392271443688db13aa27dc4f981c113f611f419085d50e2617143b6447d8eea1c4452286b6839b1904335862f077a199209bc2c108fa0a6c14c81cd026d263e39a85cd0eed11f64e2886d05820afc0e48449131e0a6c0d9847d131b27944c6486d858221b24c7c7350e221a343b586b700ee263a4fdc6e70dfe1a7c37e8a250e0527de37887510d56291438548db8cfe1c6438e87070e3e236c39349f38cee1a4434782b30d19278e16c86a093ab1df439d87670d261dc446d8716838b21cc0e244498e461c9438c83bd0e3504b6224812c86e30dc425c849c9397144c5ca849c841308fc104802c938b0b0447e84f68ebb13d4279875c8907117c24149a386260e724adc87312b505ce2d78173118921b621082bf10da028c4d142b7856e0b420b9c1ed023e05ca4e1c1ed168926ee4dd89c8936f1c8c12a86b684ff1c440f786b68383070438441c585061d5413f8b4f0122028c09e41c18e321bac3538a450e71000e0e080030389256e4ad846f0413082445b498f8242052a433cbd1044904de2748283026d196e4f28a030ef117ae2f581ef0c3904de09b807306ea219a179c18705e509fe13f865b0412263a15fc51f057d26d644889e50ef126b657a83fe931f139c45b865a815702ac320841b0ca122de1b6898e911f0c843a94889959e1dda443c88f116e0a8445548859112221c442487d97de247405d887c934723f44d149ab913221e4109889e93472b9c08d4039833e00e40e949a181ae0f6a49fc75108361d9215fc2bf127e0a6a3afc3590ebd265e11d82cd146a05b40d38071008e0c34425804b0df22afa20eca190839265618c838e89ef286427b841d883a141a27bc507083213da4bfc07100da08a24bcc31913b50c4e18983568a4b10fc29244f7899613da330ca350cc205b242cc0c110b100060618000865721cc19542e780660b9a050c083014115ee028857a92e302c456042a7806a0a9a4b7c0c917c503b60b280ec8deb129c5e9458d818a1632336cb410cd91a9628086a513f91a0e20f86828ddb073414d44f78a06132427a84f708ee1bd20e8c2c3032a074220ec41f083a1bb24b6c62115fd258620f8af892bf10942c24945883e2ada37bc4f30ded21b61608944865721b414c83330656196a4adc29b039a199a4a2c421023a046c0ba819a8def13d427b86f6927702c459b492d8086056a492c19302b5245e04581589223029405a83da9217029c059819a920b01140ad48f389da0fa427542b985722992475c333080d1b664e686d891cb022c0ab48e1858626d246ecbab0a2d236e0908a1e8de7098413480b684c7029446d41978256098a0c7c197031e237431486f290af13fc42b48cb84ce1b5a44ec9dd080a0fb43aa489b8a322cfc28b4875887e1162433c65b16b9219608e811b031a043242ec2c310c520fe136883e8027004c42e4629802618a2431c01310cd1d6e009875a838f004c0e341db8026076a004c013001103a600980e89097004c5c740078026001a41fc01312d919b60098b4884c7004c131466980262b2a333c0131731064e009819281df004c07746618026271232dc01311e50f5e00983d68c9b004c59d46458026258231ec013141118de00989ac8c63004c47240b7802602da016c0130059188600988ca8c3324c4308c1b30c1708ec57489ea8bf708fc4e345d9863217622f9caeb02b517be07b88fe8bbf) (ReplayFast.packedGroup 6 0x114444a863710f2211401780d511420394454816b07a602fc4588235145e22ac1c388a51142069e10682150422226444f8047034d05ae07288a90146029405380d71156114444a863710f2035445083ab02d6083410a82111132227c29689bd1162121411a84bf126625ec2d9416b8146029405380d71156114444a863710f2252c42240e581ae22ac228889501aa228405180a5014e18dc43c884507560c141c180e50b7614fc29d85a10b522e1421f836281cb035c4558383014a083410a82111132227c4de848506ca18c42d640bf81aa228442280d711560eac053837f070e1904452889f061a0de424280bf0c62160a05fc211045e014c0f989f1033a22644258631017e05ac0b7889301ca222a320c37f070e214418688a48c6314cc4c140d781a621e442280d7130503660d3889e81af035c44a85bd0a6a15ac06b889501a621e406c88a10172220c0a3818b0bef0bb445145d792de228a2dec163114515862fb888289ef076c318816c853305640f68abc848b04cc43541c785b2175a0d6c29904350616386874715561b6a05aca890dc902be27b87270e060b6438a40ad8cc21c940578713015a1a3c05a874f030e04dc3708a0910ee0524380811f110102d63308725015a1a3c05a876d030a10645638762830b02d43b680af0e26061408f898c830b218416940b5816a1dec0c28737015a19843928b170d1d06161f48906815b02bc38981850cc21c943bd86b904aa1dcc09b86e10d3a02b40f68af0830b1dcc0d6818515621de20c2c185011606b4057871303fe219412280470cd906160e387790e6e06b418c8184838f1dec39b83d3035a0c6405785610e2506b63bd80af0e2606b439b85bd07a6071c3bc8561871e16e403a835f13ae1db20e3c1ad0b7a1cdc0c2c77b015e1c4c3358561030a071c4e9456186b216e20d6c1370dc202bc38989fd06b215843bc89f313f606b22b0c661026e1b843b980af0e261c944d781ed13da15822dec773166629c22b0c6190e0106b60d989310e0102ce0c98154815f198439281370dc202cc057870105b202c2059c6610e4a02bc38082d911ee1a3a057c1370dc202bc13a80b30e6e1984392877b0526282434781870c822dc43b680b588322772059c0af0d1e04dc3708275144e0cbc3a740af916604dc37086610e4a02bc3088938815f198439281370dc202bc058c56105e102be2de88b30ef21cdc09b86e10cc21c943bd80b105ba24e40d984ff058a19241e980b3014a02d4488860b0a1606b4057817f00ea116417a89b30762095c45d82bb03b222aa305c5190a2e10f4256845905da13120d6c1370dc2142c30540b38ef61cdc1e985bd11661de409b86e1016224e40d984ff0cd6237428580b3016e06b4305c15b02aa01d408f89b31282121c0f68900835b0e94330872505ba04dc3708939036616f427f88b3058a19240bf845905ea10f412782571176147415d8225078206b445540b38a1602045de8a1a816313fc05880b3097a1cbc28e45d7957227aa2dec6610e4a175c3478a2303da23dc16385bc8baf259427f851d087a1984392877b116604dc3708275058a24e414981b30c161cdc1e985cd08b210640bf815502b6175c03a8405071e0fec3a749658ef6259451188b3095a198439281370dc224e40d9860b166a1cda511c1370dc209d43478941023e04843b68a2705261d3c0a283e913b610ec5cf831906b20e3439b496583da259409b86e1144622cc253866116021c924b2c1ed095a1dec45984a7058e16f4480c8b3026e1b8449c81b30a02089439b824f16ad16f63308725116604dc370868f12722c240d9824f0b7919063308725030e2404197873707a619043b148b3826e1b843b9869d127115860bf85608cc324944594315862a2eb44b2408789520f5c0438660931b25243b148c982fe2dc2459c6b9116623243808ae50ee52326335846291732a2c24548b3826e1b82448c67b01ee1bc243dc43317290ae615c81d08bdb10642f64871847e1a62341c8c90a0505ce3418172909321c415088788493092439646f5819e2b82352c05300d60ebc2a246158462291a304c50b0745007e4518849116621ec00f88b8834f069c09b81ce832f147c0cb86f48bb71824448831903661a9225dc4bb06321bfc2ea8700897712ec33d86ff06de27f434f8a15131912ee09b84bb0d861bec1ee83e915261bc225dc70109760c642ea86fe89772e7c4e8817b023e0dbc2528615169623bc2ed80d3016e04dc25d86c3094207b410089410dcd274e4e984e7030919063208874892b12bc24a4a15837604dc36140bf817e1b8a44bc03512ea2ee406188968bd717ac33941b1835606c2508c41b087e17461f085d0941b1a4407b875094131d3c07b868e847f1aac07b8676838f11bc097823f038e02141224a0796b6101a501ca5b0da1219e21d844a836306c443349fb850a26fa395c41f0e5519060a089488593083c164436d83f62eba199c0850c81012604281cb06660122198c4a516162714252832d06da0e72043c0870661235e1b6802c8533129414c88d713f50a66099829886d30fa41b4427d8c4209f21b4c44706d1065e0cb885293f70dbc36049f78a3e099c17fc2c305fd27164e2804a861f04cc1878b5b13b527ce0ff82450112219433649d584e226fa4e2c2030cd926d6300841c916f)))) (q (q (q (ReplayFast.packedGroup 6 0x3841bf83931156010c046813f115a25f42a8853517722112021c883115a006c4228bb90a6215b45be8989114d002e1e28883001e224c07080bb10f222b400080a5114a002c0498091027e006c422897d06160ddc2a680950846261a005c883014a229401f83c5001e224c0708067017621e4000820d0016006c021837716aa211444c8423090a01342c2889503b608b40fc889f034207cc2c185330a4e2ee4180805d1155002e05288a5078a220c007889301c202ec43c88ad0002023c09f897d0a9a157c005837b0846049404a854f1089002e242813f112600040aa81db03f2227c00588a2814b10bc05d8879008a0c342028336801f02ec43c800101b222bc219817b001e04fc321813b002e00a4075808d137e151a007c0a5115622b405d887901b222bc1e284330c96229444183fb007e05ec0008073016e034444580df12fa15342a9857f0b3e16745c388a711b22f541bf8325001e04f42e18151028504f6242822d058a08040fa889e81a302ec43c80d9115e2dfc0a88895014a0342094c2bd0bf5036605280d71155029605d887900021fd41dd839301b222bc094813f011e29dc42280a50036031406183791142225425382f714f904a609e89dd017621e4456888302520e64452868707f61a12094c001017621e406c88af025222b209ec001017621e406c88af115a2dec094c151089e225206cc39300e610cc0bd887b03ba00a400d846f027a024415e89c6817702ec44a81b5115e084405d81a9112902ee4568883108a02ec4c180d9112605141858205001a069c45240d981b204a4457421183ae224a0dac44f1159036642280bb014b22b40528883108a00c44ba852f0b3e0d4445688a50ab201761a688a6808f0d14453400d836a228442282e3001a011c02e820d042203620dac1e5001b003402e8844801b091c4228883036a037c44580e1112605e400688ab018200dc03a8001135619144ba852f0a62167c29e89f911520f0c1e288a7115e0cf4228840f112a044445641b585c6220c01b807500ca00041a388ad06c60c34422804d01d2260c02e837f0a5e14c4106891901fa03ec1f983f7051a0e1c45389371132091c4d5828f037606d4121852104de0c1c19b8019130a1e841c8842b09a90e465da868c870f0d241714363910600dc45588a9070603a4422434786a60b8e45588a50cba2112157c1b713c90a1e44a8451115d091e42288990d7e2282102c883028a0384297855f024a05a445141a99106050445681a9108906be12388a102d6228a0d4c88308a622ac061830b114a0e442118584834f108c1c8416b819225a2093c0350ab5048e0b385550abe1504490812305c6228a074c98301762642073c6cf140503961e680b681b70d2445240d7889a22b2068c16b1159033e18286a512260d9411684b3090a2eac45840b9807622ba052c44d1155028e5dc838106060abc298409f86aa22b2017c11111150006000802e80771144455400181ae22ac04f88950b7a00044528845112e00d4298853d014600ec05240a3813e225405188930282220a051c001114a035c04f8845112e14bc2d480b9019e22ac05180eb0272190c1b140b9827e0004452809f112a16f406b88ab108a00d432e80a580b621e406885f711410006422809f112a035c45580a5111602e445680010692229a000c415000102e604f8895014a222c0b0804d019e035c45580b9068e229c1d480db01a222844a985330dc6227c0d780e500d6019c454889301d603a2072c8a3013e22541a388a701b6034445080d711560ea4026896f0a5e0392052c04d013e225406780d7115602e405180e7021a228c1438883023a00c41a38975114e14bc1d480db01a203a445088a900d625ba04fc127114a027c05380a50c7a2284051863710f2211406b88ab034e0dfc1c188a9061a21ec44981a9070e01720d4c0cf014a027c10682150422226444f81a9008e19341024127814e0294051863710f2211406b88ab024e224c32e8387828a220a093c0a3014a029c31b887901ae22ac1c3809f0c7a2284422812712950d8e2118362824f033c27384e309d202943fa820d0422049a1b1c6471151049e434889e81cb254c42240cf81ca22b40938879019e0d8c44a4127896a2294093809f014e00bc05283b9112a18f4450884501ae22ac4c1894b0a5e14e41068215042216a42ca8899113e24d44de88b1090a126c2ba88a8896b049c04f80a7005e02941dc88950c7a228442281a7834e252a093c09f014e00bc05283b9112a18f4450884501ae22ac1bf8383070e22a445284b7090a049c45883ad046a12fc4c1852f0b6a12d2093c37f005e035c4558383115210bc3fa812687730394456836381ae05ae22988aa8287114c44a40e581ca0d3c453802f01b617b2093c6270771036e43c884501ae05fc31880db0a7e158c2b4824f130614bc03280d711560ea402980b911d2108c2b08383115210cc449814302be062c0938b4d0a810396017834f01ca0d4c45240e5819e225406888a1108a035c45588a70752014c05c80a7014a00d44ba852f0a7214cc2d4859501ca12fc45884bd114612140b18bdf0aea227c24d88a881cb035c45580cf112a034445083a900a602e442188a903ae224c03385d6805f035c45588af089a22b401780bf869e229a017c0a3014a029c06b88ab115e) (ReplayFast.packedGroup 6 0x1962fe806700ca12344e0814d0c7d04ee27283ed07d20fac09d86ed066600b206bc0d713b504f64a6822a827700ac2538471027504160388104827707f40824123805a19345d841118c7a055a084c07311ad041624f85b70945040e1b6821a81cb05dc07240ff80a22e8a07dc137017d03ae22c845502fe10640ad840900ea2652074c93d0282250a071c22f034207c206dc4af0c06175448a84c107be0f8c32940d985de24e412781b31726089206bc3e91442273c09980d3061a2d5443588fa81a727640d640d182c605aa067c0c113f1032e06980e2818f1bdc14040bf8db21b9205dc4e1092502e626f89ca815700cc2e48614814b270c16840a3960a27ca04fc1bb165102662c982f50e51025e34f89e30d45025622383c71391024e1b386e4808f011c34f40918b7e052a047c32b00ee2efa02ec8910d85011e50a86fe807707dc043402f89761bf2010c1891662116a00bc08b05321402007c0c513e200cc4a7400d92c224fa005ca0f1099000600080db1106003445683fb108a002c45480010062028c1a688aa801b0d3c000c845110600c4000800b1152259c4534001801e22540178175114e00040068017115a103c457819b004222ac46f89dd0156118c007889502ea002c31989ef087500864538017115a00bc0078895108a220c01881750816104c00588a9060a014c03580c712ea106c29785310b3e24644898021021a0374290803b01fd00864538017115a00bc0078895001a21144418031018e25d429785310a7a16a420788af00ba2294000817503361fd4084802110f2152c1cd88e68043003c44a802f02ea229c00588a9110621641c18893174a15da00bc00f112a0444017400d801e225401781110042005c00684488043229c0078895005e05d4005800d0c6604344f78405004200a406e8667087622b420788af0816104c42288830062002c454830500a6003c44a806b008d003639e88a7115a103c4578845110600c409f8001011e21e400680e9077e0dfc1ed408f880a23f40078895114e22b420788af0816104c42288830062002c454830500a601ac0a8889308760384023c8df1156039c06389750a5e167c2908913007711a413b84d4805f222c453800b1152220c4228031005e011c5c2402f908a00bc44588a7082e105445788ad001e22540bb88830062002c45488a7060a0ebc1aa88ab018e25d429785390b3e16a42ca89130aee0d9401d83d480bb003c44a8177001622a41d78bb9018e14bc29c89a70b5216542ba8647108600ee257842316c222c2017c8831116037c00588a9114e0ebc000837f005e22ac01d88a500ba22bc1df83da808f168c2d388e30a7206fc082403b86a6046a017c37f001622a4007889507060e0443c88a5008a152c2a4813f112600bc0638844805f220c00588a9114e0ebc029806b108a00c44ba81230a5d003e007803b001e059400588a91106011c452803f011e00bc1a58845114e030c4ba85330d4900be01788ac811f023c007834d114e103c04f408f812e21144418047114a00fc00588a9001e0ec44ba852f0b3e262c453834b0369011e0078883011e222c02385c111c614d43a48844808f105c023408f801622a400783b102ca01ac44188450062030c047889302f224740378001045a02dc1e088b10482228a047c8451106002c454895f001d00be227800f801622a401783af074e229c455800f068a2292007c8af001e002c454802f074e22ac1d988b1115a220c42280310ab614d42b585310ada14bc2bf8099074a00041fd8303064a0dfc1c2835d06b621e42c2806d112605ec31480b7000e227c0d788a1027e27c45708898805f024445888a302c6003c45688af001622a403588830002211401880c30ab6023c29885350466166429e856b114218a4017817b10f2114c449821f1156050418588cd114900be0b18883028e00bc495816b0316083445082eb0205023e026808e8123228c1208163001622a40358883108a01340188926811f24342ad408d809a030c4868126808709744b78588801f003c457402f9106051c006400f86a60d54452800b11520d3c4538305075e22ac0658381108a2ee44d3852f0a7214cc2cf85a90b2a191c1b28341084612bc45885130a220f343aa80ce8017002c43c802f112a220c0a380430019002e00788a7069e002a007c02f112a02341c988ab06fe220c00788a5011e224c03380e102be05040488093000208b445182410b3208cc45888a10936087c0e08206812700bc047815481230ea41808053019600fc2a085450af215342cb85a101f60c9c157801c811f075c0468393115600bc143408d811a00bc44a8883011e229c46c86350846224c2c28844811f211402188ab001e2294046843d005e22544418359177214bc2cf855f0ae6075c44980e102be050445f8124811b00bc44a8043017100be0058355001622ac05f800b005e0ea4005808d001e22944228bb90a5e155429980c7009a000452a88af03ae076c449822d00ce059c2a2408d9106037c017405d94aa105c2ae85a71315010e1aa800a801f0d4c005c00b115e02ec43c800101ae22ac1dd839307b5002e441800f1126038405d8879115a00043fa800b07260e541cb88ab114a010c0458845018e153c0a0889503b6239c1314043817621e40058395114a0004441800f1126)) (q (ReplayFast.packedGroup 6 0x18413981390286046c05687470ea21d344f281bd01b5023e3a981390286046c3be80cf00c202b4139860307be1d9a030c1390286108c067806109fe1bc401780ad08ca13fc37d83df09e2023c59c89730dcd050e03084ff02861bc437586ff09fe2b3c37d41438286033c139813900c206441ef8273015a13fc2788199035222241ef827308462dcc32f871107fa23fc5b884d5151a0c8c18d80f308d21a340b3892303a2155c2d787228353279c39a4199967206642f7868083332dcc54a868c83231d343968061015a033c3a983d308be18ec27884c1096612c44f38b710b9a11e42ea84c707ce0f942218041036e03240bd4157803e298a0a1c13900c21d1c0ab87670e6213842e6875f0b7104e603087570272050c3a383fd02af1cc41908760828704e43ab806109fe050c37886eb07fa0c8437f414389e202b406787571542036409c8061087e263a09cc0cf015a13fc09c819102861d5c49786fa828702b409c8191019e018427f81570de21bf421f8143135a09d437386f1112205c42e84143815a04e40c887570285064622f84650ee9055e067875704e6050e27884d482731d5c06780ad09fe13c409c86f104e6279c3a641398eae033c05684ff09e204e437d8aa10ec104e606c84a51421033e05681370db61b4405f86df16e61b3406786990566109c252811b14221b7208dc4df09c20a7c28989d081cb10fc50283b511fd033e05681370db61b7c5b986cd09fe1b0c27880e509521254067842681cb1b1413d83df13cd02e63b28a0d13d100be0178702811f1bec2f7867a80c3023c0138061068602b43a2829b026e039c27f828304e602e40d7874713ca06cc0de80db001a129c0678adf057d033e27189be8173009c14d80ad0baa009c14d813701ce13fc1418273015a13c41fa89e6811f0184492834280c3009c14d81370286039a013c4ff083900963958248803f21740d68b41003e02b428f819508c6002c0bf813709c60b4416982c3037e23840f689ef05e60c5c223833f0a362724256811b08320d4c012873b017e2a24442402596e2258c39c401f83320654533800b0a3e007c27182d105a6160409c802711c2081a00fcb410a3e287428b897101c9002e16181ad0332064400584ad057a19d459a862e8017002c2f38191003e1044136837c803f064428f80b88017179c0ee81ad032a04dc0568199032205fc28f84a7067e0be428b851b004a07940f08265107e1384271815703b60f24000800b003e0e9406c8623006608f40f8804700c206a4150853105ca14f40fa82d313de2bfc4248887111a21fc04780ce83eb1c440dd86c483e3082c43a86b083bb147c18b89a083af14641e685168173145c28d863906e202e20e4c8f506fa218c531826509c6299c57782d083830c440e441bf858606fc5338a62837f0b0c41f837c836b13e434a41af835a1c6a068c163046603442b5809c835b140c3ae81ad0a0613d409b84f30da906b6283850309e613d426684c90526106423b831907f610243a040ff823e2c9a032c06501fd010e0328042811b019404641a980ca21f20d3c06511e1066e032884e832f019417340ed80ca03b208cc0650231063e0328bee831701942bd417b80ca15e20bac065123905ae032899a82cf0194294409d80ca02720b2c0650a85057e032854080230194008414580ca149a092c0651251042e032890e81c31d843b386b114a205fc12a809f037617cc34440d981b21dc44e6875881b303640b585070c021ab206cc16502be0364070876f02161c3c09284e302ea0b42092c2670a3e226c36b405980b21312085c15f01c21dbc13a865912720a4c01e84630dfa1dac0bc80ac81c31964253876b01c21c3c085873307a624e40d98a9700ea216c562874a8217147c436874b04ea24e451381b3002e1a2a070c145062903660b2815f02ce05ec0d9818b0e1e09d4149871f02f606cc0c5870f032e129c11580d901161a2c07b832f0e9503660bd81b3094e1c7c3b5818b0e1e063c0f68197045607e40db81bd0e66036456f894105ba1bf407081250d1603dc3a582bb0842047408d890b021618da092c06500ea195409f81250ac6149c1e9831d071d065e1278b090d16005c2638732831f129c4ac8229049e131c584873301161a2a0c5c76b015a27cc39985d5077a0c64599874a82f724e40c581ff0e1d059e0b2817b02cd062e49c89310e1e27b437e416782ce1daa0bdc76f02f605d60f6817482f71dac0d9876f08c202b42ea84af098620ec12789770e6505e62ea84af0b96180c26083f90ca505960af81650d6a050c3b5416582be05942fa816a82eb2d14056416b92121da20b3c9e50159059648486b282bf04dc36986dc82af111c31e4151877e15c20a3c12b02a9051628f819703fe17c457d808105aa05ec15e4143963202b2035c9d5144d01a651384d31519019e54c84c480cb019428184f30c910196032862500ce26c42e9406780d2195c03389490c9d01a60348613028a28fc30d40698286051c2f4806b00d2054433889af0cc50546315861b04e6091433186570c9213ec4f385d507ba0f8418c84070c7d051e5728662828b18ac0a1406580ca195c09b848d0b4a2b1431f4143826e17f2032c1370bfa0194315861a80cb147c09b843100ca174c09986c11672273c09682d50a2e18a40c7849b0889) (ReplayFast.packedGroup 6 0x96c10681ad0eee03140ce8ae517b900763c0801d007e04543c7401d803a00e43c984ed0f360fec021c1ad0ea500fe00e878509da00fc3ca834f0e8a1e6a01fc01d000a1e6401a878900a201941d480430f21007601c879300ca00d43c48051000a1e6406680230a1213b428684ef003a1e5c1ce83a707021e0401f87850f220bf450080d1035e03dc363403f80721e4c3c0803f000a1e6400e879707020c0c01a878900a21e3c0f38115021e1e1c3cd8783033e0fec06f81a680db06b45e6401d80722f0c0368023006a07ac3c48065000a1e6425f879f134a1e2c0d2879304620144066801d069e045408987950f021e143c183a90602037c09c401d803a00142868039134500760028039062601940028799097e1e7c4d2878b17861e1c1078023006a07ac286822500721e4c3c4805108320d3c3ca820b1206007201ccbc3006a008c1a4803902121e541a9879b03d613b42868079108e269441c822b068501e615d879b00f22edc3c040798f36136c20a840f0f061e744f7817d079a219a01cc03506921e543c48787033e01940e980390afa1dfc2d3807880cb008c3da8005101a1e3401a87f31792018c29784ed09de026c0d680c9016a017407e8685100a0b0c4ce83d111ee0b8403240fd89de13b400280230f1a00d43f98bc90196203c402811305861f0c4ce8a4f05dd03762768bbb0e9903260028023101a1e3401a87f31792008c402813f0062018c298891901921f0c52780df01fa032c40781150faa0bbc5d340cb88362eda064c0230226043c40784530fa9030e276841c8137008c15d8804803b0c643cc80cd06720ea400e83570b42044c08a86e30f0605843c24035800a00d40f18818806b078c0ef8023000a00d45e484d70a12026c46188050fd21ffc061800f103e12141268baa813706b404d405b89de016a04dc0ad0fd2008c40281d909de026c06580c904aa016e02d87228197008c28482f88193008c40284bf103e02b43f489510a6e163c298853d09da03245e280dd0d6e1aac06587a5077a2782065c023100a135c26e8509055a20440eb851905da05f406540dd8fd200cc011880509ae1424286822b044a269440b83a7031e057440881d705da032e31b87d68193008c40282331021026e4a885390b2a00cc27684ef017e1d4c3bb81bb145e026c1de83d4818b1ddc276850d09de2e6c5368813074611f2061c03309de12fc05f8235145e02360dd81ad0eed01e642389130f2d014e1fd8942806b078c3c7400589ae142428c803506a201b41e7834d06aa06440618079000a014c06289750a5e14c429b85330b5214f42c7808d018a0dfc011850905fa0efc4f080cb046603243ed87a307261f742bb86a508461d52065c37f09ae142441088230f4e0c041c98825075e15dc1b28423090a24ec46e40c989da13bc176858b133e06bc09f841f04fe016e0dd86c880a7008c1bf8355069a00d403687930f0a1e443ca878701922804119816302ce014c180877f07261e5c1d786a50086059408585a10b3616ac489832705660d92002c035069a0d54061805b000902363f787eb0fa2058c12e819b098101e63f8879b105220b43f080c50466058c4ba81750a6e0edc1d7858f106a20bc53a89a51005016e02d87f10f3620a43f0823305da041c53c858d01961eaa02dc0230a120bf403684ed00f2016c3c9878507f628040d740798046142417e84ed0fda1fac3e883fb05da06ba02dc0c5176e008c28482fd00f21f643ed841506021f5c3e081e302fa016c3e94079818a25d429b858f0a6214f4276807901ba0fec04681af05da208a06ec8210f52267c2c580cb827e083453b408d976e105406284ed06020fec0d782ed0f8e20440be81e30fee016e055816b053a0374086400580da1ec43dc87bb0f6e1ebc3c0823302c60bb4046858d00b60ebc1068215027e1ef406580048187008c1aa834d006a2024405878d101e1f5440387e70602030c09381630a5e167c48f880503c61fcc0cf886f00ca0cec5db87b480db01b43c980410f0d06460bf843d079e11620b3c4ed0046143403a821513c208ac29f853313060d0c3cd403583ce00d41a88812823b08c448d8b6e806b1e3c01a81df00020d340118805018a207c5eb8814806b008c0ef834d09ae1374402878f00022054062803506022dbc1aa852f0a62206c2cf8559103a0aac408811d134a1ffc4b589a90542037452487c4823b206c3c78023100a031426d8817054e10543e2811d13de10ec46f413982c205ea036c03500661fb2011c50d0272008c0f2897e804707a409c80710a1a136403984a309ba2d1c0368015004613bc0e787ff0f4a1fa42f582131212178a0a1c945053504e60f281e103d204e408e834f06aa1f5c000878f0fd2204440a881902c60ea40cb413989ae14243ad412989b214345e3411b949e1eda084c7890f2a11fc3cf40b9817206b43a840b9826e109c0d680b881b70a2416b40cf8106129408483d9073d021643581ff094e021411481cb10a609a403780ce810b01b4040808510d6033e097812b0251023e0eb86f2802311a42338a590021018600f8496804f009c06781390286046c03080db011e1dd43b086050159023e06d808f00c204e40a1811b019e02b4278816715461d920b3c0ad08be09cc2788aa105660f7c3588a270bb61a2206dc08f019e))) (q (q (ReplayFast.packedGroup 6 0xb6437f877709fe1be409b86df0cca00841f489c901be1cd400b8ac306d600d4016402181021c440838723016e0b6437f877709fe0b743b081370dbe1d340a189390366005c010873511920312084c77702121cd421e80df02861732084c10101021c4409b808d0dbd040604080ab0e2102de09b86df01021c44083810081031994066813317020b542748b8d139e04b422380b70102275a083c9f701561c44099819502a903fe39a84230eea0b0446780ff07150406058872281570ae435b813f0e46040415a86df04ea24e405582c905dd040639186ff026e1b7c08b893881fb1c8c255803881db1a3420c8665058a0dfc4ee84050812227409d831900ea0b041c640e38eee1cd40e680df81be0d644e489dd087a10642e640df92f216e2055c72305b21bfc27f868d0d6e02ac3bb40dd8d6e009c3bb866501ba1a3406f8723015729440bf87770d6e1c8c06687110156055423680d881bf0b0c17d40dd8e9a04dc36f80d181ee196a066c04f0435032e002801f0bc9032609b86df0f421bfc28f804d0d1a03244368a8f0e99032628f804d0cca0b0c0df8003018f0da40e440c5826e1b7c4a180f901e60f7c39182750cbe031435b89eb02aa1cd408f85cd01620a441fe894108820b6c0d0831b02f5031639180ab82aa083409b82c50dbe199408f813113be25043ba81ed01361cd45bc826b0411013e04286b7009e1c8c05580d90eee04cc59240ab810a1adc02787230ec21ddc21f88f914e62942027c777009e02ac06c404f8a3e013c39a830f0552030e0a185de8157147c3b080ab09c6009c16989c1023e20f415b40ab8a3e013c00586d70cca075c0a3883e81370f4c24289391282250c49e803d0472182c285856f03da084c58f838b095a16c204bc33501dd023649c81b3002d01e60d6871c800300040e04065800209f2031c0010361015e000805680b7000437740518002143a027c00112ad01360008498807f000418840398002239a01ac001035500ce00084ea806319e43628b110db5006600c801b08e5008e29e8164803b1aa44f3400f85a20b54138811f01220a42002c00111a1000e01388628003008c002803500ca00740268bc900720004031852f0aaa000c0bf8115021e003c1288033009e00c43e4803f0f9900c60118bc900622e2c22687be806300c43fe404f90621f2c41983ab02de057a019c005006a00740008003022a043c0328039001e095415d80231792030c0bb80330252112c02787fb0f96293c414404f89da05fc01183430506285c15f8a0b010a214c45b86f48067001401a801d0072000415d8003021e00cc0328115018613b4277804f097e1fe441887c9176e050c00680e70506103415285dc809f001401a8065003a00e400082bb0586008c0018115021e003c0618255006605fc26b84dd0a12143406381e7009e0f3425e82530496089404b82f0809f13b427788350f9e2edc0a1800d01ce0a0c20685dc8067008c5e487b302361eb2018ca4f05e1003e0028001058613b40d78003022a00740118bc900c614dc2c78065006a003c019825904621ecc06587fa801f13bc0d6872316d61b22001c01d004600145e480630a6e163c00082c30576019401a800f000600c4019825904621eca019c1ad00b5000e011803500a2003c002801d1792018c298852b0072019412a807900061fe405588771325000e0328039000a00740118bc900c60134297825100060f440c0815e8007008c01a8051000a000415d8065007200745e480630a6214ac00780790066000c4da80ad0fa6013c055400384aa000c0e181a3052501e63e882ed0fd501460f38000806313bc06186c9052a1ba2007c00103ce001400e80231792018c29785a900020b0c15d803900ca00d402880c3015a003c3e987d1015600c44db804f800a00e403284fb006a1f4c11884bf003a008c5e480630a5e167c000804d08be1754240831906720ea42b9835702be044c08087c0806312fc3f187d1004614341068225009e07b44d2845f09161f742ba8476801f030c05684bf00462f24031852f0b5213b428684ef001e267406e825505da21c411284d70a1220ac12589a51756209424285750ba9003e25f80231792018c297813f02aa29e400787f70fd620ac11889a5104a0e9c09289ef0f8d003e3fb80230a1a0894056857f009a08c407688010fd602ac27680310a1a003c10780e3009e1aac1a1820b04f617440bc4051803a001400082c300ca1f7c0d68051027e29e4413405189da13bc4ce82ed104d000601c8023000a0074032803503d6008c5e4850900c60be429b858f0366008c5e4805109de0004118825900f2023448486c8811b1a0c5b6872280f302b4303872080a314bc48f81b304a2000402880ad14320752028c90909ae137427789e50dbe0aac49886fe807f046417840398046001400e8bc900ca00d401c80510462018c29b858f04b60834277803e80a3008c5e487d300a200c43d9405192ea14dc2c7825d0fed00e60bf8023000a00745e48065006a00e4028807912ea28bc29b82330b1e0bc412f4079806200cc3d8405189de0834028803f835a1ddc34d803e80a313bc05f808d0fc900e60f38038807f13bc05f8777007e0144572811c80a300c4520403f93ca1dda01cc4ef017e008c002801d1792019401a81eb000208c403185370b1e) (ReplayFast.packedGroup 6 0x4b405f80050a3e04840b780ab00ae109c0ba81cb009d05d6055843d0b9a10643658403096e077a0b7c12d017e009c0b78457155d05be05f843d03a5048601b80c7000a044c090851f025a015c2138a1f028d00de02880c7022a00dc21e8a9b065e039a01bc037017e00c40f0835902ea07242134031800a00c201bc37f00a2001408980bf018e047c106816f022a2a0c0c3814b006e06ac584803505ba095c29183d108b211040a340d9886e03620f0c43901b1077e21d80d882eb0dbc06c415186e6036209ac37501b104ce22380d881cb10cc06c40bb826a0362044c13301b101be1f780d8807701bc01d408180de0542036c4e50175001603680e5065e01440ef80c7021a001408a84a902ea051c07383df14962a6c1fe83cf087a0c641948ad50c1201d404480810295077e03689d901cb03640ef810d00da051c073843f01ca031c22a83cf10be05b20efc32f00d9077621e811503b7061c5ba406d817e04b403681d9839e0032036c0a300da12b40eac12d166a02fa051c0ad13e62c14010406d815a271c01084e50146175418c840700d9066e0cd80bf03aa0364586814701ce0434476831911de20dc1e784e50b8e13020eac0ad00420cbc0cd84a50baa0c6408683e1028e039c292419b817e00340cd84af0159066e106819b001a2da401041d381ce17320e8c8c7022d073e01080ad095e08da007c28d02f6061c17a824f001e07b40ff800d039b2d1405641cb86b207262e580ac8387070c09341c590ee04e20e1c11b03832a9444041bf822e061c08141bd84ea09cc07641b7825a06ec09841b193ca00820d6c1af11ee02e20d5c2f1022906a64f280ac834f2db4010c1ad004100c60d68030805f06b401741a5835a07d20d1c1ad050503860d680e080bb06b402e4047835a011a049c1ad012502660d68098833f06b4438419d835a224205ac1ad016902b60d680ac830b06b40c2419b835a25520ccc1ad0d35065e0d6823e832306b4544418f835a11f20bec1ad041505ee0d6899c82f306b42354175835a17fa0b7c1ad0bf105ae0d6860e82cf06b42e74165835a19420b0c1ad0e8d057e0d6876682bb06b437d4159835a1c320a3c1ad0db5050e0d68706827b06b4394413b835a1cb209cc1ad0dd504c60d686a6825b06b43664129835a1cc2093c1ad0e3104960d6873a823b06b4316411b835a1a0208cc1ad0d25045e0d68676822b06b43644113835a1b12087c1ad0d8504360d686d0821706b43744109835a1bc2083c1ad0d5504160d686bc820706b43514101835a1c2207fc1ad0d4103f60d6871681db06b437340e3835a1c2a06fc1ad0c3903760d6861681af06b434f40d3835a1c12068c1ad0cfd03360d6867c819706b435840c9835a1a62063c1ad0cf103160d68688818706b433d40b9835a1a1204ac1ad0c7500360d68137084e008400681bb01861aea006c1ad012a1c9c00686730172030c0628715058606fc0638156818b04dc49c8426818706b404a89250e4d02560d680c50186003434880b90eca025414282d103f61df40c384ff0ce60cbc39c83d310ea0364479801912d903160d6877d001a1a4459086ba818706b409b8427001a1a4438180c3151e1d42061c1ad0e0606b409b84270eca1df400686910cde0084058c4fd030e09cc49888f7052606dc0de82e105be03c417a825701360f8c43a88c109aa0f44184817a815f06b413980ae812b06b438a800d0d2202e43b28b11013500360d680950d7604dc213800d0e2a09d4057c2910376008204ac1ad026e109c006871504ea0a4404a81b30ea2005c4478020812b06b43b2877d05721c9c09b8427001a1c5413a80b1052202bc0d984ff002e1ce41e980eb087a10fc28e80d9012a26ea006c0c3026605540d6877d02fe035c069800d16e21ce2061c1ad004206b43be80c3009a1ce41e980d9018a1d9421f80ea818b06b4061804d11b5030e0d680d904361df409b84270a3e1c9c06287030c321ce4061811f02b2055403a817f136610945ba40c5835a28fc06c8881023e030e4a48764816306b40588714816f1be406c40ab87d20362019c2850065025e1f483eb09ca129c082813a80d3276c06c405b865a025a01dc12b025e022c25482cd027a00ea027c43501b100d61288b4c8043016c39a8069006a04fc01080d90ec20f8c21f88d50eea013c38880ab01da141201ac77700b61cd41e9803504fe01a43b0887501372c3406c4069826e1b7c3a6806915a21a32034c05b004203640348711009e0312034c03500b61cd43a681370dbe1c8c01080d90eee0f841e9802701fe026c08f815502b205fc03a8b7100a60e3a02dc05b065e050c010868d026e1b7c034874c80b700d409b86df0e46199402d80b7009e033430c86ff020627b44408b8d025604bc04340b7826e1b7c346832f016d016e06c871100b60714346405b8e2204dc36f808d018500d602d803501870cbc06e405b806a0bac07e82b90d1a016c38880e30185016e01a80c900c1007e00f88ca806b147c06581370dbe1c4413a805b0042014434680e30069016e06c851f000a016c062c2c1161d030e15c868d018612e433280c5037e1c42062c1370dbe2aac3a640c381860ae434640c380c21c4439a80e30eee009c0618aae816f03443a64081823e048a01aca270e990086080810901021c440838723016e)) (q (ReplayFast.packedGroup 6 0x52a000c137000a04e400081270252046c08e81250162008200cc00d13da07b400c81cd02490066000800d13da07b4440811f00da0a1427f804f035626e401980bb08ba101c42b803f003200b2027c001026e003402789ed03da018c0e680b480c727b40f68881023e000409b8005004e070c14980631172134420084ad091e0e141c0851d029a00da027c001026e0014006807100de013c1ac8081000204dc0e480b4809f000409b8005010602d4007819d07a600dc027800504e60f74042c6030159020e09b8005010301fc4f4887702b901fe43b810880e304dc0028001001a01c41af805b038601ba038c001026e0014595806f00e212b424488d3099e07b45964071800201c421e80270a3901c60ee8999035e076c05c406f80b60712005c06f00e2002c465407180e2040407e814302b20f4c21f894910ea076c08f817f02aa033203bc3bd015901c6010806f020202b403880e300e702ac58185d480e32dcc0ac406f894e001c09b89fb000a00845b581b314161714127812100de21dc263813880df131c02d406d836601960d880ac80c702e454181ae80bf0a3443b8b2102f5016e09d80f7023500b64bf8063005901360108b6d0209012e06482c50335012608680e7159a0082022c031022900ee08b8add020d00de21e817308a900ae061805d00ee053a00dc43f03b5005606680f701c5004e00381370002086c00d80150056022401b81550026009c01d8133032500ee2858491039500ae000803b0436006c01c802b008a05fc554841912b50116285801502aa056c08f812b008a01fc47c8407057a10f42f0402b800200ec0048039005605fc3a1402b955221d43a283d30049006e01588730512006a015c00104362d1c00d802b1389006e000803b026e02b4004801b00420124310805b0096279458d81b680971cfc05f4049826e000401080ad08be00240248199031e11ea024c03b015a0024010801b1632045458d812c807700240304039809201e2014c1370229007654e80ac8037000400381710262086c010817d0a16041400d8107004e0c8402f801d09721454065834316b204ca00eca1310a9006e000800702e204c410d817d006e03ac21f80ca8013013428580078002086c00380890012054400980730165004e5c682d48013022454881de800f00040098179000e086c00e83590052139c144849d094612b40f68071059e00e401d801b009600245ad83a0805300e401482d280b7040c58c81148053047c4a48079000204dc024401d803a004c0bc842d023e0b5200dc4ad003600a4000821b040601c40f6801302f202b400380210076033c15e869704e2279c27d804713c90076009800102f210a421e842d023e00745c680710436016c273849d097202ca02dc01302f22a7c216405581a602fc0cc8930809303840a3403b815a04dc01081d5153a035c02380d3117a042a00ec013004e29ea009c001000e02b4009803b01ae09cc27d8021003a175201dc1a7002500de43980890156077c06d8a07026a03ba009c137028e004c16984e915fd004e08f89490111001e00089ed171a089c003821b0406220409784ff050a0194044869700262ab401b833100da23aa009c4b9057a01fc42a40079102047c0448001000e2ab409b821b002612b40ea81a71292032a009c227050a1a5c15e89ed09362e3404183d7073d001e00088810112047c21e8137140a041c0d3810c8003021400084ff050a220408f808913da07b40038081095a2ab421e808b03f6089c01d801b007e004a01dc001044e27b40fd804b0002220400389ed03da02042568aad0112021408f843d0092022a003c00113da07ec0fb8881025e0a1434b8227010d00065a0800703da07dc000821f0076016c0378054811728144dc813a80df021409b8005004202dc04481330221016e00381ed03ee000410f803b010a04dc00284e305a603640444055811e147201dcb4100420214197802700761abc28e403b82b6035427b4001800e048c11d806f03ee2d040428485000200ec27b8177014e22d201dc03b132d000611d808b095207ec5a088e5125a0b3c02580550002009c02d8406807707dc5a0803b05a6138c28e818d0cd101be25481fb03ee2d0404482d311ca0ac414580a109ee01ba091c00703da021409b80050042036404482d309d2078a06cc02103da02de23089af06be04e45b28128811f00840428461154e001a040c02116d20212003c02105aa0b44095808909c6001c0408ba1036606a2040c51903ae22d2003c2d109c60b540958b41000e142c047400785a2138c16a808902562d04010808504c21bcc13480810a3a0f1c00380ad02da074c24a81248103047c21e8081078a05b405681d311f204a2042c085001901be05b80d900de048a0f1cad303bd07764fa804283a70d7c42084af0295072e04481e083570f7446780aa82eb009c28b407781ae01dc09c416f90ee034a0a5c8c102bd048612782670131024e0558404806f0efc45a403180620324063818714a202fa018c0c7017e00dc0968121022a05d458b803102de024c08f80d88127048408a80bf006e04b406380050226024c0ba8b17006205bc2d7814b021e01d427f8b09009e093c09a851d10a2251a0bac0bf006e04b4063812103b905be05580e6812702fc01b812d015a024c59a4121806e) (q (ReplayFast.packedGroup 6 0x6bc5438020800b00341468001000e05ec0048943028627ec00240078002001c006800b06fe003c008811704aa27fc5288013127224c400d40118016002405180070002003400780cd04ea008400c80c4800f0024005837f001a003c07b8adb12860a5c5138a6b008209e413b80070042027c18f834300d603740a2853f00fa053a007c009000202e400780110366002c4f98b21020d0046008800f001a000405c8009126204244fd8aed020d0046007800d0012093c12a810713f6282c56b8108801f003414680010172038c4a1800f00ba0b640748a16801f000400680b901c62c2412a829d004e250c07a80f1127209d404a8161015a13e400783e5004206b4176818b0152120a007c4d513ce0042006c029026e000401840098012000409b8031001a003c2308020801f00040068009004e005c05c801d035a061c59082f5020e093c054800f0916038c00a81ed058e024200ec07f128600740714017802e134c1ef8293000203dc06240178002005c07b80c512ba067400e80cd036a02b200ec285001a0294056401780020ffc0b98137001221dc4f4818503820572004c137000205ec0d789e900f1001e12b818305e900060058009000e000414e813f002e050c00e813701c603fc12a811306fe27fc52881a50037058c14b8217043a03e411c80bd00f60ba42c8853a802f04dc00b8115003600763088064803704dc0254017927206cc00d80170026041a00dc08d04ea004c01080cb00330fc4056401383760082003c137001602fc00480fd011a04dc05f8939026e066401040018026001c000800b003204f40698021038e0a3402a40198016001c0008019035e04240e380af020d0066000800b000e006400d808d0205006e0008019015e042a00cc001000e06f400d83e1003a006404280d703de22f41068046803b0f84000800b06fe04fc00e816b004a07b44a08981023e05a416d802b005a035c12a81b90432231c58e80c100f60eb4011402d811a002a015c8bd122e035a012c00b127206cc2808046803b0b6449888c510ee00d44ff803d003a15ba00dc001000e002c00d802f05b20b2c49888c510ee0bbc17885570aca27c200dc0070002006c0564019801604fc0e3801903460f7c2ec83fc8037002c1518465036a032c25484950041001e000814301da0a3400380ff034a24c2003c6190015000600d8001026e044a000c01b000e05c4000401b826e045408782d90596047c46281ed0036002c47282cd02fe2b6200dc115021e02fc16c89ff0191006603c815d038e031200ac939002a0a5a005c00b00560062005c02b001600b4019802507a600dc21e845902fe006c28f8175095a016201bc02b004e287400d40258276009402d88fe80670ae400d402d800204dc015801b02c2051c55582b9018900ae015812902be006c28f802d00ae0762016c01b005604dc0a381650196118c057815c8057006c28f802b158a0654579802d00d2241411082fe805b00ac00d81950e8500ae04d83e3087e000400d861f0232046c2e68b75083205fc5a8401b8036007e00f83191665007e01085d50159006e00d801f027600944768128803f008400d813b0032000413a829307f224e423a84d5015a13e4094401b8036002c1e98001003e05844a48b59162221d408f8b2302e5007e03b80208037006c0d7807916e6008200dc0270016006c00f80b91612061c306401f8036000400c8275001600ac00f898103da00b40c381890302059c1498939006a0bbc4ff80f901e6155c0d981a1049e065c2b185671246088c0a28587013a01d40f98361136500b6178801f8036002c1e980190002007c5b88aab02e500ae00080190036002c1e9893d003e2dc40a48172803f009c005818705da00dc033401b8016000400d843d16ea05fc1e98019004e055408f80e5127a250430582ed03da142c288815b098a128403a800d090e26ca00dc00b07a6006c00f811f03c20d6459389b2803f000400c89390366009c005893d1282182c0f6851d095a2c7c2628107049e2e8200dc00b07a6000400c8027127206cc00d811f127a250430581ed0a3a12b458f84c5049e0bb45d0834316e1006e0f08359136616e403a80531192054a00cc137025a043402483df028d002e092800b0086057c3a28acf0041002e04d8137017e0004092815f02962c441af8119001a013428284190e8a025c2024001815a0004005801b02ae00aa000c0190016006c0ab80010026007c0108b1900e600ea00dc01b0032026a015c00b0026000409281310066046a00dc2bb058604dc000800b0026007c037801b0056042a00dc00b002604dc00f800110ee02d40cf817b07a6017c0e84019803204dc016801b018d00b600c80010036069c08b401b8026002a00cc019000204fc00f802d007e00e402281030262006c065404584aa01e443a8949004205045204039807205f201fc001009900e61e98255024d00b600c8001027e026401683d3006605f2016c13f0032026409f80190002007c016813100672c84093402d826e04fc01c887500420f2c0df401f826e011200cc0610017040400080ff026e044c00581bd034a0a42005c0fd07a6037c23188c7028500060058001020200340e780fc8003007c000400590ee042a000c04f001a0064000800507a6108404984cb07110016210809306be) (ReplayFast.packedGroup 2 0x3e000400281370016012c001811280032494000400380020b0c00140058002002c02881a7000a0a34083819f13d2032a002c2b90003001407d8001000a046409e8191128603f4541811f110205ba002c007000a040c006800101a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18911 : (runProg 6 (evenMask 217) (s18911,get4 s18911 0) p18911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h95 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s18911 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6458 u95 95),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1064,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4316⟩,⟨⟨Z287,(R (R Z7058 u28 28) u74 74),Z287,Z287⟩,(R u121 Z1270 121),(R (R Z2634 u52 52) u179 179),(R Z5010 u124 124)⟩,⟨Z512,(R u1 Z1663 1),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z5501 u115 115) u124 124)⟩,⟨(R u48 Z768 48),Z1925,Z3519,(R (R Z5958 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6570 u95 95),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1118,(R u100 (R u76 Z2283 76) 100),(R Z4450 u115 115)⟩,⟨⟨(R u71 Z319 71),(R Z7578 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1358,(R Z2769 u125 125),(R Z5233 u124 124)⟩,⟨Z609,Z1729,Z3317,(R (R Z5638 u114 114) u115 115)⟩,⟨(R u1 Z817 1),(R Z1975 u110 110),Z3645,(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6794 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1149 7),(R u48 Z2406 48),(R Z4584 u124 124)⟩,⟨(R u7 Z338 7),(R u84 (R u76 Z1434 76) 84),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z5323⟩,⟨Z653,Z1791,Z3382,(R (R Z5756 u107 107) u115 115)⟩,⟨(R Z886 u20 20),(R u71 Z2013 71),Z3824,Z6174⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z6893 u74 74),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u84 Z1209 84),(R u57 Z2512 57),(R (R Z4686 u114 114) u124 124)⟩,⟨(R u1 Z392 1),Z1559,(R u121 Z2956 121),(R (R Z5410 u115 115) u124 124)⟩,⟨(R u7 Z710 7),Z1883,Z3443,(R (R (R Z5805 u107 107) u114 114) u124 124)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u57 Z2089 57),(R Z4220 u107 107),Z6334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6502,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1074,(R (R Z2188 u74 74) u110 110),Z4340⟩,⟨⟨Z292,(R Z7158 u74 74),Z292,Z292⟩,(R u121 Z1279 121),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5027 u107 107) u124 124)⟩,⟨(R u76 Z522 76),(R u1 Z1678 1),(R u126 Z3200 126),(R Z5540 u124 124)⟩,⟨(R u48 Z778 48),(R (R (R Z1945 u46 46) u54 54) u166 166),Z3545,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6586 u95 95),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1127 u94 94),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4531 u114 114)⟩,⟨⟨(R u71 Z324 71),(R Z7591 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1388 u95 95),(R u126 Z2818 126),(R Z5268 u107 107)⟩,⟨Z625,(R u100 Z1739 100),Z3323,(R (R Z5650 u120 120) u124 124)⟩,⟨(R u65 Z845 65),(R u7 Z1984 7),Z3661,Z6070⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R (R Z6839 u28 28) u68 68) u95 95),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R u71 Z1167 71),(R u127 Z2443 127),(R (R Z4603 u107 107) u115 115)⟩,⟨(R u7 Z342 7),(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2939 57),(R Z5350 u124 124)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u116 (R u100 Z1847 100) 116),Z3388,(R Z5762 u114 114)⟩,⟨(R u84 Z901 84),(R u71 Z2021 71),(R Z3967 u124 124),Z6214⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6897 u74 74),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1220 84),(R u57 Z2522 57),(R (R Z4703 u115 115) u124 124)⟩,⟨(R u65 Z428 65),(R Z1579 u63 63),(R u121 Z2963 121),(R Z5441 u124 124)⟩,⟨(R u7 Z719 7),Z1899,Z3471,(R (R Z5823 u114 114) u115 115)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u121 Z2115 121),(R Z4247 u124 124),(R Z6362 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6534 u28 28) u95 95),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1079,Z2196,(R Z4362 u124 124)⟩,⟨⟨Z296,(R Z7297 u28 28),Z296,Z296⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2748,(R Z5052 u124 124)⟩,⟨(R u76 Z579 76),(R u65 Z1695 65),(R u127 Z3245 127),(R (R Z5575 u114 114) u124 124)⟩,⟨(R u76 Z790 76),Z1951,Z3606,(R (R Z5994 u68 68) u95 95)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6674,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1135 7),Z2334,(R Z4554 u107 107)⟩,⟨⟨(R u71 Z330 71),(R Z7596 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1392 u95 95),Z2831,(R (R Z5283 u107 107) u124 124)⟩,⟨Z632,(R u100 Z1751 100),Z3352,(R (R Z5723 u107 107) u124 124)⟩,⟨(R u65 Z856 65),(R u7 Z1992 7),Z3670,(R Z6114 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6885 u74 74),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1191,(R u48 Z2463 48),(R (R Z4616 u107 107) u124 124)⟩,⟨(R u71 Z363 71),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u57 Z2946 57),(R Z5380 u124 124)⟩,⟨Z680,(R u116 (R u100 Z1856 100) 116),Z3417,(R Z5784 u124 124)⟩,⟨(R Z938 u20 20),(R u48 Z2038 48),(R Z4114 u124 124),Z6294⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6907 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1235,(R u121 Z2551 121),(R Z4715 u124 124)⟩,⟨Z446,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3018,(R Z5471 u124 124)⟩,⟨(R u7 Z725 7),Z1909,Z3495,(R (R Z5835 u120 120) u124 124)⟩,⟨Z1044,(R u121 Z2128 121),(R Z4291 u114 114),Z6386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6550 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),Z2242,(R Z4414 u124 124)⟩,⟨⟨(R u7 Z315 7),(R Z7491 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1337 u74 74) u94 94),Z2758,(R Z5206 u124 124)⟩,⟨(R u76 (R (R Z594 u68 68) u74 74) 76),Z1712,(R u127 (R (R Z3260 u95 95) u125 125) 127),(R Z5606 u124 124)⟩,⟨(R u76 Z801 76),Z1963,Z3633,(R Z6010 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6717 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1143 7),(R (R Z2345 u110 110) u125 125),Z4576⟩,⟨⟨Z334,(R (R Z7740 u28 28) u95 95),Z334,Z334⟩,(R u76 Z1426 76),(R u127 Z2865 127),(R (R Z5305 u115 115) u124 124)⟩,⟨Z647,Z1765,Z3359,(R Z5748 u124 124)⟩,⟨Z881,(R u7 Z1997 7),Z3756,(R Z6138 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6889 u74 74),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1203 u20 20),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z4644 u124 124)⟩,⟨(R u71 Z370 71),Z1554,(R u121 Z2951 121),(R (R Z5387 u107 107) u120 120)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1871,Z3427,(R (R Z5793 u107 107) u120 120)⟩,⟨(R u84 Z948 84),(R u100 Z2069 100),Z4194,Z6318⟩⟩,⟨⟨⟨Z268,(R Z6961 u28 28),Z268,Z268⟩,(R u57 Z1245 57),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4950 u124 124)⟩,⟨Z460,(R (R Z1654 u94 94) u95 95),(R u57 Z3032 57),(R Z5477 u107 107)⟩,⟨(R u71 Z742 71),Z1920,Z3503,(R (R Z5864 u115 115) u124 124)⟩,⟨Z1053,Z2145,(R Z4305 u124 124),Z6430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6478,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,(R Z2183 u110 110),Z4332⟩,⟨⟨Z288,(R (R Z7097 u28 28) u74 74),Z288,Z288⟩,(R u121 Z1271 121),(R (R Z2635 u52 52) u179 179),(R Z5012 u107 107)⟩,⟨(R Z514 u12 12),(R u1 Z1666 1),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5504 u124 124)⟩,⟨Z772,Z1928,Z3521,(R Z5962 u68 68)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6574 u95 95),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1123 u94 94),Z2295,(R Z4462 u124 124)⟩,⟨⟨(R u71 Z320 71),(R (R Z7588 u28 28) u95 95),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1359,(R Z2770 u125 125),(R Z5245 u124 124)⟩,⟨Z620,Z1730,Z3318,(R (R Z5641 u114 114) u124 124)⟩,⟨(R u1 Z819 1),(R Z1976 u110 110),Z3647,Z6042⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6795 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1158 71),(R u48 Z2408 48),(R Z4592 u107 107)⟩,⟨(R u7 Z339 7),(R u84 (R u76 Z1437 76) 84),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5325 u124 124)⟩,⟨Z654,(R (R Z1817 u107 107) u115 115),Z3384,(R Z5757 u107 107)⟩,⟨(R Z887 u20 20),(R u71 Z2016 71),Z3854,Z6190⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z6894 u74 74),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,Z1210,(R u57 Z2515 57),(R (R Z4687 u114 114) u124 124)⟩,⟨(R u1 Z398 1),Z1564,(R u121 Z2957 121),(R Z5413 u124 124)⟩,⟨(R u7 Z713 7),Z1893,Z3445,(R (R (R Z5809 u107 107) u115 115) u124 124)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u57 Z2095 57),(R Z4236 u115 115),Z6346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6506,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1075,Z2191,(R Z4346 u114 114)⟩,⟨⟨Z293,(R Z7217 u28 28),Z293,Z293⟩,(R u121 Z1280 121),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5034 u124 124)⟩,⟨(R u76 Z525 76),(R u65 Z1689 65),(R u126 Z3201 126),(R Z5549 u124 124)⟩,⟨(R Z779 u12 12),(R (R (R Z1948 u46 46) u54 54) u166 166),Z3546,(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6598 u95 95),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1128 u94 94),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4539⟩,⟨⟨(R u71 Z325 71),(R Z7592 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1389 u95 95),(R (R Z2821 u114 114) u120 120),(R Z5275 u124 124)⟩,⟨Z628,(R u100 Z1740 100),Z3325,(R Z5708 u107 107)⟩,⟨(R u65 Z847 65),(R u7 Z1986 7),Z3663,Z6086⟩⟩,⟨⟨⟨Z88,(R (R Z6841 u28 28) u68 68),Z88,Z88⟩,(R u71 Z1171 71),(R (R Z2449 u107 107) u112 112),(R Z4608 u107 107)⟩,⟨(R u7 Z343 7),(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z2940 57),(R Z5364 u107 107)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u100 Z1849 100),Z3390,(R Z5766 u124 124)⟩,⟨(R u84 Z902 84),(R u71 Z2022 71),Z4064,Z6218⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6898 u74 74),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1222,(R u57 Z2524 57),(R (R Z4704 u115 115) u124 124)⟩,⟨(R u65 Z430 65),Z1606,(R (R u121 Z2964 121) u125 125),(R Z5462 u124 124)⟩,⟨(R u7 Z720 7),Z1902,Z3472,(R (R Z5826 u114 114) u124 124)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R u121 Z2117 121),(R Z4248 u124 124),(R Z6366 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6538 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1082,Z2197,(R Z4363 u124 124)⟩,⟨⟨Z297,(R Z7322 u28 28),Z297,Z297⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2749,(R (R Z5054 u120 120) u124 124)⟩,⟨(R u76 Z582 76),(R u65 Z1698 65),(R u127 Z3254 127),(R (R Z5579 u115 115) u124 124)⟩,⟨(R u76 Z795 76),Z1954,Z3610,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6690,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1137 7),Z2336,(R Z4556 u107 107)⟩,⟨⟨(R u71 Z331 71),(R (R Z7734 u28 28) u95 95),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1393 u95 95),Z2832,(R Z5287 u115 115)⟩,⟨Z635,(R u100 Z1753 100),Z3353,(R Z5730 u124 124)⟩,⟨Z864,(R u7 Z1993 7),Z3694,(R Z6118 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6886 u74 74),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,(R u48 Z2472 48),Z4636⟩,⟨(R u71 Z364 71),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u57 Z2947 57),(R Z5382 u107 107)⟩,⟨(R (R Z699 u74 74) u94 94),(R u116 (R u100 Z1858 100) 116),Z3420,(R (R Z5786 u120 120) u124 124)⟩,⟨(R Z940 u20 20),(R u48 Z2044 48),(R Z4115 u124 124),Z6298⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6919,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u57 Z1239 57),(R (R Z2556 u114 114) u115 115),(R Z4716 u124 124)⟩,⟨Z450,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z3020 57),(R Z5473 u107 107)⟩,⟨(R u71 Z733 71),Z1911,Z3498,(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨Z1046,Z2136,(R Z4294 u115 115),Z6406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6554 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u48 Z2243 48),(R Z4415 u124 124)⟩,⟨⟨(R u7 Z316 7),(R Z7524 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1340 u74 74) u94 94),Z2761,(R Z5213 u107 107)⟩,⟨(R u76 (R (R Z596 u68 68) u74 74) 76),Z1717,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R Z5615 u124 124)⟩,⟨(R Z808 u112 112),Z1969,Z3635,(R Z6014 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6719 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1145 7),(R (R Z2346 u110 110) u125 125),(R Z4581 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z7743 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 (R u76 Z1428 76) 84),(R u127 Z2866 127),(R Z5308 u124 124)⟩,⟨Z649,Z1782,Z3372,(R (R Z5750 u120 120) u124 124)⟩,⟨Z882,(R u71 Z2007 71),Z3818,(R Z6142 u74 74)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6890 u74 74),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R Z1205 u20 20),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z4679 u114 114)⟩,⟨(R Z386 u68 68),Z1555,(R u121 Z2952 121),(R (R Z5388 u107 107) u124 124)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1873,Z3428,(R (R Z5794 u107 107) u124 124)⟩,⟨(R Z969 u115 115),(R (R Z2080 u112 112) u120 120),Z4196,Z6322⟩⟩,⟨⟨⟨Z269,(R (R Z6992 u28 28) u95 95),Z269,Z269⟩,(R u57 Z1248 57),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4964 u124 124)⟩,⟨(R Z461 u12 12),(R (R Z1655 u94 94) u95 95),(R u57 Z3033 57),(R (R Z5479 u107 107) u124 124)⟩,⟨(R u71 Z746 71),Z1921,Z3505,(R (R (R Z5866 u115 115) u120 120) u124 124)⟩,⟨Z1054,Z2151,(R Z4306 u124 124),Z6434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6494 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1070,(R (R Z2185 u74 74) u110 110),(R Z4334 u107 107)⟩,⟨⟨Z290,(R Z7146 u74 74),Z290,Z290⟩,(R u121 Z1274 121),Z2719,(R Z5019 u124 124)⟩,⟨(R Z515 u12 12),(R u1 Z1672 1),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5506 u120 120) u124 124)⟩,⟨(R u48 Z773 48),Z1931,Z3522,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6578 u95 95),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1124 u94 94),Z2310,(R Z4463 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z7589 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1361,(R u126 Z2806 126),(R Z5259 u107 107)⟩,⟨Z621,(R Z1734 u36 36),Z3319,(R (R Z5645 u115 115) u124 124)⟩,⟨(R u1 Z823 1),Z1977,Z3649,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6808 u28 28) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),(R Z2427 u63 63),(R (R Z4598 u107 107) u114 114)⟩,⟨(R u7 Z340 7),Z1447,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5338 u124 124)⟩,⟨Z657,(R u100 Z1845 100),Z3385,(R (R Z5758 u107 107) u120 120)⟩,⟨(R Z890 u20 20),(R u71 Z2018 71),Z3866,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6895 u74 74),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1213 84),(R u57 Z2518 57),(R (R Z4688 u114 114) u124 124)⟩,⟨(R u65 Z424 65),Z1565,(R u121 Z2961 121),(R (R Z5415 u120 120) u124 124)⟩,⟨(R u7 Z714 7),Z1894,Z3446,(R (R Z5812 u107 107) u124 124)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u57 Z2097 57),Z4239,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6514,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1076,Z2193,(R Z4350 u115 115)⟩,⟨⟨Z294,(R Z7251 u28 28),Z294,Z294⟩,Z1288,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z5045 u114 114) u124 124)⟩,⟨(R Z545 u107 107),(R u65 Z1692 65),(R u126 Z3204 126),(R (R Z5557 u107 107) u124 124)⟩,⟨(R u76 Z785 76),(R (R (R Z1949 u46 46) u54 54) u166 166),Z3547,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6638,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1129,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4545 u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z7593 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1390 u95 95),Z2825,(R Z5277 u107 107)⟩,⟨Z629,Z1743,Z3326,(R Z5715 u124 124)⟩,⟨(R u65 Z849 65),(R u7 Z1987 7),Z3665,(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6847 u28 28) u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),(R u48 Z2459 48),(R (R Z4614 u107 107) u124 124)⟩,⟨(R u7 Z344 7),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u57 Z2941 57),(R Z5371 u124 124)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u116 (R u100 Z1850 100) 116),Z3412,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u84 Z904 84),(R u71 Z2023 71),Z4108,Z6222⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6900 u74 74),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1225 84),(R u57 Z2525 57),(R Z4711 u120 120)⟩,⟨(R u65 Z431 65),Z1614,(R u126 (R u121 Z2997 121) 126),(R Z5464 u107 107)⟩,⟨(R u7 Z722 7),Z1903,Z3489,(R (R Z5830 u115 115) u124 124)⟩,⟨Z1023,(R u121 Z2119 121),Z4271,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6542 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1088,Z2198,(R Z4364 u124 124)⟩,⟨⟨(R u7 Z304 7),(R Z7413 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2755,Z5193⟩,⟨(R u76 Z591 76),(R u65 Z1703 65),(R u127 (R Z3258 u125 125) 127),(R Z5582 u124 124)⟩,⟨(R u76 Z796 76),Z1957,Z3613,(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6698,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),(R (R Z2342 u110 110) u125 125),Z4560⟩,⟨⟨(R u71 Z332 71),(R (R Z7735 u28 28) u95 95),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u76 Z1423 76),(R Z2849 u63 63),(R Z5290 u124 124)⟩,⟨Z644,Z1756,Z3355,(R (R Z5741 u114 114) u124 124)⟩,⟨Z869,(R u7 Z1995 7),Z3696,(R Z6126 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6887 u74 74),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1197,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z4641 u124 124)⟩,⟨(R u71 Z368 71),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5385 u107 107) u115 115)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u116 (R u100 Z1861 100) 116),Z3422,(R (R Z5790 u107 107) u114 114)⟩,⟨(R Z942 u20 20),(R Z2053 u36 36),(R Z4116 u124 124),Z6306⟩⟩,⟨⟨⟨Z247,(R Z6922 u28 28),Z247,Z247⟩,(R u57 Z1242 57),Z2570,(R (R Z4724 u120 120) u124 124)⟩,⟨Z457,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3021 57),(R (R Z5475 u107 107) u114 114)⟩,⟨(R u71 Z736 71),Z1914,Z3500,(R (R Z5858 u114 114) u124 124)⟩,⟨Z1049,Z2138,Z4299,(R Z6410 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6558 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R u48 Z2248 48),(R Z4416 u124 124)⟩,⟨⟨(R u7 Z317 7),(R Z7530 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1341,(R Z2766 u125 125),Z5218⟩,⟨(R u76 (R (R Z598 u68 68) u74 74) 76),Z1718,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R (R Z5623 u107 107) u124 124)⟩,⟨Z811,(R Z1971 u110 110),Z3641,(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6720 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),Z2401,(R Z4582 u124 124)⟩,⟨(R u7 Z336 7),(R u84 Z1431 84),(R (R Z2874 u115 115) u120 120),(R (R Z5310 u120 120) u124 124)⟩,⟨Z651,(R Z1787 u36 36),Z3373,(R Z5753 u107 107)⟩,⟨Z884,(R u71 Z2010 71),Z3822,(R Z6146 u74 74)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z6891 u28 28) u74 74),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1207 u20 20),Z2507,(R (R Z4683 u114 114) u120 120)⟩,⟨Z387,Z1556,(R u121 Z2953 121),(R Z5395 u124 124)⟩,⟨Z705,Z1874,Z3430,(R (R (R Z5802 u107 107) u114 114) u115 115)⟩,⟨(R u84 Z998 84),Z2083,Z4211,Z6326⟩⟩,⟨⟨⟨Z270,(R Z6996 u28 28),Z270,Z270⟩,(R u121 Z1265 121),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4977 u124 124)⟩,⟨(R Z462 u12 12),(R (R Z1656 u94 94) u95 95),(R u57 Z3034 57),(R Z5486 u124 124)⟩,⟨(R u71 Z749 71),Z1923,Z3506,(R (R Z5869 u120 120) u124 124)⟩,⟨Z1056,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4307 u124 124),Z6438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6498 u95 95),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1072,(R (R Z2187 u74 74) u110 110),(R Z4336 u107 107)⟩,⟨⟨Z291,(R Z7147 u74 74),Z291,Z291⟩,(R u121 Z1276 121),Z2735,(R (R Z5024 u107 107) u115 115)⟩,⟨Z519,(R u1 Z1675 1),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5519 u124 124)⟩,⟨(R u48 Z774 48),Z1937,Z3524,(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6582 u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1126 u94 94),Z2313,(R Z4520 u107 107)⟩,⟨⟨(R u71 Z322 71),(R Z7590 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1375,(R u126 Z2807 126),(R Z5266 u124 124)⟩,⟨Z623,(R Z1735 u36 36),Z3321,(R Z5648 u124 124)⟩,⟨(R u65 Z843 65),(R u7 Z1981 7),Z3651,(R Z6066 u95 95)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6818 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),(R u127 Z2441 127),(R (R Z4600 u107 107) u114 114)⟩,⟨(R u7 Z341 7),Z1461,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z5341⟩,⟨Z663,(R u100 Z1846 100),Z3386,(R (R Z5759 u107 107) u124 124)⟩,⟨(R u84 Z891 84),(R u71 Z2019 71),Z3868,(R Z6198 u95 95)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6896 u74 74),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 Z1219 84),(R u57 Z2521 57),(R (R Z4702 u115 115) u124 124)⟩,⟨(R u65 Z427 65),(R Z1577 u63 63),(R u121 Z2962 121),(R Z5429 u124 124)⟩,⟨(R u7 Z716 7),Z1897,Z3447,(R (R (R Z5814 u107 107) u120 120) u124 124)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u57 Z2099 57),(R Z4243 u120 120),Z6358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6518,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1077,Z2194,(R Z4361 u124 124)⟩,⟨⟨Z295,(R Z7252 u28 28),Z295,Z295⟩,Z1296,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5049 u115 115) u124 124)⟩,⟨(R u76 Z578 76),(R u65 Z1694 65),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z5564 u124 124)⟩,⟨Z787,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3550,(R (R Z5990 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6658,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1132 7),Z2332,(R Z4548 u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z7594 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1391,Z2826,(R Z5281 u107 107)⟩,⟨Z631,(R u100 Z1749 100),Z3351,(R (R Z5719 u107 107) u114 114)⟩,⟨(R u65 Z854 65),(R u7 Z1990 7),Z3666,(R Z6110 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6884 u74 74),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,(R u48 Z2461 48),(R (R Z4615 u107 107) u124 124)⟩,⟨(R u71 Z362 71),Z1490,(R u57 Z2945 57),(R Z5373 u107 107)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u116 (R u100 Z1852 100) 116),Z3413,(R (R Z5781 u115 115) u124 124)⟩,⟨(R Z915 u114 114),Z2030,(R Z4113 u124 124),Z6230⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6901,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1232 u120 120),(R u121 Z2550 121),(R Z4713 u124 124)⟩,⟨(R Z436 u74 74),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 (R u121 Z2998 121) 126),(R Z5467 u114 114)⟩,⟨(R u7 Z723 7),Z1905,Z3491,(R Z5833 u124 124)⟩,⟨Z1032,(R u121 Z2126 121),(R Z4278 u107 107),Z6374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6546 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),Z2207,(R Z4413 u124 124)⟩,⟨⟨(R u7 Z305 7),Z7418,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2757,(R Z5199 u107 107)⟩,⟨(R u76 (R (R Z593 u68 68) u74 74) 76),(R u65 Z1704 65),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R (R Z5584 u120 120) u124 124)⟩,⟨Z798,Z1960,Z3632,(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6713 u68 68) u74 74),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1141 7),(R (R Z2344 u110 110) u125 125),(R Z4566 u114 114)⟩,⟨⟨(R u71 Z333 71),(R (R Z7736 u28 28) u95 95),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u84 Z1425 84),(R Z2851 u63 63),(R (R Z5301 u114 114) u124 124)⟩,⟨Z646,(R Z1763 u114 114),Z3357,(R (R Z5745 u115 115) u124 124)⟩,⟨Z873,(R u7 Z1996 7),Z3754,(R (R Z6134 u74 74) u95 95)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6888 u74 74),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z4643 u124 124)⟩,⟨(R u71 Z369 71),(R (R Z1498 u94 94) u125 125),(R u121 Z2949 121),(R Z5386 u107 107)⟩,⟨(R (R Z702 u94 94) u110 110),(R u100 (R Z1866 u68 68) 100),Z3425,(R Z5792 u107 107)⟩,⟨Z943,(R u100 Z2057 100),Z4191,(R Z6310 u28 28)⟩⟩,⟨⟨⟨Z267,(R Z6923 u95 95),Z267,Z267⟩,(R u57 Z1244 57),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4935 u124 124)⟩,⟨Z459,Z1652,(R u57 Z3022 57),(R (R Z5476 u107 107) u115 115)⟩,⟨(R u71 Z740 71),Z1919,Z3501,(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨Z1051,Z2140,(R Z4303 u120 120),(R Z6414 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6566 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,(R u48 Z2254 48),Z4440⟩,⟨⟨(R u71 Z318 71),(R Z7568 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1352,(R Z2767 u125 125),(R Z5220 u124 124)⟩,⟨Z599,Z1720,(R u127 (R u126 Z3294 126) 127),(R Z5630 u124 124)⟩,⟨(R u1 Z814 1),(R Z1974 u110 110),Z3642,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6754 u28 28) u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),(R u48 Z2402 48),(R Z4583 u124 124)⟩,⟨(R u7 Z337 7),(R u76 Z1432 76),Z2888,(R Z5318 u107 107)⟩,⟨Z652,(R Z1788 u36 36),Z3375,(R (R Z5755 u107 107) u114 114)⟩,⟨(R Z885 u20 20),(R u71 Z2012 71),Z3823,(R Z6150 u74 74)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z6892 u74 74) u95 95),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1208 u20 20),(R u57 Z2509 57),(R (R Z4685 u114 114) u124 124)⟩,⟨(R u1 Z389 1),Z1558,(R u121 Z2955 121),(R (R Z5406 u114 114) u124 124)⟩,⟨(R u7 Z707 7),Z1879,Z3441,(R (R Z5803 u107 107) u114 114)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u57 Z2086 57),(R Z4218 u107 107),Z6330⟩⟩,⟨⟨⟨Z284,(R (R Z7043 u28 28) u74 74),Z284,Z284⟩,(R u121 Z1268 121),Z2632,(R Z4989 u124 124)⟩,⟨(R Z464 u12 12),(R Z1658 u94 94),(R u127 (R u121 Z3057 121) 127),(R (R Z5497 u114 114) u124 124)⟩,⟨Z758,Z1924,Z3517,(R Z5954 u68 68)⟩,⟨Z1058,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4308 u124 124),(R Z6454 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18911 ok18911)
