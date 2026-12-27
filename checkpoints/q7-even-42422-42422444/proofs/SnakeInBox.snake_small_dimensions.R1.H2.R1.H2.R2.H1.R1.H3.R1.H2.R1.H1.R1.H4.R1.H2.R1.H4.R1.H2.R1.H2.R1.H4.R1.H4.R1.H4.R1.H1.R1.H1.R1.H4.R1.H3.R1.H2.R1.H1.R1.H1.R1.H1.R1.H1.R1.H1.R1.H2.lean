import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33441 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954862087250280472) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 13691076684) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027432081) (lf 1130517866014703642) (lf 14027432081) (lf 14027432081)) (node (lf 1117028512710705334) (lf 936849887629803542) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 774704907479523460) (lf 954863187030343734) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715651750) (lf 1080976069211586636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224362949183415074970) (lf 1130534359494672422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 999900283486847014) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 1409150) (lf 1237015) (lf 1237015)) (node (lf 12819284126) (lf 9150621013826612281444) (lf 12819284126) (lf 12819284126)) (node (lf 1603336999258325028) (lf 138003608223814) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 1071978764487688286) (lf 3244369) (lf 3244369))) (node (node (lf 121506840682637) (lf 117659824799830) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328513094859710530) (lf 1103496267310956556) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129856913489) (lf 5682263784414951669772) (lf 62129856913489) (lf 62129856913489)) (lf 3383707))) (node (node (node (lf 1597603) (lf 8412634115505134338072) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 131955757547606) (lf 15503646887) (lf 15503646887)) (node (lf 14698602707) (lf 1103486373048336416) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 747682205236772890) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 1278078) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1080980466318524500) (lf 12148170915) (lf 12148170915)) (node (lf 69825364418639) (lf 1130511270421233712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 855785096081817648) (lf 3326235) (lf 3326235))) (node (node (lf 7896026205551489900678) (lf 1035953270164340836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 138003608305758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162463)) (node (node (lf 14966841503) (lf 1117024661063794800) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082885) (lf 1130507970007253012) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011731837104) (lf 675616916899020812) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 136350985674872))) (node (node (node (lf 13221568645) (lf 8486529178191163850776) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275464) (lf 131956697071716) (lf 101166882275464) (lf 101166882275464)) (node (lf 1761367) (lf 1103478676735262756) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 747685506053357600) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 126454307045478) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 1008923972731666518) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556818512) (lf 134703731900490) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 114361557975110) (lf 3162411) (lf 3162411))) (node (node (lf 101715631349911) (lf 1026920782679015478) (lf 101715631349911) (lf 101715631349911)) (node (lf 125908377182403) (lf 1103486371437723656) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361844068098150) (lf 5903651732698609958920) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3506533)) (node (node (lf 1335331) (lf 918834386655871030) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 1103473178237517846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 8191029990041315360788) (lf 2007219) (lf 2007219)) (lf 15033491552))) (node (node (node (lf 17716936713) (lf 11544002666) (lf 17716936713) (lf 17716936713)) (node (lf 130304007577741) (lf 8486466156383682871372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761433) (lf 134702523793446) (lf 1761433) (lf 1761433)) (node (lf 3260681) (lf 7010510435711887654948) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626131) (lf 131953476337776) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 8855473103149164445786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 1130525565012131902) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 936853181466984510) (lf 3547567) (lf 3547567))) (node (node (lf 18925436955) (lf 963882482523619404) (lf 18925436955) (lf 18925436955)) (node (lf 1468229559387742274) (lf 1103464381473275916) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 69826572574823) (lf 747672311913824264) (lf 69826572574823) (lf 69826572574823)) (lf 3359091)) (node (node (lf 160535408844834) (lf 9150593966940080570422) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040714443) (lf 1130525562327777302) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 828750302432985110) (lf 2023543) (lf 2023543)) (lf 1117010364392734806)))) (node (node (node (node (lf 548883) (lf 98966248079384) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206673) (lf 137999044902938) (lf 15101206673) (lf 15101206673)) (node (lf 25233924214) (lf 855766397270605846) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1035927980323160118) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 8412679184486756958292) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853149) (lf 1130511270018580522) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 855775195645329446) (lf 3277079) (lf 3277079))) (node (node (lf 1252030384833749010) (lf 1117009267364134996) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 516145) (lf 125352782151780) (lf 516145) (lf 516145)) (node (lf 1099004218327990436) (lf 138004682096710) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424597)) (node (node (lf 990879889489084556) (lf 119858848055386) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410282221763) (lf 1103464382010146836) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792662138960) (lf 6272559594774731063308) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 8486457120597125791768) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 125358956118106) (lf 11208532105) (lf 11208532105)) (node (lf 14698569875) (lf 137999447277600) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 101165405372442) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 1035944472997576788) (lf 11879456905) (lf 11879456905)) (node (lf 819754100241744018) (lf 8265123247394833252438) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025195727) (lf 1103496269726875696) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 8781505959779352690736) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 1117019162968784998) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 1130488177992351752) (lf 55531042021443) (lf 55531042021443)) (node (lf 135255904018658) (lf 138004682096744) (lf 135255904018658) (lf 135255904018658)) (lf 3293535)) (node (node (lf 158336117121048) (lf 117659958689846) (lf 158336117121048) (lf 158336117121048)) (node (lf 112713566560397) (lf 1103496267847827476) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597390000) (lf 747674508655378444) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 126455917895782))) (node (node (node (lf 11074183301) (lf 8855473066865280729112) (lf 11074183301) (lf 11074183301)) (node (lf 163834346430498) (lf 131956831289446) (lf 163834346430498) (lf 163834346430498)) (node (lf 12618104422856248672326) (lf 1130507971080994852) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 101165807747104) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 131951865233514) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 1026938371241181270) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321425) (lf 134705074077790) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 936859785516154954) (lf 3178801) (lf 3178801))) (node (node (lf 12416393367) (lf 13691682892) (lf 12416393367) (lf 12416393367)) (node (lf 15369674949) (lf 137997836664840) (lf 15369674949) (lf 15369674949)) (node (lf 1630363545429098538) (lf 7010483398720960593928) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3211625)) (node (node (lf 3422871587) (lf 954863183674900534) (lf 3422871587) (lf 3422871587)) (node (lf 6376005711) (lf 1103478675795738646) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603)) (lf 1035940073541779532))) (node (node (node (lf 1253513) (lf 112162266906700) (lf 1253513) (lf 1253513)) (node (lf 1062944631225090188) (lf 8412724216084984234060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2040033) (lf 1130511269750145062) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 855774093852000292) (lf 3195149) (lf 3195149))) (node (node (lf 99516339658901) (lf 954863188104085558) (lf 99516339658901) (lf 99516339658901)) (node (lf 136901614297269) (lf 119855224012890) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181459523) (lf 1130534361105285182) (lf 7181459523) (lf 7181459523)) (node (lf 3342661) (lf 8191291221909447508030) (lf 3342661) (lf 3342661))) (node (node (lf 120407060603027) (lf 112162266660940) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027366537) (lf 1130491476795719692) (lf 14027366537) (lf 14027366537)) (node (lf 69826438291535) (lf 101164197134344) (lf 69826438291535) (lf 69826438291535)) (lf 3252619)) (node (node (lf 11611185315) (lf 8855464076158700388406) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192783) (lf 1130491477735243802) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 6125057705276382412822) (lf 8121147447) (lf 8121147447)) (lf 126452897923174)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (node (lf 161635054706722) (lf 14227947604) (lf 161635054706722) (lf 161635054706722)) (node (lf 6107603027) (lf 1103473178908606496) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 936831191234428950) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302663) (lf 14228357204) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 8265123246295321624660) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832803997) (lf 1130525563669954602) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 999890383050162214) (lf 3424537) (lf 3424537))) (node (node (lf 100615985504407) (lf 117659287765078) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926021586976) (lf 126452293779558) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731273482311) (lf 134703731245130) (lf 57731273482311) (lf 57731273482311)) (lf 3359063)) (node (node (lf 10805829783) (lf 123157382938720) (lf 10805829783) (lf 10805829783)) (node (lf 119860593524939) (lf 1103473178103300116) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192107217) (lf 7231790286609372577804) (lf 132507192107217) (lf 132507192107217)) (lf 954846692946640920))) (node (node (node (lf 2483134469) (lf 8412679151501408124952) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 14630764634) (lf 12416589989) (lf 12416589989)) (node (lf 186922681647124) (lf 1103503965234642976) (lf 186922681647124) (lf 186922681647124)) (node (lf 14093884494345342271550) (lf 738678304516898848) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14027202705) (lf 1035945572509204566) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319140) (lf 8855419057754612645974) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008928926708973774) (lf 134701986414640) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309861) (lf 936853188446388286) (lf 3309861) (lf 3309861))) (node (node (lf 1261021641035644936) (lf 131952939090032) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 55531042021381) (lf 1130493675550572552) (lf 55531042021381) (lf 55531042021381)) (node (lf 135255904018598) (lf 828743704423596040) (lf 135255904018598) (lf 135255904018598)) (lf 3408225)) (node (node (lf 123705863938201) (lf 126456051843126) (lf 123705863938201) (lf 123705863938201)) (node (lf 121510062301325) (lf 134700107366420) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091)) (lf 954863185621057590))) (node (node (node (lf 1122439) (lf 1116976278928293912) (lf 1122439) (lf 1122439)) (node (lf 95669055742114) (lf 16643981418) (lf 95669055742114) (lf 95669055742114)) (node (lf 14967038103) (lf 1130514568150859812) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 1071957877122252832) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 131951865348208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1080981566769725526) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305041) (lf 134706147819630) (lf 15101305041) (lf 15101305041)) (node (lf 3195187) (lf 122058139566174) (lf 3195187) (lf 3195187))) (node (node (lf 101715631349897) (lf 15033860192) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289221) (lf 1130517864806744072) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 720650714149552136) (lf 16175177901) (lf 16175177901)) (lf 3441003)) (node (node (lf 12013838499) (lf 8412679167994082541622) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1130507970141470742) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 747678906701889556) (lf 1859795) (lf 1859795)) (lf 1026937272333533268))) (node (node (node (lf 147339658502148) (lf 125356406440036) (lf 147339658502148) (lf 147339658502148)) (node (lf 12819243183) (lf 9150611993433217990732) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 8781505953182282924068) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670533) (lf 14362706006) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 9150612004428334268512) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 1103503967650562116) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 1071961172301643838) (lf 3260743) (lf 3260743))) (node (node (lf 119857237680274) (lf 1080980470881976404) (lf 119857237680274) (lf 119857237680274)) (node (lf 1663051) (lf 1103478675124649996) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 101164197412872) (lf 132507192058031) (lf 132507192058031)) (lf 3449251)) (node (node (lf 125905692565667) (lf 1116992771199942710) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716473473078771788) (lf 1130500273828397082) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798679) (lf 828753600967917590) (lf 7986798679) (lf 7986798679)) (lf 98966516727832)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 119861129461846) (lf 12282290339) (lf 12282290339)) (node (lf 5839151123) (lf 1103478676466827296) (lf 5839151123) (lf 5839151123)) (node (lf 2056413) (lf 936831192845123606) (lf 2056413) (lf 2056413))) (node (node (lf 1695903) (lf 15302099044) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 1035944469642133588) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701915) (lf 134702523875376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 8191291208715307974694) (lf 3195163) (lf 3195163))) (node (node (lf 118209782210711) (lf 1117012565899018330) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033746499) (lf 1117024657037197418) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 134704133898320) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)) (node (node (lf 12819095707) (lf 125356406194276) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921925) (lf 1130500273425743892) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 8191020978444014092300) (lf 132507191877809) (lf 132507191877809)) (lf 100066028216374))) (node (node (node (lf 4630814725) (lf 9150566928849641881624) (lf 4630814725) (lf 4630814725)) (node (lf 828759099600830600) (lf 131956428636256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117112149942421) (lf 1130534359092019232) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303889133792) (lf 7231871362397781671968) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1812111379) (lf 119857237442650) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 8486511197877514797142) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008928926440472734) (lf 138001461477438) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 909834889216999492) (lf 3227943) (lf 3227943))) (node (node (lf 84122774184073) (lf 954863188640956470) (lf 84122774184073) (lf 84122774184073)) (node (lf 13758931139) (lf 1103478674856214536) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 7010438362724686807048) (lf 66528037642343) (lf 66528037642343)) (lf 3375461)) (node (node (lf 1008894837821505688) (lf 12214845494) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8117504253868195217548) (lf 1103469879702585366) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 855760901994168332) (lf 2023669) (lf 2023669)) (lf 1116992772206690358))) (node (node (node (lf 145137145552900) (lf 116559776546900) (lf 145137145552900) (lf 145137145552900)) (node (lf 97318390292645) (lf 16644030584) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761493) (lf 137999715991588) (lf 1761493) (lf 1761493)) (node (lf 3383707) (lf 7674728328156437577760) (lf 3383707) (lf 3383707))) (node (node (lf 10182981044251920580612) (lf 116560313548884) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 8855446081551400173658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821409) (lf 138001460543550) (lf 17248821409) (lf 17248821409)) (node (lf 3211583) (lf 7674728344649111994430) (lf 3211583) (lf 3211583))) (node (node (lf 6789122479188201341064) (lf 16107602032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687883331) (lf 137997836943368) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080994217999302828) (lf 747672309632122888) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3309935)) (node (node (lf 15235113123) (lf 8486484158687564480566) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 1130514567211335702) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 999900282278887444) (lf 2040053) (lf 2040053)) (lf 981902375571374166))) (node (node (node (lf 95118293049477) (lf 136351522717816) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1035940072937799756) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 1130525563401519142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 882806693175001126) (lf 3260687) (lf 3260687))) (node (node (lf 7822122132367603810436) (lf 15436447846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523341879) (lf 123153758896224) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 138002265882694) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 122052770775110) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 1008923976355545174) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829174300739) (lf 1130507969470382092) (lf 58829174300739) (lf 58829174300739)) (node (lf 131957436039342) (lf 855758702970912776) (lf 131957436039342) (lf 131957436039342)) (lf 3187075)) (node (node (lf 15369347237) (lf 119860458373196) (lf 15369347237) (lf 15369347237)) (node (lf 15101206735) (lf 1130511268944838682) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 747680008495218710) (lf 16712130743) (lf 16712130743)) (lf 85772108546072))))) (node (node (node (node (node (lf 286725) (lf 963869286505037848) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 131955086458956) (lf 125906229502117) (lf 125906229502117)) (node (lf 132506252353741) (lf 1103503964831989786) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 999900282413105174) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379332) (lf 963870386285101110) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 1117004866230616140) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 1130500274902138922) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 101166210678822) (lf 3277077) (lf 3277077))) (node (node (lf 47830433718291) (lf 963886880033259604) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819218590) (lf 1035953267077333092) (lf 12819218590) (lf 12819218590)) (node (lf 1603338648727093284) (lf 16442523718) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342673)) (node (node (lf 121506572181645) (lf 1008926175378800730) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694914) (lf 1130525561656688652) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856913457) (lf 5903624713299868942348) (lf 62129856913457) (lf 62129856913457)) (lf 3408255))) (node (node (node (lf 873787397950718084) (lf 8486421091800106762264) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 136353804124246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 1130507970812559392) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 8191102050933888303130) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 963882480913006668) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 116556689129556) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393756520526) (lf 134701986136112) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178785) (lf 882806693846089776) (lf 3178785) (lf 3178785))) (node (node (lf 7896026205551422750854) (lf 1117018063457157220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1103512765488545886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211615)) (node (node (lf 8191210140627843104918) (lf 131953475960944) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306155323595) (lf 134700107087892) (lf 130306155323595) (lf 130306155323595)) (node (lf 1085498367919390896) (lf 7674566187574735667212) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1474695))) (node (node (node (lf 10000375941) (lf 8855464059666025971736) (lf 10000375941) (lf 10000375941)) (node (lf 101166882259080) (lf 136354743648356) (lf 101166882259080) (lf 101166882259080)) (node (lf 52232641470535) (lf 1130500274499485732) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 828759099197227040) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1080990364876013670) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8486529212276024311894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556818464) (lf 138002266783818) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195179) (lf 122058139484230) (lf 3195179) (lf 3195179))) (node (node (lf 10805780631) (lf 1035927981933772854) (lf 10805780631) (lf 10805780631)) (node (lf 14295867589) (lf 1130507969201946632) (lf 14295867589) (lf 14295867589)) (node (lf 1621361844068098148) (lf 828747002958528520) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3359079)) (node (node (lf 2617548835) (lf 918834387998048310) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 1130494776001740822) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 6125039689778361270292) (lf 2056439) (lf 2056439)) (lf 15436144742))) (node (node (node (lf 1122437) (lf 131952939335792) (lf 1122437) (lf 1122437)) (node (lf 792728653582860428) (lf 8855401037858544992332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843413) (lf 138001058676774) (lf 1843413) (lf 1843413)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 136351522848888) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1035947769519194202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806339) (lf 134702925938750) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 999903577189695550) (lf 3178821) (lf 3178821))) (node (node (lf 155037179535378) (lf 1008918478797406284) (lf 155037179535378) (lf 155037179535378)) (node (lf 1468229559387799623) (lf 1130485979237498892) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 69826438324327) (lf 8781397851398063046664) (lf 69826438324327) (lf 69826438324327)) (lf 3391859)) (node (node (lf 1315106069256880132) (lf 1008906380545622070) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040845519) (lf 134700241584150) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 720658408449245206) (lf 8523817079) (lf 8523817079)) (lf 117656804900950)))) (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 16174948497) (lf 1130534358689366042) (lf 16174948497) (lf 16174948497)) (node (lf 25233924200) (lf 7674701301061115166742) (lf 25233924200) (lf 25233924200))) (node (node (lf 1302673) (lf 100066027978806) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 8486466160781729382484) (lf 16174686383) (lf 16174686383)) (node (lf 15101305037) (lf 138000118366250) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 8781505954281794551846) (lf 3293463) (lf 3293463))) (node (node (lf 1252047977019793426) (lf 981902378054402134) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 516129) (lf 1080989263351119972) (lf 516129) (lf 516129)) (node (lf 9003074083391570215076) (lf 1103496271471706186) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473749)) (node (node (lf 990878240020267148) (lf 1026943872423198816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 120410416439491) (lf 1130485979774369812) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792662138928) (lf 6493920523659648335884) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 98966248153112))) (node (node (node (lf 2483101701) (lf 8855392002071987912728) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 126458467762266) (lf 12416589991) (lf 12416589991)) (node (lf 1744981) (lf 1130514567882424352) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 6125057710773940551712) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940553) (lf 1080980469271363668) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740181) (lf 8412697199984778100822) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025195679) (lf 1130517867491098672) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 882809992917844030) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768329) (lf 126455380951142) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 1103469878763061256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163)) (node (node (lf 88521357631641) (lf 119858981978166) (lf 88521357631641) (lf 88521357631641)) (node (lf 121509793849485) (lf 1130517865612050452) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 8191102043237306908684) (lf 974947) (lf 974947)) (lf 136351522545784))) (node (node (node (lf 13221666949) (lf 1035911485635477528) (lf 13221666949) (lf 13221666949)) (node (lf 19999309867) (lf 136354877866086) (lf 19999309867) (lf 19999309867)) (node (lf 12618104422856248672278) (lf 1103489671851704356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 936849888300892192) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 136349911810154) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1035945569153761366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17248821471) (lf 138003608961118) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 999913478834339920) (lf 3211569) (lf 3211569))) (node (node (lf 101715631349909) (lf 14228553812) (lf 101715631349909) (lf 101715631349909)) (node (lf 14295801989) (lf 1103492968507588616) (lf 14295801989) (lf 14295801989)) (node (lf 1630361895557480490) (lf 720650711867850760) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309929)) (node (node (lf 6644097059) (lf 8855392018564662329398) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 1130500273559961622) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 8191075026037589147668) (lf 2056419) (lf 2056419)) (lf 1117004866834595916))) (node (node (node (lf 1155085) (lf 116560313417812) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1008918475173527628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1843353) (lf 134701315047462) (lf 1843353) (lf 1843353)) (node (lf 3244301) (lf 7674701308757696561188) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190661) (lf 100067101720630) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1080983765792981082) (lf 12416639129) (lf 12416639129)) (node (lf 15504023779) (lf 134703328313412) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 936853183077679166) (lf 3162439) (lf 3162439))) (node (node (lf 120407194820755) (lf 1008922876843917396) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613961) (lf 1130493675819008012) (lf 1613961) (lf 1613961)) (node (lf 13503584177088541573198) (lf 909828288926007304) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3375481)) (node (node (lf 12148056227) (lf 1035927976967716918) (lf 12148056227) (lf 12148056227)) (node (lf 62128917192781) (lf 1130493676758532122) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 828752501456273430) (lf 8523800679) (lf 8523800679)) (lf 136348502524010)))) (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (node (lf 1324114369164140578) (lf 131955623329876) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5704933443) (lf 1130494776672829472) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 999881586957139990) (lf 2056411) (lf 2056411))) (node (node (lf 1433735) (lf 14362574934) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 9150566961834990714964) (lf 16174686353) (lf 16174686353)) (node (lf 14832738461) (lf 134701583761450) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 8191264187117543702566) (lf 3490073) (lf 3490073))) (node (node (lf 100615985488019) (lf 1008926174841929818) (lf 100615985488019) (lf 100615985488019)) (node (lf 1597507) (lf 9150666050922397696102) (lf 1597507) (lf 1597507)) (node (lf 57731273482279) (lf 138002266128458) (lf 57731273482279) (lf 57731273482279)) (lf 3424599)) (node (node (lf 12819112095) (lf 1035953270701211748) (lf 12819112095) (lf 12819112095)) (node (lf 119860459299010) (lf 1130494775867523092) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192107185) (lf 666609715362562060) (lf 132507192107185) (lf 132507192107185)) (lf 963853892201398296))) (node (node (node (lf 4630618117) (lf 9150548914451132366872) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 125359358771296) (lf 11879620745) (lf 11879620745)) (node (lf 1531270608053633044) (lf 1130525562998865952) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018097) (lf 7674584212968361459744) (lf 17249018097) (lf 17249018097))) (node (node (lf 7674638256168252833928) (lf 117658214023254) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098979476296319124) (lf 9150566962934502342742) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8265145767599913156766) (lf 138000521297968) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326245) (lf 999903583229689918) (lf 3326245) (lf 3326245))) (node (node (lf 1261025489527685128) (lf 136350985601144) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11953868503918561476612) (lf 1103473177297993736) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440993)) (node (node (lf 123705863938193) (lf 12214681654) (lf 123705863938193) (lf 123705863938193)) (node (lf 130306155323533) (lf 137998642249748) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 936849886958714892) (lf 811059) (lf 811059)) (lf 963870384875814966))) (node (node (node (lf 1237127) (lf 12081004700) (lf 1237127) (lf 1237127)) (node (lf 11678351531) (lf 1032298) (lf 11678351531) (lf 11678351531)) (node (lf 16577650839) (lf 1103496268921569316) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 7231979448788838760480) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 136349911859320) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1117010363788755030) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304993) (lf 138004682702958) (lf 15101304993) (lf 15101304993)) (node (lf 3359031) (lf 1071978769453793374) (lf 3359031) (lf 3359031))) (node (node (lf 10805780617) (lf 15302295652) (lf 10805780617) (lf 10805780617)) (node (lf 125907840311429) (lf 1103503963624030216) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 828752500516749320) (lf 15906676941) (lf 15906676941)) (lf 3457387)) (node (node (lf 15235063971) (lf 8486466144289054965814) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1130511268676403222) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 8191102047635353419796) (lf 1859763) (lf 1859763)) (lf 1035944471588290644))) (node (node (node (lf 17985798157) (lf 126455918067814) (lf 17985798157) (lf 17985798157)) (node (lf 16040468655) (lf 1035940071595622476) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 1103496269055787046) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 828755801064947750) (lf 3162383) (lf 3162383))) (node (node (lf 117110136348821) (lf 14631141466) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 1026943868799320160) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 111057654333510) (lf 3293511) (lf 3293511))) (node (node (lf 119857371898002) (lf 1117009267901005908) (lf 119857371898002) (lf 119857371898002)) (node (lf 50033081294923) (lf 1130500272888872972) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436235982) (lf 1071957875511640072) (lf 131957436235982) (lf 131957436235982)) (lf 3473785)) (node (node (lf 125906229436579) (lf 1116992771602710582) (lf 125906229436579) (lf 125906229436579)) (node (lf 1513271053890756686) (lf 138001058578458) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986667575) (lf 747680006213517334) (lf 7986667575) (lf 7986667575)) (lf 10470227992)))) (node (node (node (node (lf 1597575) (lf 10201579544) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 123159664394326) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 1130500274231050272) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 1071939182069088278) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 1278058) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 8855473099850629562452) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701911) (lf 138001058758704) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 999890383721447462) (lf 3244315) (lf 3244315))) (node (node (lf 6715326495144419672198) (lf 119858311184474) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13624713411) (lf 136347898544234) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 138002668781648) (lf 61029808365607) (lf 61029808365607)) (lf 3440987)) (node (node (lf 14966579355) (lf 1080990366486626406) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 134702523645972) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 666609717644263436) (lf 132507057660081) (lf 132507057660081)) (lf 1278087))) (node (node (node (lf 9463472261) (lf 981868290106933272) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275492) (lf 15033417824) (lf 101166882275492) (lf 101166882275492)) (node (lf 14832803989) (lf 1103473179177041956) (lf 14832803989) (lf 14832803989)) (node (lf 3162371) (lf 747685503771656224) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 1026943870812586080) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1008923971389489238) (lf 1499191) (lf 1499191)) (node (lf 1004422578034032798) (lf 134703329247300) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260711) (lf 936856486981271620) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462613) (lf 963870387895713846) (lf 101715094462613) (lf 101715094462613)) (node (lf 14295802051) (lf 1130500272620437512) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642341) (lf 675614715594063880) (lf 66528037642341) (lf 66528037642341)) (lf 3391845)) (node (node (lf 1008894837821505680) (lf 7822338321638029361206) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8707800064226900869260) (lf 1130491477466808342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 6124994653782087483412) (lf 2056437) (lf 2056437)) (lf 100064618856502))) (node (node (node (lf 145137145552900) (lf 117659288174678) (lf 145137145552900) (lf 145137145552900)) (node (lf 97318390292621) (lf 7896161338824648720460) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843415) (lf 1130534359360454692) (lf 1843415) (lf 1843415)) (node (lf 3178761) (lf 936836688792567840) (lf 3178761) (lf 3178761))) (node (node (lf 1243039678052057092) (lf 119858848432218) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9445746397716005126304) (lf 1130514569895690302) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277119) (lf 8191237178713918963774) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 16644472952) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 1130534357481406472) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 7453232278088559411208) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 8338730055520019054755) (lf 9150566945342316298294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 1103496267982045206) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 101165002719252) (lf 2007269) (lf 2007269)) (lf 1008923973335646294))) (node (node (node (lf 112710479093893) (lf 12080873598) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 1080976068272013388) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029675210) (lf 134701315325990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 101166210400294) (lf 3293455) (lf 3293455))) (node (node (lf 7822230220957885309074) (lf 1409130) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 174830805049398) (lf 1080987064327864416) (lf 174830805049398) (lf 174830805049398)) (node (lf 1603338648727339076) (lf 134704133701702) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342667) (lf 1071978764487606342) (lf 3342667) (lf 3342667))) (node (node (lf 121506572230797) (lf 1026938374865059926) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979639883) (lf 1130511268005314572) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 8781505937789120135176) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3219847)) (node (node (lf 12148056197) (lf 123158993305676) (lf 12148056197) (lf 12148056197)) (node (lf 16174948559) (lf 134700509741082) (lf 16174948559) (lf 16174948559)) (node (lf 16577781975) (lf 855785094336987158) (lf 16577781975) (lf 16577781975)) (lf 954857689203769368))))) (node (node (node (node (node (lf 548869) (lf 1026919681288339480) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 136353133035596) (lf 125905692565637) (lf 125905692565637)) (node (lf 132505178579089) (lf 1130525562596212762) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307161192) (lf 101165136936982) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 918828891648401540) (lf 1008906382558887990) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 20402012209) (lf 8043744303011894837332) (lf 20402012209) (lf 20402012209)) (node (lf 14832853205) (lf 138001058709546) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 1071957877524906022) (lf 3162391) (lf 3162391))) (node (node (lf 47832447000599) (lf 1026937274816561236) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015575691422) (lf 1080989262411546724) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260036) (lf 16845176902) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375445)) (node (node (lf 720662262378037388) (lf 1035947773143072858) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113813212455107) (lf 134699570495500) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849)) (lf 3441023))) (node (node (node (lf 1089541) (lf 9150503878454858579992) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 14362329174) (lf 11879637157) (lf 11879637157)) (node (lf 14430134419) (lf 1130511269347491872) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 882806692369694746) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 1035940074951065676) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1080980467258097748) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357932669026382) (lf 138000521019440) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211553) (lf 101166881488944) (lf 3211553) (lf 3211553))) (node (node (lf 1253401) (lf 126455380787302) (lf 1253401) (lf 1253401)) (node (lf 1017928978064244931) (lf 1103464381204840456) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (lf 3244383)) (node (node (lf 1318945) (lf 112162400469046) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 137998641971220) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107209818288) (lf 828752500785184780) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 116560313245780))) (node (node (node (lf 11074117765) (lf 9150611964845915668504) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 15301853284) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 134702523777060) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 1117019161895043174) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8855464093750886432854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556703776) (lf 134704134553680) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244331) (lf 12348883014) (lf 3244331) (lf 3244331))) (node (node (lf 101715094462601) (lf 100067638591542) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369609413) (lf 1103489669972656136) (lf 15369609413) (lf 15369609413)) (node (lf 61030076604459) (lf 6125039683181291503624) (lf 61030076604459) (lf 61030076604459)) (lf 3457383)) (node (node (lf 2885984291) (lf 8412670160794827784246) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 1103475377260806166) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 828750302298767380) (lf 2023651) (lf 2023651)) (lf 16644104312))) (node (node (node (lf 10268844169) (lf 100067639001142) (lf 10268844169) (lf 10268844169)) (node (lf 1062946280693907620) (lf 9150548943038434689100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2040021) (lf 1103486373450989606) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 855785095276511268) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283283) (lf 12081004670) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 1080983764853407834) (lf 12416639157) (lf 12416639157)) (node (lf 6778806307) (lf 138001460822078) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 104460584534078) (lf 3195205) (lf 3195205))) (node (node (lf 87421711769747) (lf 1035940076561678412) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736550504854511682) (lf 1130488178260787212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61030076833871) (lf 855785093397463048) (lf 61030076833871) (lf 61030076833871)) (lf 3424627)) (node (node (lf 1315106069256880132) (lf 8486529194683838267446) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978771065200842) (lf 137998776467478) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495)) (lf 1117018060974129252)))) (node (node (node (node (lf 1161964990027153412) (lf 116558433779736) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (node (lf 8855446076609906966672) (lf 1103472079396962336) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17249018103) (lf 855766399552307222) (lf 17249018103) (lf 17249018103))) (node (node (lf 1433745) (lf 1080963976596946998) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 8855401042256591503444) (lf 11879686289) (lf 11879686289)) (node (lf 15101304989) (lf 1130514568553513002) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 909818389160575014) (lf 3326231) (lf 3326231))) (node (node (lf 1252047979033059346) (lf 1008923975818674262) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4228259873) (lf 1117018060370149476) (lf 4228259873) (lf 4228259873)) (node (lf 1099008066820014244) (lf 1130517869235929162) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490133)) (node (node (lf 990879889489035404) (lf 1035951071677956192) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982156300482) (lf 1103469879568367636) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1657386792661942320) (lf 828743704692031500) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 819738704125280280))) (node (node (node (lf 4630585349) (lf 8043744270026546003992) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 14630600794) (lf 11879637129) (lf 11879637129)) (node (lf 46734814781461) (lf 1103496268653133856) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640382) (lf 828752502127362080) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879587985) (lf 1008923974744932438) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8486484176279750525014) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025162911) (lf 1103503966308384816) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178789) (lf 104465953243198) (lf 3178789) (lf 3178789))) (node (node (lf 18143619751945) (lf 131952938975338) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412128261) (lf 1130491476527284232) (lf 46734412128261) (lf 46734412128261)) (node (lf 130857387704486) (lf 6124949611188743929864) (lf 130857387704486) (lf 130857387704486)) (lf 3342687)) (node (node (lf 123705863954589) (lf 123157516910646) (lf 123705863954589) (lf 123705863954589)) (node (lf 130305886871693) (lf 1103503964429336596) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 855785093665898508) (lf 974931) (lf 974931)) (lf 12080701566))) (node (node (node (lf 13221798021) (lf 1116976278525526040) (lf 13221798021) (lf 13221798021)) (node (lf 163834346430498) (lf 15436071014) (lf 163834346430498) (lf 163834346430498)) (node (lf 12618104419007622332438) (lf 134701180829732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326211) (lf 999900283084193824) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 10470015082) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1035945570495938646) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321377) (lf 16443179112) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 114361558171728) (lf 3244337) (lf 3244337))) (node (node (lf 10268876937) (lf 14362771542) (lf 10268876937) (lf 10268876937)) (node (lf 15369543813) (lf 1130514566271811592) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 7674566185375712411656) (lf 16175177957) (lf 16175177957)) (lf 3342697)) (node (node (lf 11208532131) (lf 9150539923744552026166) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 134702523662358) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 720657311219318804) (lf 2056403) (lf 2056403)) (lf 963886877550231636))) (node (node (node (lf 17985282052) (lf 117659825045590) (lf 17985282052) (lf 17985282052)) (node (lf 11879702699) (lf 8486529206778466173004) (lf 11879702699) (lf 11879702699)) (node (lf 2039961) (lf 137999849930790) (lf 2039961) (lf 2039961)) (node (lf 3260685) (lf 8191210142822503530532) (lf 3260685) (lf 3260685))) (node (node (lf 117110136316053) (lf 13691617356) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622839) (lf 1117012562812010586) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 138001863196740) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 999903577860980798) (lf 3211591) (lf 3211591))) (node (node (lf 86871888846994) (lf 1026937275353432148) (lf 86871888846994) (lf 86871888846994)) (node (lf 1712265) (lf 1130494775330652172) (lf 1712265) (lf 1712265)) (node (lf 13503584177088541540430) (lf 936849886690279432) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3408249)) (node (node (lf 15369281699) (lf 1035927978309894198) (lf 15369281699) (lf 15369281699)) (node (lf 1513262256791076940) (lf 1130494776270176282) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8523800663) (lf 738672806958759958) (lf 8523800663) (lf 8523800663)) (lf 1117024658043895920)))) (node (node (node (node (lf 1597573) (lf 10201415704) (lf 1597573) (lf 1597573)) (node (lf 161635054829607) (lf 136353669906516) (lf 161635054829607) (lf 161635054829607)) (node (lf 6107619411) (lf 1103475377931894816) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 8191264178321450680342) (lf 2105595) (lf 2105595))) (node (node (lf 1695879) (lf 14631010394) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 8486511196778003169364) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 138000118644778) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 909818391173873702) (lf 3522841) (lf 3522841))) (node (node (lf 118208171532435) (lf 1026940573351444570) (lf 118208171532435) (lf 118208171532435)) (node (lf 4765294659) (lf 1080990362862747750) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1130534361910591562) (lf 61029942616135) (lf 61029942616135)) (lf 3490135)) (node (node (lf 14966595743) (lf 1080989266974998628) (lf 14966595743) (lf 14966595743)) (node (lf 119860593516738) (lf 1130496974890811412) (lf 119860593516738) (lf 119860593516738)) (node (lf 141303419363537) (lf 7453151215494289850380) (lf 141303419363537) (lf 141303419363537)) (lf 1008889888475185176))) (node (node (node (lf 2483200005) (lf 963853891597418520) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 126458870415456) (lf 12416491657) (lf 12416491657)) (node (lf 186922681532436) (lf 134700912672800) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018081) (lf 738678306798600224) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1080981568782991446) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 981902374967394390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008928926708973726) (lf 1130534360165761072) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162407) (lf 104465953521726) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527668744) (lf 12215287862) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11953940561512599404548) (lf 1130494775062216712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243941) (lf 6124994647185017716744) (lf 62129454243941) (lf 62129454243941)) (lf 3490145)) (node (node (lf 725166411895472272) (lf 131953610063926) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 130305886822541) (lf 1130534358286712852) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 101164465848332) (lf 679987) (lf 679987)) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 100067102130230) (lf 1368199) (lf 1368199)) (node (lf 11544125602) (lf 136355548954736) (lf 11544125602) (lf 11544125602)) (node (lf 122609976631447) (lf 1130525563267301412) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795))) (node (node (lf 46730922074131) (lf 100067639132214) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841239) (lf 8412724223781565628506) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821457) (lf 1130511271360757822) (lf 17248821457) (lf 17248821457)) (node (lf 3424567) (lf 130854232637544) (lf 3424567) (lf 3424567))) (node (node (lf 12416458905) (lf 15436513382) (lf 12416458905) (lf 12416458905)) (node (lf 125908377182341) (lf 1130525561388253192) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909)) (lf 3162479)) (node (node (lf 11476983971) (lf 9150548930943806783542) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 134700241305622) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691)) (lf 1117009264881107028))) (node (node (node (lf 95118293082253) (lf 12080873578) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8855473095452583051340) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 1130517866820010022) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283269) (lf 15033794656) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116994424628740248) (lf 1035951068054077536) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1035953273856082082) (lf 134703328591940) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 1071967769371164742) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397525) (lf 116560313172052) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829174317131) (lf 134702523580428) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235950) (lf 7674701293364533772296) (lf 131957436235950) (lf 131957436235950)) (lf 3506553)) (node (node (lf 12148121765) (lf 116561923440716) (lf 12148121765) (lf 12148121765)) (node (lf 14027448525) (lf 1103486372645683226) (lf 14027448525) (lf 14027448525)) (node (lf 16712130791) (lf 7674593214670058078230) (lf 16712130791) (lf 16712130791)) (lf 963856092365504536)))) (node (node (node (node (lf 1335443) (lf 7822338305145354944536) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 125358687682646) (lf 12282355879) (lf 12282355879)) (node (lf 14295916739) (lf 134702523744288) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 7674566195271317061658) (lf 2105581) (lf 2105581))) (node (node (lf 927837191354318982) (lf 16107405424) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1378131176212152338) (lf 9150621005030519259220) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 52232909938767) (lf 1130507971886301232) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 8781650069469870669862) (lf 3277083) (lf 3277083))) (node (node (lf 7895918115861830975622) (lf 1035951071141085280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161584323) (lf 1117024657439916144) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 1130534362313244752) (lf 56631493189671) (lf 56631493189671)) (lf 3473755)) (node (node (lf 12819095703) (lf 1117019163505655910) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 138001058529300) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 8781316788803793485836) (lf 141303419117745) (lf 141303419117745)) (lf 117658214260822))) (node (node (node (lf 10000343173) (lf 9150593950447406153752) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 126459138850916) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295802005) (lf 1130494776941264932) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 7674593220167616217120) (lf 3187075) (lf 3187075))) (node (node (lf 5570224147) (lf 123155772325984) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 8855446079352376918102) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 16443179078) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 999906881764573252) (lf 3309863) (lf 3309863))) (node (node (lf 10268893333) (lf 981884786405228598) (lf 10268893333) (lf 10268893333)) (node (lf 15369543875) (lf 134702523547656) (lf 15369543875) (lf 15369543875)) (node (lf 1621357445551800420) (lf 8191029983444245594120) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424613)) (node (node (lf 1008894837821472912) (lf 7896125297933001785398) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854109071898132620) (lf 1103472078725873686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267)) (lf 14228185172))) (node (node (node (lf 17716813828) (lf 125355869569124) (lf 17716813828) (lf 17716813828)) (node (lf 95119232770189) (lf 8486457149184428113996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950551) (lf 1130496976098770982) (lf 16711950551) (lf 16711950551)) (node (lf 3211529) (lf 7674755349754201849888) (lf 3211529) (lf 3211529))) (node (node (lf 86321931657363) (lf 123157383315552) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 1026940570264436826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 1130517868430622782) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 882809987549134910) (lf 3350935) (lf 3350935))) (node (node (lf 18924920850) (lf 1474686) (lf 18924920850) (lf 18924920850)) (node (lf 1468220762757849154) (lf 1103463281961631756) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856929895) (lf 7674593206973476683784) (lf 62129856929895) (lf 62129856929895)) (lf 3457393)) (node (node (lf 1351717) (lf 981884782781349942) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 1130517865746268182) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 828747003898052630) (lf 2007253) (lf 2007253)) (lf 1035945571099918422))) (node (node (node (lf 112711552835717) (lf 12215091254) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 112158642618444) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675162) (lf 137999850209318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 7822230218758660702340) (lf 16107536496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015575691422) (lf 1117015861346893920) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603338648727339044) (lf 138002668585030) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178833) (lf 1071967769371410506) (lf 3178833) (lf 3178833))) (node (node (lf 88521223348365) (lf 1035945574119817302) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979607107) (lf 137998105100300) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 74773770584072) (lf 131407076245678) (lf 131407076245678)) (lf 3416479)) (node (node (lf 15369412773) (lf 125358016593996) (lf 15369412773) (lf 15369412773)) (node (lf 15101206733) (lf 137999044624410) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 882806692101259286) (lf 16577781943) (lf 16577781943)) (lf 819754098428919832))))) (node (node (node (node (node (lf 286739) (lf 1035926880543096856) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 13691240524) (lf 125906229436549) (lf 125906229436549)) (node (lf 16175079633) (lf 134700510019610) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161192) (lf 1071957876451164182) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2211918) (lf 1026920781068402742) (lf 2211918) (lf 2211918)) (node (lf 11879702701) (lf 8265105231896812109908) (lf 11879702701) (lf 11879702701)) (node (lf 14832853197) (lf 1130507971483648042) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7231979452087373643814) (lf 3227927) (lf 3227927))) (node (node (lf 47832446984211) (lf 116559776137300) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015575691422) (lf 1117018059967381604) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260004) (lf 134706147213382) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391829)) (node (node (lf 990879889489084564) (lf 1080983769416859738) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454063665) (lf 6124985642184786214924) (lf 62129454063665) (lf 62129454063665)) (lf 3473791))) (node (node (node (lf 872488965) (lf 8412670144302153367576) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 123159932829786) (lf 12416508069) (lf 12416508069)) (node (lf 14698569923) (lf 134700912394272) (lf 14698569923) (lf 14698569923)) (node (lf 1153058959936815324) (lf 936849887898239002) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10805715081) (lf 1080976071224852556) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1117009264277127252) (lf 12282388627) (lf 12282388627)) (node (lf 12913288357382577635406) (lf 1130514568956166192) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244321) (lf 101166881767472) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 1080990365949755494) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 134706147213416) (lf 135805726941351) (lf 135805726941351)) (lf 3277151)) (node (node (lf 6509830169) (lf 116560447045686) (lf 6509830169) (lf 6509830169)) (node (lf 130305886871749) (lf 1130514567077117972) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153054011731607728) (lf 828753600296828940) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 117659824873558))) (node (node (node (lf 13221601413) (lf 1026904286380720152) (lf 13221601413) (lf 13221601413)) (node (lf 19998793762) (lf 15435907174) (lf 19998793762) (lf 19998793762)) (node (lf 52232641372183) (lf 138001058660388) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 882806692772347936) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 126454307209318) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 9150611998930776129622) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321437) (lf 138002669437008) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 130854232637510) (lf 3309867) (lf 3309867))) (node (node (lf 10268893321) (lf 100067638755382) (lf 10268893321) (lf 10268893321)) (node (lf 13758931077) (lf 134699301781512) (lf 13758931077) (lf 13758931077)) (node (lf 1630363545429098570) (lf 828750301493461000) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3178857)) (node (node (lf 2886000675) (lf 8486457137089800208438) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 1130496975025029142) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 720657308937617428) (lf 2023635) (lf 2023635)) (lf 1106046))) (node (node (node (lf 1187977) (lf 1474716) (lf 1187977) (lf 1187977)) (node (lf 1062946280693907596) (lf 981896877409255500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1745049) (lf 1130507971215212582) (lf 1745049) (lf 1745049)) (node (lf 3178765) (lf 1071957877390688292) (lf 3178765) (lf 3178765))) (node (node (lf 86321931657349) (lf 12215222326) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 1117012562409242714) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181492323) (lf 1103512763341062206) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 8191264200311683235902) (lf 3227973) (lf 3227973))) (node (node (lf 120407194837147) (lf 1080976072835465292) (lf 120407194837147) (lf 120407194837147)) (node (lf 1712325) (lf 1103469879031496716) (lf 1712325) (lf 1712325)) (node (lf 69826438324303) (lf 882806691161735176) (lf 69826438324303) (lf 69826438324303)) (lf 3506547)) (node (node (lf 160535408844804) (lf 1026920777712959542) (lf 160535408844804) (lf 160535408844804)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 720658410730946582) (lf 8121147479) (lf 8121147479)) (lf 1117019160485757030)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (node (lf 161631833481250) (lf 126458065109076) (lf 161631833481250) (lf 161631833481250)) (node (lf 5839167571) (lf 1130493677161185312) (lf 5839167571) (lf 5839167571)) (node (lf 17249018041) (lf 8191237156723686408214) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695889) (lf 13691486284) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 9150548947436481200212) (lf 16174686381) (lf 16174686381)) (node (lf 14832804045) (lf 1130517867088445482) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 936839987327451174) (lf 3408153) (lf 3408153))) (node (node (lf 100615582834835) (lf 1026938374328189014) (lf 100615582834835) (lf 100615582834835)) (node (lf 401441) (lf 1117019159479009382) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 10805829787) (lf 1117015864970772576) (lf 10805829787) (lf 10805829787)) (node (lf 113263389532354) (lf 1130491477332590612) (lf 113263389532354) (lf 113263389532354)) (node (lf 1657386792259289136) (lf 7010429357724455305228) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 10201653272))) (node (node (node (lf 1409392645) (lf 8265105198911463276568) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 131956025983066) (lf 12416508041) (lf 12416508041)) (node (lf 186922681647172) (lf 1130517866417356832) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563509310) (lf 7010501426313609642016) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027071633) (lf 1026938373254447190) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 981902373625217110) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099679) (lf 1130525564072607792) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195173) (lf 909831590682116158) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527685140) (lf 1117024660526923888) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 55530505150469) (lf 1103472077786349576) (lf 55530505150469) (lf 55530505150469)) (node (lf 135255434215590) (lf 6124985639985762959368) (lf 135255434215590) (lf 135255434215590)) (lf 3375457)) (node (node (lf 88521223381137) (lf 125356540198966) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912724033677) (lf 1130525562193559572) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899)) (lf 12214919222))) (node (node (node (lf 7231862348606289805445) (lf 9150666008041444212760) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218878664867) (lf 16107044970) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134423) (lf 137999715713060) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 101165808025632) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1117024659453182064) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1117010363385987158) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025113761) (lf 16845832296) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326257) (lf 1071971072872398928) (lf 3326257) (lf 3326257))) (node (node (lf 12416393365) (lf 14631207002) (lf 12416393365) (lf 12416393365)) (node (lf 125908377247941) (lf 1103496267042521096) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 8191075019440519381000) (lf 16175177933) (lf 16175177933)) (lf 3391851)) (node (node (lf 11476967587) (lf 8043744286519220420662) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 138001058545686) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 828753600833699860) (lf 2056371) (lf 2056371)) (lf 1008922873824018516))) (node (node (node (lf 147339658502148) (lf 123157383184480) (lf 147339658502148) (lf 147339658502148)) (node (lf 11879702695) (lf 8855464088253328293964) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867253227672) (lf 1103492970520854566) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3293453) (lf 855774096133701668) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626117) (lf 14228488276) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 8486529217773582450784) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 1130517868833275972) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 8781650082664010203198) (lf 3227975) (lf 3227975))) (node (node (lf 119857371906203) (lf 1035944474608189524) (lf 119857371906203) (lf 119857371906203)) (node (lf 13960249480) (lf 1130496974353940492) (lf 13960249480) (lf 13960249480)) (node (lf 132507192058063) (lf 999900281473581064) (lf 132507192058063) (lf 132507192058063)) (lf 3424633)) (node (node (lf 99517413499043) (lf 1080963973644107830) (lf 99517413499043) (lf 99517413499043)) (node (lf 1513271052884099148) (lf 1130496975293464602) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8523800631) (lf 738672809240461334) (lf 8523800631) (lf 8523800631)) (lf 136348502573176)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (node (lf 1324114369164140578) (lf 14228111444) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5839151171) (lf 1130496975696117792) (lf 5839151171) (lf 5839151171)) (node (lf 2056429) (lf 8191291199919214952470) (lf 2056429) (lf 2056429))) (node (node (lf 1433759) (lf 15033663584) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1008922873220038740) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 8781559997477323096102) (lf 3162395) (lf 3162395))) (node (node (lf 118209782145171) (lf 1035947772606201946) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 1117019159881777254) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130525566220091472) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 10671579287) (lf 1117018063994028132) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 1103478675661520916) (lf 1679437) (lf 1679437)) (node (lf 141303419363505) (lf 7674512144379207122956) (lf 141303419363505) (lf 141303419363505)) (lf 83571944439832))) (node (node (node (lf 4630683653) (lf 8265123213309972791320) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 15033253984) (lf 12416589961) (lf 12416589961)) (node (lf 14295916693) (lf 137999447556128) (lf 14295916693) (lf 14295916693)) (node (lf 17248952545) (lf 828753601639006240) (lf 17248952545) (lf 17248952545))) (node (node (lf 1543675923) (lf 117658214187094) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 8412724221582542372950) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 134702926594110) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 1071961177267748926) (lf 3211559) (lf 3211559))) (node (node (lf 88520954929301) (lf 918834391621926966) (lf 88520954929301) (lf 88520954929301)) (node (lf 11953940565910645915652) (lf 1130496974085505032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 136351656640566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8707854109071898132676) (lf 1130488178931875862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1666396739890462770) (lf 8191210129628363997196) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035927978913873974))) (node (node (node (lf 1122313) (lf 1409180) (lf 1122313) (lf 1122313)) (node (lf 11678343330) (lf 16107159664) (lf 11678343330) (lf 11678343330)) (node (lf 1108007568553951382) (lf 134701181108260) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 855771897110446112) (lf 3547567) (lf 3547567))) (node (node (lf 1243006692703223812) (lf 1474732) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206689) (lf 134702925660222) (lf 15101206689) (lf 15101206689)) (node (lf 3522871) (lf 882809985267433534) (lf 3522871) (lf 3522871))) (node (node (lf 12416393353) (lf 1474666) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172895966150788) (lf 134699302060040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906480301) (lf 7231871349203642138632) (lf 15906480301) (lf 15906480301)) (lf 3285391)) (node (node (lf 12013887651) (lf 963870384271835190) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 137998776188950) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 936849887495585812) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116557293273172))) (node (node (node (lf 112710479126669) (lf 131953476206704) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 9150621000632472748108) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350219) (lf 1103503965637296166) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 6641530511650192507012) (lf 15302230116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 1117015860944126048) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 999913472794427462) (lf 3162443) (lf 3162443))) (node (node (lf 88521223397517) (lf 981902378591273046) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979623499) (lf 138001058463756) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 8191210127429340741640) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3539321)) (node (node (lf 11611185285) (lf 117661435084876) (lf 11611185285) (lf 11611185285)) (node (lf 132505178595533) (lf 1130507970409906202) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 8191102048734865047574) (lf 16712130775) (lf 16712130775)) (lf 1026906487148806168)))) (node (node (node (node (lf 1597587) (lf 7896125281440327368728) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 14362165334) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 138001058627616) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 16644276344) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 1035944470984310868) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451415) (lf 1103489672657010736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 8781505956480817807402) (lf 3293467) (lf 3293467))) (node (node (lf 7896026202252887867526) (lf 123156846067808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 134705073422430) (lf 61029808136231) (lf 61029808136231)) (lf 3490139)) (node (node (lf 14966579351) (lf 126455917822054) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 1103486372243030036) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837136) (lf 828744804203675660) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 136349911933048))) (node (node (node (lf 11074084997) (lf 1008889887871205400) (lf 11074084997) (lf 11074084997)) (node (lf 101166211170440) (lf 15301689444) (lf 101166211170440) (lf 101166211170440)) (node (lf 9003002017000365523092) (lf 1130496975964553252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 8191102054232423186464) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1035953269090599012) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 9150593984532266614870) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332689952801) (lf 16845832262) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 1071964475802632260) (lf 3326247) (lf 3326247))) (node (node (lf 88520954929289) (lf 1008906384169500726) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 138001058430984) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621361843598311524) (lf 675614717875765256) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3457381)) (node (node (lf 1008894837687255184) (lf 8486421108292781178934) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8707854107422429315212) (lf 1130493676490096662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 675621312663830548) (lf 2007251) (lf 2007251)) (lf 14362402902))) (node (node (node (lf 145137145552900) (lf 126455381196902) (lf 145137145552900) (lf 145137145552900)) (node (lf 97318390243469) (lf 8043744298613848326220) (lf 97318390243469) (lf 97318390243469)) (node (lf 2040023) (lf 1130500274633703462) (lf 2040023) (lf 2040023)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190675) (lf 126455918198886) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 1035947768177016922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 1103503967247908926) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 8781532989073698357310) (lf 3522881) (lf 3522881))) (node (node (lf 155037179535378) (lf 954875283268862028) (lf 155037179535378) (lf 155037179535378)) (node (lf 1468229558850871362) (lf 1130484879725854732) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 69826572574827) (lf 8191102041038283653128) (lf 69826572574827) (lf 69826572574827)) (lf 3482023)) (node (node (lf 160531180961796) (lf 8412724203990356328502) (lf 160531180961796) (lf 160531180961796)) (node (lf 14966972619) (lf 1103503964563554326) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 6125039690877872898070) (lf 2007221) (lf 2007221)) (lf 1080981567373705302))) (node (node (node (lf 112711552966797) (lf 918834390011314230) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 9150666036628746534988) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029609626) (lf 1103512761730449446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 936849888703545382) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957885309060) (lf 16644407416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819284142) (lf 1035953265735155812) (lf 12819284142) (lf 12819284142)) (node (lf 13134550210374361710628) (lf 134705073340486) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211601) (lf 999913473465630800) (lf 3211601) (lf 3211601))) (node (node (lf 121506840682645) (lf 1080981570393604182) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175256455500821782594) (lf 1130514566540247052) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1974385) (lf 5534689831825006821388) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 15369281669) (lf 126457528238156) (lf 15369281669) (lf 15369281669)) (node (lf 16174948557) (lf 1130514567479771162) (lf 16174948557) (lf 16174948557)) (node (lf 16577650871) (lf 101165136658454) (lf 16577650871) (lf 16577650871)) (lf 12080840728))))))
set_option maxRecDepth 524288 in
private def p33441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169480d90130d72191433b8a490b0a33f41ea8086a03731d42c28a489f173e2c14250198c7a19cc0435017842240560e08256a027071c108501186320d7a7cec6131f39403e2e785c305be0bfa806c319088e0d92801cccf18be400c0a5500b8c8a402633b8086a00f147c1af5005803a095a801cfff010e19dc32286b91f1e083c7c881c11906400613b82569fff0f546524ffd815e135c0de4ffb8a8a0c642398382926313340de492d924e24c44964ccf999e052a498c5631261333e13d891b0606068464d8ccb07ae021c339863d0d920a142c18cce9f5f02d405d8faf17dd3fe602c800102113fde33486cb8ef61b2a7fac3d901393fbe7f780869fe71da43434ff18d0e1da433b4fef8cf23fb67a481089fd700141af4fe98a8a2f627f3c7790d093f960158fe382563f8602c8f89810e3e2432d4fdf888e04327eec91b19091a763ab869c9fb719047ebc675010d3e060ea825682973e040a54fb38a1e0d9248dc2cf05fd052e640814b196a09c4181891b1f66096c64b81a11a4a1d747e4c0870cee191435c8fa68297052c62d8c810386246c30b828304ca3f4c13b825700323f241e1875d013a06846924fd3810e19dc32282ff0d720aec107414b9f66246c12e8c9702960684692875d010e19dc32286b91f0232047d3cf911f1f0aec17f4f819f020bfa7c2c27b06053df67be86b482973f5c0928fb305fe0aec48d825d192e052c31e86850d6a3e4464082d717ce3e14084414b9fae049417f8fd316b63e3c61c85cf0b86196c02c8fa700522ed4181814b1fb309ec16f4fd785fe0aec7d9891b1fa62d6c7c78c3904ba325c7e48303036a09ec0be8c81176a3e4401486b50c7a196c02c8cd302520b445f34fd582ee3ee27d3c125026e01640148bb49f1f3e3c7e98b5a9f1f0c0c13d8c8105fe3ecc48d825d192e071c15d8fa71f1d3f4e11a8cd29f9f1de435a4fb392363f2c7de8c390c2e3f3c1348fd5034206740cc8d2517ce302c7d9812b1fa53ece3ae8fb29fab246c7dd8fca9fa708cc5ad4fd18ef61a627e7cb8712363f2c138861304b2095c62d801d004200c47d78c0b00da199c31e8697060602640d0819d072a34945f38d1501763f36239815e9f97185c133826b04ee3f1a7e4c08b011a0c0a7e3c1cf04ad3cbe1cb861307520e946848cf71a3a0f1c18a8fc31a4a0f7c25b84bb097a11047974fc58ef21baa7e1c3c7010e19cc33b863d0c8a1bf437783ed092e0d727e0c6991f7f1dec33a4fbd83263eee13883028d471a8c0d44fb98c2605ba7dbc65b00b13ed60c983029f6702ec04386730cea19dc31e86410c8a1a8c34c86871f6306a40af849702153ebe0cc8f829f5b02fc08d4fab8c8a197c0304fa7841e1ad431e865b1f4e04ac7d4c00100b13e9e09581091f4b083c34487570d753e7e0848f9580b23dfe3428f7d8ef2196a787c77b0cfd246e17f8f7d0c263dfc48d8f9f060609ec17f8f95192e173c2e182f717ce0b7c7d282ed0bda24643168f0f1e153e7e30985cd0b8606840ce8d2517ce342422b844712153dfe7bf89009f3b0e941c84f7f9efe3e743098be71f3e3494181809b04ee12ec64b84411f4b3e947c2c0b501763e127d2c2ff06060aec13d810d19023e8e34581c7041e3e8632586bc9f3f127c24a85cd0b86115c4784f9d8c32185430985cd0b8602640d0819d0332064c6928c0b093e12642398d150722115c42d890d03120e9426d4f9b8f061d3e3be874e9f331af4043864b0cf53e5e3098f8c9f2b09dc1294f9385a20bfa7c8c1c7041d3e3e7be8be69f1b031c0b94f8b810e1b247c4c7790ce51d761e98d088ca7194c3ae4f879e1e18127c2cc0b1f07184c0b94f138bc63c4a7c0c2cf19a53dfe17f8f7d85a2334a180c3fd0b3d0bfe180809705fd3dee13f857d0daf026418146578cae1b5a7bcc4310cab1c3430486550ee9196632c877e9eef178c3174f758bbe3dd232cc6590ed618227bac29f05653dce0d083031ee3026c25c4f6f8bb218cc3084f6d9ec2130a7b5c5e30c113da60e880229ecf069c2614f658e1210c27b1c5ef0c5d1b4e3c086d29ec31c1c3be87309ebf041416247658eca16da384c7710e111a4e32a86928e2f1c143c087168ca3194436a82c49ebb1c14388c7810e213d6e2eb84f5803a007c27a4f598be604142254f5784ea09423adc77f0f021d6a7aac4c11ea71dbc3b887329ea317bc17c82c294ff103c2174a7194e229fc29a853b14ed29fe53f853714e929c65388a6f0a7229b27a7c9fd140a14ec5014f4d850a1ad43bc86c89e971bc47a4c7570d11074e04a802283a307440e985d69e8f029c0c88f45827e06d27a1c59f0b5209cc7a0c3e301393cfe1ed8f3d832a12ca79dc3c507e13ce60538191027e06da79bc4711e463c9a390c7790e413cd609b80bf01f13cce24583c0837f022404881ba837306fc04581b89e63155c3134f2f86ba0fb4796c6eb1e571de437e4f2984e615ea793cb4d08e62d52792c5df03fa1432790c195036912d618d8f20896312d404c84b09e47065426783db096d3c861d083d907193c7e10381f300453c7624986269e3709e41294f198c0e13f478bc76d0e771df439d4f158916189a204c3f908120272789c6071e2318b4787c76b1e1b1e043bf4f0b8bce1822784c5e90c113c1e20e841f00453c160ea827504453c0e24b841508e9) (ReplayFast.packedGroup 6 0x1b1c395866ea08b028c12f9044a143075413a8256a13f1cac324509d97c218a45f3509b8eae19e2847c5990af142362088f78a0b73d4c26147198efa1c623b7c7710edd3d3633d808695772fdc7cb8bd08e2b1c5439b87888e0f1df438346cba0b63d34846908f193a1b2c04b809903362aec6705099a13233a255dcabb19d215e42bf8f8b212f0f4c66c4abb87ae426a365cf97211e425c64e86190c2605cc0b7801d002e007c060818d213e1b2c55d8ce921360f0c1e8839519b52aee6118bd10c32170c30a85cd20860f741f18cdd19c2136c66c8457097e111c55d50438c2a185c04e8579014a16a2365cc9d190e184c04d839519b6427413e8c672086071c28782490ae61b0c2bf86caa13b327484e8ce8a13f184c841825700fe026c13c839119d2336c84ec3d121373e2c84cc58319c9425e8478613031e05cc7ea801d003e03045bc8ba1005e01b433486670ef61de433a86c1212e095c04d8279072a33a466d83d1010d425e6438249038e07146338c49044e32e284ac257190d423e7cb85cf0b86185c47d909305c60b7410e8f81211d424e8498a52a1231614527508d9e9a2fdc52982f913662fcc1728956a0cf3e44107901517dd3d3682d907b0c8242345f8906717da0bfc1818f7b057602642878579042a15fc7a6508f844e099282dc5cf0b86294c47d828f050e293c82d908f1f2e425416e9090a12b293c52985bb0b9e172c2e18617045608c41718507136628fc17c8ce50a6a14bc523508f94a616ec2e5861717ee0be44d98bf304620bb4604850714a214ec51f505b860606645f98fbd17d241ec82d823720a2423c40a509385f226ca848c9b305f232e2847cbb702562ca2846d07b2117066418150898bda126c3175087a0ae336a842ccdb07a233a2841c25504a6007404b8f82a10300b402e507f8a6e3c627cbc1971f2d05c63098170a0fb184c013802916f22e840b8c0c102f205c283dc27f20f309c4320507784fe0c0a7bbc12b02522e3c7ea8b5e8eff1e043bf8f768cff19fc3bd865ca0eb2fbc2a28bfe9e4f3c9c59450738c26185430b8f2307c641c62d48578a0df172c2e19040a0db0f7404e506b80060172834c3e3096d419e14190670c813ebe6488c8b1f5e3f7a833c2ff04423dea832c2830c8209fc18180990afa417c11082fea0c704ac030505f8b96170c297505d87a631b2828c19d05a20c1a80fc09f203d4106297857c9fdb014c0ce82d1023515a67f686790d76021c2b48216a07b415c5eb802702560162819c6130722415c1cb902f804e01ba807c1c70a3e085a801c7690d713f2e5e38b95166e346e09481089a0b1da432f492d8a8a31c2424c0871fe20432325c61310911906667814b0b96170c80186410a66192c63648498882111c25d8c788c97185c30a85a118fa160c28a8a488c831904667900f0c9619040a59003199e185c30a85cb0b86416c49682350b4214ac6828bd9169a344c2c18517109204ac6158fb504ee40f46464d05959640bc7e58f9d149231662c285831a352b2e28b851f1a0924b6565864b2006333c0a586170c2a172c2e185a10a5624b46288c592082145c132902e925b185c819904104ca24b42ae902ea083184c82e50338386413468982110b063d327e9d03304212b2e667900302964144667864b05fe0aec3208acb038e41047c84acb8296417c5658c8d18e209dc12b83030382068468783d71fa52b2e17f82bb0296172c2e18533159609dc62e8c8b07aa418628f90309597184c2e685c3060602640d0839508ae008412b8acb18b9417e3098bd9178e417613b82570606008404c83949597322c648851f088e2b2a82bc61307222df41d28cfc9f930f54636464b8296415c32583d11f91416e17582fea0b3070c108505782960f448019057192a160c7c550578c96052c1e8827704ae07047e950558d861b2e3658284a0a700a402c464b8296333c3259002a0a3185c30a85a118fa160c527464b87a23e2c2c18c7c8c83333c0a5819d0c96190413b830705a232fc28f8c62a09b31c428f8cf88c83192c320904c9fef3fdc038504f8ef619a2826cccf02964126636851518f919063259049038e19040a585651fa5412e15d8f909f4f2fb428f8bfc8c83092436186410d6e3e9a824c64b0296333c62e851f1915411e2b0855d15d141160228080a087071c809904184921adc81fc77b0d8540f66388f4d2025409e043806f204b19cc3bc8666a047011c042501f8076020280dca4d0abe291a7c9c619007600f40c5464b8c9640947c990268c7b009c819805d0422196c005863d0dd60d7a325d0231f96333c2e185cb0a66052c80186132036407c32583d907220ffc817c9251256157c4935023999e400c0a59023205e406c3258f9d87b23e72325c64b20770f441ea8cf88c97192c81ccc6d206f3e64809464ba06e404c35e90330c962d343799010a06f31c481ac3192055193e37a80870c9e19f2819c6b50d7a18f4325865b0de63faa817cccf205e40b40a550319f320852817c19d04ee094c183825d05a208e2816cc8b166e0f54322c0870ce619dc31e86450cb61bbc7f5cfeb00b9408e667814b2006407c811502b810e0d7c33b90298ed21bba813c277190940960ce8302a0473e4c11d8c8504ee408612e8252a03f0db480d501d8d7a1cac379501b8b86172c29986170c2a)) (q (ReplayFast.packedGroup 6 0x184c85b8189117143ee1eb80870cee1da43778c69218a1a240ce86130b96170c29990fb18ce31c4881c62908e628c287dc3d7010e19dc3b486b9012e147c80b8613190e3234314847315c5431604c80970c260e54010831304ae31748038c8a98d30f5c04386770ed21ae433987790cce1a240c8819d0132184c2e585c3218a0e441ca8533072e43ec18d83e71f3a31a487f903298d331a45b6802d00dd43fe28f9012a1f702643098689033a06441eb8087218a0e5418986770ed21bbc87d8c13200e30a287dd03d0d12064430a861909b6184c04c819d07ae021c8628391072e19cc3bc86fd0cce43ec3148a4d147612fc819851f18e943ee66e84bf07d9431630990c5061643fc66d50c58c2643fc6154689a07a1a245e18be121f643148818be721fb43f434551038d1240f45f08099012e2f0c86290fb0afa4406287868aa1ff11cc2a28a2ca1f3147c815503d8d12067c5e181a117a206545dd85cf0b860b8c04c80970b96424c87290f921f6026487f86bd0e5619ec331808706f60f2c1ea903d17b143fe10890fd8a3e2f5a87dc0970382071c12b8bc6a1f341045f350f787aa30a2866d0cd010d43b61e48086a19f02647fcc09720dd3f267fc868b9f320842344cfc9020e025c344877d0d162fdc7da8be88efb06540d08c228d17025c7e48689219e43b4345877ca1df001402e477da12a02ec87782110d7a1cac37990f719b611cc3be50f78132184c1ca8cd90626111c1e98364a1df026404b850f0afa33a47fcc51f19b11df634f815e8ec71df43b185b68d1743b47e480971f6a0bfc15d80bb1ff21af4395868b021a111c61450cf99c23ed46194689a1da3f2408081070b9e170c17b82bd05c6424c86790ef0d1226e404c809721ee085435e872b0cf6021c2b3906f1a4943de04c80970a1e158c2be8d24a1eb00ac02e4689857a1a22879c1c7048d1a260ca80bb0c2630a48798c2f099212c4220810d0d121d5c35d8ff8a1e706541e390f1810e19dc3b486b91ff143be602819517d1433e15e90cf1372126424f89ad08b626a2876cfc90202025c2e785c30b9a304c7da819505c6319c63c8c6d08ae43ae22390e99352439e17c8a24a1cb184c86782f91461437e7d586cca1b7341436646a581761a940ae4fc99f92437c86d50e39f120182870c05b0cbf197c3b486a70351425604b81c1038e425286fc12b21be06a435387690cbe418a86fc1a5020e0aec17f82bd17ee02ec08081a30256184c25e84b10882042c34287790cb6418a352c6130d361a643b4877b0d0e1a9408581a921bb110425e84b0a1b73f2415d82ff02560694083861918ce0be4631881b1142053c0c34fc98256041c61f8bed215e1a243ab8679010e026404b85cb0b863f248208c80a193009c02c50a78a1e15f280acc9704b2316a7f1c57d196930fe0958f9e820f066c80a81071fc631e2083c099012e184c61f8107079e0f5c1e483d30eba15e467e8b69a18233e2083d0c9031e3e5c08390a702562da486cc0271fcb021c33987790cce01b2083c10721923f840008fee96d32da40b88b8e987f063c0cd819919c230cc1868ccb045632ba083d0c9202a063c0cd8099012e024430982bb187e31e461990a102563244665822718aa00ac0e28fe500b2196c3bc86eb0c76417468783951a0200841898223001a143c0838360a0bb0f346804c3f987e3f8e80a90d720ba43240c78fe31825435e013802916da05c45c950d5805a016a61fd0c9031e026461f83cf07920f4c67c8c2920ae04ac859c027216530fe3278c3ea1a73294614830d19b143061ff8390987f0aec8648099012e02443098c3f21a643040e682270446330c2878395197e0c4c1af50c18132184c62883952182313a7d9c099012e02443098cdb072a33640108313088e3ecc11150d3987e43240c780990c263f94615839518524306189900d888e0d7261fd0a12192056c365818f201a151460b8c85044e3f9461f500d8576432486090d30a1e40346278227197d434e04c80970122088c2be81cd18b54306864818f0132025c860857d0a1e40347f28c28a1833f9461c50a9897e0fca80ac19b1f2e43048548be1218a021c33b87690d72025c7c8820f202a2f1a854d0c1031e066c04c8f9f025630cc7fc86bd0e5642a27fcc0971f22083c80a8c169f3f3fe439586bd041e001c0018f9e9ff3198c3458ff8a1a30f5c3ae50cf8c2626aa866c6790eae1b6a860d0c121933e5c0cd8be1218a021c33987790cce43245b190cb804e01b2864cf9703362f84862818f1776021c33987790cb605c45c590c7805204b402c50c587a62f5a860c18f03320af483e8c230256016432d865d0ef21dec33986692181430e1e78086a18306640cd8ce10132021c1e783c907a640cc66d50bf993a0af45e54fbf801a021c7df863e8d8f19ec123872b0d8d3f1e6218fc7190542f6139857c84b3073c12c50bb872a329a373c7690dcd42e605f8fec8deb1b7437a50b784b6094a812d025010d3f060438fc102b93cae04383f31e5619ca85ac2730b3d19fe014805b0cfe035a12cc25904a9429e09490a6a16701b402d90b19a0a19aa857c0bb021142b60cc8fbaa15709ac134826d04ad42a633d866f010e0f241e783d3206630aa7bbc61302de18647c180c1031a01ac7cb8f771716429e0968bbaa14b1c0c36e8670a147) (ReplayFast.packedGroup 6 0x41c309906b07ba15e489a9139872a006c8885135820e0f742bc8599226a027402a906ea0d7041c30c86130c2e41ac1f0904387220e5400d9042a0d741ac23986a51a1a44de05d83c91f8141ae239810700a641ac1ee85790b32444404e9135994e02bc899c30d185544463099111072141ae02981070c32184c30b90c120d60f841c883952087027418d9043078144c61e483f3092e0d8a835c4731a1a0f2404386750ef61b0c33987790cb641ac123512f86ba016c896c441024a0472860c473225a441c8608c8aa25b34341e49064a257006c04e512588e6041c88fc30319b544661e98644a087028c821510999b609fc8845111880a0272884d0511985441e13c82570042184c1f08394a1f70f742e585c3214209e482050c187a611cc30c86130c2e41941f08391072a0e5c010831306360f040358fc30d12425613c8256a0cb323413c8ffb84ae073c6288f8f810e00ac87d4cbf8af232942cc8cfc97a734942238be696d32e1c7ce8d1c8efb338466e8b7908e64192344cc9116de323c2398f9d1919190e2cc8b73195e3e748844107820e2da432186888d4b2f842398bd88c8708ac65f44a78ed2190a083d111020e44640434107894e441c34490a10c261a9451681070342321c674911f0a8a336a083c6131f1e1a945168a311ff6441c08385cb0b86068c0a585630a5228aa352cffb094e2f4c0d0877d0d4a2f425e9d111010e2f4c7c7cffb094e441c34490a10c26170c2e681a5032606548608c8719d2447c5e88457088e336c2a28473155d2f4e33b87690d0e3fec34481070346246c60f8bd302563e3c8574bd39ff602643098be108e62f641ca911306362f4a7fdc4a72222441c34490a10202067484a8c8719d2021c33a877b0df2447c7fd8cdaa23f444425380870132184c1ca911306363352253d111220e1a2485080870cea1dec34c86c32232129c0c8819502ba449488f509d8c2628c40b180bb2139447e2e685c308ae325c5e38fb31921446688381070132184c88f839522260c6c5fc44a7894e1a248509111220e021c33c87570e4e44b464b8c8f182e44ac88c8c910c5212fc252512da222021c33a877b0d861a64892815ca257129c34490a12222021c33987790dfa02643098c8f182e44646488473097e32341f69129872e0e42893c047010144960038246a24704a402d5121872e0fb2881c12902152dee095810a894f1a248509111220e021c33c87570e4e184c5bd911f2242325c64684a72206305a890d111010e19d43bd86c3048e444404386730ef2196c835511f8d124284083911d8d9641d4605511b8a8a0e0a881d1192206324288cc1070d1242845f7819f0d4a2f1a253c191032a2f1c64884470c5211cc2534b7b8132184c1c883a11f3a0e5c5bd511799124456889808696f74444043911316f6009c81351138ce61de432d9080a223441c08383d507a6302c6928195033e30e45f386a582561a92883cb690132025c02b86130af2166488383cd078e34341ca831b06dd442e05d810aa20f026404b857d21bf143c322467d8cfa021a795c4bf1e5543063be8ce1032630ca85dc91b19953f8e682870096d32da404c80970c26185430b8fe31ffe32d42bc85a9194a0f348608ca69fc72da47f18ca4a07b0024005816306fa09327f1cb69010e19dc3b486ef0132184c6598fe306be0c4c18c90ba9fc7026404b850f0a2a3f8a7d9c4470c5228925b4c099012e3ecc2bc857f207a06547c586150c2e16a404c861321be34041e78b68a1bf185430b85a90132184c1e983cd2182343a81ec6150132025c7d985790c2e16a42be850f207a184c6148645079a430461550998c9e0d8a7d9c1070d1240f466783090efa308c5fb8ce10322425c5e88087017619d43bd86991f9a425c04386770ed21bbc7d982bb19b2421e2238848a07b1a2404c8097207a15e46679087061a4262843c6892142026404b903d0af2333c0d281070c32185c843806b0312099c431508781320c346748f8b07960f441ea9086a18b04ac857503ba07634241e68d14a12b33840cf8bd0a0cb3e7466d503da07a15fc832830d19c2067c5e882850256437a81ec0990c26185430b903d079e0f4c5b485a8a07b15fc7c54c6984ae0704345475d87a62ff2344d0cf207a025c3448c811a4a1d7404386730ef2196c6348c9704ae073c7e3d0f518b531a63ae88b9810e19d43bd86c321e51a2681e868918f222e41ea8d00917322e464881c70132184c04386750cee1dec3b486c30dde09342a28d0f072a340418990069173026404b861304ae00840e7839518aa343c01583d122091a263448191033a0f5c45c8c69220e021c33b87690dde43147e38c1318ce0c3462f4fc7a21606740c880970382070c84a82571f8e443e1868c16a2170f5c04386770ed21ae40ce81910d16083c28f82bb19b2442c615910d88e64392885c30d21ca44262398ca6a20f1a240ce8191020e4362634c689033a064445c810718d243665fb8be9061a2fc245cc3d7020e026430988b90d96436483a8087072a19dc7d38bfd06261da4377835ea1b3041c04b90b721b22d92882c08721f719cc3bc865b00b922e61eb80870cee1da43778c69218a19cc3bc86670d12067404b90fb220a18a445c8473191a42dc8658b7ea20b025c64390b721962de245cc6890322322c08380970c32))) (q (q (ReplayFast.packedGroup 6 0x12d466e8fc30ef912d625a858518b215aa7e3ccf321a201cc6158a250db6052c04386770ed21bbc33987790dfa041c1378ce91f8e041c67486190c2a444c529903918b3184c803855d18b1401e30990069f8f337448d8cc698b30fcc1f78497072e0d7418983928db71b6c137824521a2185c0438fc70ce619dc31487790ed21bf4377907918b23e7413389008db7015430990d1020e021c33986770ef21da437e86ef0db63f1c314907918b20f641c884018802027262cc6150c2e16946558c5914ad41e6529861321a2185430b83e70b4a295c2ae8585194a401e1af83630626125c89083929f8f434404386770ed21bbc33987790dfa199c30a86171a1232d47e383e7096a169452b85871a513f1e3098b691a3a3f0e1ec8fafa25240ba36dd0d1010e19ec3958759020e185430b8ce90db618a45298faf0aba167c52b4faf8ada15fc8a146db820e33a486880870cf21d5c36d86770ed21bbc33987790dfa196c02a8d091a3a12d417d82bb0c8a143c11181cd1f8d28966798c2b00e63ebc512861301360e5418990d1010e19dc3b486ef20f233cc0a58cd9200e319a512c61301360e54189824521a20bdc14080870b86172c2998a250c522934529855d0516295a512c6770ed21bbc2e185cb0a6643446408d09144a127c1ae4faf80e633cc7d78fc3222e43440a580870cee1da435c90ff0c82319a88bc64119b13f0e67990d100e63ebc0a580870cee1da435c86ef0ce61de437e85c31856172c29981070c3218546748fc322262934529855d222e40e666c8fbd1852136c81c51178a3e42a46338fbd1825444e08384b522130c0c66c4fc39f8633f2828c1070606319a805c2bb060d33a63098ce89f87041c63a8cdd038e147c18382bb042d3ebe6798c2b00e63ebc3148a530b86172c2998a4d0aba295c30a8617020e402c7e185a4a0170f648844fc38c52294c2e186130b9614cc526855d14ae1f1c08386190c2e3f0c1c88395013a44247fdc31b01460f027e1c62914a6170c2e58533149a157452b86150c2e0f642cf4faf9902071c8688f858d8e021a674c3d9016244ac1ca4a25949a1a2628c8d28896b184c24f849906ba0fb41898397072501ce0838073096a42847c28c86896b33cc039814b21a212d4344827719b243146334689896a33cc039814b1856184c12b802107260e5c1ca83d904a6170c2e5853321a2185430b80870ce61de433386fd205e45041d490b70b4a3fec24c868914920fc463a851f19f91a262b0901a8297052c67444b580e633cc8688c870d12402c25a4689991630ac309809b07220e541cb83131f861a2225ac687020e0c1c15d8faf178e41446424073985633cc868861300e6026c1ca831b096a428488b44b59856184c039809b072a008404984b504da095467985c30c2630ac2e58533072a0c6c00f839121a2056c08386190b9a021c33986790ef21d5c32d86db191218a47fd8f9d14a60bec52682bb0aba295c2018a3b092e289422b811b028606244504ffb8c32185430b9147078132268408cf6896b33cc7fd8c9680e730ac67990d10c2601cc8508087229612d48898c88a297428464b91498c523cbe30a86170b3e450a039ccf30c2630ac86880870ce61de43338f2f0c523fec129825700420e541c983d9072e021c33987790cce170c2e585330c2a185c0399141216e451e03f85a511a22334463c55d118d45065b68b7d218b147c3224ffb8c5233cc2e185cb0a66322c62e851f14993cbe0838613192e095c01081cf0726316c1cb8f2f005601c45c34c2b88e630ac8a0847318563fec1378309194d3fee6798473218930ae67990d1010e33cc2398ffb191a041c33b87690d0e1ae48a38cdb060e0aec7c88c711856333a8a3c67b0e561d6468a90d10c5233e468a91430afe15b48a2c5151a25450e52985cb0b86295c2ae852914993fee679847321a23fea8a0d07b19b5431668a90438c52172c2e18533209a2932615c2d71f7a1a948628c2aa07312fc51d4cf3820e184c81c904307c2441c1ca8d0119220c6c679802d2182345c89e827d18f2071c89c46c580ba3414362513d87c2184c1ca801b222344442bc50c1878e4412821d0391a1e410c13e827918f232440e38d01079a1a2c28c8d20a087410c1ee90391a1e15f42878d0120d70f343225043a072343c68b83c52086026c139827d04f232bc63c906b192140461e29010a08740e46878d172072340418c83c52086324404386730cea19dc3bc877b0ed21bf436186ef06be143c2ba857f07de092e1bb824aa087095c0e78f8f18a940e681c83e7208609e413e809b08e6184c89e8391072a0c4c34483ff0ae6143c8a090c118d945061e9902a8d131a246458027227f0f4c882513d84fa31c4689912519f144e602e865b0d831de43608246a24b0f4c28c8644a183071c2b9850f04221ae43b486c5048d40e6821827d04e6026c2398613218244941c88395072e0c4c18d90390a1e15cc2bf913919fa33bc1e99114a2730f2404386730ef2446637e83eea07340e488c8cfca0730f247e19038a24b34346538c71079241ae0e380870d1619cc28787790ae61b242bf8284a08711cc083906b20860f742bc911f2213184c89c5043820e186430986172212410c8359124a21341ac239810707860f8467c8cdb22120c1c35282bb227702ec843506b88e6) (ReplayFast.packedGroup 6 0x3e2a7eec05718ba147c8164b6b80b22dac8508fdd190d2dae02c807307c6052c1ef83db0786026c08385cb0b8614cc88f89ff16d61df462e864f20c927fe30c861700d60e6c1de8a01140e158c4ff4b6b80b201cc1f1814b07862dac5b750cb804e0c641cd806f0cd619a43b4877b0dde1bfc5b450338a8a26ca7e1c05504de0272125cd0d1a3a15141254ced8c26306c7918caa8db7325c3be8b8686e71a6436186da8497172c2e18fc318e9016603981070c26016412583df096e0dcc8198ced19ee3fdc838c6150c2e0f9c1e58d0920af09f48384ced8c2601cc1ef8395063633b463681c7005a44e2819c3730c2601cc083824b07be12dc02c86150c2e0f541e3903319de09f467b913d20e133be30983df072a0c6c189801f0036041c25b839107fa041c63a8cef038e00b402e865b0ef218ec35a800d1f2202e405d82bb17562f7408d813b198d40ce309807307be041c25b901787220ff468e4cf78c260e5418d801b0722185c1378ce9013a028c79943738496184c03983df072a041c25b8391072e0c4c25d8441010e19cc3bc86fd0cee1da4377835d0cce12f41f69032849701cc1258a2519f201cc1258a250c26041c1e184b707a20f141b9837b1402405c684827d19ed405e1e18ff719e640ea7fbc61319fa329479dcf23061a30a267bc579080633f2512c613020e0f0c25b83cd078e1324686424b80b2021c33a877b0d321b0c1258a250db633e2512c24b010e19cc3bc86fd05ee01cc5128d091e7633dc67c4f3b8c26041c25b84bd04fa3cec83990d29e7709bc1418cbf0af215fc1f94cf78c2601cc0838a25096e12f402c80870cee1da435c86750ef61b0c33987790dfa31b40e3824d06ee342488085730afe3cec67e8403140e0be47c84a2587c63422125c059010e19d43bd86990d86092c36d80870cee1da437786730ef2196c877914506bd092e03986150c2e289467b824b1a2a0f8c13e8579226a16a267bc059010e19dc3b486b919ee31c480985191a25289604386730ef21bf403981070c262894137824b1a2a0f8c2bc9135096e15fc6868c89897a0fca125c059010e19dc3b486ef0cea1dec36186990ce61de437e8073207a32241258b68944b01cc2e585c319ee34541f18a2499ef016404386770ed21bbc33a877b0d861a6433987790dfa01cc81e8c89020e184c5b4835d06ee110412684bb038e0f8c6404c89820e184c8658c6987b60f8c68e4b698c260d7486e83ec80b301cc309805907be0e441ca839700420c6c80b9021220e095c1368b691a12329467683cb005a415c7fb8c6896d30f541e38cf716d2322401690b7a16201c2810c61307be041c25b839119160f1c1fe8c8ea02f184c08383df097611041ca831b0626008480b910704ae09b404386730cee1de43b4865b0dde32241ae90b6a02f184c1ef83950626322c327911680b301cc80b903b204201cc04386770ed21bbc02c90a1191a322c18c9113222f041c30990caa22742841ed8c8f2022145464a4059a04201cc8898b6b00b201cc04390b78ce61de43648ca518d3184c142830d0b0a30a47918cfc80b3021c33b87690d721bbc33987790cb6041c6278c71209a084410a81c10016000c15d82bd04ae0d9402c8bd90126110485b4c4f810e19dc3b486ef020e184c18c8c4f18d2026c865c4bb08820d72634c6730ef2196c12b81cf21ea30f2627c319010e19dc3b486ef020e184c28f8365088212ec04d8c6896d7021c13682590efa095c0e08b6b0ce61de43338c4f16fa00ac0364b6b810e19cc3bc866716d600ac7d7806d16d92dae33987790cce432c5b55113810e19dc3b486ef191a31746459065820e184c18c851f06ca40442208c8f07b612ea810c073202e345481d8c97010e19cc33b87790ed2196c3778d090632041c309835d00ba1104013802b09762e1c62d809b2041405e80b90a11916429c3279064a02f429c80b50ff857a3e7a853d07919f2322c1e290fb19f941e61e683c7191a43ec686501787c6021c33b87690dde1ae48328c8b202e09e4853501798da322c13c9016a0cb184c08383e309761104832904186320d72797c3e319e7172c2e18a2584e641022b5c2bd109101ce67980730ad6340483c8f2f19c2349451283d52177071c7d7c51f0d153cbe69286131a020f5404386730ef2199c7978caf0c8a295c68b8f9d07b23ebc5c14a578c2a185c1f385850b4a295c2b18a4e9e5f349468083d5010e19cc3bc865b0cee1da437786b9217619d43bd86c30dfa041c1378ce91a2e3cbc1af85151a413cbe309831300160e4c12683971e5e157c1f750bb9a4a34041ea81070b96170c63c8533038e147c10b87c306be0d8c15d82bd000a11045f0805b216f0494090507999e601cc6928d0107aa32448508c790a3e191468050398a2a291a7e3cc791a4a172c2e18d011f8714cc615c51f148d1df613690b68ad701cc687856b0efa3382512d0bb18f11df66798641020e3eea2b5ccf300e634941e880870cea1dec34c86c30ad6428464886db8a8a0934003815c8ad733cc0398d2507a2021c33a877b0d8631e42b58c910a8a071c126456b80e633cc69283d1010e15ac1848cae8ad719cc3bc866700e609b485b90cb170501ce0398cf31856289436d814b21a2184c04386730cee19ec3bc87690e56199c37e86ef0eb23f1c6678c9d19b2)) (q (ReplayFast.packedGroup 6 0xd74516cfc50cb528961ee908e8c830164083861317ee190464346f980b2041c3098bff191a190680281728acf0164365837706eb0d64043850f0ce615d43bc857f22310d66327901080b30d6402c864120ee016637c835900b2184c1ba90d11ffe434c5128a2d1462159c6928f23197f0c3461c4a258df20dd4868905f029641e467043758df2041c8a88a2500aa09f489e837519b20f3466d4375878615e4083913d00b2184c89a8a2d06ea027420289f8944b289466c8a2522a232fc3098f3b19de016481090e500b231e415d8f910d7a1cac34f816099df01641ac902122a2289467782450c26185c7ce4cef8df20f3c67c4a25a2a2408437c83d3079a417c1ac805922be33bc512515f848a184c30b8d0f1f3b3e7413388f2a2a3408482f8cfd06b21be41e1905720be0f341e98d0d19de345a65fc6f90786417c1ac81071956454413e8cbf227a0f34653515186b2408465286f920be0d641e683d3194e33bc65750218df20f0c82f902121a2434c8ae83d522a1457608386131a4a132425b50d38df2434482f8d1d1a2e41e61ea90d29fff3ffc65a50218df2457464583d320f24084648515da20e429a8adc4410975455e2c18aea925b24b46405071a2ae3e4282fc3590c2a185c1f386f907860f1c83885a920bd456615e89aaa0bf0f1c1e58d090786417c2b95157857643928aac6130b0a18a457551538c52147c57150578c2a185c82b4ae5995e111c5e54ae18c262bac572856315c145362878cf78b5215d21acc10705060d6413786f90786453467b8cbf21a245468698d0099ef45341e1826f079a0f4c67b8ce9211e40ea67bc6131a2e343467b84b6a29b0f0c30983c7078a453425b8cf719f1453e68483dd19f9451604383830ce944b61f183dd1a2d446e2a28cf88dd7041c30984bb096e110425e86eaa1f30c6488d50f38c2628c4513849b14314276309909ca02f000402e4b698ef61a640b04359820e3eec02c835916d2337480b83c321e5405e1ac8b6919ba016480b90f3a11e336456fc14b18ce184c2e585c315bd423e139908ea02f0d645b48cdd18ce0f641ee8cdb19b2052c18c90f896d30d6402c86f907862da4679901721a7184c1e18107096e40ec8698cfca02f184c1e18107096e0f5480b903a96d32da48688d2507aa43ca5b4c3c319e52b7e299851f14551be604386750ef61a6402c816087071dec37c435986b20f0c1e383cb19e634221acc3590706184c08384bb088233cc04386770ed21bbc89586750ef61be433987790dfa196c25b84bd1a120fb41cb8adf072233e256fc05921de0e6c88d8b7d0efa322a1c1c35900b20f8c1ef80870ce619d433b87790ef61da437e86f90dde0e0c6368c7119020c648a28b688707021c33a877b0df21b0c33987790cb6170c1f185cb0a660f7c04a805915be33e41c190ef06fd2b7e04386770ed21bbc33a877b0d3219cc3bc865b00b2041c3098163145602d400480010176147c1ae805b225a2f9a1acc35915be33628a6c3c91a012b7e56f835900b233cc879514b810e19cc3bc865b00ba000c345514784a6447e148809c95bf0d6466c835900b22b7c88f5143808e020a88fc05921e7184c6808d09213b18a45184adf87860f8467c8c6d010e19cc33a87790ef6199c34c86c30df20e0c1bf8005207a322c3be807116f90e0e1cd8b7d0efa43cc645435980b2184c2e585c3078e447c679853306b23384633814b0a3e021c5718adf0ce619dc2af87790ed21bf437783f3093644aa1acd11f19e60f1c02c81070c26173c2e180870cea19dc3bd87690d321bbc895844107060d641ca801b003e4274091811d02820b6a1acc6770ed21bbc33a877b0df2170c2e58533078e01641ac835f2286413428f837f228b446c1cd8b6d98ba1df45b651438cee1da437783c700b2170c2e5853306b20d7c889c68919010d66309831906b2343c68a90478c522b8a1c1c3c719e619dc3b486ef0cea1dec37c86990ce61de437e80590c26450c1c18391072a0e5c18983ef208e0d7a1c1c3c700b2444c1af904d0a3e0e0c63c8c130aba42a28a1c3e70c2a186426d80590c2634948a0cc39227312fc513512b86ba0d8c1898319189e413468a51218a3233925bccb790efa321a88fc3c7010e0f1c02c81070cea19dc3bd87690d321bbc889835d06be110488b8be597ca146463c844717852f96690844717c9445e04a85cf0b86445c091811d02920b6a88bc0b502c5444e02c800902c544260438ff1021541de0839076a203016c002835c9fbb184c7ee50d387fa0e42828c0870ce619dc3bc87690cb61bbc877835c9fbb33747918c228dd709f45b542d78dd61bcc3bc872b0dfa1af41f982110afe143c2b9407385ae0c1a02cc05900e6184c0838f2d8976116c25b4b6b878e15e42be857f0a1e2daa627c61307292dae1b18f2d07e5246e2bf8a530ac2419202cc1070136016488481070136016403983db12360c0c66e491b80b201cc1ef8c4f16d6336c48d8cc296d7016403983e302962dac1ed86150c2e15145298ccf148e15842cf8a4e999f172c2e18528989f016403983e302962dac1ef83c30136041c04386770ed21bbc35c9051038e147c80882172016336a5b5c07307c601645b58c4f2142333c6434c4f80e60f8c5b5805902960f7c1e18c4f1fb9419680d8a48989f313c653902d8b0a) (q (ReplayFast.packedGroup 6 0x9e43758ce998e22f645d38b8b857a04a47cf46eb86320f34309810702e6030405a8f97010e19cc33a86770ef21dec3b4865b0c7e1a1c35c86eb1716192e5e18b930c96440a5c5c613020e05cc06080b51f2e071c006802917162fa615e8f908dd7184c083817301823e5c2b3464186b201645ff864104fa15f4287906a8c83041c3098f2d00b22fb4602912518110d66083861307860d647cb8173018219045eb8d1b174919061ba809b0c26041c1ac817301823e5c1ee86410a1e401c8358d0c8c83185430b8cf68acf2e5483c8bc686b301641f183dd0786023c04d810717fe30046028bfd06b20c64043850f0ce619dc2ba87790ed215fc37e86ef07e642a41ae84bd17d2111c5db81bd02922fca1bac0590d96041c30983750ace2fdc55d814b02e641f400f80c1174204a4320854519b60e541e18fe08c83159c320826d190d159e1ba81070c32184c30b85670dd642841378faf19d2333c1f38391072a3fec7e146eb8ace016408386130dd63e8c1ca8bfd003e05ca7d1c6eb06ea159c02c86cb020e184c8238f9702e63ebc05a80c104da325c88d8fcb1919325e5f38c9719020af47d190869f97184c0838173018202d47cb80590d960f442a28fca9fd319e40434baf851a0272375c5670c26041c79683750ace016408386130dd60e5400f83131f06302c7d383d520551bae2e183750b9614cc2b380590d96041c2e785cd20762ebc7f48f971f5e0b8c22b826d0dd615ac2a2904d1a1e2f6431490d28ad7184c0838173016a3e5c5f38bd30ad53fa62e185cb0a6601640838c0118162fb46028ccf016218a428f826d0fd202725d7c375207601642b386cb020e184c2e785c320423e5c0b98faf05c602d4060826d0dd62ebc04386770ed21bbc343912b210e111c7f45021a07601646058bed17fe147c1ac4faf8c32184c8104ccf80b244722b3c5671f5e026c04a8375214233a47cb8613020e05cc00e8ccf20bd33a602c86cb020e30046058ce920e93ebe02c856718d2026c36581070c263ebc8a78bfd02e6007412b8c8b0a8a33e46748cfc98d3026c02c86cb020e184c1ed8c6907be300468681730a8a007412b8c8e9f5f170c1ba85cb0a66159c04d8059020e17347d78ce91a3a300463a8d170a3e3e5c3148bdd08ae434e2238acc9f5f0dd404d81070c263ebc7cb8173003a02d40608ff184ae3fc2375c5c30b9614cc6488be50dd53ebe1e1809b00b21b2c6058bed20ea095c62cc1c11f5d159e04d809506ea041c30985cb0b86159c86990471f2e05cc00e8c58a1a7159c1e181070c26411c7cb8173016a03046368bd7174a0af40948fee9fe30f0c02c86cb1fe2021c33b87690d0e421c2a28c7117b21be45d3508797ce2ed437c8c809fe30f0c7e5c05718ba2f1c15e80871fe23f2a823c05917f9401e1e183591f3b2f645d38d1b805204a47f045678b860dd42b38f970ad20254309810702e600742e5809b18b314a482f45698136184c0838173003a095c06080b51f2e173c2e182e318b20f7c2b4492d8a8a2f1a2b4c3c300b21b2c2b48be5010e19dc3b48687125a147c5f38bb50df30af468d45698b86172c29983c301360d6468a8c710df22f642b48ba698b33e5c2e785c305c6026c309810702e6007412b80c1016a007c1f383c30b9a0f9422b8393072e2ebc62c80870ce61de437e83ed097a43ca5f0cc391faa2e1a5d7c5c30b9614cc6928c9118f22f845d7851f0ad3071c15e81290ad227b262cc0590d96021c33986770ef21da437e86ef07da316424b8be70ad715ac6404be5992e147c62e46eb992e31745e3863d8c520af44f6456787ce01643658c0b0ace428483a83df229230122b3c05918160f0c36586130b96170c2998bed0a3e18f483a83df180a159c823463d80b21df431e8b648acf01646058bed0a3e0f9c1e183e5180a021c33986770ef21da437e86ef200d0dd602c81070c32184c139837517ee3ee40b9801701821bac02c8abb17ee184c083817301822e84094907d07860f841f18cdb19c2336418c8f9c86eb0dd4139857919e6041c1498fc286eb159c51280590c26170c2e683e3210e0dd4600912d1f2e2f945ee50878786021c33987790cb6421a1bac05907c60f842b386130b8617341ba8bff1a1e3e5c5ec8be588ae111c50c437597ca0f0c04a8273020e184c1ba8f9702e6007482f850f06b1423e2239102a0bf173c2e1822304560b721bac0590786023c139837506b20e5c1cc839b0a1e2fe45b28575008e0a3c0424be580b20f8c1f083c3020e184c82f83e30786423c7cb831906b2021c33b87690dde2f941ae508f80b20f0c5f6835920ef14646044567944a09cc02c81070c32184c83b8567180240867dc8173002e0304375d0210139159e83b8059020e186430985670dd62ff47dc81731f86030481046eba0ee33ca2b3c27320ee15e42bf857d0a1e184c1e38cf30dd6021c2b386730cee1de43b486fd0dde44c41f791291a1d41de02c83e307c20f0c5128273020e184c04386730cee1de43b4865b0d0e421c83b8c01225a3e5c0b98bdd016a03045d5c44722062eaa843c059020e184c5fe8f9702e62f5c0608ba520f300a4891507780b2041c309856717fe343c7cb817317b202d4060844722062e9a82fcbff1a1e31c47cb817317b202d415e9086a043028c056818c9f3b111c79dc05b19df) (ReplayFast.packedGroup 6 0x170c2e58533136626c42a28c810d1234224d4c5670b9e170c1ba82e3190e31745e382bd0e47172c2e18c8b0a662f944d845678b9e170c1ba82e30ace2fdc5f68bb7057a170c2e68f2f17fa115c4d48c048acf0dd42e785c305c63cbc2b38723145708dc65c47238b9a170c7978457144a4394352872318e233e468782bd1353111c4d447238c32185c352847318f20af44d98377134a1a161b583b68acf173c2e182e300b2184c59a8b2716863c9c8ac43758ace0dd488e8a2b0d091a1e69286190c2a1c8a342c6850c261a1c66d8cd915be11cc55d8ce08d0f170c2e585330152014c3438c7119f2345428f906515cb0a2c04e46878c261a1c55dc45109751a1e343854514a618a47e346878b86172c2998d091a4a11cc343472389b61c8c68e4a2b8ace0dd41e18a2b18e233e485d8d1494570dd451585668497092c67e4a2b878628ac518cfdb06e528ae1e188b919011c8e309909d22811a1e309909d222628aa342c0590b96170c59a8b4d16b615142998c2b16910dd6029827306ea02b404e8375015a0164342868716511a161f18375015a016439186850d0e2d52391c0ad00b22d34343c687027e1bae22d81bc8d0b0f0c1ba80ad0ace11cc33c877b0dda1adc3918685027e1a1c22084a3097a06f235ac52f0ae91a1e09f80530b9e170c090823705b51a1623983c300a601643098b3516920c645188685094611040a1904b02411a1624d835c86eb0dd467946838152027233cc69908e605822b3c059166e08dc642437587c60f0c5128059010e0dd42b386790cf72ca411b8bf28cf30f0c04386770ed21ae41f1867918ce336489090128cf30aec02c90e51e4e08dc661864b88e6332a2b3c3c3010e19dc3b486b904e6159c8338bec8acf0f0c04386770ed21ae41f185cf0b86159c16d8f9118ce31c48868c7887e30fc412345678786021c33b87690d7219d43bd869907c601641f88237041e2cd21f8c007038e058c638847318f10dd633c87570e4e19d43bd8699078632345f78c8f1922305c23984bf0946110488b435987c6415a083c7570d05016602c907b020e0c0c02cc059020e184c1ba835917ee32747cb8173003e02d406083f119b60e541c98cd907860f841ec83df072e1a1c0a544b5873601ba1f8c35900b22aec5fb8613020e05cc0608ba10252414c32d87790d0a19cc05a808702160f0c1e78441097633821acc375020e0d642b380550c96184c02c81070b86185430b85cd096a34246528bfd1f2e05cc00f839507260f0c1ec83df072e021c67e85a51a02115c339858522aa18a43bc8ad10dfa125c1f844b58c26041c2e185cd0d6a12d40b9801f016a03041ca839307860f641ef839708ae19ec3758687810e19cc33b87790ed21bf434386f917ba2eac68b46f98b0a0fba375cbe71a362ed233dccaf17963ecc65a44b580b2041c3098bb718160f5404386730cee19ec3bc87690e561bf43778759096a313c189835d0882111c25d8c048d6b01640838f9718160f5404386730cee19ec3bc87690e56196c37e86ef0eb212d4627801f06260c6c5fc802d225d12d602c8c0b07aa2fc430a861707b20f7c60085a5180a12d48aa464b80aa0f8413e911120ad15a6677805c8acf184c02c81070ace2ff46368f9702e603045c5456786b2159c30981070b9e170c2e6864b1f2e05cc171801f072a15a41ec83df17ba31d468e8d1708ae0af4314844713ad192e2b3805918162fb47d3856b87aa452a2b3c059020e0f848838c4f003e0c6c7c18bf917fa2fb45f7802d00ba196c3bc86b520ee404a1acc56719f20d642b590a1199e184c083817301823e5c325903b010d192e02c86cb214224b433987790cb6192c2a290791729192e33987790cb641e45da456b8ace411c309810702e603047cb8ce906b20dd42b390471f2e184c0838173003a02d406086eb0b9e170c171856b0c960f3c1e883c522ba3472325d0830c26041c0b980c1016a3e5c04386730cee1de43b4865b0d0e421c32586f921ae2f0c8918b928df3021c33b87690d7219cc3bc86c90cce016436582850aba4394345821506ee000c0e182bd00e22efc12e8b628c972f2c5cc86f918bd15ae309810702e6030405a8f971f96325a2b3c35906ea0164365856b214219046678613020e05cc0608f972076192c7ce8613020e05cc05a8f9700b21b2c49680870cee1da43438567097612dc22084cd1eee042a2b3c0870ce61de432d80590d963e5c309810702e603046348567219615141868be08c97333c309810702e6030405a8f9720760164365864b010e19dc3b48687125a2b942a28bd322062ed2572cb95211e3242496c92d17cd192e5ec8ba71a1e04a422391088c83329c6418545196915ae1ac86410c26041c0b980c1016a00747cb86eb1e5a0d643208f970c26041c0b9801d016a0304375903b010e19dc3b486870c960d641ba86411f2e184c0838173016a40ec57285c30b9614cc2b58f8b0a3e406a572d0bf17962b9442446eb81363fc2320d03b00b2302c8628bec86b30dd402c81070c260d643208ba500aa415c13e8bfd1f7205cc04e80c10dd52e9632090471f2e041c3098173018231b45c5cbd717162e92375c6191f4519061ac8375020e186430986411f7205cc00b80c10dd6415c13e809d1f4702bc052818c8dd70d643208f970c26041c0b980c120de))))) (q (q (q (ReplayFast.packedGroup 6 0x9e412982570032073c13584a701421ad41f88279137d1ad604e83dd0b96170c30a86170b521ad2253c3750d320dd41f88279094e26fe04c906e894f185c13c825304ae073c13581c10032016425383e3013a027c4e144a7894e24b404f809d07ba273c4df86770ed21ae430a8617229a0842253c0590c32184c30a8b3b183632bc04f8473013a0f7426d913919550fc686783750c26129c646869907e20f8c7918a2a87e301645a68d0f07e21dec33a90ed1a1a19e44ffc151198519e61ee80a70cf206f234cd133194d19e62e585c3080e27fa253c3750c26172c2e18617094e0f745968f23015e2d8c5b7867900761a645b689d88d33184c791847307e21dec33a80870c263c8c82e43f18d321b0c1f846798c263c8c02c8b351e4e2d5433c877b0d6e41c25b7c3750c26185c13388f311f611cc1bd88b918f12d8e05786131e460f7402c85cb0b86185c59b8c91079e11cc4ec8b6300762db611a82650a5e02141ff857296c72dbc04386730cea1de43bd86670d322d8a5b2c4d7036d2d8e0af800100d92cb61ba84a707ba184c51484bb08821b6c5b1830d165a0f346144b2d810e19d433b877b0ed21a6436186ef165a30a25b1c375094e28a41ee8613096e2b7c05280590c2e2cec01d8c9b046a0ff41328084965b40f41ae4adf8c32185c133818910ad29c61b483be925b01644964a2986ea297c5388adf0b76184c2e5861713b20c341b482350a1630946078a29186d29c62dd86130b96185c657847313b20da411a8ca10a16310c6598a2989f228a2391c6190c2e099c0c4872314e22b7e2398acb861a30ca538c61311e51c8e3098723195d297e02c89c3967624b61868b2c894f0dd425389c314e2297c4968c7894e3270c1ba8c5f139f0c3460949c386ea129c4e189cf14bf0f8c515c5cb0b86185430b85a913ff14bc2b949cf939e27fc0e3892d1a2e0f147c2492d939e00ec05386190c2e11cc4ec823504ca24b24ffc03b014e185c6418c91191e0f3c239808713b219cc11a877904ca1bf40428c95072e161c1f749cf8c32184c30b8267077a27fc4e789f91a2d27fe30b82670c262e0c4fcc47311e527662e785c305b643924e7c39b11d9270e1ba86130d8e0f8c79646c78db6071c36389bf937a430c68b49bd878a021a4d4c09f0c32185c496c68501091c8e23988948db7443c64144a780b22cd45a88b37078a22e21bac375094e2ffc867911d181609643be83d117d62d94018902700b22ca41ce839b17f20da460046a58c2a185c2cf8d1d170e34a41cd8a708d1301645ad86879e4e42745aa467b88e64274343463d8c2a186426d80590c263c9c5aa8b5122722cb2299c613136626ac1bb89a4894f129c02c8566894f170c1ba809919e6172c29985cf094e31c468a904d0cf602646798d15033e410c68744a786ea026467985c30b9614cc81d80970b9e1a2417186a50c7a091412c825703821b6c3918c6d17862db461e8319017600c400684a700d91c8e15e90fc8db726c45c590488c7b170c2e585330c7a24b46368c5d18fa151481c46a58b86172c2998c8117ce342415e8d290a3226c2344c5c306ea026467985cf033e26f411b82db0c97192c872467b85c626a45ec463da0661c8a1bac37500b219ea1bac375048a18f45bc8259189200c4352908519b609b412b81c119b20c643448bd101763efa344c05916860dd41368b9304ad18f6352837504da095c00c85cf0b96170c2998a5f05c618f45d58adf0c2e18643be83bd04b209b412b80191456170c2e585330382091434486db137e08dc63149bf857a2f744ff8b628db71df412286db13862db44df8c748db7184c36d89d89387147c67e8b7d137f0e6c4e0856313851b6e4f58377137d1a265f38d1d0db6405468480bb13f118f62e785c314be0b8c35285cb0a661a246388bd91a2a413431e8d0e8d131a942e18a5f0b9e0b8c34485c30b9614cc30989cf190231b463c8c7d08e614544ec49cf8b9a170c22b8613172a27644e78acb17a634225cac4731a4a2e2e56589b0945740ec02c8b4d14562eac4de4a5f8b861a9481d837504da095c00e80190efa09642e78a5f17562e2c5ca4bab81622e9e1ed809c94bf1a941ba826d04ae2e4c4dec5c30b9614cc02c8613166a2d6c5a48f2722a62d52352c37504da095c3be80590c32173c2e186170b9a28941de8ba707c61a946028bfd17ee2ffc5948bed18022d945c9839b05c62edc22b82bd088e26f2352c375174e0f8c30b86190efa28941de826d04ae091402c86130b8617343528b4319b633745bc8ce119b22e4c1cd847317a2115c2238a5e974f09b412b8019228e15e2352ca2506ea09b412b877d04b2091479790a7172a2e4c3528c7117b233e46878ba5857a44ea352cf2f0b86173c171877d144a09b412b81c104b21a9405d910d1a2e340462a8b8313f30c64018839b00e20034253c4a70cd51a9630b8619077a184c3528bdd16c60e6c4fc4b9580b228ac5a64b93803a00642e785c3171708dc16d8147023528ae02c8b5116622c7c018839b204d1a2687284730d4a0af463c437580b20dd42b3ca2b16850dd62e185670b9614cc2e7837505c61a2456fcc7117b2345482689a9857a26c2344c9a90ace173c2e1837505c61a2255dc2f910f91a2634485c30b9614cc4968c810a8a424a496c2bd17ae2f9c4968c2a8d13) (ReplayFast.packedGroup 6 0x146466c41719f2e173c2e182e302b61b2c872837b06fa0ddc1b9856702e2304c15e90f082e33e5c321817107a1190e1868b73188600c4813456786e6184c0b980b50182159c6098c0f171e0af40e18035041e1906006909f0d79159e309817301823e5c1e8c30d18be2e6462190bf03863e9418543739f2e2eec1868bca86b301645a18a5f010f063c7dc81751faa01643098b1f164600bc03686690ef619d44de808716a20f3c7918b54861702dc0938108828b01640a2822b045a2cfa16bc01f06ad085e10b8bce84a7016459f414580b2159c00c8f970b9e170c1718145046e0b5c3be836d0c32185c1de825285af00647cb85cf0b860b8c0a2823700323e5c2e785c305c6330c8728f9702b61b2c1bd8c85179e085c6318f991f21094e6618bcf0a66085e15e8c62828b056c3658f9700b2184c59a8b4d164e0af40a28b5b07a2151459b82590efa09b412b8b31163e007401890271f060ddc0cd89dd0c522d520a2c05904e628945a883c5010e19dc3b486b9028a085c0e081c704ae2cda0a2c05916b214645a4401980b200640a28b29045e2fca0a2c01900b20b5c0a281a50032428430986150c2e0c2c129822f0452099466183591e4616a41b986410c2a185c3098f230b52170c2e5852919a6331c52b90648c8332cc3208cb519da1604527437384fa41ca1acc61313f2332a129c30b028a0064850805904a60d641b98227167d0dce309861704ca23ca1acc0591e4e3cdc1ac425380b22cec5a686130c2a185c5ad83731e461694129430b803208b4185437583220272185c05904562cfa0a2c1450032016416bcb43045e32e20a2c1450d32051452f836d05ae00640a28a5f21421b6c11782290b76185c13286150b8618441ba85cb207614a44d485cb0b76185c2838619077a1a94321854512350b5e00c814514be428430b827d05ae0f9c1ee85790afe0c2c1ba822904ca192c32180ab07fe0212325c3cd1fed190e04386730ef2199c7c58c4316e618f6018806c86eb1864309861700763e4c02083bf112a226c1bb888e861709f41ee85790afa4284391806b044243942398acb0c850b5e00c827d028a185452f861720ae0f8c67b8221045e192a0a2c01900b20b5c0a28019045a428402c8b5b166e0f445184145803209bc0a283e30afa143c2bc857f144a184c1858d0d19f20f1c04386730cee1de43b486fd0dde0fcc86e836286170064137814507c615f42878a25045a01645a88b49078a40d20a2c01900b205141168b4285af08b45a64145803205141168688828b0064512822d0c790066309801917fe05141858f2318020f1416b8bf318162fb402c8b29046a2fac60481c30a2e1a2a16bc6131e4630041e2819517da0f8c25b84bb097a11045fe831916d60d7413c82d7038e2fba185c14500320dd45fb8c050616302c314867917e6302c5f88059165216ec2e586150c2e08d41b48beb0b4230242838bf90b0613e45854679981618a45ff8bf100b22ca436586190c2a185c2d28c0122aa16141bb868515010c2e1858bf307ba016459481511ff219e2185cc050eba2fb45f880591652185430b8c0121da19cc3bc86fd17e6054411a8beb0b5230240e185870d160c2c184c50f012e15d20a2c01906ea436200cc3750032336c63381450612052c8428cb900b22d0c11a8c4903863f22184c1a518ce01645a18309032a3f7433d8c49046a32e233dc61307c612ec22084b7097a0f140e18cd906320b5c1ae430999c20f3c2398cb900b22d0c2dd85cb0c2e08d4184836919aa142c87d8c490c26185c132891509f23392184ccdd193a3e2c2c38ce4828b00641ba8144849709e42be414598460c3c64e401986ea01643098019028a092c0ca8f2306122d346538d151a1a0f2c2c280870ce61de437e89ff0617029c64481bc861300641ba8613028a092c79181950cf60c24185468782a224c233dccb51a3a0f1404386730ef21bf4669805916b6029c0a881bd1a5212f4253c58707e50c2e30a86170c263c8c2d285cb0b86317c29584a71965094e02c8b3716a21514848424b80320dd41258d151a1e18a468a8ca718e2172c2e186150c2e094a125c14500320dd4185824b18f2172c2e186150c2e16842958d21094f145c832424b8b96170c30a861704950fc6396815f0dba1a821b9c0590d0d0c2e02c85cf0b862d6c6408d2500a2029c868847313b243940a8823505760b8c62d8191038606f410784bd0d7a1cac34f872902be128c05a84410239094e2d0852b1a26160c28b8b1484971684295861308e618a45708ae90aba2b8a0a2c3750d32092c30a83750032173c2e18617028a067c171830b182630e45dd82bd212626e42d0855f136905161ba801900b20dcc59d8c1b1ffe32d40a28cae84970dd434c83750032184c125825306e60c3461c8f2d21ee0f6c8168c2e86e70dd400c830d0c2a184c30b8c39186611cc31485a122ae30da129c0590c262cec62f8c1b1ffe32d40a28caf1e5a026c12b8c591949051630985cf0b8611cc31489d921ca0b8c0a2883b034e1294043909b0e4d092e1ba80190502094c1f8892d00a2129c04f809d07b6443c12589bd0cea1dec361867b038e0dcc640467b849a151465f44a786ea2b7a1f8c375003228a4363867b18f1094e3208c5f190632d452982f906e61dec35b900f194900661ba861707e2)) (q (ReplayFast.packedGroup 6 0x17cc7af4c2586ee152a611c62503112b2e34c84fa8caf0f3456546518ca21e12162c2c50cae1dda60fc6a90861306e35487751e1116ae327835c889316ac2d8844883af075c0ec85d6982f133425c4c1381621032607c1c303bd302e07582b89813028c12d8084980b17ac3164bd9815a2f621d3c48b074e189a600c0ad032a02723bfc77f0ed52ffe78b860697fb13842804bf983261baa5fbc58b17e7194c3b94bf18eda1c1c2184bef86320f3479d45af815e02846cb42c9878e297c1b142c1858216bc16444b5804e12d25f6c47306fd2fae02480fc848f01b4851824697cf1a74336806e82bb02ec0ae4be5816e02ec6c043b3876602142a8840c97c302142aa835697bb18fc32e4bd9832602725ebc04d00452f4e2788bd18bfa175a38ec3d50a2a0d7a091c197018e048a13bc19904ee0bf2357c6af0f121c74352855f0a8e16ac3154bcf84c2028c0424bcb892601fc0c64bc79e1a18aa533c3eb14cd2f0e0fa8856977f137c27e4bbb881e10c239cc5230d2e1ce25dbc49b2112130c3588788976b03a41594ba183ea0ac25ccc0e905de0aca5cac5e3211903fe060816c81f703fc00880fa9727157c3164b8f87c615ea5c5c0a508191b0e27d86c30ea12e1e3198626970715342d44b7f814a02125bec7070e7613ec2d8842e96f3103c5bbc707085d2dce20d843e96df080c15b4b6d8bfe115a5b5c5ff05b92d8e31b862696b7177c31344c18e6213025acc4c51ea618225aac4110e373d9438d4b518eda18225a6c7310e661c1c3b784310b5a18225a4c1f5056d2d0e0d384c4967f03c421f4b3b89de13b40114b37886210bc0698327031a0f040d283e709892cd620d847a96630a2488f4b2d836606b404e4b2981e60ada593c1fd05612c8e3b78750963f13842a54ae981420272570c48709012b7e82786ec95970c64538c35f14bf28b402e4a57832a02bc5d34a53891a0632518c35f145728b402d4a298076020a512c197018e05b21dfc557077d27fe066816c93f30af408449dd88a2048a4ecc0c1031e05d40b6475f80661d7a0b7c16d02de033c23d4249838a09224e7c1910379270e0c981bc937f166414a49bd832606d24dcc6f506b926a624583b68c9319d4324492d9efa0842395c72b1e8d1b46368871b08e91d863b0821292370a7c158491587924062485c4cf037923ce013839f0f0342dc02d477d8cca1a141f94141832205040da437580a60dd23bdc65d0b3b413c036459b8b3a166c313476583421d923bcc0f901fe030c1584771862a0d721e8c19d00a60f423b4c21100160d7a3b3c3e30eb11d9613f8f408ec340741b1475f873e01ba1d8c0a503060ec4041475da0321a8a3acc27f0af51d5e00e82088eab03840f580228ea7041c323474d857621223a5c1d104111d1602e8f7d1f211d0e2ef85d905e91cfe28c86df20251cf628c8737862a0d7a39ac0bf02351cb620385a88e5706f4246818a8e530ffc2d44249a0aa0922393d0030e011c8e13f83048e3f007406482b304111c4e682805a8e1b0c7c18e85d68e07016c7bf90ae8d8b00ac0e286c504911bee35884c08def0b8408e46ef80da1b7433546e99f42198c02e46e5824a0182170c5ff05b50b6616c85c905c11b8610a86dfa03a0d7a36ecd0500b91b6e1e490a88cff02e433f46d5878e0d7a02cc0591e4d1b463b887648d971dc438946c78ee21b52348c7710d211b0e3b8873c8d031da4340463b8ef218ea35ec7790ea91ae63bc86f68d6b1b8436f46958dc21a52358c7370e691abe39b871e8d531cdc38646a58ebe1d4a34fc75f0e891a663af873e8c9b1e0432646978f021d0a344c6dd0e991a1636e87028cf71b7437446798e561d6233bc72b0e9519d639586b08ce71d5c354429d8ef60a7231fc77b0c7d19be3bd86e48cd31dec35745b78ece16da326c7610b6d0a76368829c801b193400646498c920032323c647001918fe31f800c8c7718ec00645078bb6141a15ac5df05690ade2ef82b684470154111447d8c2611f223fc61308fd1206309848088f7184c23d411b80a6046a090c0530241048e0298122823f014c08f411d80a60472282c5db0a0914362ed850c8a13176c284450b8bb6142a21fc5dd087d0ace2ef82b28573177c15c42b18bbe0ac2308c5d90c2104ee09d90b88c970154782464380b22d52320c0591699186602c8b488acf0164593453380b22ca224ec05916850f4613f906c86fb014c0c8814102350dee0c88053026e3eb21bcc053032204fc08d43738aae09921acc4cf1e7d085e24f849d219a0bea0b8c49b1215051636e86fa810f0ffc1db40358ef21a5a00cc171198600640b88cb88033051400c818f1f7205d47ea815b0b9e170c7cb817105ba1b2c04390e506f60ddc10b8229188e2e745bb8035204d085e00c85cf0b863e5c0b882dd028a021c0c78fd50c32185c10b83590a6505160b88cb902e2051464d830d183d0d6653883bc82e3051400c8f9700b205c45a68cdb17b208bc11a8c7118a20af40e1820f0d7a1cac3378359031e3f5431e8b7e86b300640a281710d32336a0b8cf970b76173c2e18359045e08d41718171031e029c0a88fb902ea0adc0de846905e905c60b88c6719ca31240e183731f06025c04c819b19c2425c345850f0a2e15f40a543738386056c36580b501822e8401a83730d1608441bc864086e7) (ReplayFast.packedGroup 6 0x1442b385330176186400d8613012a0e5432083cd00b2190c25d844100321d3418342e781d20b9a1d8c04307613cc611b85a29e5f0c9c1b74f2d8bfa0b7c793c5d30a5d3c8e2ea82de9e3b0c541b04f1987c23c1613c85769e0329c47e94eff87c63bee0d084b69df314ec29c8a3c9def0cac5fe4e9d881e113254ec5f10bce17b458b4a77953a0cac53b4a29813e28a274dc41b08f9385e2eb870d1c2b13cc0114e0f8bc63e1c3154dff862e0e641bf4dd983aa3d5a6e2c03909f20cd26dec3df08f212da6a7c0c71fd93366246863719b115d60e682228ae715cc04d85748e73137c5df85610e7132262f284df1912181a69ec51f042134ce249818c9a5316fc2dc84569a4b05dc0414d21882210ba26ac6590c55134626a84d10c4d3476223810a8e271c4c3534d1b838e18fa68bc5ff05c534562828d138ba210fa687c0550fb317ec2974059892a0254048805300a2006c00b85cd0b86184c2b38c4f1f06115c22380590fb134360288017001e177c2ee8b21029e03f2684c2bd187d340609590e099fb070c1074cf980a617442e2845699ef158417c8c0499c3024c048830499b74064884865b1f5133662a886269997112429041c9839607243264cc78c0a19343b54cc389d6141a381c5df1e3914c609587028a5b14c42e2852c8f23024404487908b37166c1204cbf8252371a62cc5e30c551f6e2ab807f07811ed60e1868a8f2305540de45f7a0b6182a179c09500360bca1d1c31906fd0bce2a7838e857f117c23285f705e61e4408282bf025204ac0488089024a06f41d183e700a2005c007836f064e1ed43ed8ccb0f611f6e2078f6d08651ed60928017001e332c3da4791857e0bcc2fb812902560e8c1f380510fb611941b787cd064e130c7b084348bef0afc048808905e604940de83a307ce01442fb8cbf025a11941b78791064e330c2f9840f18b210ca65fc0950122014c65f4a718016000c53845f7812202241798125037a025402985f7197f12e46f245f78122022466342bf812202540298051057e12e469e42bf812202241798125037a0e8c1f3805500a2338415d81050fb6330c232836f19b235446a28d4b064e17dc28c82bd057e32fc66d8d4899c3024404482f3024a06f404a805119c212e46a74ce1812202241798cc7824a06f400b800f198e1194665cce101fa0bb466942f385e6333c0488093060a025422f846d09721e5c3c682f91d650bce1798cca99e715342824ced89be13ea674c48716b5334e029805119a5339656f806e997f1edc3e987dd081e041465f4ce18bf20ba46594cdda1b60a1266dc7230a6117de04a80910bee12e266cc0910112014409281a7037a353a669cbc719a634c4029805119ab049c69b4cd380a62f1c0288d46978f2f1c095812d1b792f1e6e281291bc11e560958e4c8c1f014c0288d3d19aa353a1d1c795024a0254048808908be119425c83a3178e06f43074bc78122025425c8125002e003c66980fd05d22f1a669c05300a2334c69e8cd5824e34ca669c05319c204b46e04bc78122025425c8cdb024a024c0298017001e0c146638bc719c204b466e8dc0978f014c0288d3d057a35da307c05300a2353c6708de487470e8c3ca8091012a117c25c8cdb00aa01446678cd30c1e2f1c66a8599048131466b78e0302523762307c091012a12e4029860e87471e54048809508be12e40298cd90746333c669860f8f6e31443ee43a38122025422f84b90f2a336423280510c8604942ec808900a6005c007860f19ca34f47098e1706ce1034707802d037a379409686571b82385407c83a31e393396048809508be12e43ca846519c2024404a84b9024a02240288017001e06f46a7812719ba34ca670c1250122022400b800f025204ac0de8dcb19bb0bc407e4cdb824a0244044805500a601446af8df7025606f471f4cd9812a024c02a850f0af6335474d8e910a2a3a7266accd51df2145c77d4cd58a32147c7804bc780aa3bfc77b85191d311e5623687948e5f2f1c3974cd3812a024c02a85f50c2214c431985788c5f1bec31747959996333c3c687950f2e0be47b186fb8df61e22667c09301220154029830305b1332e178878a998f069c3da4cc3834e1f6a3e7c4890c4d1e463c881a70f9d32fe2258f5d085d32e608287b6996b014c0288dff1ad204ac7244cb380aa014c14f82de995f13ac2974cab8cc21bc48804ca78912063236ec3ed0dba1c02039c27b00e53296047808d0af932861d48c9d86360e3264dc423192f0c8c2eb4137826e04722d3c04b087a0d5a2d1c5a30c3a169a07fc17901fd32562ef8f30991b116c6464c9187c20c8c1c74c8f965a1aba646c5e71441322e1b8854699131db439d84fa990f13842738a6c990b17943024c838bfe175a640c4e109f51abe24684da85cf0b9c7ba45b189321abc2d885ad18fb151c7cd862a8d5f12643578c6c885b16c4216850098f318940c481870086021263ac4eb0a091b0e27086c30a8d31c615180e5056d31b624c847498d31574273854698cf155c03f826698bf0cf41a6802285af004416b4c5d83ea098a62dc1f5057124b6496805c98b31c14388844a98ab17d43084c51820a380a624c5b7188f1aa42174c438d5216da61ec54d0c4d30e624983bc986f17a478c46798ada19e47a64c3389c213f2617c5d3056d30ae20884309853))) (q (q (ReplayFast.packedGroup 6 0xe3c0b481d2882b10548388a92a2ff059c23e45a58b4a0e42162c5e3058a3daa78fcf1f22ea45fa8c0c26f0a5545fe07082b293bb27740ac517d85be45ee06585d6a2f3141c2e984ed09de0adc8bbc0e1004545d615082a30045459e1a09166a2db0a948b65173859a175a8b8c453089e175a8b7c421229145b61538022a2d715f42d14d7d9a7e111c6be4f7b9ef60062788c5e31e2145a604b857c89ab178c26a516781e645928a6d14d21352a1624d8ab2905f2a14417516598e20adc1508022a2c729442b18a4aa2c33b3c3148eb0a2bf03cc15c4eff8bfe109415385d6935726ac3154b63891a2d8a68bceff096e12c40cf8d1693573ebc4d6849913552a460d581a2950f01fc61c483b81d20ae241bcfaf136d20be543849f152120b64168837093e20ba41ac83b092e20d28aec2f9136d45660b38480a2af04645b651558d8e1e128a7c5f9229d454e06180c50bad27562f189d4a2a3023c04c81bca29f0a9c16d4fad832a12e20d7c1af1f5945360ca8186877f124c1df514b8c3e061a8a4c48908f5451e214847ca2831794566513d8a6e14ec4cd454b848a0dc42a5513b84320b7a89cc4e10a8d29961bb8a64956310442078ab0a26b44c41585133864e3222547c5590c4d27562f685ef13a912ee04784ba882b104420a8a8ea19f17ec2eb8e1589e23852043c54f0686021a279c4f3219d1c562f681050ace1c54225477f8bc61dfa898c1eb03f6008a897c5fd044244b6278852ea257156c296512986563fdc77b4bd388462f4a88bd117056d448e85283ec9f4f0cac77b8fa71a4130de2708c36a2430a4c20585a29e2f181478b8c32a23f1db488dc73b0e0e30cc88d8430a23b1c1c5dd475780921d5a842c4932109446e06981dd056d1cbe2f6855f0e5e130a88cc49909362ac288bc0d3177505c624c8170905b126424d882c8f0f1e1c889c4e10a913e4e7c9855d133d10061ef84b287eb0fd4200511181a610d2887c497098544362d4823306dd441e0c381892207010c07e504d8a9a33cc28383672099440622382c8a1fb023c25c50f987d62d0a788cf110c1143de1f184b2a1e702bc0de8099081943c61ef8390a1db07f428450e587b20e4286ec0ef040e0ada86dc36b047d436685f804703153d6620a84971eb1435e113852ea1a70d3428450d187be0e3a3a9c29b05321d4c06b50cf843614ba866c5fd0a5d432e2a68cc2a187153428646558bd219546904f559eaa182285fc1870316028404250bd808208f25e8c5db09d62f4285cc1ff0a190cfe19f850aa16f0f7c25c49ed8bc617a42f289eca16b07f415b50af89ce15742a450a98bd2179c49d50a78a5e14a410f857892ef25dc4c48497130125de24d849912ed428e0c98186a13f023c259509d837a062284dc187031602840de509786360e3a781c3770b61130624b84c11e05424e24f8c589f4b154c7d25091845214b2847c31b0725421e08d8456a10b153c5c3471989321c62841c2f9211141fe4ed82f915d941f62fe84f30bad2afe24f8499157d407e80f83c0a0f3127c55b5077a0b618220f6c4ef03da141a80ec5fb0bad3e6e1f085a2980b158c80e8f9b18092ffe5ff8c80a0eb40747cd906e988f311c3a05073882241c62078ab2a0df158c2f5862aa0cf0cac5be50658b7216f42944fd3a08e3f4a82fc55b0b45417633b86f29fef3fdc3a05055893618aa826c2310b51412e26f85e520fd412614985a8a08f42d42d45043a17a16a281ec5fd05bd40ee27590398bfa3ffa387c63320651a56387869502692b961498ae4a06b0ffc2cf50338bf20bb43084c978642325a815ccc3204314b411285a2a03b139c2b18546a037101c2cf501587c20272807c0450105401e14182649fff08842974ffb802a020a7e5c28f1f953fe605280829fef1aa421a4ff184863fb6514826a8b4b0f641f085a49fbb0f641c74fdb865629fa7eac5fb0a513f4e1f0857c9f9707e41324aab81c6008a38cc49b15550d462478351167d130638c84c09f93007c00a80fc966f01fc59b860a9f8f108c0114fb9851e09aa7d9c3e70c813ebe2f782f90c593eb60d5809c966f124c3b687750e0e1ac459b4fa9864e1902663c4e70bca331a7d3c6a90e8107660ec81cf0a0d321629c8c849f4b0d1463a47179e061c5c5dd4fa387c215e2636c76d0c152d565aa8c6c9f333e645504f9d8bea14a27ccc56115313e5e2af856315352a1624c849b15093e4e2af8563133531b62088c6c9573127c55c4af7884a045c5b64ae795ee12645734b878bb22e1a7c3c63709b53dde2078f769f07195421a4f7f812e06f27a9c4c51ea6182a54fc55d153d1dfe3bf86089ef319545dd4f778bce3de27b6c347078119662f1865921111e1e35287870c593d961a982050a153d8e1ff834506dd3d862b08c049ebf063c04e4f5d8a32383a7abc1f90a193d1e3b686049e830dac0ac4f3f834e1fc279bc2790af127760cf89dc8eab07ec3aa471f817e1c7a39cc5350e71322629b8c889d3b179c74e4dff815a273a038c03100e116c62af85b0876702941d94dbd8056303a5ecc27117b1305e0ca8c168e5b18dc39647298a9e1ca25dfc3cd21f119fe096867e8fb70f146ff4723833636f2321c4d90f21190624987da826f064409b46198a6a2efa2b3c2f91ec514ce0d08722828302b40a040598126005c0488f8300a6) (ReplayFast.packedGroup 6 0x6546c8836d1b26365c18a83c71b3649fc1f1809d04f209f46c4873f1b0d4a1e0cf811ca50b070c1e3868b250714646cd52818056195a37cc3d30df2366293fc36b1b220c546ce856d0b02362c119853ca4fb362c903c2371b192e9e1698d8c8a7b1454926871d20ba14f2167c2cf1b190e861d092068df30f1c5d38d968d9f08d46c646c9872e0e3a35ecd9b0adb15b42c282848adb14542c283c70d9a1b2436790290d7a1a1438e83630ada1be41f983130632126c1cb8d9521a2366293cce971b0e49e493dc2271b1949e66c585851b0a00ac8f652778a9e31e293ac551051e4902939c2f9135d49c617c89b0a32b465448045758aea090a8aed15d14b149be8b68b6aa2ff12248bf526d89260eda580c3150e3929de53b8b00a4d7349c681851f18f549a60268356a463011c2ed85dd063648c28f5c39923d53ec67a4869d0ce63ec2933d2670a2e1464683526798fe14546355265829e2cf2852d0a507dd1c6e88484758c9e0026004835c8823104438d8474a4c706540de52618442090292fc3eb098949761728f74a4b707f486552598c3a09a292bc02714bd49562e485d30a51494e722812b1bf549460948dd4a49f08bc2974f278b923c9a798c3691e6149366c284f91b21120e2418480a49717f411092498a5e174c16d524783ea20ea902c01f084e2b84902847aa48b09a4921c0a3010549060fa8264a47f161c61a523d907a0fac4124fff8b7a16e47ff523b8c3618842d45239a27a264c29c8994a46f11e479e52359f8614aa919c28f0e5148c61d48356a45f0ebc8a1522d9b960e6c672504987361b727a1c0990c3618841ed8f42908714e4421483f8c3618842059048906b0a2c10e8240905b20b441a883ea45717f41714b318aba2cc46345229881e446a803c245200d489e14186989e8f2df47a3522583f2488e2aa8506a3770f8c8dd52218a9a167a90fc23b047a01a417a521d8bb63e541da85552045486e2318356a433126462c51ab807646aa90bc04516fd48562a9850ca427124421f521185ca246a4d4c4031351483e13c91bca18b3ab428c8e769dfb14648fb4ef58a321b82779c5fb09e644b40114e9787aa431274ace971d2a3bcc28f8efc9d2f3bd474685151d2d3bd628c85171de91b7e1ea81c3062a1b7a5f9cbf30b1d483605d815e993b0f7c23c8c9ca41711c41ef8c9ca4130c641e6835ea40f0f6484b5205833605b2901c1271b19480633d8670939f029c4e751ffa13647f60c88186a31b031c8c651fb807a03f28fcc0a70379416628b90590d7e1a2429e51f78c9e0d7c45ec00b0d151fe645e81a70ff147d62a88264a3e702fc08f51f1833a04828f7c0ed057147b666e805ca3d70f141f751e9809a08228f3c2f103fa0ac42e485d30c22187428342b585de0ad206fd1750046037c15951e585f23c4215ac54d03fa07b47928507056a0c7c02580df004547260798f748d2b1a5421a43f187e2128a598c3990b1112862508fe88d33138434c86a5239213f20e7c3ff0a9e2cc4633864100fe0d1c13581cf004533a63098ce8a11301348c54b8b874a2e2a5bccb791ed53b1628f85171d8941060c780af1fe93e560c086269d3700a405c8de582be467c02d4ba7815601440d08ba69b970f348204dc1890a3a6a185c30b00523e52307c0530c1e37946e5812b1b813796094812d1bc919462f686512111478e17c87b28f2b380c3ca8d6ea3c30f540e186dea3bf180c23740bd817a02dc21851dd8eea32128edc095012615da7aec51f1eb947663cb849b0f25475e1a48cf2a3ab1ecc24d87baa3a317fc8e84bf397e6181a8e9c5fd23a30b9465951cf80aa014c8e6c5d30b8a0b7a6f7c1fd1bdd472e14b864c894b0f4c2524bdd97ba01725f8cbf10c09472688981dd048a09928e3c08304d52de65bc876ca19b015402985fd219a174c17151c58bfa32ca689c5551a26142a63ac34918e91ce60eb82568bd717ac39c4cab878e32aa8c7c1272311451e244918e877f01fc1df4087891e021a7b2c5571ec90eee244914683e315540f84137817e04da1dcc3bb0c4a0ee236fc51f0dbe34f279dc12b19563d245bd800900023cea01fc03f1ed1470e14781f50485470628281ed18bd46fe15182b2a37b02bc83651bb84e63002821d0430b3d46e6046808f0af146de04b80990af146d608b82dea3670b7411382e2a363043c16f51af851615c42d151ad8b8e172406843538a9a0d4c85c407780ee0ef28d5c09f010946a627683410a09469e0c2812302b1469611582e2a3470b6411285072343174c2e282dca33f3f4432e519d8a4e175a8cdc1a10605459e1aa916683e313bc0f8850683b3076412b51998ae2095a8a0c08d1efd3c7e0c7817295b706340c480c117d52afe02580fc950b2afc5428ada9a63108c1924a9d953a4502144c26904d60a2412b4cd5840e3c7a5e3cbc71a8e335469851978a9a141a7cdcca50b450fde1fb8f9a9907184c641519585f2239a641d16d1905464e1ed84b8a32303a40de518f81c205a40c5514782d2451a641c421190546360cb811c9567065c063811a94cb2acc5328acea3170c6c0115189816e042a627cc4f0031461e16f82db230b067408e44bb811612ea85bd0b70901460e13f857ca0e30b9c14f86f695270a7c64146f78dee0b620e9c489085205a40e990d10901074e244914908fa)) (q (ReplayFast.packedGroup 6 0x2d743228d2b0df23674836822305763fba37cd0591b2519166c9810b1afe0d9405a801d0c891b561ef92368c8b3fbc33e8fe105761bd400282230a1e1b521b2c1c71b32042c6bf80170612365c1ed809d2032196c83141c7838e361c126cd8d045e089c6958f8f1b09056e28f815a838f042c6bf8d93088e058e941815b8c9e22f41b240b3838e363c0b180170612056c04e80b31b0e042c6c98d7f049a0f1c37c85af1a56360c8058c3e849b071c6c781630612402c0598d87049a143c818415b82b636740858d7f1b260f0c1f083e30cfa36546cc86f506324032126c10b1afe02cc6c3824d057a363c15d8163200909360b180b31b0e364c0858d7f002e0c240e38d8f049a0f0c1e386f9013a16bc6958c3f1b0509360e38d8f02b636740858d7f1b2602d400b8849088e36646528764838f058c0598d87252e364c0858d7f002e0c241e183c7013a365c05585af249a34aa0b1c15b1b3a02cc6c3810b1afe364c05a801f013609fc13c8d8f1b12071c0b1929682b7364c1ea80b31b0e147c0858d7f1e9a19f47d086f502b6093469e8d2b0016000c1b281051fc1056e6c983d5016641846c340b382b602cc3228d931fbe36746c6822f227d3f7e0858d7f02b602cc3228fe91e92364c05a801d04fa088c15d8fdf1b320f8c08446459b26042c00b801d06120f0c1ea83d31b3a366413e8223013a0a9c0688429084a12ea059c15b021640fc85d8d970c8a09ec0858d7f1b2602d400b830907ba46f404e8d8320c602ac32d8d2b1fce04ac05950bb84421914287810b1afe364c1e3919d0cfa367437a929b0a663662322c15b1b26042c00b8309207e09f432283c3078e02746cb85af01624a446c146458a1e364c6c6822f0c8a34aa81fd1ad24aa14a42e880d0a00b0c2417e473f8e7e361a7e6c5331b1d2fa633080608f6b42046c8472780ba000c1074405a50a361a0e3c69b20062fa2085cd93021610146ce827d1b0e1c9c13c8d89038e4a0c10847278216031c6c0809b016a007c35b90031fa2058c80444059b26031c6c080b507aa3f02126c51f0f6a4a2a085cd93049a36740858d870a3e0f548fb424d802e0c247e6809d049a363c0858d870196031c00f91830af2143c2bf8d93200a3654949838f072e10142998d9705760f1c1f78727042940160858d87079a47da7e6cd930216361c8028d890786031c6c080b5207e36741f183e11b3236547f4869d1f9940fe1e190ba849b031c6c080b5049a40fc34e90df07c60f8494a8d98a1bf40fc34e80c71b02042c6c3801d251a143c6c990df016a007c81b816382c60f3423883951b294a3600f824d018e360400b8309013a4a3494bc0b51f814a567e68d94a5270e541c7848708f94a3694b8d93078e365c94683cd1b294a362bb840521a140fe7f4928d1fd2005c18483c3013a4a546cc8d970b5e2eac6c1830d1b1509366ce810b1b0e4a7c0858d87003a095c6c481c7207e09342a28d95206e007c00b830907860f2c1c783f51b2d40fe81f929d1fad042e5d3810aa33b0f5482c913f9a56191428a8d9a8217364c06580c9003a042c11150df84ae3622085cb5d16be41b439f8d2b1b3a0f5486f40b3861234740858d99088212e426684c9250a02ca084c3091fbe04240868d99088212e426692991b05418e6cb85af0156360c8318d2aa13304347a58dcaa0db14948ce468384e61a0a5f2c27320d92e9635f8fcf0dea196c1af800500bd1cf60a18ffc8613364c89f8d872526365c39e8d2b078e3c0428f8d9d2526365c5d28d7f0322360c0cf8d991e5615fc184473da526365c1e3913f1b0e4024814873c974b4a4c6cb83c7227e361c5d28d832132111c6cc81a10336363c5f282bd20123fbc814812b1a561cf61b58d9b0e7a364284cd2931b2e0f1c84c913f2506361a5d2d2931b2e0f1c89f8d87031e06540c98d811b322e946c75293a5260db469552a1857a33f2949d2931b353bd615e8519088e3bd40058760a5274a4c89f8d871dfa364a949d293252f366494ac3d31b254a4e89f8d87033e06840ca8d7f1b1e49366848d82a27f49346c18007032a34ac6cc8d8d044e3614015913ea49b493494b513fa27e364a926d24d025635fc6c6822b1b160674947524da52a4a9c6c7924d1afe06441868d82a49b4a9c9508d99254a3f9c9498d83031e2f9492652a7a54a3f9c6c9819d033206846bf8be51a3a3662952c65b00c24a5a951c3c922094a860d081952526360a94fc51f1b254a761ea8d92a537111c1b1529982564a5e39f8d2aa52b4a146c55293a50a4a466c5928f861a363a942c22b1b19493668e8d92a40f02b41ba453d9b220c5429e5059845a1af46c54007800e1cfe1178d8c800f364c39f8d9906d6364482c8d871b36029c0288519062a0f4c1af86f320523e8438090131b1209e40038d7f03220dd48de83e11b2e36549038d8b0427161c8f540079b0e366c28c836b1b220c5439f8d9907a60d7c3798fa1202636243788f4920b2001c15e8d8d1b1e08d40c992851b09001e10980071fbd41661b58d9b1b0e367492686cf20b149366cd858324f941666c2924d20b1417682e8540a50b014490792851b2d45ee064917aa51b0f1c6c94f2b87923caa945c6cf1b091a0e0288682a51305246c64f7d9efa085293fc3dd099212e25ebc70d17ad0b4e6c682d31afd1cfe02880a706d6) (q (ReplayFast.packedGroup 6 0x9f480a453d87fa3cca285ce011bae04a46b64477892e2b4222acaad09362b5a202cad922322baa200c19b08010e860cd8172870f171c2ea82dc86c30a8c0708b6e859b41ec18142c58aaa142a142c2ef2385073e2fd8a1b039e0b3414285c706c2203c0828f0b0eda1cec1d08327069228cc1c385010b660be4162438783ba171c0e783a10b920e1c15b89508743484c0798950870f10f40e7436188ce073e14282cd05f20a140e78f6b0ed61b4c2e482cd1e22156c296820b058225440828b99101d073e2fd81cf156e075448641cf8bc22d440e785c9173225420e7c5fb14161d3c383836114363f6c47a840f09120a147b5876b0e220b343e085e10b8e27ec407807f020a28dc2258951092a451c23d917f06e20e1c1c49139039e157c51c43618bf617842e48361121a2aa484683a112f10d861428f6b059a17241b0849f1226260c3838bbb0743034c5a44361881e1dac38885e108960414407435985ee3c42184c32716f10b4e1b39212859b17f44d6428593220a142fd8ac10bc21724304876d0e0e42d406980f317762a5a142c9910bfa278c7848af3050a2a5c2fd8ac10bc217243b6873b059a2bec29d82d318662be2169c53b081e077415b80d317e10b362fd8ac1152e103c1668af3064e0cac53583ff0c82247a166c707085e2a5a142c5fb15823c2c3b6873b0b8e17244c880f3056e0774909832717fa2be212cc1a10971093610080f5056d09262ab8a86842b174c2e282da83ab15540fc8cc282c7049407d8bc682b7202c17c881a828b0f241cd847302be1a8434e81450cda0dfc002806e8217187c0c640cf84e626fa059c0472315001e0ad8d93016635fc0858007078e0f541e98d970b5e36740678d9882b7056c085808d06120c0a0adc0071a5602cc6bf8d8f2012400c80c865b049a361c15e8726821b133436a40b39b26058c6c3815b088202cc32d8fc51f9e4a0c108800b06c102ce0038d2b01660c2408686e5023504360038d2b02c6361c0ad8441021602240598b5f16ba0aec2ff81d51b32115487a805d00c23614016810d03a22f5c6c841d5800e34ac1e9805d0e4e00144dc86be82c702cc1849289174e046a0adc0b30612056a085c10b1b2504360598309024a046c1668d8c821702cc184810b021a11040add28902390436085805302b60f340868d9482b707540b18d86821b09246cb83091fea07546c380071a563a5c6ce8d9b04f214646c490130d7e3f3c37a865b21de0d82085c2491b2e07546c380071a5635fc6c6810b0a1e056c6ce8f0120d60f4c6ca8d99019e133c12c810d1b1e1e443b2410d857a085435d8fcf1e92196c80b810c84b309246cb84cf08820d6436a847702aa062c790415b800e34ac0ea8e971b0d042e6bf81d51b0e001c695810b1b3a147c1ea815b0d1640c480c8003020a3eda085cd7f0492365c12c81d51b0e001c69582830612366c28c906b224a36546cc80cf050a36248098fcf0cb642040854285a41e3c6400d85950e524342124c1d51b0e001c69583c725063c020eac1d504fa367412c82491b2e1af46c9424983aa09d46c4827d1b3a09640038d2b1b36160c93d8d8504920a142a286cd1b2a34141d087b483ab015418481d51b2e3fd46ca8d9303aa365c02a8d9b000e34ac184809d07ba367428a906a83ab015412c80071a560c246cd809d080a364c2b68d9d03aa0f8c1f082231b32365415d82d3088e42646e5800114bd10166cd8d930a1e0f0c0038d2b04b2161c184856d1b3a0f8c1f08d991b2a404481486f50e02199425386db00c212f46c18125037909666c582591b350d963be805c84b3101412c85191b2509660038d2b04b201546c38d8d046236140e1802b1259096620282591b3a001c695856b1b2509660038d2b061204241398d97013a0f846c98d9520221bcc7d08657005636141128d87202609646c44007a4fa0d946cb80ab000e360c02883090a7a36741ee809d04fe4a3a29ecd9306ca365c6cd85830d9e0da429e436586ca1cfa299c3c70a32129c380902920061da21b2cd9b1b260f1c77e430787c21a0a167c3c70e6d07560e083c303aa3e146c442778292047408d844f08a645ca0e3c1430239042e1b38d90821302c45f240cf9b0634ac09580cf00aa361c0848d8f0a660aec7cf410980aa43fc6c340cf8612033c1398baa819f360c6c5928f1b0634ac0848d870612033c1678306821330fc68482bb1f99033e13e827f1b0e34246c740b3803e364c0598d81019e0f0c1e983cd02123662067c0cf1b0e071c15d810b1b1e364c94180cf1b0e02cc6c0903704ee36220e3cd93019e071c6c3410b9b26042c6bf80cf1b0e0af40e3d283019e40c46c341099b2a11e41ca40cf838e366406782751b1209f46ce810b1afe19f40a2836520123fcc04d80b5061204246c1915b22122dec901822f1a550d960598d811b2611c423c8bbf1b29042606782751b1219f40a2827d1b3a026c0e38d99016636046c981090882133436a8f3d1b2a11c45df4109819e042c6bf808d038e366405a83092212049449840cf8166360406780cd021635fc05a801d16be2d7408483651b3a41b43a6822286cb0d9437c8d2b1b264a1493c410986ca364c084919d1b3904260858d7f0c8a04140e38d991b2602d41f18fe91e920422322c3650166360406780cd021635fc05a801d16be) (ReplayFast.packedGroup 6 0x6ee2078f0b0eda1c1c2188a7f006e034c3ba86b1088212f421580bd057e0244044805300a21a3c26282fd21aa19742378f0f02b206ec47980d7016e02e46cf81771bb91a3e7b4907685fb014c0288d37088e35a205ec7a30126024402a805300a21e6417e8ac1196a1a3c05e87d70dd61ec41828fb68dd7015402982d9238a0bdc7e387d2817b0bf40288053017a1e543478cb500aa2b0404980910dd62d443bf8305238a1fa428f89e316911bae02a805305ee0b643e382f90f5d02f63e3868f00a6014417e80bd19a6333c7b486090eda1c1c0698ce116a22eec8f140bd892a02f402a80530cf22db205ec05105fa014c22d87c1034e1a3c6f08441196a0f4c02a8ac1012602441828b51057a3bd430588490eda1c1c05e468f857e1f1217ec125057e024404481bd0dd60bf422d87e085fb0afc3cc86eb0faa02440448125036a0bf406981bd091a0154029868f020a1ee416c91c505ee1f9c3f787890d522eea3c4c0590f123d843f687a10c6e2d6a347c1a5025e447434746eb85fa034c0d287b30dd617a430487750d2604bc08287be8dd7024404481250dd51ece0488089024a06f422d82fd01a61e646678f690f663de43d842fd8122022409281bd1eea116c3d7809101260bf40288fcb1e4604148734fcb80a637ec17c87c68f33049404880890f32118c0de479999a6116423180f300a61f040d38de100a232d402a80951f961e6416c82590f2a3f36223879c9f9704143ce4fc78a3e3c427dcc0f3242617541594fb785f22d4215fcccf01260244044805500a60144182846908be1f0415f91d508da47640de81a715822d4415e8de096b715445ad45898aba16227cfc2ef0f453e3617887a289f7137c29a84fa9ed3179c2f487b29a2b154c1a7848f1a293d4e2ae8b230b113d1e00f801724ba1d549084c85a142098a4c1d0a104c925de4bb8c851305390e0b9818496d3393c2c38e4293af179c4eb46d99e0e10fa17dc2fb16d21b6279ec6130bae10a6214842700453cee2ab853c85974554165459d8b3a1bb2791d2511ac9337602e8d870052001a56fcd8b15be1d7a55dccdd2101228655d88a0990b264424f897895e741e45794b238732151a58ecc85164642ba58bcb17163a14d45864929925224bc29a892296bb2d740c24ca79e96442a245c3d309152d766538d80961f2c3c5ae448b8ee200b451543bd8c6e122c20185a9077a028c79142058aaa08140f88c5e9e6f175420e841f22622ca2799c32b1fee1a0a295c5c90ba614aa791c3bd224e0eda384c709185518ee31d86ad03c5081610285049e2b174c2e8811701a1081659d82050a193bf61c3827b0cf137f68b68dfc9d3707a40fb80229bfb17fc7ec926e9bd70be449a49ff9c0a37ac27c8dfc82db27fc7ad816c9b3b069c44b4d9b845e0b8a5d7c287175d36669398a449b2f17242e085cf0baa1ce20ebc5d30b92173c2ea81d72142425429549d78bd2178c4eb4d9593aa17cc4f94aed950a2bb26c9c1a124fd36461e9929a9b1f17b482a4d8d87124812485c1951215074e00e81d287470f341d14b5f8aae2d7a6c5c3c70ee133a62ab8ce88b5f17ec2d740cf8162033a39ec1910e79071e0c881c69b130bbc92349a98a9e26a26c3c02700b9273e09f89ce9b0b17ec8964b8b87b22e2a6c1c3e11e6d0bce17991da953b180c54e4c4f8a9e313a59ac48516691e460be87909b03065c7c64d7f8b86172c6b9c52f0ae534ae052922e807f014401f4d25854e45f2144c5510511345e1f18d1699e70f2c81641d38022074a38fc0110e3d2a4e2ef8a92953b178c54e4cef8aaa3f2a665c2a520f9313e31990348aeb15d41204c3f8142450a61ec0a11a49100623c8400985f01247b446798b8e3c8a314c6290cf12fde1fd854d0ade40aa5f8c0f101c638525f6c32b1e8d2f9e2f2860895570c3c7a9458f85060f9c2c7462f893618ba1a8c553069e46a467985d109de484c1a88aaa97cb04143224bbf8bb630f25d5d05b1e152e9e5fb860696f70f8c2bc4b5f868a3d5a3adc62d0eb6163258cc6a923b92c4e13e8240961f2c3c589856316312c3e2af8561161d2d7658b8b1d0aba2c6a5a8d2531ac92d267288e07025635ca37bc6f702351b861ea851f0dc105be0b7847e95fb12bc8bf4af9880e11ba575c3b116b52b6630f82f10c2217241594ad7868a33ca568c0ad03792b0671b8df10256355255bc27b04450ba6174891a955b0f1c1f74aa980660ccc900806e952f397c73282bd1bd52a1e228918c94d7169c1b74a1b84fe466a4f1c3e32305165e1e38f3a8b27165c2c98626937f04b474d49b98ba60a9c1528c5f19e526b61a292148d2f17c43888697199524b6009801d01f1247e07780e11c29244e1578bea890f0f042438395077124361e78bec917b01741e38cee90770124022818a9037297c6e5480f818a3f1a405cb3b04060b123dac0431ff11e46050877d8086020a3b4c5df22ea313c2eb474d87c2328239fca8515f91cde255917e8e4f01a412146f996020f5432746e580662f9c0af46d58aa249da367c2ef10751b3659d85088d7f153c31b8f148d7b15440fb8fb88d7747040f68b3b18be42e2350d175056d1a2e61785088d070cac27d467d89d6434a336c2210a591916305812f0d261dd22d7c4f10a51160e14785510e5915b60fa92108ad7155c135454580aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c0dd85191c6906ee22c84410d1e17843b081bb0fa507966de800e80b30bf405e80171b8e244c6de8e3080ab0144797401b8966111c307400f825e1a3c301879b05fa0244044805500a2003c3e081bd034e38ec6a281291b86006c71e80591c7200b418a88bd0882051623780f30f45016604882fd011206f402a80511a8a38ec3478603017a005c21e8e4108de244c2208e2b005643d416488bd0cba14dc005866903c9006e04882fd011206f402a8e3b0f821a3c1f383671c72006c32d8fc500b217945ac40599e3a36445d5401b81220bf404481bd00aa0d9c71c805121023512007c12f0d1e178417e809100aa116c0078ffd0992101c00d812b1c76128c71f401b80aa01446ac8d611abe111c3ee85390fbd003e09782c10f361234231845b097a1a3c2f0805500a205140d28127025635640078495088e3e1c3ee87cd0fbe2c64209400f80a20154097814502560bf405e801708c6049c697800f01fa357468682c10f36123425e868f00b2025400d8d5f0996189c2528d5b0d92015402885e100b21e6c2468d5f0996189c6ad82f31ac6356425e83ed0e0240a432187c9059e0e9c6ab464380aa01446ac85151ac1129602a80511ab212941f687010dfe40a41c192091b960e8c2f28105211a0b943d844ff8a721962252c08900aa014400d800f072e0e641cd8d5717c234b20a2c12f05821e6c23182fd017a015400b8145094613fc09484a51b86244c7c78e2a894b12f404a80550036133474c8dd302ea05f47118dab0176009c6c386dd0cb60e5c1cd8035094a3a4a27fc05500a235142668d5e894704bc22d84470f7d104e61584a30e4a40a43b8835d082610ca0a2c4bd012a0154028801b1d1e356471d8129099a3744748817502fa38846d480bb004e361c0a286dd0cb63a341cb8035094b0e34221c47102bd0b0602a80510582110c1e383c91ab23a4409584cd1c75110e02a80511aba3a3c09583d31c7a133474c42c185fa024402a8ffd09920b040958e3b07a638fa160c05500a2357c1e98d58825f015402984ff1be604bc0d387c105820f4c1e38df7099237d2160c05500a6014427f8d35017a04bc17e8017034e1f04231812d1b76244c7c78de8825f1a3c16085e50c121dd4349805500a6014427f8d351be60bf40488ddf025e3ff401490c11be90b0602a805300a213fc69a8df30bc20bf404880890582190c6ef876d0eea06f47fe84cd0e0e1a4c22d84631bea37dc09787dd0fa60f1c221802901aa29c45ee8315085d0b062f0805500a6014427f8d351be61a3c17e80bd002e003c0d3812d0f8236ec22d8463122603f43ee87d31bd20b9478585e7081e00ac3db876b211a017436987110cb60b04225872105f21292321c5e10d1e3c2c78487dd0f6e47443d444ff89fe17843e144ff80a6014427f8d3b0a3234fa27fc643034e1f0423180bd0d1e0bf40298017025a13fc3c5802b0f1236fc4898dec8f13116c3c4478b8f82118c22d868f00ba1974334878905fa02f402980171b7e244c6078dec8f130f4c1ad8f5d0fc513fe3e084630d1e1794304876d0e0e1cec3c4851d0a324414001802b005a13fc347860305fa02f4029900920a2400c10782bb05ea37bc3e8840f08651e2617e80bd00a6005c6df89131f1e37b2321c68f0bca18243ba869305fa02440448053025e04cc01486431bc606f47fe84cd1c224a8c7094643817a1a3c2f286090eea1a4c097813300521e6c17e80590122022402980510036003c28c87890f1606f47fe8643097a38641b783c700ba1b7432e8397209e0d5c90e806d1b411e2e0298de68f130bf4048808900a6118c0de8de68d1f02f47c687c48cf3175421f45e1817a19e42f08f8d0fd5178605e8f8d0cf202f434780550a5a3c9c17e8059012a024c3f285e117a20bd492d85788d1f1a3c3c4878b0cf211a402a852d0ab61eac3c191d30f723ebc3f7478b8d1e015433c8f2700a21cec383878b0f8211a423187e10faa103c7ed87cb07fa0dbc1938bfd0866077406982b70f551e2e34784bd0f13015433c8f2705fa1e8c05e82f108de1e843cf86eb83ea2ca2347c67908be1f1233cc67905fa0154296855b0d1e343c67c849509aa1e5c22c845b0fae1f040d384c320ee2d342f480d30f5a49743dd468f80aa14b42ad87e31e220bdc86691e28cf30154296855b0cf20bdc86687c723ca1eba33cc0550a5a156c785876b0e221b4c2f3850f05fa024c048805300a23c443cb8679060a1eec0828c291a720b0470485b508960f4c7804679817a0b943d146598bca15745d345e18ba2171c02a852e8ad701fc2b542fd9f3e02f20dfc70b0a6a06fa0ddcc1b086902f60dd80bd0f1d06ee0dd84670f790afe2238baa837f137c56541bb857e1f1405e878f037611ac3e041bb817a014c02881bb037e06942f0846102b20bf40698f768bc3014c02a82d905ee473c33c80590f162a4c3c986590f2d06fe0dd91cf00a6015433c84bd085602f415f8059037e1e2c549846e837f06ec25e84610f460b9c65985e120ee06fc72480531f9a37820ddc1bb0d1e11843df468f8d1e06ec25e80bd012202240298051037a1e346f08e491a8e17a483b83d319b51a3e0dd80bd034a0bf4230878e85fb014c02887930f4e1e740748158837712f421582bf00a601442208f0b081e1db4383843101a606ec0d2815908dd) (ReplayFast.packedGroup 6 0x316207ad057247641b2072c0f501c91f7625c87d583361202336ce01025635b2180c6370a9e0c0221fc6250c3e16821acc7a7087d013602690bc81cf1f74073866d0ab60d643ea84af892a13544ae44ad895a12bc68b47d58cda15c481c85d10442104c57b91570e4a02743cd806308161f8c11e40e78fba039c2c1835910a61f7411080e706b2160c20391af082623943ea84070c6e466c3c747d58442104c2358407235e18dc3c7847f092a13542ad852b01224484915918d0da9104e2b7852c86b308842fe829f05ca0b7c40582da81cf039c1ac8979082622b21acc7df01ce0d643ea886e86b31fbc209898b12d619b42ad884881cf1fbc3ef80e70fc20d643ea886c86b319b4407855b06b11f8648f87de81cf44bc07387dc8fbf1f843ef87d513011f863ea89908fbf1f843f78f0b0eea1ac43ef887b0fab0b943ea47dfa25e17f42098975101217743f381a7221e2624309841b0fbe1e742eb47e1a25e1f742fe822105d61f840349261047e0a3c28e88e4923f08847b5876b1e1a44ac6c748499ed61dac786876d0e9e13548498495146e289c89c83711669203e1108f6b0ed63c348978a090cda1f9c2ad922b09aa48648c684951b822862405c19d060615c433647ef8c0610ac3ee846f225e039e11085fd05d601a43f0883524c208fc28e87ef01ce0a3c42940e78bfa3ef4181811105be056407385e08fdf0bac92547ed834202723f5c33b00451f9629d89588fbb1f7429b853b0fca44f42b689268fcb1f7429d87e510ee15b443147e987c609cc04e47e7892217542f0834b167d1f963ee853b082625623f1c04d06dd039607280228fc30a9c8d847dd8fba2902209c5fd05ce0a7c92e8f4705ca4844110841305b60b7c6c291848fbf1774309841b1996484c1a583430676074c01147dd9132254c29c925d0ada4844209912f12411f5e07180048fab08842fe829f05b60b7c0ce830304fe19b23e9cd25230d1f463c9901c8f9b108c3c547cb9f522df2179c49305e51f263d292128f8f0a8c24681b114a6336435f9217235627747c34651820a19423e2c55f041d10760158d008403041470241ef887e014420f841d040207bc01147c38efa098a3e0cdfb1aca3acc7588dd51d5a00a488047bf832204823dec08f013206d23ddc7bb0f7a0e6c1cc8dae8f7b3ae41cf8db08f7736cc764839d1d7505160a2818a8b1f163c32047b9a31a47fa3dbc08b20451ece55991fe8f6303cc92e47af84e62c4a3d6c19921451b6649682b6800b001436c47ab800a3d7a3d4c0051e7910a600284288f4f001461747a5800a3cda3d1c0051d351e860028bae840b0014102479f800a37f23cec00517e10d4600283508f37001457246cd800a1b323ccc00513711a8600286a08f2f00144054793800a203a3c7c005191d1e360028e148f1700148674789800a247a3b4c0050ed11dbe0028ff4816700140594765800a2f5a3b0c0052111042600281088eab001459d4733800a3d0a392c0051de51c86002920e856b001415a40df800a037a364c00523751aee00286ba835f00140d74697800a45e234ac00523151a3e0028c828cf3001466a4659800a45d2321c00522cd183e00291648bc300148b643f5800a0fd228ec0052261146e0028e168a27001462f44b3800a3002252c00517b1128e0028ae888ff00145964443800a295a209c0050ea910260028764813b001404e43b5800a1022011c00500450e9e0028f0686670ddc89c42fd88fe109c7ee42d185a247c2179c00500fe2f2c32083bf2082062a160c2450506319a15fc53b03c90a761938fb30989091e2ab807f04d1083e32992270b1507968338c6c8393001489a41459e3e0632097c18f02ea06d205ec031038a091a04ac44715bd024e00280ef22ed024631b901a811302fc08e4059a2f6047202ac3150665014e1da8d3280a319e415b401b81e62ca42ea9212802f3d24655400f890a2dca002c00505fa1e3a002c0bd000a118c0978055020a003c3d882e50f49003e05e85e1025e001422d87a300361a3c00780170ed61db402a81051eee04a420781030bce014c02881c9041e1adc14e87630a36144c28e8d7d0d2d0156002845b0f7d006e3ee82e51971005e3048f0b0bca1f72002c00f025e1a3c2f082fd012202243e081bd034e00141f3801708b2006c06984c50e662d343b78be70fa5006e02a84c50e661dbc3058f6b0a321fa200bc0050f82069c04882fd011206f4097868f0c061e6c04a846f028a0b4c3df80550836006a002c7c1034e024417e8089037a04bc34786030f3600140a2801700ab014465f8d4a802f1a3c3e081a7000a1efc15f812e800b01543e081a701220bf404481bd001e04bc34785e1012601442208459000a35346a583c71aa214643e983630dda1a547e880b70f5247443db8655057a057c6a4908b1a81001622080550f82069c04882fd011206f4097879b012a04a402c86ad0cd23f1401a865d1b0e00146e48e5b1cb2368c6e581791cba387465080bb0885001622c844105fa02f400b805d000a00ac0dd8dc7122638c20ddc3c706b90166097812908b211043e081a701220bf404481bd001e02f400b80590376002c00181c3117a37244898e328377003c3e0809105fa02240de81a700aa1164097812900b202f400b81e50582244c6e483c7037614646e642c19c66)) (q (ReplayFast.packedGroup 6 0x160c301828f0aa200fc230816b0f921804492868b0a1a07dc12582570b4210fc04b86150c3612e40b683b910f51f26209816b051e1544345850d23320f06850852c82d7104c0348285051e0ffc2d1855b02d60e5643d81718f923c420b6c42902da11f20b5c3ff08c246bc04e80690f3e104c2a8828f24660ffc2d1855b0c3e00fc4eb82850b0605ac304876d0ed61c1c7868395076e0c9c43d81710fbd05ae2099233051e0ffc2d1892100fa1544034892503d2156c30f82851b1a10a43d183c102d64a4c24a84d510f524964c1823c92430a3c2a8826b04ce07a48cc468b802607a48e3434fa4e229320b4c5e5069d00462a6849123ae0d2400885d102d21d52209c41310ae153434588d68eff07f434b445588aa126455c441388261dfc522853714991dfe42b8921080e18dc20987c91ed63c443bf87770ab6125435a85a30d5e0a0c4c34921924a00fc20982ff0f9224ac7b58f110eea1ac44b283e7132224842b18a3e9323104c29b8b431469259647b8f110ab6168c1418f6b0eee1ad43bf84130a6e28d44b28987834a0c424b2c987097e25924c3c283062125960d38e549257204c29b8810924b215c01f88d70d9e07ec209851d00d20bbc295879f010a1f2417f81251aca42cc6d6491f85de01a40748461234d1e7e1ff879e8f9300fc6cc853724e1147665291208827104c2318901007e104c42b88d701e611644eb86090ed63c343e487a505a6484c1a5833b0c1e408428e855b03a626aa472c0f31f720acc46dc34b067619623e4c85708260d0c46b878f81e61f222b3c56f08fd14ae48b81fb03d6236a17ec7e702ce0bf48bf4421901610841dd9086882700fc42b852b11ae116c4eb8407235e18dc47386090ed63c3448088e50ace156c24a85a30f1e104c115856f24aa4084158491d845a0dba295c9010c06215c01f88e70bd218243b586d311ae23942ad88350a562e64237452b852e14ac1058f50922f0ac415c80ef0cb120d62fd84f3106a14b411388e091cb479447348e18b5e495404982b691b7024c32c82b2906b16bc92a8093056520be29685a3043e1f9a3e3c9fb141628cc77b8a368f3f0ce41b7462987ae18a236cc2a10db11e662fd8cae8d1f1534345c1fd0d2e465c2e990dc869f179c2f489d2856b0d3c15a43538aa20d4a286c91f04c914262b7809c83e707cc1d3450583fa1b3a277cf1118b20be438c89de884b2b7424b8ac8878310a40b58ae086d30bbc2ef8b9901d21b3c2e787c686b3177c0fa82ef24ea075c1584309817e4a1a146c08f0529039e7f6823c80cb0a3403282428197032c16e4045808a01240c6403f81ce0c241a4839301ca40ec1b480e706120d24072803f07262382072c1fd01c90ad624885531a2a485407182b48613039c184853906b2121c81d896e86b3039c24383090a720d6407383c108490c2601f80e70612121c4b8430981ce121c073803f06b2268c4bf830911c110964be899f11be0c2618483938aaa3d5a1acc45b01ce00fc81d835903fa07e447083698a72237a1acc0e720760d641b48539242226b42768957131a25944cf8f03130a237c2aa86bb03a621ca1b4d211007e25621acc0e7135a40ec2ed92250a120d3419e868f06b214e4476891d1256245c781892486b3039c2ed85070c2e14241a6833d1dfe144c10c89ad0d1e0e4c908803f207615cc4cd8e9512ce255c1bb8986818b031455f40e58a121a2c27684ef01c907b6046809b081900fe01f858301ce121c073854d007e1cb420380910f3218dc82381ed0bb618dc82183e11ef62d8c42941ed8526153435d85fd21962fdc110823103da0272008c01106aa143415ad1a90bb614142e885cb0b8a0d620f6c11305bd05c66908894807f039c2a681ed0d76004401f8349074e20bc0b4c0e3242500fe073854d03da00fc7ab828f03f209940b48369212a168a0b4d0a10479034603482eb048500fe301816908de180c073803f0a9a1aec417817102d21e641728425022e007c00881d3056a0d9c57b879f01a603440b284b720d2023c8a89221010a042a3cfc95d11b62e5446c42b5822e17fc86191b3046a0dbc1fd8efb15ed05c63cc854d0d76045c5b5801f00221e7c21283032336455a0b4c82f01ce153435d879900d20bac15a810f01ba20d40ac846103561f9c7da8387234603442d181690ab605c2417c3c10c06039c01f854d105e0d4e7ab828f03f209ac6958352905f039c429848783fa48421e0d03b01cd0ee654e86090ed63c344ab897720de25521a9d14301463e6a1a8c6090eda1c1c21a886a81033dac26a876d16ee20ba01fc3450a9a0ffc7d289ad06a63d5c56b84ed077202041a886bb13221e64237803f1ec62bdc11a88e4877315341dc848707820f8430f9220932301a47b14081810241147cd403f88de2b5c27685c50b9617442ed8117007e3d8a15ac29f0569247e80782668a1b143428383550ea923962ff91b30f3e466a46ec49715e913d627a9152877b0c042a788dd0779100e31b83010a9e100c7e983bc91bb156c64546cb8ada215a288c2e710ad11263b186cb0a221122073c0e712a615b447b48ada392215a073c53701ce25542b688f890931df4135480f95e62b52405c42115f91fbe04590fc8f3b17443ce82d28fcf0fec205809c8fc703d42d147e1864e29fa0b8c8e511ba05c426a47df905e) (ReplayFast.packedGroup 6 0xcdc3018f090eda1dd4509881714421c1c35881a714fe3f6c26283271f663d3a19bc1f5000a00fc2fd883509e642541238f090eda1dd4509881714061c1c3588f67065612546908421145d0bf607987a524260d2c19d860f03ea23f2169c24b0a7623dc0fa82a905a628cc2f486090eea1ac43b68707141a204450e81a714fe131492f832707ce19044fe42d38a7617a4301824b11ee18243ba86b1000a17ec41a84f305a607d484a8247102243e47a742d38a7628ca154c6eb003631c4150834b0fd5092e002889d042314ec44c42078da6041416381c304221adc31f84e9082e19320d7c1af123d07fe2af91e4819303d40fe8cc3056e185c06484eb0bb61e6410d87d083e707c41b085130f2d037e06f801d0391073e0fe80f505de0ac20b8cb0b0a6e2c520b6c0f30036484c10381f2822b158c8f240f58ba60a84151851321d9039e1a480e4819307fc33e404d819214e4439804d019b075442940c9800a2562007c0d3001d0036006867b066d0206558842e809b00143f2889880230f742bc400588260134008800500a3124407981ef06960cec0fa860e800b00fc209804d000a0044147927501ce0ffc12580868023104c008828f0c0600fc00285a302ce156c0b6401188260a3c002804d0aa215fc01f860300a20044040816b03d20e9c169846701c60bd43d1833b06da090455b842d1d423aac55d8d6480a3104c01f8551000a0a3c1ff840b0a1a192c028836d04810146026803f0c060452002c04d0826154463a803f051e160c00283ff08b2123c1a185a308ce275c320855b037203240fa805101a60bfc49280570c121dd434988a11e221fe409a8e531c5e13e442340c9800a0ffc209828f009a021c2a883430b46156c1b88641007e11644eb8c750c121db43a78871227221d2002c413051e01342ee855102e2168c490800503ea49d449281d70dd628a2002c41302e20a3c2d189210ade156c2a885a90c3e18548d78583009a31d4287803f0c060ee40ee81f703d20e9c23382f508b2275c0e78075013a001407a824106d60e9c17f921323e605f40bc84af03450016301846705ea0bfc15480c3019203348a68005064e0dac30487c10eda366439d8bfd12ad073e233845905fe143c2ee900f1452073c0dc808b0fde090409085250a4e454c5e3815b0f81073e23380f700460cec002417188260d4420985830c060fec20583e7051e01342ee8551007e05c4248845901021e741dc89d703d20e9c16980e30f460aa419d8347064a025c87282fd0f5212547aa81ce82e300fc209840b0c0605c4807840b051e154449083c10a1905c614785510771045623382f4809b104c026811502e20ffc124828f18ce092e2d183f7049505c608a804d08260ffc03f828f1242168a08ac413087e0e5408a804d0aa200fc147808124ea168c3bf82450ab627b4304876d0e9e05c4522853722262c4221fc395022a104c01f828f03ea49d4325836d047910b66cc8537069d0e562098395022a01342c18d89010249d48d790a104ae007439291de872b045420983518aa20a3c0fa826b24ea177c85081d70a5a0adc87d859515d50456209804d0aa200fc301828f02ce0454046807504d6099c0f4825682cf0a3c2a881d503f205aa08ac413051e04542d1855b02ce05b60b8899f0a6e26620b3c413051e04542d1855b0aa216a430f804d0102160c01f8603235e15bc04e83b903d205b40b38429090245fc1c7831b032a007c1b78069220d05b60ee803f12ae0d442f1816c86a326244ba89691f4e266208ac11512a614dc4aa416ba43e192c132411587f6104c147804d02d60d1c4058114868f02742b8882e822b00fc20982ff07f60e4400c86030aa20a3c02683b903ba05ac2fd81e90102160c04b825704ce0e542ad8595068e04541b6842c868f0f9c24a834709aa0d42216c50f0b7a435c21641158c4e3e540bd81a3022a008c15487cc885b32f459e906b19810e5601f85fb07ce3f542e8878d022a115c24a83470bc60d462f4894682d70fec0b5809d0ae2087c296416b807e104c4eb86030aa20a3c02683b903ba160c1f3809702d6122417e8495068f18243b6873b1eaa1f1a0b5c413009a180c01f8551051e0ee40f4809704ae099c0b585830ab600fc4ae89d702db18243b58f0d135505ae1fd8583051e10fc848852d096200fc17f8603044e11bc04b81af02d6065c0bc815882d7061c09e8a90810301e435e404d809a104c148855100ce219c0fa8924809b013401f816b0136104c2a883fb051e48cc1fb85a30c3e0edc2b78339068e0204147927503ea1a84325823b05de24b412b408187f6104c14785a30ade156c1a98394809b104c0b583fb0aa2026c01f8603051e160c1a9816d0b52168c34580690c3e156c2b783e307c2088c14289ed06de487c2308327009a0d5c18e81dd0c1211ec1a8887b0eda1dac040873b1e1a21ac21684ee82d7104c1a9816a81cf0a3c2a880e724e90d4e0ea8b5f06a505ae209828f02d605b41ff85a30f9249d40fa86d921291f260b5816d07fe104c14785a30ab621ec01f88a11e210ee64c1921e82db104c1dc828f0aa200fc286816d01cf192c0fa80e68773104c147855102da177c93a81f503ae212415b416d8826180c1478551007e0bd47f881dd10f63dac3b6873b10d621a443a8ef710e105ae2098069050a))) (q (q (ReplayFast.packedGroup 6 0x160c46c45658a9a3c92274c1fd0a9a107e86e869686c31dac21f876c86a7048409191f323f90d467a98a7e866f03d488b42018bbe2d8a072c35300a30d84102400f81ca0804007888b0402003c4f3833713d6255c899878e801f0804028888700a20cdc002800e80a3107c002805106a1107e20f820110c9107e100841e82d71544147816a840313a42b2820111ae00141a843bf864e1e3a100c46309d2124430183bf00a20bd44a6800504021ffa2b2c8fb09d201444ab44e989d203961a4839301ca235a274c56509d20cdc002800f10b9159643084e98c06001419b889b09d207d4449800f0fee31c408f810508c606e42768de6801f05a4302876b0e221db439d8c81064e118c0074563820a4414098435b89ce15941ad852086d318143ba86930ed61c44082844d02620c545ee416d83fa05b2160cb1d058213fa126cc710f2e0b142e9824c85cf0b9c1b444398bce36520ebc5c103ad05b6321816c818b10e4062454b811e1cca293c0af1215074e00f81d28a4b02ec7d8450d8cf2245a19bc07d019a0cdc20fc60305ea0014231860b0eea1ac44ab90a912761ff449f81a7221e24f420d841f24260c9c1a48bff1281107e727860b0eea1a4c069817d02ea191409a8db51c52040c6c3919f02bd0cde03e8337000a01f430182f5019a182c3b6873b12ae253417f8eb502b636640828c811c0a0c9c8f9811f083e484a277c28f0aa230cc34c81dd0ab6090c275c36d0b450efe8f987b2857f091c2a583be819b01f430184eb08de03342c18852819b01f4275800510ea0334438860b0ee6214c4ac886b057e21a42ab87c510f513b63fb81a7117513ae03e80050c0613a617a84630372393c257cf3f10dd0e5643b81ff10f50d664cc894103fe265219dc967126e07fc4b4429d80961de2075d1f3237e047a03ec07d000a03ac42b88fb0a0a0b9c36788f711ce077461b40eb80fa0bbc2ef81d503ea36241ac8c5b174247bc4488899113a03ac2ea85d3057e223c2ab80df00d211ac19c81d706de0c945c5826880fb01f4002833b11f60d44477829d05ca121c9088f7511ee07740698c331e2e1d042d68c1e853b01f419d88fb049e001414e88e70bd218143b6874f1e2e2ffc0ee85fb09e613a42ad88e086a31ec407987a511ce484c2f4832717fe23dc0fe8642867701f442b429d867623da03ec07d095e07d40ea824f0bf6001430587750d620a745198811034e13cc1dc835113fa497c520429d800a182c3ba86b10eda1d3c39d839500fa12bc127829d190230cc275855b09d113ae2fd84f303ea2382274c039222607140ef86c10d5901f60fa83950db201f41a8889c872b1164127407d9122226c0ea8899000a0afc447855700fa0e5430587732256083a257c45b049f0014257856d03ea0754127860309d211ba21fc4e1087d0a760028a37142220540f28b7d034e0a7450044e9855200144eb86050ed61c443b6873b1132226c6408327001f225c43e88930fe63d646ce8895001e2f92127c005049e12be42b88fb095e17f414f822105ca3dd416d82df01c24612257c85713ae18143b68707003623dc27581fd21da0c9c321848f91de29fc478401b90ae275c5ff83271e2e077400d84e10c0a1dac3b688ef11e210fe20791cb223510be42d885510b23c24207911e849f160c217856d03ea0754231843f00fa091c1dc83950026008435083fd049d10fe4eb80050c0a1dac786848f087e12bc5098bed140512be2578bed134a07fc50344af942e07fc4d3448f800a275c23fca0114222fb451f443f948236645c98a44885f15b44eb81d5000a226444d84631122160c44e8605085e1db43b9855700fa1f141ca88b71e4e48a2217cbed111d08e610f8287047110b619285c70a5d104e10d81da80fb155c0fa8c5b17420a841dc877900fa42aa1dcc2470ad60a1c12b424f8826093c1dc441384ae24b41248fa30a590d4693a8351235e095a1fbc04b06ad0f0623f818687734254296439583ea42841158372870b1fe472b433b89d643b419e81fd01ea0adc19d8092868f285c17c89a6840f00e4103424b83f6012c15c4211863a0dba073d24f06dd037e177865901bd01361c290a6800b0014073895901ce0134108803f0a72092c233833711be07c49128b5f072613b4193851303a625bc4a1865513090cde0ea88d6849700fc073860305ea084446b81f383f207c40ea83930aaa05ac143822321b5039e108800501ea092c07390dd03e623f2073c24b042207f407a82b701a6039c002833710c617a41c983271f0622aa125c21101ea14e412590dd03e623e410880f503fa0adc12580e121ba1b34289875503e60cee10d81db1e3614b2125c539042207f407a82b701a6039c01f824b10be0e4c19388890bd214e4304876d0e0e10d4454424b83aa215a108c00504962564108846308b600141258a4111fa07d4002824b007e084464689b5149e284c5108f0909c2103c3b687630e0e0a5c88b424b8a7600fc4d7853b147e07fc5224211842200fc002824b13690cde002803f1119092e01f853b135e08461258211066e001447e8d8912b10cde002889c84230cdc125853b0422362447b424b84960cec1a38537000a29221a3c00514820cee77c824b800a092c4ac824b066f14ec4a942fd843e0b4e8db8b7b210d092e002824b05a623f417e8a411472) (ReplayFast.packedGroup 6 0x2ffc78b8bed09c23c243b6874f08820804099824f14f207fc53a424f9e121dcc329869f0bd20454540820d8072157458e85890a4207141068d8a841f3c243b6873b0ee6180c17a820f09de0e52107c60305ea17a45f68f090eda1d3c39d8773040213bc19d4133840e181206dc01b11de006c44880db00362834002807d1e1217a4103876d0e9e0804007845b0265081e1038772826717a45ff84e11e121dd435887730ca61db43a7873b0266083c5098f5313e9083e54d8a5d21f22a52103c1f5051e49d42a886990c96156c275823c82d305a40ff88c7041d05a646881151185036e46b8005001e006c4b685e90c0a1dd4358876d0e9e1cec640880110d613842f4820108b6257c4b581a724be13144b883e716460a3c82f401b88b2003e007801b1365003e00d82c712220b1c14d80db000a093c0b4801b0c0a1db4383800f040e241a163c29b01b6006c163805111650b1e007801b0536093c00281690c0a036c508876d0e0e1f841c940f599ee2a8a06dc01b11f6006c50f801b102a003c00d829b049e07d400281690c0a284407a876b0e223c343b681051d3a180c23780db1182232467b88cc81b70014163855700fe091c29e864b01b615cc1b58df91c363a5c69f42c7800a28fc8338a008537006c4ab40db823e048400e809704ad006e00d829b10aa0a6c19b82c7000a036c12781690c0a1dcc00d83510aae0cc4444888d0602221a1a8c1690c0a1dcc329876d0e9e1c1c4448883111a21fc27383508537006c47380db066e0b1c002824f02d218143b6874f003607d4028829b048e080412289e9215e279214dc169053618143b5835b0ed90a6e0b486050ee61a7c3b6829b13a10d6e21f89ae866f003c00d80f511cd0cc60fe89ac858f036c127801b001e22044e384e7000a05a430287730ca61db43a782c7139623a402882c1138a26ec7a98bfe858f23a407ac6030b0611ba06dc01b1276006c432860305ea006c06d81f311a9036e06d85e7000a006c07a88d70c161db43a7894104033c5c2708bff020f077419382be81eb182c3b6894120ce24da06dc01b001e24e2066c26f0445006e0668f090ee6194c3b6874f0e76003c00280db049e041c100801b058e216c784876d0e0e0e4c07a832722222dba163c24f1e121dcc34f876d0bd20014163885b0aae22d445888af0603157410742c7800a0a6c457401b800a003c784876d0e761d3c3b98653019a036c12781070402006c02888f081d71554075401b858e006c5628ac30582243a00dcf090eda1d3c2f480051e2e13845ff81dd064e0afc00d42c79e121dcc34f876d0bd2001414d8ac503fe2b2214dc74f1e2e13845ff90670662298c5308b1d0aba31a40e285211b9608360ef86750de508065468a8b09ce2c7427f8903048a0a0c0fa83732482296c2aa8f5319022a22083c0db019a003c50481070402039442b420181b6003c0668a09020e3c243b680050c060804457874f09c211bc2c183bc840322bc83388a2820f3c243b68707001e041c0728565064e123a083c00f019a2874784876d0e9e17a4002860317fe0c9c083854f07fe124c1db83712272156c180846e820f0014784876d20ce27da06dc94d019b3c243b986530eda1d3c39d800f000a033412780db020e04cc2078f090eda1c1c100820783fa0cda100c813000a331c14d8299102217a40028f1717fe0ca4198864903bd04ce414882b09ce2c7427f87fb048a0a0c0fa8373248220742aa8f531902209a083cf090eda1c1c002880d0266041c784876d0ed617a421f87f682673c243b5876d0bd20014099843f0d1e2102099c40f000a331c14b84e9000a17a4784876d0ed610fc40840eb81ea107a06dcf090ed61c4408280db1d3a103c066800501d604cc0fe8207052e0a6c14c82b701a60832099c005049e04cc51e40eb81d6036c20780cd1e121db43838005198e080414b81fd222d083620781051e121dd4349876d0e0e17a42198131005a0da2103c5e9020a3c243b5871108960f4c36991f7058d08060028571148204ce2f483611e1103ae78480db019a1db438380eb020f1f842b240eb800a003c78487750d2603342f481050ed61c4406d840f08963a741e9849501d6093c3b68107087e22fa083c5e9020a3c243b5871101b6103c22584951d3a0f4c3ba8693001e001430184e701d611bc784876d0e9e160c1de885d1e121db4833888e81d715fc301846f15f218dc08340db819a093c007800501b6284c2b88a0e81b7180c002800f019a0414075824f08de2be431b858301b6153482685cb0402216206dc6370afe041478487750d261dac38885e9000a036c226844b07a6125408388a9000a331c14b842f1209041e25e81050d5e06940d68be50266048401483651c31036e784876b0b6a17a420c8005141a3c5c5ff82070bd20414784876b0da616d4163820d0ee61a7c1ad841708321dd43498f1717fe00e42b18647020e036a075c0eb1c0903363ff856f0c060bd40078005020a178c0668e0508de12341a945e3800a25642b889548adf15bc30182f5001e001457c8ecd0ffe3c243b58711000a041474e8e05078e047c09180b51f8238a22b7c60305ea003c002856f019a11bc24683531c0a0414400456f801e00142b7897112de15c678487730d3e17a4273835b163a1574291820d1f0915be301800f08de)) (q (ReplayFast.packedGroup 6 0xefe38f811e82e305c458b43958a6a213a12bcbc304ad0e1604b83510ae9095e1b482b905621b6407681ff0ba6010c03188570d7a090c11f82870446095c8768243050611bc7ea836f0ab60f9c1c2915d11a6233c3ad85ef10f90e1617f88a1072a0efc0dc8f1307090efe29d889c877b003c8ae439585fe06e42768e4486d32f0c15882b908c6119422c843b23e6215c1b4837b851e49d4850823a86d306e417f85cf0c723254007915d06f62d4475a8a2906d24284116826286d3003c793857306d10dee427883d1066214491e84390c5d0da610388c486c3003c44f424d832209321add15d161e3ada12bcba1054207d411c801b04ae49621acc00f10310d5675a82bd1d650d4604b808b052905c60b885390a762c0a15ec2bd02d10d063dd8a04867f2c6c5418aa722522c3219dc36b04810cde4f989cd13b62d544f0432980ce0902180d0b708f90b1e3c987250bf60bf42d742c186720fd41b742bd857a0b0429a871908490b0622a8ae3092e2b3215ec2bd0a6a203a15ec45515e90a762fd852d16f6115a14dca850e7e2bb424b8ad285230f7460942898b92175422b4285802a174c2e485d51a62115c39184b709120e2485f424f9e4637ea126c37b237e046a107c5fb1b0a1e343b4420d8b8e0c92103c2070a2e146476342079cf6145474242039d66380c15e8e808403007c00a80f883ff1de415c41f38106023439c40078052009c003416b888e3b1a0b4c16902d5073e2e9832482d72af457d849f080905a688c847708090456057840c820f3b1c74285191da903d65738b1a81db0a7415c401b8bea0bc4308400f801e006c0b6888a81b7036c0418288801f003c2358169022a006c00780ed11ce041c074887c81db05a408a801b001e001447380ed01ea362444240f582d621f42ab8b370b5a03d44d7416b9b1222020b4c16b02d204520b5c11500360014305876d0e9e1cec4a088d709c23204619832703ba0afc4324115803621f40b5811502da006c00281f3039e21520f9c87f110e079444041cf81da05aa0b6c01b11ce003c6c4816b926a006e00d88fb0036226c0078d890036255a0b3c0690f3d041e1018557056e041c2e9833e820f080c15b86a10ba63d9207ac6070eda1d3c39d84e117fe041c619401b80361184007401b801e006c07a8167039e001444c85e90c0e1dac3b68891087e224a0b3c01b001e1414007801b01ea36242f480050c0e1dac3b688ef11ee10fc478401b801e11ac0b3801b02d32d7c46b416791ae006c0b380f50bd20014303876d0e0e0e4c193816b14fe25e44b0816912fd05ae4b5895f02d225c20b3c01b0c06059c46b416987d605aa00dc16901ea00140078125003621c42f484e117fe3c5c01c85e90c0e1db4383876b10d605b4436401b92a603d42f480050c0e1db40078125129a3c5c0ee8bff00720c9c3a784e10ed63c3438388d7057e006c841897502db103c1948bbb0ea619320b5caab17e505a6235800e81db003c07682ef18b504ce0348284822b141400740f588ce003a075d0f10031039607880e30ea9036e2a8808d0522365c132401b92d62fb44b1400f81b6003c44580db001e039400d807d13d603ac02888ea81d717944f780050c161dcc329876d0e76279c30c84fb03ba0c9c3c789c917da2704475858f0ad5039606d800f0c0603ac47581f903aa03940b540eb81b6003c4f388eb01b6003c445828f01b6003c002801b00fa07d44f5856b0bca27045f68c89077e272200dc0db128a003e06d800f00362152007c0db01ea03ac03e81f5001e155400d8889111a2c7480384fe801f036c07a80eb00fa006c00780050882182c3b687730e761a7c3298889110e22342f284e709f6083430c40f581d601f406d801b000a03943058207110d03ae06d88650037036c47380f50036036c075807d000a01444d789a7136226d40f282c1134903d606d88e701b603ac03e800501ca27b409989ae81d7036c46a800501b6182c3b6860305ea006c0f9874f0e7600144a084e1190230cc19381dd057e24e4341893681b7036c44d80db11f60454028811503ea01f40b480db01d600142f486050ed63c343b680f503fe2fb40b6856b0506293c5f983e70f9507fe5828aff19ee2c220b6ca7b14e633dc53e40f5954203d454c416981b6045403e816d02d103ae06d88fb01d6036c44d40eb851e00142f480db0c0603ac08a807d03ea15ac23f81698f1e0c9c51f8c89148d04564ab80db81b6045442b40db83fe036c0b485e9022a15549128f250ba60c9c5b780d31f0622420ffc0db02d207f41268355068210f4307411581b605a4028811482d3235c30182f503e6036a075c1f903aa03ac0b540db81b605a408ac07d11f20454480416991ae036e06d889903fe05a403e80db001e116c1008a41058228f2100c1ff02d201f406d8f090ee6194c34f85e9000a08046438a6d14de29a42ae8b1d0b120fa445c852284033c243ba86b104020c3c520925f146508062f48a4117e613fc1f58aee83ff05a40fa807d01b649d43258245051e3c243b58f0d0eda1d3c11e81ff0ab613aa0ffcfaf0a92139c581416981b600141ac860305ea0a3c2c18ea7131626645558cf323c9036e78487730ca61a7c00780db0bd2110400284e117da3c5c5ff820f00fa07fc10382010aae05a2100c8a5041a229a0ffc20f0bd2) (q (ReplayFast.packedGroup 6 0x3a1a0b4cedf09f239c2099cef11dca39bc8f08e88819343c41aa40958636006419180f51f3a059c8d591e70ab2008412a801f08be019c02f8fb9002a0bfc2ef836d0192184c244838b0266183464b8095045208cc1568281031a1eac85f409585fe03d48f3805f06363ee400c83231f3a117c2ef801f02ce01a41b680c90c261564099860d192e0a5c0b4838b11ee025476f8ed71db23b742c08515124d02568d58021003e047c17f81850476088c04b84b9012a13e47324185862608b475a84f91ce205c67308e69152e1b820b4cd99068e0d3c87484df081e17c42db86a91fb623b20b3c36f07b2304c0f685748267184c3e740f580be0c6c7dc832306e205b400c82ff0bbe4574876804d161e03d476f8ef103ea29dc0b88e71180a13e4583404d86363ee4191804c81eb05b48ae8b0f029618e449785590c4e24cc24488f511f616c448c40df9b320d1c1a790e909be103c2f88c431775032625882ff2356032406980df01ea0af47718ee91db63bbc6db85150b020e7c53a40f59de23b947758edd1b720f54812875e81bf36641a3834f09be037c29a88fc81bf3ccc47640c995b20512026d2551faa2ed4237401985fe017c064804d0032037c2a787030b2a03d493640df80be14ac02f80c9009a037c2b985f50036187419c857309260edc29583dd09e2429a06fc04d0ae6037c02f80c901eb0ce429540df80be037c1268bb481bf017c7dc852b09e234c4237404d8192017c02680df210a170c7b740df80be14ac064804d02ce017c064852b02da0c6c7dc83890042425402692750642005400f83e106e2124c17f833107fe0dbc12b846f01be034c15c82b30f6608a4142820f22d1037e2ad8919003e0bfc19b80df0afa025c13e90690236080c07a84e10a8e23bc384875081bf0cdc6c2820b04520ac414b890901be104408084950511037e8ae80df1265013602f852b0712007c1f085790ae646e48db827d026605a42fa804c82d318e46bf8702826705cc24983ad184646440a240c980be03248f381331ede17245d082b10566077406980f3030904ce064846d0192479c17f81330032017c472823904960d5c16b831d063e05a40fa833306d606aa199c1f50bbe17d4297851b04fa0ab42bc91b9236e2dec8a890232292390a0b4c0c908be479c02f88e502660bfc11c82d7023e092c1ab831d00420c9c2ad82b901a60dac066823f0486143c13e82830af22dec8a8914902d22d444168d771dce3b8c9408e6c82d3056c1a390e90f2a10d40b4870b0e0a1c1c3298f0d0e6216341a08a3b097e0cca1a0c5ed13550cce8748a3b098a130c24b8a6702d108e612682b1056607ec07083330472171c6b9827d045200441b743338f1a15ca192c08d011e15ea165d1511e3e305c8a440c980be03245da85d31b1204cc0b685050baa0a5c233846104ae24245118439081e08e41938c4909c223ea146c4f1085909362ea85d304730c94295416f84e60a52064c13300be14ac010801f01922e840fa85d50b92174c8af832508de0dac066823923860b4a064c13300be05bc472846f084603241b583250aca174c0d7c2b103ae0aca064c05f11ca11bc21182ff026600640b780c9003e008406681fd035e0c7c0b68ca522ba09340eb82b30b920d6422b926316a109a60698184849b177c8b882ad049906be1b783fb019e2c4c2be40c982de005400f82ff0266006402f85df09e205b48ae88e508de108c698878b01920c9c1b583591212095c0d782ad1e4637ec126c24d02361edc5ae41af8ab6177c15c824301a6164c21a84890e1623ec47689190d4a0cca0b7c16f0ae506ae3d7857b051a15d20b7c01f00be23942378d85084617ec17e413380be04cc5da8d890a560c6c00a83e100d205bc0d7836f16fe033c205891f048206ac2a241af86360f842bd81ed06dd05be0348d891e4e0dbc10f8b7f035d04ce099805f0a56008484a927502de2e82099c05f0a560c6c7dc8133056207fe15981fd03af034c0ee818591ee23bc47d912911d904ce2e4805f0a560c6c7dc801502661c8c0ff81d706da2dfc29380cf04860ab40c241ff87c211bc25c8f6f236d075e099872300be14ac18d836f00ce46ac8788489101642720b7c3e1192205ba099c5c900be14ac18d8fb907c23244099846f1ede05be2b985c9214d025617f91951c1a3bac7728edd1dda02546dc41338b92017c1f084210721037e2f782cb01bd03b65528a9f1545037e316862b20fe12647d789e080bf03b4236805f08d603b206dcdad1aca39947568eaf0062195a032d24504c9017e42b80ed026603b40ff885700ca037c5d082a10ba6173c2ea81f505fe049431c8c9500d20ce400780db22ba49545878e711dbe35ec01c805e81b7155c84a826907560c92032c0ed10ae07d45d082a105fe07fc092800f01b645740348065161e15cc7388d7b0056017e02f865d0cd2077c6de81c51d16192c74f406581da0bfc42b81f5001e2e8415081ff01b6457403484610e4e08e4032823f03ae490c134862524aa46dc5bd854502de0a6c4658895111e0ddc7734257801e248a0ffc1fb18150136278804c819b090c066823e81db1fcc12b836908d2215c0fa80ed18b607fc0218f3b00c608045d085d505fe003c8ae845b23e62d443de84d7099a134c4ec847d071a0d021f5cea11d6a39dc75885331d59) (ReplayFast.packedGroup 6 0x296400c82f10036033400881f50552014c02f80c9001e45744ea801f0baa0a5c2e485d31e4e4954853820b0ab646dc8dc854507f20f8c31680e722921e0c3c283270e0e1d3c3638a5122720b0c5328a7f1399007e00d801905e22754066801103ea0aa4029805f01921234007915d05fe0adc06980ef0f12037c52884e1003e104c04984290e6e036c1b8838b0f42098c0bc807501d6027424a821f0502156c63e40df93aa003c8ae8a55019229445c9855f0f061c1c3a7913914ca2eec50a40dba292120425481790f423172064c00f1485017e0fa80df048e0ff4124821b1b0614b2029c01905e2033400881f505de0aa400d846e803f0914850912b0f0d006e00881f50bf613cc00f82b701d2006a00fc5fb00320bbc2ea82a31e4e0bf492a401b802207d422d845900320bbc100801b045608bc8508c8506e6010c1ab87b506dd006e00c82f10c7217ec27981f505de14bc29685d1236e46e484a873508ae0a74834828719d21f0a008c00f00320bc417785df04ae004411a82ff22ba036c24e80cd0036206400f84630f1e124431c8343151d007e17882ef046a275424e81dd001e177c237810b003e156c31687830f0a1cec363836f064e14045fe85b313e230a4567401f844e14b200dc0cd00320bc4007915d002208d417f849d044e07ec15782ef08b2361429691b72372116c31c81bd00360dbc1ee840d0e060ecc699401b86ae014c381401180320bc400782ef05fe4574066801b043608ac117821f01ea004415b801f019211ba00fc2b70546175424e85df091a042c92a836f236e46e42a28b7b22920514023902305821962008c00f22ba0bfc24e85df055603cc04991f308de004425e848d02160dbc19c85590c4e136400f805f14aa161c2c08ea8821713441fe855881eb006417785fb01d20adc2ea82a305a64952074c01905de03bc07082c70125006e00c82f101b60334007915d04ae0bbc79382b701d2034c07780e10f1208f4392805706d620644ea852d0ab63c6c31681db0036024c1b8828c81b7003c52c401b8f061e143a786912272006c09840cd80320bc41b040c991b61e3a02fce6b1aea382c20e8e54803f35e472b8e6f083a383200dc9f1020a2b3a00cc05f0032177c00d816d0c6e0bfc064801f0d7e170c7b7915d093a08cc394401f819207f40fa801900be006c173801f077e05b423488e5019a206417f915d049e0dac75580f51245033600d80c903f607d4066801f003211a430081fd00be23942ef816d22ba101c0f581dd05fe034c15680db045208cc39685a30c2e156c295833f13aa042c64b84270f52452426e84950c621e0c39d825709fa14048628a7682170cfc477907308621c14786883681b7101c24e836f0e1a486a066c05f0032006c0b6846922ba03240fe81f505ce007c1df82ff019a0acc7938229049e2062066c01b0032017c24680c903f607ac15680cd01b605d426680eb885211f206dc407235e07ec0f5848d1f0e10a425484ab0f3602743f18328819b017c2ef801900360bfc06481f5003e101c07080cd235e12340b6846922ba036c119849d0b26408206dc5670b45033624680db1f0e03ac5b140c980be006424685df00360b9c31b82b9056217542e785c9054233645b186bf177e3dbc00f810b0a3a03340998123019205d4266847c8193101c2468f8718f20dac23c80c8824705b417f915d0246095a099c52b00bd048e8f9836b01920c4c1c8809b07c2088c0b481328217101c2ef85cf19b2038424691af02163e1c06d84a9095602743cd80670485042e20391af035a06cc284925481b712347c384bb074231e200dc01b0032017c17f816d0ae611a41ad401b80be14ac06d8ba100be0ac4085801f0032006c5da8b27077e05b48ae82ff097a177c091822906da0faa091c48d093a090410f881916a206b426c82c1151d004683680110421042e11280e98a5a46e40b740db8032007c02f848d01b603a40d88187024601a40ac40db80be14ac06d8c5b002a0a8c2ea801900be123492a8f2704fa46dc5bd8fa3229203240b98339217d036e92a8f2704fa3e8c064805f0032006c15682a3003e047c1b5816d22ba0bfc287881916a205f406d401b8c6a006a00fc45b0033017c295801f003207d41bd4019803e05c402f801911ca042c0b34171867a15920b3c05f02da23fa07ac0f51429042e6278f6f0b9206ba026d16314b100868a88c16803f006400f805f0042037c026810b05fe025475b40ed81da3e5c7cc410b80be007c010919501bf07d41dc404d803e006402f84f10672037c7ce804c81eb0cac476409591fa23ec2ae88f8803f008407a816702e2007c01080f50a26017c00c8167030a117c18e88e5012a11b41b580cd070a077408582690565042e2e482ad0c222b6486c82cb02e6042c23d87ef2045061600f80210a2605b417f915d161e3bc4494817183ea0dac0664167803e008407a851300be239400c9255174206ba07ac05f012a03241588ba111ca07fa06fc4f1041a14a2064c5d5039d025602f816d0626007c010801905fe0c8c18d83211f7203d48f38f9d08be059c034811f06da02545d081f518b60a5c2e480d30c22187430f80df019242ac0bc8301012e088c09981691d6e05c40c281e10006079a0c2c6ad0d663f14344871d0a861604770416982d205c427c8ed723c2))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec00c8e3709660cea00ccda71aaa009c0558e7f034a052c0ed81d30cd61a6c35381a9015639fc25e801908e201bc1cd8e7d08f2058470f409f839e027c0508d5503a601840558e7f039e39ec04f8d55014238dc0ed80a31cea0f1c04786650d0a07641f984bd061a096473b41db888211442cb8df083b3028c73a80ab03b639fa0e9ce3703a635520e7c1cf1cf6022c046808f015639fc74084bf1c6e128c6d381d91cfa079c045808d011e02ac73f84bf1c6e128c6d380a71aaa0336066902e83b302ac73f84bf1c6e022c046808f0946369c0538d5507920c641cd84b50cd6199c81486b91b96125c1bf41cf9d0239ec0ec8da703c238dc05381e9039e39f20f4c0a71aaa009c0558e7f07921b740f3c0ab1cfe023c1cb839f212e39e20f0c0ab1cfe0f2479590090296355405481db1ce9052e02b81a5015639fc0458c6118c640a468290c9024a2b0409681b31b9e02fc04484410bfe113c6c581bb1cf20c4c21e87a7029507660ec8e8083b7161c74141d9814639d40558e7f079207642538e8283b302ac73f89150df9075e32f90c8839f355401380ab1cfe0f248244117828e37c2055c0a50156369c6aa81cf219239ec32d8fe7039e045c74280af1c6e02c473a8f89079a042c73e84c903ae11042288df122161c8c70f41d79b2607561868e76839f02ac6aa80a51b4e009c0578e3701160494560812d1b9e0224228810b2209045e0558d55014a369c01380af1c6e045c74081cf00b6074e0928ac1025a11441848dce822f045c73c80ab1aaa0f5c88a41cf8cb640641ea8e7a822f39ec1ea80ab1aaa02946d38027015e38dc0458117201234147f090c7024a2b040448dce839311446f841179cf60f540558d55014a369c01380af1c6e022c6308c6320123f5c682904f1fc2431c0928ac1036618f46e7844f08a6045c72f843d03a21d941568abe836738dc6aa8ac1025a1cd46e741af97662ec431341ab8bc20b820d1c49101e607ba0b5ced302d6381a0c6c49b0df6363a0c2c3db0fd905ee21e8abe82e32e0c1b390c281cb03944cb416d900e069c4c6400b8c0600fc17a400387aa147c5d28d3d0016000c518416988e212c2011c0230bc244ea003c00700b5059e2e285d3234a46820b2c3cd2011056629a83348297246c55f41459ad635bc2398d4282770f141cc83ec80133f9c7e2844707a6002468e4133a2a20c947bf857a81eb063407a818a826302741ba8193070d048e1eb83d51d85044e6a984f91acd043e1538f5a81bf171c06f410b9cf60f4c74040799dfa01e207ac18f15a103ae2ff80ea8197032c2eb40f1892a0eec4bb40ef834e2012076c0890f710376110801101ba2fac8fd823e81d70a9c8da40e9863222f206fc5d10baa1f4a048d18d0122037a06ec2a7017e0372072c9a10a6a2672070c25f047d037e242841b06010376110903c80930124104407986060e1a027c07903ee018c1a580f1009d036e00e82a50432461a03dc49300f63db2068c1e903ee1f5c3d140cda162361a04ac0bf220d024e09d8d4f030d020624683c080cb00443a5405f801e40ec026807d00be0d24032405f80fa0e4c03e804d0c06017c04086390aaa003c1a680cd244607c40498755215605ec0c18094819b01f42aa804d001e1aec06882eb01ba043c14391a31f6a3d0204acf1508dd020603e90c30aaa003c1478cef124a076404a82791e61017e231807d0726013403e855500be0014305876b1e1a1dcc329876d0e0e15cc246800f00220c9c1a6845b2446024c3aa81d3211e0d9c1b584d9099624941f282830f42059408981a305ee020202fc05f0099032604d86d681032a740648d2114fe020455a8b93155d0326076858b12e10256850922303e2400410a40938bb6141c2e586268123067c6e0407d8022235a032c491058a0394689405f8a9a176c5b185cb232d013600888668037175c0ed83a68033022c84f40118022006c00c829f0bbe17ec172822105b640f408c82cd17a6045c0e4401b8032006c17885f500220a7c110903d1eea02fc09e91868033006c22f801b05e2479c00c804d002215b4387925d05d203bc0f5805f0a5640cc2b9861d00fa02542588ed5057a3b4a00dc01b00ca004203ec49308520e24570914922b205e48c98c38803f125c5784019803e0064026921124ba15b424387b103ad01962b688fe80bf17e431a861080a708a416c404d803e1b2c00c401f85ca004200dc01b0ada003a00dc01b090e003a00dc07d001e014c2ff801f009a0a7c00d85df10ae497407082b10392153c1ff833924da443430a8c9a80a7003c00d88ad003e01342a783ff00a618dc048840320861c0c1f08f7a80a7014c8ef404d801e006c456800f009a0774134925c80a714440074051a116466c23e404da422003a00fc07d001e0a7c00d82b103ba00fc636873b11fa23dc30c88f880370b94007401180320bc400788ff003607f400891970b96014200dc01100320bc4007915d14a223fc93a8245214226dc5218a590bde1e1c2ad852d00990046007801100320bc48ae801f0ae62c3c0a5801b00a307f44d685df0aaa01441c9922503e20d342e885c5215607cc032401f80220064178800f03aa23fa008c01905e2003c52a8011001e00641788b0f05fe45742b980c9003e003c525401f8a6a3bc200dc00f11fd004600c82f1001e) (ReplayFast.packedGroup 6 0x196c33080350ce606a425f8e81061205746f84127826e10dc21d846708b204bc0938b34812301040488df1088e3a0412c8e7705b2056a09bc0411d06119422c846706e2001441e884d10a220cc23283e70936063483a855b0a5a292a097c041096220b474041278faa464a02cc0051495015673d865d0cde0152020c12f1b4e049c6aa80411cfe016471b81250032135c09b81b71e4206447408df106ce39ec0858e79088e076a09bc0591c6e010473f84d7025e369c0938d55004e3184631813702fe0d9c73c859b1b0e3a0c1208e7b0cb6197418a8fc5209e1c740378e85072e0a4209bc0591c6e049c6aa8dcf025237c4020873d1cfd04be0208e7f00b238dc097817d1b9e049c6aa81290e7a37c2097c0411cfe016471b812500322d940938d55008239fc6958e7900b238dc0c781950322387c7408df10252373c3c88397074a39f418b83cf228a2432093c1e10083010402c8e37024a006409381b50082016471b819303220b642348360824f010402c8e37024a06e2020c04100b238dc0be8dcf024e355401490c11cf5049e02080591c6e05f46e781771c3e02e40c08e7b078e3184631803b024e37c41b58e791d0604bc25e84cd09b23a0431384471b160fc481484730e0239f425383ad179e39d2097c1251cf6010402c8e3702fa049c6f8836b1cf205dc70f8181229a3a042238d8b0dda3f440ae412780b238dc0c88041024a060473d83c70032318463189cf06d6116c26c8e791d0604843138315007e074408f82610b2605ba075ce7b1b960d8c73e874d040d010602c8e3701d6063c70f80411be202ec09381c51f8103fe1b58e7881d703fc73c8127008237c402c8e37024a00641b58d550252373c568812f099a387c89b8e808083010409b80eb1aa904de09280591c6e06448c6813700321caa075c0591c6e01046d38125024e064409080191d0600fc0758e7d03ee081c2968a4b08d237fa075c39b019901066d380591c6e010409381c500b238dc0c881250e6a373c0178fe48083110409380ff1cf2369c02c8e37024a17fc07581f51b9e00bc741803f03f612946ff845d1cf60104279922d149639f41f0820683f7369c07f8e79024e07d46e7802f01d6110402c8e370322049437b82a500833a0c00c8e7b245a39f434a80411aaa0b2410381f784e60f841ba41f581fe39e409281f3802207be05f817a83d74294037412781fe0cec73c40ff9b4e049c6aa908101fe19720e9c1c71be1049e74181271b4e08cc72f839f03a61b9c6e283151cf5074e335875e838b0f2c1e48e850d923a02093ce831b4e0e7c73a858702960fbc37f80ffa09e1d7a02cc12500b2355407f8df1024e373c1b5803d06da39ec73c8e7f062a0f1c0088e8301ee387c05d81eb1b4e0e7c0e7875f03a61b940e284bf0ce2104473a8685042507ae07f8df1024a049c6e780591aaa00f41b58e7906da39fc73d8315002203dc70f80bb078e003408f81c580b235541b58e7906da39fc73d83151d060f1c1198e5f1b8a4064371400d9d060e5c08f82331812003472f8e7306560cb40e2863a801b08cc6048e5f1ce600e427c81c50019047e08f8e8281ef030407b80fd02f210ac6d381d3873e2aa207fce83024a03fc02c8d5503a607861b68e7e83a74634220819706d62a1c73d8e791d02042c6c584bf20521c0425386db07da39d42c083991d0a0c1c73e40ff80b2355407f81aa83a339ec74282070e3a160482e41ab9cf60db473f83c71c3e373c0d2c0b91f81047e73a85871f15047613681e681ff01646aa8125017e00448fd80ff08b24a1a07fce81017e049402c8d55002247ec22c811f08ca118c741836d007e39fc25f898e80b3015c0d281d3025a373c560812500b203fc08e4161802203ea07fc011017e05ec73c81ab023e0aec70f810b1d02067473b816101fd06ce32e805c81ff03fc73d41ab83c2387a08ec057034a074c0858e7b025a373c56080bf024a0474220801102f639e407fc02d14be1dc202cc057034a074c0858059025a373c5608125032e03fc6d3918d089e11045598e7b017e009c0d58e7d036605ec73c8dcb073a33920d9c4410bfe39ec6308c63056207443b28e790b3a1dc20d5d18d089e2acc2ff80bf18c2318c64b87a70562463422080bf02f639e405ec64f0ee1016602b81a503a604b46e78ac1017e049400c8c6118c617242e981ab1b4e06cc15d82d5053e05ec73c8e7b0216016405e8e1f1b0228940cb918d22de1dbc2208adf1cfd016604b8059201211048148770817b39dc7408161017906ce0d58da700ae06940e9812d1b9e2b0405f8125036647cc04b84411cf6042c05e41e9802203f205ec1db1cf2012c21e80fd055a397c05e8d971ce5076e18a925706b906ae02b81a503a604b46e78ac1024a06ac0cb8e1f03b647cc0f0c10b088207820f3c25b04a1078673d84751f81076e0cb8e1f033a39dc0218e810576178418981db02c3085c0b082fb0d3a12820d5c0430ba617240e98ac1024a318463181b300b20b540d584410626076e73d810b0b5507661e490e2839f0e7c891875e82970f1c73d40ab80c2355204fc1db1cf500660558e7f1cf6027c6d38019015239d40a58e79073e00cc7418587155a1bfc827806e82970dac00cc09f1b4e355400c80cc811f11046c54019839e027c6d380ab1cfe0e7c73c808f011a)) (q (ReplayFast.packedGroup 6 0x37c41e3877101b33d2c8c740c19cf602e400380170182355451480d9098e061c23c90f081b303046aa8a290172001c00b8401030e12241c840c18172001c71b80171b9e030425e84010cfe387a060c041001a39fc1e380070eba38da05cc0071c6e003473f808f8082021674084bf035239ec02080831cf21a9c68290d51aaa40a474080171b16015602a81aa801b001c0198e36800f005c6e780831cf200dc00c8c6118c6001c6d3800d07b20e9426b840d1cf60db4741808f1d0a0214580408f874a0f642ca85911f2a3fec1c740859aaa0104515400d9cfe003473d406b878e4022006c3c70082020c73c800d00af015c6aa403b802e373c05a80b703a500360418e791cf63a0c18a83c7001a05bc047835f040e00ec7f3811f008200640fb86c91be23474740403b862a005c6e780370dc61bf419a8535155900360038da7007639ec1e380831cf20c5400b800d1b9d00d600c803b002e373c73c80370082362c0b78397187a021470f8393017220c419580d8801b0e5c61e8e1f01720032003c00706da00ba003c03500d6355422080831cf2005c6e780411cf6001c32d8fc51fce1dc40859189039100d600b80831b9e0304017836d1aaa39e401b80410f020e5c01a40c1810639e400b8dcf008202ac6f880b7021a3a0473d810b01773474223868d0dea1dc2041c0831b4e0d9c01740ab818e071a041c31b002e373c02080ab0752011c1b58d550052016c32e8f0f01060d5c215846701b202dc05c8df1231a387a041c0190752408c0f880b30176011c00c83a901060f7c1dd908e81770ea484b402f805e355402090b2805f0dac73f8e790ebe19ac3409029008223cc6aa80171b9e00bc06b808f802e373c05b80b91be2387c0a3918d011e39ea055ce7b008e0ea400c914320460c6c22080171b9e01041b5836708b2355473f8e8306ae00a41e381f100b602cc32d8fc5015603ac6f88451077502ae0208cab1e92005c8c48dce806b005c6e78e1f1aaa02e402080191cf223cc73f83d909ae103473d831521923a0c32d8fc5006a1c74742815f0b2216642ca84710b4902463198c548067038c0558e7b0176196c3308fc50ce60f6400c83671cf203042068e8316023a142cc80911cea1dbc18680328183010425e81a88177005c8638dce8157005c6e7804106da355401487131cf60db46aa80171b9e00a470f83e706e201040d4836700b626fc73c865b1a0a13047e28fe70156442c3b88df1033e042a055c0190ede02447428e7b07aa4022048c27304fe075473a40558882111c02a918d1be101562238116808743547f1813a8067066473b4017802e118c019846b02c100ce00b84bd008201546d3804302fa05e471b8e1f015639e40608e7f03521a9c68290d51aaa00cc73d8df1062a0f1c05d8090818302ac73c80551b4e05f471b8017097a01041b68d55005a4382055c0551b4e05f471b8017097a027e02081a90d4e34141b580aa80ab005c25e80551aaa027c71b804103ad027e02a801709ae39fc04f814b2031027e6aa80410cb6432202ac0ff002e12f402a836d1cfe39ec1e381ce80ab12f40208d5511e639fc26b81d71c6d00ce231803c802f010400b80551cf2027c0608397074a369c01980f78f02038e1b68d548183005c04f83d9003210340608da700820db48598d548183005c04f83d900aa39e46308c6300860ec41d986271d06165474286f91cf5027e73e80171cf60f341b68d5500aa39e402080579f12435202ac367002d00f605f803d027207a200bce7b002e053473f83c7009740246aa80411f55005e73f80550082006400b8e37018239e40258d55007a39ec7418011062a47ec07b80bf1c3e37c402b8e81013e1104237860303a2102473b914f02b5027e6538d8a812301040d481cf0d56369c342800d07d9015e25f80090d45012e0258041018239e486a86650d0a1984339865b006a3f9c02b8e3700aa034c00c8c6311e6369c0bc81831c3e06a425f8e81013e0c242378df10122442c90680e3105647ac38b40c19c6e012c06081f31be1030673d836b1aaa01042cb8441088e3a045f484b108e20154020869d241a387c060819b1ee62afc838815b1ced012e02a8160802f39fc02a80410032049c73c804b06d6355473d812f1e4203e479a8e81016a37c422380171a3904be73f8d551cf601040be81751b4e387c01390c90cb6197401a904f00de12d41cb8e7d0636169c286817b03de02d46f8800902be482c740412780aa049c6aa8e7b1d06004418a83c701f605f46d38033073e1d7c0f5816f0cd60b3c3738158824f06e4020817d11e6369a071c0411aaa435432d86610ce606a41f4901881231b545c340879042209429b882280ab10ac0938e7f087a39e422c80e3072e01546aa843b1d0639ec233816f059e081c0208465026e057404383e11b160244097416f862a1bb4814866f0e02371472f82331cea161c556415d81e6210c42241378aa60ad41c9901e81e714dc1ca4055808200b402a90d481c7038c21e8e79024e39fc020801908ce116440f839f1b4e1df4079880281c7049c73f80e3008211942338825000a3a0a071c43d1cf2110473d8315078e1194233804100320e7c6d3879100861df40428e3702f2038c70f81371aaa003408f8e83040a02ec1198df11cbe47cc27c803f108904de220804121aa) (ReplayFast.packedGroup 6 0x17642df809701620bac0888ccd05ba00fc0d080510536332200fc5db0bb2007c56340b1801e02a62ec811881471764007829a8103052c5e64031825608dc5ab401382b2003c040816106a2004c28784410b7a02c40b782950152028c3ec822b044a331459e8b75188a32f401882c882df16f42dc809b002d02c61a885bd0b7202c40849181052905860ac816102de06740d08d2882df0a1c182416182c2004c2de822b0fb105860ac815d996e056e2ec83bc82b33ffc00941538b7217042ec827104e60b6c8ae8b0f19cd05362ec8573161e349a0a5cb3d025630720a1c5df0a6a2682009c5d9002604662ef895a810b333408d82370109033e1158ccc80af177c4ac401380260a0c2ef8957000a177c00780eb0ee6194c02b89588027033c00985d9046e3334074ccbd000e016628c8058819f004c2dc85c10bb211840748a4b0082050c0ee823f0e86033c5ab802b0296026408c8be305c604ac2528c3482972d5c3cd83c32209033e23080130bb203a4525814303ba08fc3a180cf166600ac22085c10b7e31ac933881b18de0f843cd84ad22ad033e23080130bb203a4525814303ba08fc3a1828f0a32145c0a581190f36152c5a3802b1a0e33fc06792a319f5052e2ec80e91496145c28c801308c20a4c0a181dd047e1d0c2dc85c105c6341c2048d288287046c0a18231028f30ec28c8c4c8287001c09fc519197903a607480050237315c1188ccc81d3118400981dd047e1d0c01f8c7b057602160428b5681030a3c2ef85d911c5004e230822b045a09bc311861b0bba18842ef8b3d01d2088c009801d01fa02ec0268081179a04a402040818c46046c55987b301320202074c22b051e08b42ec8b3d044a31140158ccd052609bc220803f149604fc08c8cbd0a2a33440678545198a03a4660413f808217045b58bcd02563ed460e413d8022254a09dc011129104e601f894b03ca252209bc1bf14fd04be8a88374824f00444be412187923d3202dc05b00f9047e1f18258822f00444a7410da20e03ea085c1910e41041e15d808e81ff244c157875681f315fc28780050a81031e0638197194609da07bced10a323b0a079c2df04f60b72075c03f0c1503967238e4f09f238b2071cbc70081014e11a805281b33a94756830d1c91030630f883a81772e6c5ce86268173004401740ab92ae0014619409f97f20b42047c01105e90236094830a810f19442da8714810b00ac3748cfc80bf07e45af805e80b707e4319828f02e1015e7c9858a80ab0bac666404b8ef63372021c467008300443ff403b827a07ba01ac78308921e12019c49b0e5d00be91c80e48033001c7628106802f02341399234800f015c01d8e7b000e39f400b8dcf0082372c37a86650032414c6aa4019803200bc6d380331c6e010c0d880071cfa00ec73d8dcb0dda3c3c73f845b06d600d47414043800e39f401d8e7b1b961bd433280331c6e012c00b8dcf0082414c4e78d54803300ec0258e7b006638dc0038e7d002e373c02080191e7235540148bee803300cc71b804b0322006425e8f4500aa39fc0038e7d1cf60f340218d5480ab00cc71b84d7006638dc02581910032050c0db4043806638dc0038e7d002e373c02080290086016c73c86650d0a0fb41cb839b187e369a01dc441006638dc0258191000e39f400b8dcf008201546aa8029028600ec0558e1f010a133474084731bc902160198e37003206f202ac441006638dc0258191000e3184631813f0242463406f8e1f139e11a424180331c6e001c73e8041099a3a047418473007e20e2025ce7b006638dc00c8df1009601542238e81032a054c49840559be2001c73e8e7b1b96005c6e780410de23d248c4404b9cf6001c73e80171b9e01046aa802917de35540258df11cf611042238e81006638dc2668195002e373c01480071cfa39ec18c83cd0082015473f805b0cb619947e286b90d0a48241d1838107de157423890f71d0901560198e37099a06548c9404b802e373c6f880b7000e39f473d83cd006638dc020804b1cfe015473c836d1aaa02ec7408195099e020c2209192810700dc515877080ab012c1b38e7e8097001c73e8399009639e2019ce7b0066020c73c4033800e39f418c803300ae39fc25f83cf00820e6402183ed1aaa1c0402a90290375020e02b80331cfe12fc04f4057800e39f400b8dcf00820d9c73c803706da355473d805b1a0a059202ac033002e0152019ce811cf6001c73e80171b9e012c02b8033088211446e580d91be1015e00b8dcf009639e401b80071cfa39ec18c83cd008212f4264846908d639fc1cc83ed0e0240a43738e83059e0cd428784f701e626a4043404b800e39f473d83cd06d6012a019c0071cfa39ec1e680411cf200cc1b68056806739e40038e7d1cfe0e6473d8e830066387c0cd8083155a1c0437f902907060b3c3ed820708e243da041c0190b0e160473a87e91d0900ce0038e7d002e373c1e681a4801b1f742584007801a369c0038e37002e373c01780831cf200dc0208033072e03da006ce7b001a0e9473f80171b9e0f1c04281a51c3d0216042800d074a39fc1e383ad075601046308c630c4e132c200844108a21c6c6f84085801a0e9473f8007011e38da006c0071c6e01040068e7f01720f7c04240b9801a39fc0038e37010639e400b8dcf0172030422084511cf6))) (q (q (ReplayFast.packedGroup 6 0x1b402a80510bb617642ef8005005e004c6588c57005633cc6938f191a220f14882400580260144310806d04ca00140388054800b176c2ec8005125101c60098cb118ae01c42b98d2680db004c1138c99044e333400285870bbe17644d0405580a202c45ab405180a22d5c009800300da014428786211a32340c1b78ccd044e0152038c02b0b0a47b2036c00300da086c028850f0bb6177c68c8d0320ca0dbc1e3855b064e47a45388c570056017432d865d1f8a19a49048dd919261b1436181e280db01445ab405584d6315c918802b00ba3444516901080a3004c0288b39000632a42878ca3078e01541138a71188243d4015865d0cd2077a02ac01319320146287805100ae161c0018cfb06de015401590f50cae1974685904f246218f45c0405598a6089c66240518bbe000c5a7801d8b0e2562001c051003a000c009862100aa09d4132806c80ab0154036c5d90bbe00144714055802618847c0826480a3000c038401d800601541b3801f19ea2d5c681805d0cb63f1400e84411e3a1dc428783d307aa347c3b38d26803b2d5c0018367003e017432d8fc51a0601542ec85dd003a13246c9846f1a4e3a5c63d827b030a0294028401d9a060d9c67a83150bb2177468f83d306be0d742238be3033a007413f83b508de0524666401d833a01cc00e405596ae015428785bd0b7202041b3852f1a06419467a827d062a43d432d8fc506be0f4c68f844300d902060018c5680ab01542b9800316ae315c68f8d2700560f5c8824071802608f202ac3db0006015400f8b5718ae01b405784cf081a0e5c02e865d1a0a413c0388b85171634440b28d0280db30d40098cb1061a338a00fc01f168a00e4597405580062d5c62b8ce30056015422184cf03da01741cb83af0cba2e14827807080ab004c024ccb1061a30d2001c36700050076933926a8007007400185db0bb2012405c4009974614645c84003803a188c30d862116ae33d4681802d062a00240d7800317c6052411381b31a06188c2ee85df18f63a5c693805519261d1468d82bb016a0df45599107009901560858c35009704b402040098bb61774113814f01fe31ec489805d016a197468d904f192601b412e8b848007340c0248003044e31ea001c12920a6196c0048d1f1fce02dc00189f91a4e1d9c67140498b7a16e486b401d803a0d9c65d40319efa017200ec01d167a334466690810cb63f145808cbc803b004c12083dd04fa012400e80310aed00765c5845b08d6135c00e8040809307342ed85df00aa08240248025167a012c5ba40558026188484a82668063143c59e8cbd198200b432b401f805a00ac625401d8102015200bc12d0ffd004e0268085046e08ac0098b33002e007c05180310b7a16e429785d90bbe2d1c28c800b1495004e00f8017010a028c118822b0026188c2ee85df0136303460880bb019e441c0c4801d0056176404782bb0e8a047460a40cf805605e43778b668177188c5c68187025246345dc409b803e005c05180130c4604ac096809b030e46345c4409b803e005c04280a3025608c4115801301362ef401590f50cba413c05d817900da2d8205dcbc10c4616e42e085d90bba177c8838189003a023c15d82e30e8a09c40f38bc48137188c2ee85df231a0252018c0130c46186c2ee86210bbe30d45ab8031025a2f8c0d7918d0135028e2ef87fe811300fc3a14085802e007c04280890082020659e8c1d0c46186c2ee86210bbe020409681970176026e05f810c8113176466680130bb616f42dc85dd045a08cc0038c45197a14642978a4b024e02244208829109613e45bc40898c46176c2ec8a4b024e00fc026835306d62f3465d810509f22792042c5d9003e333400b8013010a022402a822d01d1022600f8040810b005c00f8013010a015402040858b7a16e4116852e80ab3074311861b0c422cf4040812d011202ea00bc5bd0b7202b402a8ccd010a001400b809b0a1e32f42979065044a08b41f08c45167a4a04660409b815a015400f85d9010a333400280170786026c525813f000e08941168c45167a02c43f381bd198a12f487a8fe30211005e2de85b90f3602747e1801702a5021600986230b7217042df8193032a06440c782dd199211f402681ad0145015600f85d90456023c02a80ad0b7217045689141025e064c1714055845616f42dc852f0bb20214525801f045601540d684bd011e0aec11b8231019e135c08c814702222ccc28c8b46822343d432d86651f9e1a14088411998e6146467d411182120f0c1e5879b1e5233f463f41098bb2176c2ef83f30afe00ba067c11b16ae0534015857f0f360a2c3f383c306ca3462042c01f0456176404782bb007e021463d40558bb2023c05685b90b8205044de82e280a304945ab90b31709007e00f800f000a015200fc0510c36188400f83e107b2167c83280b10299007e02885d9003e152c1f19065149602c46938d030a3e033c63d40b18bb617642ef802e803f004c034805108d6026404d86230b7a16e42ec85bf08f604241b78327003e14bc14d80b0803f176400985df003e0a3c471401f8bb2292c2ee84150bbe045c088801f023233b46238972823317640a18a4a822317642ed85df005e347a084c0130bb21f9c084906505362c3c691405188d601443d085df11ad02c61158cc880a3004c31185b90b82) (ReplayFast.packedGroup 6 0xae015813a805b004409c802b8022003c075876d0e7602ac0ee874f12ae01f4270803f19020c9c15f8866803b173400e402988f6045a013cebd1d7211cc7124003800613d200fc0030195007600180de8037000c08740178006006a009c00300c9002e0018d24801300444a840058bf21842001c0050026186c31085a10006002c11a80088017001483285db0bb202e4666400980060dac002800b0012349a005c00520ca02c2004c0031a0633d462b822f0dbe31ea002c003002e08d400285d90bbe238c00180130c3618841b685a90012176c2ec801702ae16f41b585b901ce02e41178c7b1a0633d418a8037000a34641e38c570bbe21e413286411e3201541cc8d108013005c00580030012177401e85d9003a11bc00f8d28803b001400b800b00060db431080090bbe17642ee803d01f6004c00e817d04d6238a00ec61b003e1aba004c003002e08bc00286230b7a16e430d85d90c4206bc1b6836b01ce0024525400b82ae000a002c017000600140a880890006005c00280a702a2009c00585df1a3e00746718d03013e34a45f184471301009e00b80050ab613547888027003b000c11a822f18ae31ec1b5836d038633d468c8d0300720f2409083151fae3e8431f92a119fa02d45f182bb06f1002e00b8003000a029c0ca8686800b156c31185df003a125400580d3004e383c002887b030e2a1c00f4027802e000c01f80690e85002e00e8017000617742ef8157001647ec05f801e8017186c31086230bbe002c0d7401f802e000c2dc85c11436366c3a1401d809a188c00e85dd002e000c00985db0b7a16e430d85d90c420db41b5815708de16a469480e7012602e40248ce2803b000c311861b06da136a00bc0030026177c64c8ccd06da48ec00e8cc4800b01a4001c005002e000c009861b0c4248ec41f83db004e1682002c5bd0b72007c29785d9000a335c632805919c500162e080050b72007c00b845105c6056a002c5c10056000c0028407002e007c2dc9193033e0b8c0ad8029168100ae00b8003000a101c009861b0c42047c2d0401f8006001420580130c361884015801f0a8a168200fc01f00262ce400b81a1032a2d041868b2a8057007c5a38003000a101c00b83db0c4616fc5a5800d079a0c64220835d2052059200fc01f000a00a400180050816005c1ed80130c36188423085a1004e1d0c0ae40298006101c00b83db0bb217748c984b11f5a09640cd847102b630845fa89bf173e2be40a7815c803f000c002840b002e0f6c00985b90b82186c310821d0b42009c04e819f2366005c0ca819b033e0aec1b3801f015200fc5f18c070a6230d2013c27f0fd9005e0138017000a000c009861b0bb21774310840b06ce16840148cad19e233fc68f802d062a420432d865d0cc634147f3867701f200ac6948bdf15f2053c0aa8bad186202dc046830d231e18fc15d8cdf0be611140e0829904fe088c3f38c770332072c60181650da226fa015c013195a0f4466f830d0e7a30c2014c01306ce15fc2ec85dd00522be4220802b193e328c016831507a615a2015c02b07a64142015cabb19d500a600986210c3616841b381250292053c0aa802900c219840158bd5184e0c3466b827f0fce06642928bfa8057018468283d3201100a60098c9f19462f245cb83d3088e020a013c0050006009c0148c1d0816004c64c861b0c4216841e8830d196d00a6002873d004f34a46648bcd004e111c65e40278006001400b8027024a0d9c65e848b1975009e2ec85dd15f1005e5a98017164a001400185d90bba009c57c812506ce2d1c5a2844707a61dc43788f49231201aa013cd29002f2d4c00280030bb2177400b8af908822d1c1e98367017a2d1200bc1491679001600180132475000e036800502aa000c02b802b061e48fc616400580ae000c028802b004e00142ef80290b0e005c61a4029809630b2002c02700da015c0018051005600142ee85df005200bc6168ba917d602fc5ed803182560102017c6230bb6186c2ee86210bbe161c2c28c35035e31ec69380fb17d603fc56d80bf00ea2f8c684812b03b2338c2048d1e8053004c002823c804f009c001802f0bb6176405c8d18804f000c002802f18e601b4028850f004e00a45d440278bba177c07d817d004e2e02017c0050b7a16e4297802e805317640148107006100be01580570b0a161c0368051000a188c30d85dd0c42177c63d8d2700de196c6c3805d170a00a401781ae80df01bc48a8d1e80df3f3c1f1874305763e447828c9280db004c0028240804f009c377406ba4ca2c82028c05100ad01560e185dd0bbe257c3ff80d51f7d01460158003169e161c5ab402f82fa03ea015c003002632a459c802f005632640a780408057004c5cb800319522ce40288003002632a459c802f00263264014802b0cba3c3c0a48bc9016e035a028c041005f00ac32e904f1a0a196c0098623024a32640178b97025a04a460c8bc900a201540508915195a3c8426691fe80ab188c0c5804c80a3004c2de85bb00d6031a017c1250026176c2ee85df1f9200bc5b880270ebe01bc64f839707ed00be09285dd0bbe03ec009910302fa02fc60c812b179100ae00985db0bba177c8408c9f21ea361c02e806118822dc40148125172e326407f8fc901f601fc1fb400580a2000c2ed85d90bbe00140178d18800b)) (q (ReplayFast.packedGroup 6 0xe0178017000e0024001800b003e001c004801500060394014803113fd002e01580570c3e185400a8029005a0154008800d045a473416c800b215a441c00d400d801a00ac0018007001200d400a80e500aa01640098573006d004e06c8061061a1be475a400d8056000c0038009006a0db4000805500b200440648759006e16144ac4003805200ac02a80590026000c1b68053045200047b980c90eb200640938a4902d6160403240038026077401580570c3e185402a801500520164016800709ee0044120820b001a2b6c071800322050036008887702c600342f58808802700ac02b861f0c2a0054016800709ee0894119801d003600ac02a8011008a2b6c0278012803f044c6b8401580520024015805500b200b40038011037200848a091510266017c02b8615002a02b414a84a502ce089400f8037004643cc091839705e601fc07e8025204e36bc6da84f91b49008e01580090052450402f891d002b06e401580290012015400a8023054e0b744e18067015e0dba00ac02b00ae187c02a802900b204cc0dc8009005a001c27b8011002a3f24019909b0326009c1b68053000200d467980379daa3afc27c8e66806b3a9c75184f91cc5009e01580570c3e00848a891410372426c0458131006e015430a80590486004c1798041022a00f46288001028a009c1e491148067063c7fe91f906dd008e015805700aa008c031836f04863ff40c780c080530024014918d003600ac016801100ae187c04a914a80531cf44e7836e803700ac02a8059002221dc003800d0a6a06e47278011095d0026015805500b200b40038011064e0dac002861f001200ec3dc81b910ee003429a8e4f1ae2376c435812d026e1fd2006c01110e5002601580050c3e0dac0168011001203141c380330f5a01e2004c02b06d600440049141001a0a9c0bd80e2801b00ac02a80f28013002401580050c3a0dac1b3802d000e13dc02a801b006a00a418d803900f6178400640398056001430f835724d2011c07a8242806b0dac0168033802206e40b187f08053006c004802b000a187c1b5909b005245440714029805a00ac002861f0c3a0d9c00384f709720274014807705ae00e200dc009005601540168011157e030c006c30305b90026015836b04a6015400384f7003600ac02a836b01b60264002861f06ce0044021800d04861d84004400d805601541b580db06ce010c002861f0022003405980f510cd0036015836b0132001430f801100130034014804112a2314424c895c800f001c004805b00222562004c00900d2004401a8041034e00cc4ab403580221ffc0158007000a1874004805b0022267c0d3857312ae157472881b900423b4c07886ba800f00444bd80070056015402c8051002200840248999002225444ca856101de3942003c011000e291424d898a800f00444cc802b00a23b0c2f8805500b2001407b8ed10c3e001c28a8ed30c5609f42bd81330132393427680ed1c06111401a829701920b72028c0111325013e0708240805700ac008895c805700ac017804f00a201a6008894c80a3069c0288bb68057004401540658b0a3a9a030ceab1d460c34723404980922e3a02fcfb505b1003e6f5895c800b0014007405b80b6003a02ec091001d01667b7800e80af40cc00740558bf2003a028c0111bd5013e008804d12a1010e008817b06dd00ae00b87fe8003005c0008040802f11b400740018022013c6b6836f0002392c096866d0076375a000c00f1d823b3400085151d9e1464003827d0a1e11a42328043024a4544099805b22d601449038e008003003c234804f08ca010c7608ecd1ada005c27b802b0e8e1a247e286651fd6003c7668469009e1194021801709ee00ac34486650e923f441b783451d82117c6b683d3079a01747658ec9000205a464e815f1c4d010e008804f1ada04940dc80fb1c9604b46eb4017801e013c1b7801108d2117c6b6812500a2380401d8dd7025a392c8a89141182e1efc0e392071d96005c930804280a3003c0278465002235b409281010256142c725817d1f9229ac6d983970199013e0078011009e392c23481a712a1013e007804f024a0044387804d23f2273c0ca81931d960b64110813322c22572027c00f08d2003c09291f9139e06540c98e011d963ac422f90eb1d810136234800e80970bb40074049812e3dc2021c127093e237201fc49b05f2021a01ec471072100e62388172806f11f408b40358be200d200fc2a7003d00be22f800e805b1194007c011001e256a015c00f0a7d005e1dd8116801f01f402f813d009a003c075876d0e7600fc016807d006e077400b802f0baa00b40ee8b2912ad005e00780eb0eda1d3c016802f0836045c2ea85d10b9a171c015807d09c23094122804f002d00de2818327034602aa00bc3a70432005a017c00f005a010c231801112ae00bc01f80eb0eda1cec64084e10056254407587770d6a1dd4358876d0e9e00fc0d38b4324be17dc591862919e60c42017c03f01d61db439d8011005e00b403e846312ae320402187750d621dcc329874f00562cc44a88959051e47d41228b1f07322d0a017c00f0056077403e802d009a12448258459002200fc075876d0eea1cec34984fd0a0613942718327065e03449098467225e118c02180d3024e05b4322813502062f72016c02d001d) (q (ReplayFast.packedGroup 2 0x251c0d38bb7005e24ea001c00f0003012c026800300560884796802b000608840009261000e3eec0024007805606749254005805601549244001800600040158017005e00b4002861f01ba088481c87b923990006001805d0056004400b903b06da0dac0dc88770002001c2578b6904660392003c01110e1) (ReplayFast.packedGroup 0 0xb80410022000c0178001009a25444a6803f12b90006026800112a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33441 : (runProg 6 (evenMask 217) (s33441,get4 s33441 0) p33441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h32 h64 h69 h84 h93 h96 h99 h100 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s33441 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4789 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R (R (R Z5538 u29 29) u93 93) u117 117),Z907,Z907⟩,⟨(R u100 Z2069 100),Z6276,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3069 u127 127),(R Z7252 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4956 u14 14),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1177,(R Z5751 u127 127),Z1177,Z1177⟩,⟨Z2346,Z6448,Z2346,Z2346⟩,⟨Z3415,(R Z7594 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z493,(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),Z493,Z493⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5855,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6644 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,(R Z7852 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z693,(R (R Z5389 u26 26) u127 127),Z693,Z693⟩,⟨(R Z1894 u5 5),Z6082,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2884,Z6885,Z2884,Z2884⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4853,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R (R Z5556 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2121 121),Z6314,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),(R Z7325 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z5783 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2418,Z6504,Z2418,Z2418⟩,⟨Z3449,(R Z7688 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z544,(R Z5298 u22 22),Z544,Z544⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z6704 u116 116),Z2634,Z2634⟩,Z3750⟩,⟨⟨(R u71 Z751 71),(R Z5415 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1951,Z6136,Z1951,Z1951⟩,⟨(R Z2926 u116 116),(R Z6915 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4889,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5574 u29 29) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z3320,(R Z7421 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5047 u14 14) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z5801 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6546 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R (R Z7749 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z578,(R Z5321 u26 26),Z578,Z578⟩,⟨Z1746,Z5994,Z1746,Z1746⟩,⟨(R (R Z2691 u20 20) u36 36),Z6764,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3782⟩,⟨⟨Z811,(R Z5460 u117 117),Z811,Z811⟩,⟨Z1976,Z6182,Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z7050,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4394 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R Z4933 u14 14) u22 22) u117 117),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1118,Z5720,Z1118,Z1118⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6410 u28 28),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3355,Z7492,Z3355,Z3355⟩⟩,⟨⟨Z472,(R (R Z5205 u22 22) u26 26),Z472,Z472⟩,⟨Z1392,Z5829,Z1392,Z1392⟩,⟨(R u57 Z2512 57),Z6592,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7777 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z623 u5 5) u14 14) u15 15) u29 29),(R Z5364 u26 26),(R (R (R (R Z623 u5 5) u14 14) u15 15) u29 29),(R (R (R (R Z623 u5 5) u14 14) u15 15) u29 29)⟩,⟨(R (R Z1789 u3 3) u36 36),Z6034,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2830,(R Z6816 u116 116),Z2830,Z2830⟩,Z3833⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5492,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2019 71),Z6224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z7192 u28 28),Z3018,Z3018⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4798 u26 26) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R (R Z5542 u29 29) u93 93),Z915,Z915⟩,⟨(R u100 Z2074 100),(R Z6288 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7258 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4961 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5755,Z1212,Z1212⟩,⟨(R u126 Z2384 126),Z6464,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7603 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5275 u22 22),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5859 u117 117) u127 127),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R Z2610 u116 116),(R Z6652 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3710⟩,⟨⟨(R Z702 u94 94),(R (R Z5396 u26 26) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1902,Z6102,Z1902,Z1902⟩,⟨(R (R Z2899 u54 54) u64 64),Z6889,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R (R Z5560 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2128 121),(R Z6324 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R (R Z7360 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),(R Z5016 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1282 u93 93),Z5789,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2429,Z6514,Z2429,Z2429⟩,⟨Z3472,Z7704,Z3472,Z3472⟩⟩,⟨⟨Z548,(R Z5305 u22 22),Z548,Z548⟩,⟨Z1720,Z5968,Z1720,Z1720⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6712 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3755⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R (R Z5422 u29 29) u93 93),(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1957,Z6150,Z1957,Z1957⟩,⟨(R Z2930 u116 116),(R Z6964 u99 99),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4895,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R Z5578 u29 29) u93 93),(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨(R Z2210 u44 44),Z6368,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,(R (R Z7446 u28 28) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5051 u14 14) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R Z5806 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2485 108),(R Z6558 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z7754 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5329 u26 26) u29 29) u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1752 100),(R Z6004 u99 99),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6784,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3794⟩,⟨⟨(R u1 Z825 1),(R Z5469 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1986 7),Z6190,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7077,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4534⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4941 u14 14) u26 26),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1127 u94 94),Z5732,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6420,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3373,(R Z7532 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z478,(R Z5212 u22 22),Z478,Z478⟩,⟨Z1424,(R (R Z5834 u117 117) u127 127),Z1424,Z1424⟩,⟨(R u57 Z2524 57),Z6600,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3641,Z7788,Z3641,Z3641⟩⟩,⟨⟨Z632,(R (R Z5372 u26 26) u127 127),Z632,Z632⟩,⟨(R u100 Z1857 100),Z6044,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2842,(R (R Z6841 u28 28) u99 99),Z2842,Z2842⟩,Z3854⟩,⟨⟨(R u84 Z891 84),Z5496,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2038,Z6236,Z2038,Z2038⟩,⟨(R u57 Z3022 57),Z7202,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4820 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u116 116),(R Z7273 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5761,Z1224,Z1224⟩,⟨(R u126 Z2393 126),Z6484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,(R Z7615 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z525,(R (R Z5281 u22 22) u117 117),Z525,Z525⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5865 u117 117) u127 127),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2616,(R Z6666 u116 116),Z2616,Z2616⟩,Z3716⟩,⟨⟨(R u71 Z736 71),(R (R Z5402 u26 26) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6118,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2907,Z6893,Z2907,Z2907⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4870,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6338,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3237 u61 61),(R Z7404 u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5024 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1336 u94 94),Z5793,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2448 u127 127),(R Z6526 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3495,(R Z7736 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5311 u22 22) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1732,Z5976,Z1732,Z1732⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6738 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3759⟩,⟨⟨Z797,(R (R Z5426 u29 29) u93 93),Z797,Z797⟩,⟨Z1965,(R Z6162 u116 116),Z1965,Z1965⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4903 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u108 Z2222 108),Z6380,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,(R Z7452 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z436,(R (R Z5055 u14 14) u127 127),Z436,Z436⟩,⟨Z1373,(R Z5815 u127 127),Z1373,Z1373⟩,⟨(R u108 Z2491 108),(R Z6566 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3555,(R (R Z7766 u28 28) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z589,(R (R (R Z5333 u26 26) u29 29) u93 93),Z589,Z589⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R Z6791 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),Z5475,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z6200,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7100 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4566⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u22 22),(R (R Z4946 u14 14) u26 26),(R (R (R Z270 u5 5) u8 8) u22 22),(R (R (R Z270 u5 5) u8 8) u22 22)⟩,⟨(R u71 Z1163 71),Z5741,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨Z3380,Z7538,Z3380,Z3380⟩⟩,⟨⟨Z484,(R (R (R Z5226 u22 22) u29 29) u93 93),Z484,Z484⟩,⟨(R u84 Z1435 84),Z5841,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),Z6618,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7796 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5379 u26 26),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨Z2858,(R (R Z6846 u28 28) u116 116),Z2858,Z2858⟩,Z3861⟩,⟨⟨Z897,(R Z5504 u117 117),Z897,Z897⟩,⟨(R Z2054 u8 8),Z6252,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3032 57),(R Z7217 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4735 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4824 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R (R Z5551 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2099 57),Z6306,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3198 126),(R Z7285 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R Z5779 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2404,(R Z6494 u28 28),Z2404,Z2404⟩,⟨Z3443,Z7624,Z3443,Z3443⟩⟩,⟨⟨Z538,(R Z5290 u22 22),Z538,Z538⟩,⟨(R u1 Z1672 1),(R Z5869 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6682 u116 116),Z2623,Z2623⟩,Z3735⟩,⟨⟨(R u71 Z745 71),(R (R Z5407 u26 26) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1925,Z6128,Z1925,Z1925⟩,⟨Z2914,Z6898,Z2914,Z2914⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R (R Z5569 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2171,Z6348,Z2171,Z2171⟩,⟨(R (R Z3315 u96 96) u127 127),Z7415,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5035 u14 14) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),Z5797,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2452 u127 127),(R Z6536 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,(R Z7742 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z574,(R Z5317 u26 26),Z574,Z574⟩,⟨(R u100 Z1739 100),Z5986,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2671,Z6755,Z2671,Z2671⟩,Z3775⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1972,Z6174,Z1972,Z1972⟩,⟨(R u121 Z2949 121),(R Z7007 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4362⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z4927 u14 14) u22 22),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1103,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6396 u116 116),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3341,Z7463,Z3341,Z3341⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5198 u22 22) u26 26),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1388,Z5820,Z1388,Z1388⟩,⟨(R u108 Z2499 108),(R Z6576 u99 99),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3608,Z7771,Z3608,Z3608⟩⟩,⟨⟨Z593,(R (R (R Z5337 u26 26) u29 29) u93 93),Z593,Z593⟩,⟨Z1779,(R Z6024 u116 116),Z1779,Z1779⟩,⟨(R Z2821 u117 117),(R Z6811 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3824⟩,⟨⟨(R u65 Z856 65),Z5483,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z6212,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4590⟩⟩,⟨⟨⟨Z290,(R (R Z4950 u14 14) u26 26),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5746 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,Z6440,Z2336,Z2336⟩,⟨Z3386,(R Z7589 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z488,(R (R (R Z5230 u22 22) u29 29) u93 93),Z488,Z488⟩,⟨(R u32 Z1560 32),(R (R Z5849 u117 117) u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2576,(R Z6632 u99 99),Z2576,Z2576⟩,⟨Z3663,(R (R Z7830 u99 99) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z5383 u26 26),Z683,Z683⟩,⟨Z1883,Z6068,Z1883,Z1883⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6854 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z3866⟩,⟨⟨(R u84 Z903 84),(R (R Z5534 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z2061 100),Z6264,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3048 121),(R Z7225 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4750 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4790 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R (R Z5539 u29 29) u93 93),Z908,Z908⟩,⟨Z2070,Z6282,Z2070,Z2070⟩,⟨Z3071,(R Z7254 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z295 u69 69),(R Z4957 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1182,(R Z5752 u127 127),Z1182,Z1182⟩,⟨(R u126 Z2377 126),Z6452,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,(R (R Z7595 u28 28) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z497,(R Z5268 u22 22),Z497,Z497⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5856 u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6646 u99 99) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3696⟩,⟨⟨Z696,(R Z5390 u26 26),Z696,Z696⟩,⟨(R Z1897 u5 5),Z6092,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2885,Z6886,Z2885,Z2885⟩,Z3882⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,(R (R Z5557 u29 29) u93 93),Z969,Z969⟩,⟨(R u121 Z2123 121),Z6316,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z7329,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5003 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R (R Z5785 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2423 u15 15),(R Z6506 u99 99),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3469,(R Z7689 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z545,(R Z5301 u22 22),Z545,Z545⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z6706,Z2635,Z2635⟩,Z3752⟩,⟨⟨Z754,(R (R Z5416 u26 26) u127 127),Z754,Z754⟩,⟨Z1953,(R Z6142 u99 99),Z1953,Z1953⟩,⟨(R Z2927 u116 116),Z6941,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R (R Z4258 u26 26) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4891,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5575 u29 29) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2200,Z6360,Z2200,Z2200⟩,⟨Z3321,(R Z7434 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z5048 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5802,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6548 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R (R Z7751 u28 28) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u108 Z579 108),(R Z5322 u26 26),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u100 Z1749 100),Z5996,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6769 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3784⟩,⟨⟨(R u1 Z814 1),(R Z5463 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z7069,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4402 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4934 u14 14) u22 22),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1123 u94 94),Z5722,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6412 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z473,(R (R Z5206 u22 22) u26 26),Z473,Z473⟩,⟨Z1393,(R Z5831 u127 127),Z1393,Z1393⟩,⟨(R u57 Z2515 57),(R Z6594 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R Z7779 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R Z5366 u26 26),(R (R (R Z625 u5 5) u15 15) u29 29),(R (R (R Z625 u5 5) u15 15) u29 29)⟩,⟨(R (R Z1790 u3 3) u36 36),Z6036,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2836,Z6817,Z2836,Z2836⟩,Z3835⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5493 u127 127),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u71 Z2023 71),(R Z6226 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z7195 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4799 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5544 u29 29) u93 93),Z917,Z917⟩,⟨(R u100 Z2075 100),Z6292,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7260,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4962 u14 14) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z5756,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2388 126),(R Z6468 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7604,Z3428,Z3428⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5277 u22 22),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5861 u127 127),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2611,Z6654,Z2611,Z2611⟩,Z3712⟩,⟨⟨(R Z703 u94 94),(R Z5397 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1908,Z6104,Z1908,Z1908⟩,⟨(R (R Z2900 u54 54) u64 64),Z6890,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z3986 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4865,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R (R Z5561 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2136,Z6328,Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z7398,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5018 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1317,Z5790,Z1317,Z1317⟩,⟨Z2431,Z6516,Z2431,Z2431⟩,⟨Z3475,(R Z7733 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z551,(R (R Z5306 u22 22) u127 127),Z551,Z551⟩,⟨Z1729,Z5970,Z1729,Z1729⟩,⟨(R Z2661 u116 116),Z6713,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩,⟨⟨Z785,(R (R Z5423 u29 29) u93 93),Z785,Z785⟩,⟨Z1959,Z6152,Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z6968,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4306 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4897 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1047 u5 5) u22 22) u23 23) u29 29),(R (R Z5579 u29 29) u93 93),(R (R (R (R Z1047 u5 5) u22 22) u23 23) u29 29),(R (R (R (R Z1047 u5 5) u22 22) u23 23) u29 29)⟩,⟨(R Z2212 u44 44),Z6370,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,(R Z7448 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5052 u14 14) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,(R Z5807 u117 117),Z1367,Z1367⟩,⟨(R u108 Z2486 108),(R Z6560 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3546,(R Z7760 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z584,(R (R (R Z5330 u26 26) u29 29) u93 93),Z584,Z584⟩,⟨(R u100 Z1753 100),Z6006,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6786 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3799⟩,⟨⟨(R u1 Z827 1),Z5470,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),Z6192,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z7079,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4546⟩⟩,⟨⟨⟨Z247,(R (R Z4942 u14 14) u26 26),Z247,Z247⟩,⟨(R Z1128 u94 94),(R Z5737 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6422 u99 99),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3375,Z7534,Z3375,Z3375⟩⟩,⟨⟨Z480,(R (R Z5218 u22 22) u117 117),Z480,Z480⟩,⟨(R u84 Z1428 84),(R Z5836 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2535 121),(R Z6602 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7789 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z638,(R Z5375 u26 26),Z638,Z638⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6048,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2849 u23 23),(R Z6842 u28 28),(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z3858⟩,⟨⟨(R u84 Z892 84),(R Z5499 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2044,Z6240,Z2044,Z2044⟩,⟨(R u57 Z3029 57),(R Z7205 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4821 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5548 u29 29) u93 93),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u57 Z2091 57),Z6300,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7275 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),Z5766,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2394 126),(R Z6486 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩,⟨⟨Z531,(R Z5285 u22 22),Z531,Z531⟩,⟨Z1659,Z5866,Z1659,Z1659⟩,⟨Z2617,(R Z6668 u116 116),Z2617,Z2617⟩,Z3719⟩,⟨⟨(R u71 Z739 71),(R Z5403 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6120,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2908,(R Z6894 u99 99),Z2908,Z2908⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R (R Z5566 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6340,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3301 126),Z7406,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z386,(R (R Z5025 u14 14) u117 117),Z386,Z386⟩,⟨(R Z1337 u94 94),Z5794,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2449,(R Z6528 u116 116),Z2449,Z2449⟩,⟨Z3496,(R Z7738 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5312 u22 22) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1734 u36 36),Z5978,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2665 u99 99),Z6745,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3760⟩,⟨⟨Z799,(R (R (R Z5427 u29 29) u93 93) u117 117),Z799,Z799⟩,⟨Z1966,(R Z6164 u116 116),Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R Z6996 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4921 u14 14) u22 22) u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u108 Z2225 108),Z6382,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3335,Z7453,Z3335,Z3335⟩⟩,⟨⟨Z440,(R (R Z5056 u14 14) u127 127),Z440,Z440⟩,⟨Z1375,(R Z5816 u127 127),Z1375,Z1375⟩,⟨(R u108 Z2493 108),(R Z6568 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3572,(R Z7767 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u108 Z590 108),(R (R (R Z5334 u26 26) u29 29) u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1757,Z6018,Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R Z6796 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),Z5476,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z6204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7104,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4570⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22),(R (R Z4947 u14 14) u26 26),(R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22),(R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22)⟩,⟨(R u71 Z1165 71),(R Z5743 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z6430,Z2310,Z2310⟩,⟨Z3382,(R Z7568 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z485,(R (R (R Z5227 u22 22) u29 29) u93 93),Z485,Z485⟩,⟨(R u84 Z1440 84),(R Z5842 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R (R Z7821 u99 99) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5380 u26 26),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1873,Z6060,Z1873,Z1873⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6847 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3862⟩,⟨⟨Z899,(R Z5508 u127 127),Z899,Z899⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6256 u28 28),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u57 Z3034 57),(R Z7220 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4737 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),(R (R Z5552 u29 29) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2115 121),Z6308,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R Z7292 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z5780,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2407,(R Z6496 u28 28),Z2407,Z2407⟩,⟨Z3445,(R Z7630 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z540,(R (R Z5291 u22 22) u127 127),Z540,Z540⟩,⟨(R u65 Z1692 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,(R Z6684 u116 116),Z2626,Z2626⟩,Z3737⟩,⟨⟨(R u71 Z746 71),(R Z5409 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,(R Z6130 u28 28),Z1928,Z1928⟩,⟨Z2920,(R Z6899 u116 116),Z2920,Z2920⟩,(R (R (R Z4066 u14 14) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4882 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5571 u29 29) u93 93) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z2175 108),Z6350,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3317,(R Z7416 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z5036 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5798 u117 117),Z1341,Z1341⟩,⟨(R Z2453 u127 127),(R Z6538 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3503,(R Z7743 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z575,(R Z5318 u26 26),Z575,Z575⟩,⟨(R u100 Z1740 100),Z5988,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2677,(R Z6757 u99 99),Z2677,Z2677⟩,Z3776⟩,⟨⟨(R Z808 u96 96),Z5454,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1973,Z6176,Z1973,Z1973⟩,⟨(R u121 Z2950 121),Z7040,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R (R Z4928 u14 14) u22 22),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨Z1105,Z5708,Z1105,Z1105⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6400,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3351,(R Z7469 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z5200 u22 22) u26 26),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨Z2504,Z6580,Z2504,Z2504⟩,⟨Z3610,Z7773,Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R (R Z5338 u26 26) u29 29) u93 93),Z599,Z599⟩,⟨Z1782,Z6028,Z1782,Z1782⟩,⟨Z2825,Z6812,Z2825,Z2825⟩,Z3826⟩,⟨⟨Z859,Z5486,Z859,Z859⟩,⟨(R u71 Z2012 71),Z6214,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4594⟩⟩,⟨⟨⟨Z291,(R (R (R Z4951 u14 14) u26 26) u127 127),Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z5747 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2342,(R Z6442 u116 116),Z2342,Z2342⟩,⟨Z3388,(R (R Z7590 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z489,(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),Z489,Z489⟩,⟨(R (R (R Z1579 u15 15) u23 23) u29 29),(R Z5851 u127 127),(R (R (R Z1579 u15 15) u23 23) u29 29),(R (R (R Z1579 u15 15) u23 23) u29 29)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6634 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3670,(R Z7831 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z687,(R Z5384 u26 26),Z687,Z687⟩,⟨Z1885,Z6072,Z1885,Z1885⟩,⟨(R Z2876 u127 127),Z6855,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3868⟩,⟨⟨(R u84 Z904 84),(R (R Z5535 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z2062 100),(R Z6266 u99 99),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z3058 121),(R Z7248 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4774 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4793 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R Z5540 u29 29) u93 93),Z909,Z909⟩,⟨Z2072,Z6284,Z2072,Z2072⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7255 u28 28) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4959 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23),Z5753,(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23)⟩,⟨(R u126 Z2380 126),(R Z6456 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R Z7596 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z503,(R Z5271 u22 22),Z503,Z503⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5857 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2607 u116 116),(R (R Z6648 u99 99) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3707⟩,⟨⟨(R Z699 u94 94),(R Z5392 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1898,(R Z6094 u116 116),Z1898,Z1898⟩,⟨Z2888,Z6887,Z2888,Z2888⟩,Z3883⟩⟩,⟨⟨⟨Z35,Z4857,Z35,Z35⟩,⟨(R u84 Z997 84),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2125 121),Z6320,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),(R Z7354 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5007 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5787 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2425 u15 15),(R Z6508 u99 99),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3470,(R (R Z7690 u28 28) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z546,(R (R Z5303 u22 22) u117 117),Z546,Z546⟩,⟨(R Z1706 u99 99),Z5962,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,Z3753⟩,⟨⟨Z758,(R (R Z5420 u29 29) u93 93),Z758,Z758⟩,⟨Z1954,(R Z6144 u99 99),Z1954,Z1954⟩,⟨Z2928,(R Z6949 u28 28),Z2928,Z2928⟩,(R Z4274 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4892,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1023,Z1023⟩,⟨Z2204,(R Z6362 u28 28),Z2204,Z2204⟩,⟨Z3322,(R Z7444 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z5049 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5804,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6550 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3521,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z580,(R (R Z5323 u26 26) u117 117),Z580,Z580⟩,⟨(R u100 Z1750 100),Z5998,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2735,Z6780,Z2735,Z2735⟩,Z3789⟩,⟨⟨(R u1 Z817 1),Z5467,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z6186,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7072 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4937 u14 14) u26 26),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1124 u94 94),Z5723,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6414,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3359,(R Z7522 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z476,(R (R (R Z5207 u22 22) u26 26) u127 127),Z476,Z476⟩,⟨(R u84 Z1422 84),(R Z5832 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2516 57),(R Z6596 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,(R (R Z7780 u99 99) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z626,(R Z5368 u26 26),Z626,Z626⟩,⟨(R Z1791 u3 3),Z6040,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2837,(R Z6839 u28 28),Z2837,Z2837⟩,Z3837⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5494,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2024 u99 99),(R Z6228 u116 116),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3020 57),Z7199,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4816 u29 29) u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z932,(R (R Z5545 u29 29) u93 93),Z932,Z932⟩,⟨Z2080,Z6294,Z2080,Z2080⟩,⟨(R u108 Z3103 108),(R Z7263 u116 116),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4963 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z5758,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,(R Z7612 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5278 u22 22),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u32 Z1614 32),(R Z5862 u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2612 u116 116),Z6656,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3713⟩,⟨⟨(R Z704 u94 94),(R Z5398 u26 26),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1919 u69 69),Z6110,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6891 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2145,Z6330,Z2145,Z2145⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7401 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5022 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z5791,Z1322,Z1322⟩,⟨Z2434,Z6522,Z2434,Z2434⟩,⟨Z3488,(R (R Z7734 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z557,(R (R Z5307 u22 22) u117 117),Z557,Z557⟩,⟨Z1730,Z5972,Z1730,Z1730⟩,⟨(R (R Z2662 u99 99) u116 116),Z6718,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3757⟩,⟨⟨Z788,(R (R Z5424 u29 29) u93 93),Z788,Z788⟩,⟨Z1960,Z6158,Z1960,Z1960⟩,⟨(R u57 Z2940 57),(R Z6992 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4310 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4899 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z5580 u29 29) u93 93) u127 127),(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩,⟨(R Z2213 u44 44),(R Z6374 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3327,(R Z7450 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5810 u127 127),Z1370,Z1370⟩,⟨(R u108 Z2487 108),(R (R Z6562 u28 28) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3547,(R (R Z7761 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5331 u26 26) u29 29) u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u100 Z1754 100),Z6008,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2809 126),Z6788,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3800⟩,⟨⟨(R u65 Z840 65),Z5471,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z6194 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z7080 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4554⟩⟩,⟨⟨⟨(R (R (R (R Z268 u5 5) u8 8) u14 14) u22 22),(R (R Z4943 u14 14) u26 26),(R (R (R (R Z268 u5 5) u8 8) u14 14) u22 22),(R (R (R (R Z268 u5 5) u8 8) u14 14) u22 22)⟩,⟨(R u71 Z1158 71),Z5738,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6424 u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3376,Z7536,Z3376,Z3376⟩⟩,⟨⟨Z482,(R (R (R Z5224 u22 22) u29 29) u93 93),Z482,Z482⟩,⟨(R u84 Z1429 84),(R Z5837 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),(R Z6604 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7794 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5376 u26 26),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6052,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2850 u23 23),(R Z6843 u28 28),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3859⟩,⟨⟨(R u84 Z894 84),(R Z5502 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6244,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u57 Z3030 57),(R Z7208 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5549 u29 29) u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),Z7280,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4971 u14 14) u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u96 96),Z5769,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2401,(R Z6488 u116 116),Z2401,Z2401⟩,⟨Z3439,(R Z7621 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z532,(R Z5286 u22 22),Z532,Z532⟩,⟨(R u1 Z1663 1),(R Z5867 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6672,Z2619,Z2619⟩,Z3722⟩,⟨⟨(R u71 Z740 71),(R Z5405 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6124,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2912,Z6895,Z2912,Z2912⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4875 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R Z5567 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6342 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R Z7409 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R Z5026 u14 14),Z387,Z387⟩,⟨Z1338,(R Z5795 u127 127),Z1338,Z1338⟩,⟨(R Z2450 u127 127),Z6532,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3498,(R (R Z7739 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5313 u26 26) u29 29) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1735 u36 36),Z5980,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2667,Z6751,Z2667,Z2667⟩,Z3762⟩,⟨⟨(R Z805 u96 96),(R (R Z5428 u29 29) u93 93),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1969,Z6168,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4922 u14 14) u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5584 u29 29) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2228,Z6392,Z2228,Z2228⟩,⟨Z3337,Z7456,Z3337,Z3337⟩⟩,⟨⟨Z444,(R (R Z5193 u22 22) u26 26),Z444,Z444⟩,⟨Z1379,Z5817,Z1379,Z1379⟩,⟨(R u108 Z2497 108),Z6572,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3575,(R (R Z7768 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u108 Z591 108),(R (R (R Z5335 u26 26) u29 29) u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3818⟩,⟨⟨(R u65 Z849 65),Z5479,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z6206 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4582⟩⟩,⟨⟨⟨Z287,(R (R (R Z4948 u14 14) u26 26) u117 117),Z287,Z287⟩,⟨(R u71 Z1167 71),Z5744,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6432,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z486,(R (R (R Z5228 u22 22) u29 29) u93 93),Z486,Z486⟩,⟨(R Z1443 u96 96),(R Z5846 u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2556 u117 117),(R Z6622 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,(R Z7822 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z679,(R (R Z5381 u26 26) u127 127),Z679,Z679⟩,⟨Z1874,(R Z6062 u28 28),Z1874,Z1874⟩,⟨(R (R Z2873 u117 117) u127 127),Z6851,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z3863⟩,⟨⟨(R u84 Z901 84),(R (R Z5532 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z2057 100),Z6258,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3046 121),Z7222,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4742 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R (R Z5553 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2117 121),(R Z6310 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),Z7302,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5781,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2412,Z6500,Z2412,Z2412⟩,⟨Z3446,Z7631,Z3446,Z3446⟩⟩,⟨⟨Z541,(R Z5293 u22 22),Z541,Z541⟩,⟨(R u65 Z1694 65),(R Z5872 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z6688,Z2629,Z2629⟩,Z3738⟩,⟨⟨(R u71 Z748 71),(R Z5410 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,(R Z6132 u28 28),Z1931,Z1931⟩,⟨Z2924,Z6900,Z2924,Z2924⟩,(R Z4086 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4887,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5572 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z2177 108),Z6352,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,Z7418,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5041 u14 14) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,Z5799,Z1358,Z1358⟩,⟨Z2454,(R (R Z6542 u28 28) u99 99),Z2454,Z2454⟩,⟨Z3505,(R Z7745 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u108 Z576 108),(R Z5319 u26 26),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u100 Z1741 100),(R Z5990 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6761,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3778⟩,⟨⟨(R Z809 u96 96),Z5455,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4382 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R Z4931 u14 14) u22 22),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1108,Z5712,Z1108,Z1108⟩,⟨(R u108 Z2274 108),Z6404,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3352,Z7474,Z3352,Z3352⟩⟩,⟨⟨Z467,(R (R Z5201 u22 22) u26 26),Z467,Z467⟩,⟨Z1390,(R Z5827 u127 127),Z1390,Z1390⟩,⟨Z2507,Z6584,Z2507,Z2507⟩,⟨Z3613,(R Z7774 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R (R (R Z620 u5 5) u14 14) u15 15) u29 29),(R (R (R (R Z5339 u26 26) u29 29) u93 93) u127 127),(R (R (R (R Z620 u5 5) u14 14) u15 15) u29 29),(R (R (R (R Z620 u5 5) u14 14) u15 15) u29 29)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6030,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2826,Z6813,Z2826,Z2826⟩,Z3829⟩,⟨⟨Z864,(R Z5487 u127 127),Z864,Z864⟩,⟨(R u71 Z2013 71),Z6216,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4602⟩⟩,⟨⟨⟨Z292,(R (R (R Z4952 u14 14) u29 29) u93 93),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5749 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2344,(R Z6444 u116 116),Z2344,Z2344⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z490,(R (R (R Z5232 u22 22) u29 29) u93 93),Z490,Z490⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5852 u127 127),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6636 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3689,(R Z7842 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z689,(R Z5385 u26 26),Z689,Z689⟩,⟨Z1888,(R Z6076 u99 99),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6867 u99 99) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3875⟩,⟨⟨(R u84 Z905 84),(R (R Z5536 u29 29) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z2067 100),(R Z6268 u99 99),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3059 121),(R Z7249 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4784 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4794 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R (R (R Z5541 u29 29) u93 93) u127 127),Z910,Z910⟩,⟨(R u100 Z2073 100),(R Z6286 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7256 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R Z4960 u14 14),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u84 Z1209 84),Z5754,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2382 126),Z6460,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z7597,Z3425,Z3425⟩⟩,⟨⟨Z509,(R (R Z5273 u22 22) u117 117),Z509,Z509⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5858 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2608 u116 116),(R Z6650 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3708⟩,⟨⟨(R Z701 u94 94),(R Z5394 u26 26),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨Z2897,Z6888,Z2897,Z2897⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R (R Z5559 u29 29) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2126 121),(R Z6322 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7357 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5009 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z5788 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2427 u15 15),Z6512,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3471,(R (R Z7695 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z547,(R Z5304 u22 22),Z547,Z547⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨Z2657,(R Z6710 u116 116),Z2657,Z2657⟩,Z3754⟩,⟨⟨(R u32 Z777 32),(R (R Z5421 u29 29) u93 93),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1956,Z6148,Z1956,Z1956⟩,⟨(R Z2929 u116 116),(R Z6961 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4278 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4893 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1044 u5 5) u22 22) u23 23) u29 29),(R (R (R Z5577 u29 29) u93 93) u117 117),(R (R (R (R Z1044 u5 5) u22 22) u23 23) u29 29),(R (R (R (R Z1044 u5 5) u22 22) u23 23) u29 29)⟩,⟨Z2207,(R Z6364 u28 28),Z2207,Z2207⟩,⟨Z3323,(R Z7445 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5050 u14 14) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5805,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2481 108),(R Z6552 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3524,(R (R Z7753 u28 28) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z5326 u26 26) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u100 Z1751 100),(R Z6002 u99 99),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6783 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3793⟩,⟨⟨(R u1 Z823 1),Z5468,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z6188,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z7075 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4418 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u93 93),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1126 u94 94),(R Z5731 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6416,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3372,(R Z7530 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z477,(R (R (R Z5208 u22 22) u29 29) u93 93),Z477,Z477⟩,⟨Z1423,(R Z5833 u117 117),Z1423,Z1423⟩,⟨(R u57 Z2518 57),Z6598,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7784,Z3635,Z3635⟩⟩,⟨⟨Z629,(R Z5370 u26 26),Z629,Z629⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6042,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2839,(R Z6840 u28 28),Z2839,Z2839⟩,Z3840⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5495 u117 117),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z2030,Z6232,Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z7200 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4819 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5546 u29 29) u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),Z6296,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 Z3116 108),Z7269,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),Z5759,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2391 126),Z6476,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3433,(R Z7613 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z522,(R Z5279 u22 22),Z522,Z522⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5864 u117 117),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,Z3715⟩,⟨⟨(R u71 Z733 71),(R Z5401 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6112,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6892,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z3994 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4869,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R (R Z5563 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6332,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7402,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5023 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,(R Z5792 u117 117),Z1328,Z1328⟩,⟨Z2440,Z6524,Z2440,Z2440⟩,⟨Z3489,(R Z7735 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5310 u22 22),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1731,Z5974,Z1731,Z1731⟩,⟨(R (R Z2663 u99 99) u116 116),Z6735,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3758⟩,⟨⟨Z795,(R (R Z5425 u29 29) u93 93),Z795,Z795⟩,⟨Z1963,Z6160,Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4314 u29 29) u93 93)⟩⟩,⟨⟨⟨Z87,Z4901,Z87,Z87⟩,⟨Z1050,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1050,Z1050⟩,⟨(R u108 Z2219 108),(R Z6376 u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,(R (R Z7451 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R Z5054 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5812 u117 117),Z1372,Z1372⟩,⟨Z2489,(R (R Z6564 u28 28) u116 116),Z2489,Z2489⟩,⟨Z3551,(R Z7762 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5332 u26 26) u29 29) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1755,Z6010,Z1755,Z1755⟩,⟨(R u126 Z2812 126),Z6790,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),Z5473,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z6196 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z7097 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4562⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),(R (R Z4945 u14 14) u26 26),(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨(R u71 Z1161 71),Z5740,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2291 108),Z6426,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3378,(R Z7537 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z483,(R (R (R Z5225 u22 22) u29 29) u93 93),Z483,Z483⟩,⟨(R u84 Z1434 84),Z5838,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2542 121),Z6612,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7795,Z3645,Z3645⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z5377 u26 26),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),Z6056,(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨Z2857,(R Z6845 u28 28),Z2857,Z2857⟩,Z3860⟩,⟨⟨Z895,(R Z5503 u117 117),Z895,Z895⟩,⟨(R (R Z2053 u8 8) u36 36),Z6248,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u57 Z3031 57),(R Z7213 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4823 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u57 Z2097 57),Z6304,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3197 126),Z7284,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5773 u127 127),Z1235,Z1235⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,⟨Z3441,Z7622,Z3441,Z3441⟩⟩,⟨⟨Z535,(R Z5287 u22 22),Z535,Z535⟩,⟨(R u1 Z1666 1),(R Z5868 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6680,Z2620,Z2620⟩,Z3733⟩,⟨⟨(R u71 Z742 71),(R Z5406 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,Z6126,Z1924,Z1924⟩,⟨Z2913,Z6896,Z2913,Z2913⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z2166 108),(R Z6344 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3304 126),(R Z7413 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5028 u14 14) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z5796,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6534 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3500,(R Z7740 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z573,(R Z5316 u26 26),Z573,Z573⟩,⟨(R Z1736 u36 36),Z5984,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,Z3763⟩,⟨⟨Z806,(R (R Z5429 u29 29) u93 93),Z806,Z806⟩,⟨Z1971,Z6172,Z1971,Z1971⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7006,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4350⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),Z141,Z141⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z5585 u29 29) u93 93) u127 127),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R Z2241 u99 99),(R Z6394 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3339,(R Z7459 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u93 93),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨(R u108 Z2498 108),(R Z6574 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3579,(R Z7769 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u108 Z592 108),(R (R (R (R Z5336 u26 26) u29 29) u93 93) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1763,(R Z6022 u116 116),Z1763,Z1763⟩,⟨(R u126 Z2818 126),Z6810,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5480 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z6208 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z7132 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z4949 u14 14) u26 26),Z288,Z288⟩,⟨(R u71 Z1169 71),Z5745,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2323,Z6438,Z2323,Z2323⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z487,(R (R (R Z5229 u22 22) u29 29) u93 93),Z487,Z487⟩,⟨Z1553,(R Z5848 u117 117),Z1553,Z1553⟩,⟨Z2560,Z6628,Z2560,Z2560⟩,⟨Z3661,(R Z7824 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z680,(R Z5382 u26 26),Z680,Z680⟩,⟨Z1879,(R Z6064 u28 28),Z1879,Z1879⟩,⟨(R Z2874 u117 117),Z6853,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3864⟩,⟨⟨(R u84 Z902 84),(R (R Z5533 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2059,Z6260,Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z7224,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4745 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2119 121),(R Z6312 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5782 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2413,Z6502,Z2413,Z2413⟩,⟨Z3447,Z7659,Z3447,Z3447⟩⟩,⟨⟨Z543,(R (R Z5297 u22 22) u127 127),Z543,Z543⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6702 u116 116),Z2632,Z2632⟩,Z3739⟩,⟨⟨(R u71 Z749 71),(R (R Z5411 u26 26) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R Z2925 u116 116),(R Z6907 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4888 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z5042 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,Z5800,Z1361,Z1361⟩,⟨Z2463,(R (R Z6544 u28 28) u99 99),Z2463,Z2463⟩,⟨Z3506,(R Z7747 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z577,(R Z5320 u26 26),Z577,Z577⟩,⟨Z1744,(R Z5992 u28 28),Z1744,Z1744⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6762 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3780⟩,⟨⟨(R Z810 u96 96),Z5459,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1975,Z6180,Z1975,Z1975⟩,⟨(R u121 Z2952 121),(R Z7046 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4386 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z4932 u14 14) u22 22),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1114,Z5717,Z1114,Z1114⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6408,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z469,(R (R Z5203 u22 22) u26 26),Z469,Z469⟩,⟨Z1391,(R Z5828 u117 117),Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6590,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7775,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z5363 u26 26),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6032,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2827,Z6815,Z2827,Z2827⟩,Z3830⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5488,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2018 71),Z6222,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7189,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4610⟩⟩,⟨⟨⟨Z293,(R Z4955 u14 14),Z293,Z293⟩,⟨(R u71 Z1175 71),Z5750,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2345,Z6446,Z2345,Z2345⟩,⟨Z3413,(R Z7592 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z492,(R (R (R Z5233 u22 22) u29 29) u93 93),Z492,Z492⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5853 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2584 u58 58),(R Z6642 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3690,(R Z7846 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z691,(R Z5387 u26 26),Z691,Z691⟩,⟨(R Z1893 u5 5),Z6080,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2878,Z6884,Z2878,Z2878⟩,Z3880⟩,⟨⟨(R u84 Z906 84),(R (R Z5537 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z2068 100),Z6272,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3060 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4785 u26 26) u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33441 ok33441)
