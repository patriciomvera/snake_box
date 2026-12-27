import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116991672695062580) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 105565196337204) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772246211) (lf 666609718516678668) (lf 15772246211) (lf 15772246211)) (node (lf 132506990739664) (lf 891794094777614356) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1155211) (lf 1117015862219309152) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 8633995060882726027318) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353741) (lf 909818392448942118) (lf 132506252353741) (lf 132506252353741)) (node (lf 3416479) (lf 972891874627551254) (lf 3416479) (lf 3416479))) (node (node (lf 10403094675) (lf 918820092736274460) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1053958873923010644) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 8781280757807751200776) (lf 8120901717) (lf 8120901717)) (node (lf 3178809) (lf 7305793449980110340134) (lf 3178809) (lf 3178809))) (node (node (lf 88521223397517) (lf 117659019165736) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 128657088397396) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7674728314962298044424) (lf 15772442787) (lf 15772442787)) (node (lf 3441003) (lf 7969930296323065118788) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 136348502523962) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 1116998272784728116) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323589) (lf 134705744805900) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 7969876226739257507860) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 16644137080) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 12214648886) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761491) (lf 134706147213360) (lf 1761491) (lf 1761491)) (node (lf 3260687) (lf 127553683980314) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 9150638988642703196188) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161190) (lf 136352327729252) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14966939803) (lf 972852292208476168) (lf 14966939803) (lf 14966939803)) (node (lf 3211591) (lf 8191291208715307974694) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 819749694074175532) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 131955757547606) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880488) (lf 8781587002582412951560) (lf 136355549880488) (lf 136355549880488)) (node (lf 3449251) (lf 1071984268219891786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 1572999) (lf 2483134469) (lf 2483134469)) (node (lf 819750800968704134) (lf 117659824472116) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7449747535) (lf 134703328296982) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 936839987327189014) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 810733698726395932) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1117004865827602490) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 1103492972668338246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522847) (lf 7231871364596804927524) (lf 3522847) (lf 3522847))) (node (node (lf 10256777031044682629126) (lf 864791195287994408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 94905178124558541550665770) (lf 117661435084876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1044925282630533128) (lf 1826911) (lf 1826911)) (node (lf 3539277) (lf 1044946175633473578) (lf 3539277) (lf 3539277))) (node (node (lf 10805829789) (lf 1053947877464555564) (lf 10805829789) (lf 10805829789)) (node (lf 118211393151171) (lf 16643981412) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071985919098699946) (lf 7305577262904345001996) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116978478823964700))) (node (node (node (lf 73735) (lf 1117009264881107028) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 1008906378532044854) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845519) (lf 134701180649508) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 127556100014102) (lf 1007723) (lf 1007723))) (node (node (lf 3288473609) (lf 105563585724444) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 835642) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 1103503968992739416) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162411) (lf 1044949473765752868) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 105564391391272) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144030826654) (lf 963886875201421396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025113761) (lf 7969759126551875895304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 127557308121136) (lf 3408225) (lf 3408225))) (node (node (lf 6644129827) (lf 1116987273641754668) (lf 6644129827) (lf 6644129827)) (node (lf 1477229061658427460) (lf 1103469878763061256) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1080995317913600174) (lf 7674593209172499939340) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1116985074618007563)))) (node (node (node (node (lf 155659) (lf 12080021515) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 98962757861428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1103469879031496716) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 136347495727111) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 9150539923744552026166) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670284) (lf 1103512761730449446) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178761) (lf 1071975465952673814) (lf 3178761) (lf 3178761))) (node (node (lf 945853788618653843) (lf 9150539909450900865052) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 134152566636692) (lf 1008923977160851542) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 666607514862911496) (lf 14564384981) (lf 14564384981)) (node (lf 3309881) (lf 8191237165519779430438) (lf 3309881) (lf 3309881))) (node (node (lf 121506572181645) (lf 123156577386536) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 1008923970986836054) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245797105700) (lf 8781532959386884407304) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408241) (lf 8781623064364780814404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 1138746) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 8855355988668131672116) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 738671711003901972) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 1044949472692011028) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 756690506016423964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129753983303820) (lf 112163071557690) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728659) (lf 1103500668712976446) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 7453376403172240179226) (lf 3227925) (lf 3227925))) (node (node (lf 12147990677) (lf 136349911810076) (lf 12147990677) (lf 12147990677)) (node (lf 3691421737) (lf 1572966) (lf 3691421737) (lf 3691421737)) (node (lf 120960373571738) (lf 6272586614173472079880) (lf 120960373571738) (lf 120960373571738)) (node (lf 3342663) (lf 909820588183650346) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 954857684640153644) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 15033204832) (lf 112163408068740) (lf 112163408068740)) (node (lf 13355992209000575549514) (lf 1044957168468213768) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3219847) (lf 1071984269159415896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 963882479503720524) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 123157382692916) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 134704670638102) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 93461709930518) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 8264952078723155656732) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1053958868151468090) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 1103503967784779846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277089) (lf 7453250307880231714852) (lf 3277089) (lf 3277089))) (node (node (lf 10805747849) (lf 9150404808059149271080) (lf 10805747849) (lf 10805747849)) (node (lf 4094124077) (lf 112157031956556) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 7305658325498614562824) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375445) (lf 909831583300042800) (lf 3375445) (lf 3375445))) (node (node (lf 12953329821) (lf 9150503889449974857772) (lf 12953329821) (lf 12953329821)) (node (lf 117661570228358) (lf 16643981414) (lf 117661570228358) (lf 117661570228358)) (node (lf 16175177933) (lf 8191020978444014092300) (lf 16175177933) (lf 16175177933)) (lf 819747500218302504))) (node (node (node (lf 1122439) (lf 1008923973604081750) (lf 1122439) (lf 1122439)) (node (lf 127554691580040) (lf 918839889314283574) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965263) (lf 1103496268921569316) (lf 7583965263) (lf 7583965263)) (node (lf 2007261) (lf 972885277557686294) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 1053928081825677340) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 16107044922) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 134705745477726) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3309867) (lf 882796790993518630) (lf 3309867) (lf 3309867))) (node (node (lf 10671595675) (lf 7822338313941447966760) (lf 10671595675) (lf 10671595675)) (node (lf 864796144030826654) (lf 1008922871475208276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764448) (lf 936823494652854280) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 11543560236) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 134699301601288) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1974385) (lf 7969759128750899150860) (lf 1974385) (lf 1974385)) (lf 94567328596012)))) (node (node (node (node (lf 548883) (lf 954863185621057590) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 12080070708) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920055308) (lf 134699570036748) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 7453232284685629177876) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 1106020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 117659958689846) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 134703328297008) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122323) (lf 117658213859356) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309031) (lf 1080981571198910550) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 693629111150755848) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522875) (lf 8191246172719034187814) (lf 3522875) (lf 3522875))) (node (node (lf 990878240020267148) (lf 128654135607336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 8191246156226359771144) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359091) (lf 1044949476047454278) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 117660630179926) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 8265096207105371308084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707800064226900869260) (lf 1103496267847827476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 909811792090447894) (lf 958565) (lf 958565))) (node (node (lf 385055) (lf 774704901707366428) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 12885721146) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1103492972534120516) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 7969903251635556663322) (lf 3277079) (lf 3277079))) (node (node (lf 14295670933) (lf 9150359772062875484200) (lf 14295670933) (lf 14295670933)) (node (lf 171527438237736) (lf 16107700336) (lf 171527438237736) (lf 171527438237736)) (node (lf 1810637) (lf 7674539163777948139528) (lf 1810637) (lf 1810637)) (node (lf 3490121) (lf 7305793452179133595690) (lf 3490121) (lf 3490121))) (node (node (lf 14966595743) (lf 1116987273641410604) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 130307900334283) (lf 5682263784414951669772) (lf 130307900334283) (lf 130307900334283)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 963886877550231636) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 1116991671688282164) (lf 2751782921) (lf 2751782921)) (node (lf 14027448519) (lf 1103472079396962336) (lf 14027448519) (lf 14027448519)) (node (lf 136356019486902) (lf 114354578391062) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1695903) (lf 9150395794262824747036) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 1008923970718318650) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1103496271471706186) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309861) (lf 127554355068964) (lf 3309861) (lf 3309861))) (node (node (lf 10738630792) (lf 92365688094760) (lf 10738630792) (lf 10738630792)) (node (lf 4094009373) (lf 1117004865827815500) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 8191102041038283653128) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 972885277557686320) (lf 3490133) (lf 3490133))) (node (node (lf 12953329809) (lf 954857685848326188) (lf 12953329809) (lf 12953329809)) (node (lf 4765294601) (lf 134700107522068) (lf 4765294601) (lf 4765294601)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999)) (lf 954855489308098600))) (node (node (node (lf 9740061023700435124228) (lf 1117010364392734806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 105565330898998) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 127554355683364) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 936857579513495574) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 918839887569453084) (lf 10805715081) (lf 10805715081)) (node (lf 819754100241744018) (lf 112163071754316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287348821) (lf 5460866824533992112136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211569) (lf 972868784883105830) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 9150503887250951602216) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567392) (lf 1080980466318475348) (lf 12953567392) (lf 12953567392)) (node (lf 1859683) (lf 1071931485487235080) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 8191246185913173721150) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 13893214411) (lf 1103490769484300296) (lf 13893214411) (lf 13893214411)) (node (lf 202317723467824) (lf 7969876222341210996748) (lf 202317723467824) (lf 202317723467824)) (lf 105565196288007)))) (node (node (node (node (lf 1138821) (lf 1080963975187660854) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 1008911881727639604) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 1103496267310956556) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 909808493555744788) (lf 2007267) (lf 2007267))) (node (node (lf 95118293049477) (lf 1106022) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1080963973644058678) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 134704670638128) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 7453250302382673575962) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 1116978477548732444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 123158188048480) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 882780298318888968) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309887) (lf 8191264187117543702566) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 7822230229749414133804) (lf 2214846487) (lf 2214846487)) (node (lf 6778626117) (lf 1117010363385954390) (lf 6778626117) (lf 6778626117)) (node (lf 16644964585) (lf 7969903241739952013320) (lf 16644964585) (lf 16644964585)) (node (lf 3252619) (lf 1044957172628963398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 12886007910) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 9150539922645040398388) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 134701180551190) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 909817289648668694) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 774704904660156444) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1572922) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 972885279906660420) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293467) (lf 7453250305681208459296) (lf 3293467) (lf 3293467))) (node (node (lf 7822230220957683957892) (lf 8264952085320225423400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171531867422760) (lf 8855392030659290234956) (lf 171531867422760) (lf 171531867422760)) (node (lf 15101304989) (lf 7231862342004387381256) (lf 15101304989) (lf 15101304989)) (node (lf 3342667) (lf 7969885246033140170794) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 963875884916981804) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 835684) (lf 6912925767) (lf 6912925767)) (node (lf 1071986469458690250) (lf 6272559594774731063308) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 116557293060180) (lf 11074183301) (lf 11074183301)) (node (lf 3288670217) (lf 131953475846196) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 1103500666699710496) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437736) (lf 891817184522125334) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1140957193) (lf 7896026204447548293148) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 15033172026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 1103503968455868496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260711) (lf 7674737337554715590692) (lf 3260711) (lf 3260711))) (node (node (lf 14496825480) (lf 954868685393788968) (lf 14496825480) (lf 14496825480)) (node (lf 1432179320012849182) (lf 9150666036628746534988) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1585320401457315872) (lf 7231889363602151653384) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473751) (lf 936859778536783920) (lf 3473751) (lf 3473751))) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 5973352517) (lf 1103463281693196296) (lf 5973352517) (lf 5973352517)) (node (lf 132507192090831) (lf 7231862344203410636812) (lf 132507192090831) (lf 132507192090831)) (lf 92368037265448))) (node (node (node (lf 106507) (lf 123154362826848) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 12886392886) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298487312) (lf 1103489671985922086) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293443) (lf 936859778536783894) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 105563586068508) (lf 1204243) (lf 1204243)) (node (lf 4094074917) (lf 963886881375436884) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769431) (lf 7231754255613330292744) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391797) (lf 7453340380972290916390) (lf 3391797) (lf 3391797))) (node (node (lf 10478020867438799962132) (lf 954855486690852904) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4765294659) (lf 1080980466318491732) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 7674701293364533772296) (lf 6778806307) (lf 6778806307)) (node (lf 3408231) (lf 7969885260326791331908) (lf 3408231) (lf 3408231))) (node (node (lf 55528357404707) (lf 8264961099116549947444) (lf 55528357404707) (lf 55528357404707)) (node (lf 15772262603) (lf 1103500665089097736) (lf 15772262603) (lf 15772262603)) (node (lf 1085498367919587536) (lf 1044949472155140108) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 954862086109429812))))) (node (node (node (node (node (lf 155653) (lf 1116991672963498036) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 954862082686664756) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 1103463281961631756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974965) (lf 909808493555531796) (lf 974965) (lf 974965))) (node (node (lf 1269899) (lf 15033491552) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8855355989767643299894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085556881) (lf 1103496269055787046) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 999913472794427414) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751396) (lf 1080980471687282772) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120967257) (lf 666607513118081032) (lf 8120967257) (lf 8120967257)) (node (lf 3211577) (lf 7453367402570055188518) (lf 3211577) (lf 3211577))) (node (node (lf 86322065875085) (lf 1008898682353614888) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 9150666041026793046100) (lf 15235326147) (lf 15235326147)) (node (lf 128658095751330) (lf 7969876220142187741192) (lf 128658095751330) (lf 128658095751330)) (node (lf 3457387) (lf 8191291225207982391364) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 136348770959418) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 12886376500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 134700106694676) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 6346436651858344083484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 128655075131446) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1103489673596534846) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 7453340374375221149722) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626131) (lf 128653330300956) (lf 99516339626131) (lf 99516339626131)) (node (lf 135252682399922) (lf 1572964) (lf 135252682399922) (lf 135252682399922)) (node (lf 122060556353738) (lf 999873890375352328) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227975) (lf 1044949473899970598) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 7896026213243641315372) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 136353804124246) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549880488) (lf 8191327221019652587528) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473785) (lf 1044953874765119568) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 1572875) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008905279289163828) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 134703462531094) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 972868784883023894) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 864790094971043868) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 13690830906) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1103496271203270726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044238822162438) (lf 7822239234749645635624) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550665754) (lf 1008918473428697164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 6272640657369000624136) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211601) (lf 8781559999676346351658) (lf 3211601) (lf 3211601))) (node (node (lf 12953329823) (lf 1080969475228827692) (lf 12953329823) (lf 12953329823)) (node (lf 963883583311200390) (lf 1117021358502264934) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 7453151215494289850380) (lf 16175177963) (lf 16175177963)) (lf 10470088732))) (node (node (node (lf 188423) (lf 1117009265149542484) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 100062269489206) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 1103489671851704356) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 891820483057057814) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 954848888547131420) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1117021358502264890) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 134705745428568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195179) (lf 1044953871812329508) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1053947877196120104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 8634040113371674230868) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709890896033) (lf 882780298319101960) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440993) (lf 999917870841004080) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 11543543852) (lf 11208532131) (lf 11208532131)) (node (lf 1477229060987322376) (lf 1103472077786349576) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1080995317913600174) (lf 7231889365801174908940) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 11274616843)))) (node (node (node (node (lf 286731) (lf 12080734260) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 98962892079156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 1103472078054785036) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 7231844334202947633172) (lf 1007715) (lf 1007715))) (node (node (lf 42334217805837) (lf 136348502524004) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 134701583302698) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211529) (lf 130857453862934) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 117660629893206) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 7231790284410349322248) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359035) (lf 7453376409769309945894) (lf 3359035) (lf 3359035))) (node (node (lf 720662262378037388) (lf 1116985074618499112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 1008923971121053782) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 7453376393276635529224) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3441009) (lf 7674755370644922777670) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 112163072073804) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 9150503893848021368884) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 134700106907668) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 1071984264596013076) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 253969) (lf 756690506150641692) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 116561118134330) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 134705745215550) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 7674737332057157451802) (lf 3162391) (lf 3162391))) (node (node (lf 14295474325) (lf 864785697729773608) (lf 14295474325) (lf 14295474325)) (node (lf 8120623157) (lf 1117021363334217834) (lf 8120623157) (lf 8120623157)) (node (lf 122059885199514) (lf 693629112627183624) (lf 122059885199514) (lf 122059885199514)) (node (lf 3408201) (lf 972870983906361386) (lf 3408201) (lf 3408201))) (node (node (lf 86441664369572614550798358) (lf 1008900880973905964) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561454579844) (lf 1117015860944093280) (lf 116561454579844) (lf 116561454579844)) (node (lf 13355992209000575549482) (lf 8781650052977196253192) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 112159246549068) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1116991671688265780) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 16443572246) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 909820588183601174) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433735) (lf 810733701544968220) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1080980466318344250) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 134705745281094) (lf 1761367) (lf 1761367)) (node (lf 3293473) (lf 7969759141945038684196) (lf 3293473) (lf 3293473))) (node (node (lf 14563942549) (lf 100066832859176) (lf 14563942549) (lf 14563942549)) (node (lf 4094124061) (lf 1080976068271964236) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 7453232278088559411208) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391829) (lf 127556100014128) (lf 3391829) (lf 3391829))) (node (node (lf 15100813469) (lf 112161729380396) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 131957099724906) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177901) (lf 1044916486805815308) (lf 16175177901) (lf 16175177901)) (lf 92368036905000))) (node (node (node (lf 1368199) (lf 117656804687958) (lf 1368199) (lf 1368199)) (node (lf 127554691563656) (lf 954868686333313078) (lf 127554691563656) (lf 127554691563656)) (node (lf 62128917192783) (lf 1103500666968145956) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941725) (lf 999906875724562454) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 1080949679992553500) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 16643981370) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101254) (lf 1103512765488545886) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3457325) (lf 891803990382477350) (lf 3457325) (lf 3457325))) (node (node (lf 10537361555) (lf 8265060171711282511912) (lf 10537361555) (lf 10537361555)) (node (lf 105015575691422) (lf 8634085149367948017748) (lf 105015575691422) (lf 105015575691422)) (node (lf 1013431976714698912) (lf 972852292208689160) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375461) (lf 7969876249829001691198) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 9150638997438796218412) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1103486371437723656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 936825693676109836) (lf 62129856716849) (lf 62129856716849)) (lf 105564660129836)))) (node (node (node (node (lf 548899) (lf 963870384875814966) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 918839889180065844) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 1103489670241091596) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7969741118750436147220) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 1138788) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898341) (lf 1008906378800791606) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 134703462531120) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 747682203760377882) (lf 3178765) (lf 3178765))) (node (node (lf 46731190509573) (lf 9150593952646429409308) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309015) (lf 1117010368217940054) (lf 4228309015) (lf 4228309015)) (node (lf 15101272277) (lf 747672307484508168) (lf 15101272277) (lf 15101272277)) (node (lf 3162431) (lf 1044943976341749798) (lf 3162431) (lf 3162431))) (node (node (lf 990879889489035404) (lf 131952670539816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778560579) (lf 1117010363385938006) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219110) (lf 1044943974328483848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391859) (lf 8191327255104513048646) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 117660630212694) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 954862083760619572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 1103500665894404116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 909815090625380374) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 864785696924467228) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 128655746220090) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 1103496271069052996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293463) (lf 8191264180520473935898) (lf 3293463) (lf 3293463))) (node (node (lf 99516339626117) (lf 94569274638376) (lf 99516339626117) (lf 99516339626117)) (node (lf 171531867439156) (lf 16644571256) (lf 171531867439156) (lf 171531867439156)) (node (lf 1810589) (lf 8781343808202534502408) (lf 1810589) (lf 1810589)) (node (lf 3162443) (lf 7674728333653995716650) (lf 3162443) (lf 3162443))) (node (node (lf 12819095707) (lf 11543199788) (lf 12819095707) (lf 12819095707)) (node (lf 5839052867) (lf 131956428636256) (lf 5839052867) (lf 5839052867)) (node (lf 131407411962027) (lf 5903624713299868942348) (lf 131407411962027) (lf 131407411962027)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 963886877818667092) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 12080431156) (lf 3288670245) (lf 3288670245)) (node (lf 14966989007) (lf 1103489671583268896) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 118753161773078) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 98966515908636) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 14362001466) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 134705745313866) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 7305793448880598712356) (lf 3162407) (lf 3162407))) (node (node (lf 118757994430600) (lf 1080956277062320168) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564735) (lf 13691043916) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1044926382142177288) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 909835981346619440) (lf 3539285) (lf 3539285))) (node (node (lf 15100813457) (lf 9150539918246993887276) (lf 15100813457) (lf 15100813457)) (node (lf 5973352519) (lf 134701181263908) (lf 5973352519) (lf 5973352519)) (node (lf 62129856929895) (lf 7231817308207136849932) (lf 62129856929895) (lf 62129856929895)) (lf 963862688294420520))) (node (node (node (lf 11342520453) (lf 1117010364661170262) (lf 11342520453) (lf 11342520453)) (node (lf 58827831894059) (lf 105565330915382) (lf 58827831894059) (lf 58827831894059)) (node (lf 7584096337) (lf 1103512761596231716) (lf 7584096337) (lf 7584096337)) (node (lf 3195139) (lf 972886377069330454) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 954868684588482588) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 112163071770700) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 630578716099051528) (lf 5973401685) (lf 5973401685)) (node (lf 3244337) (lf 999890383049981990) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 112161460944936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567392) (lf 1117009263874310228) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 7231979435594699227144) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 8191327250706466537534) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 819754092120686644) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 891787501265010696) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192107241) (lf 7969885229540465754124) (lf 132507192107241) (lf 132507192107241)) (lf 105565196967988)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 105565196681268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 1103500665357533196) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1071938082557001748) (lf 2007251) (lf 2007251))) (node (node (lf 112710479093893) (lf 835595) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316686594672508964) (lf 1116992771199893558) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1745107) (lf 134705073340464) (lf 1745107) (lf 1745107)) (node (lf 3162383) (lf 891797393312710682) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645553156100) (lf 10469802012) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105015642841255) (lf 1117015865776078944) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967087307) (lf 891787497707847688) (lf 14967087307) (lf 14967087307)) (node (lf 3350935) (lf 1044946175365038118) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 810742497637990444) (lf 4228128799) (lf 4228128799)) (node (lf 6778691653) (lf 14362132566) (lf 6778691653) (lf 6778691653)) (node (lf 136355549880488) (lf 7969930263337716285448) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375481) (lf 1071984267951456326) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 136352327852152) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 116560312827956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465227) (lf 134701314785302) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 882796790993436694) (lf 2007221) (lf 2007221))) (node (node (lf 1187975) (lf 8633850931400998748188) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 954875276826345530) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 1103503967650562116) (lf 121510599237829) (lf 121510599237829)) (node (lf 3375389) (lf 909815090625511456) (lf 3375389) (lf 3375389))) (node (node (lf 47832446984211) (lf 810740298614734888) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638710399019) (lf 9150539935839179931724) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832804045) (lf 7305649318299359805448) (lf 14832804045) (lf 14832804045)) (node (lf 3440973) (lf 8781541985277836836906) (lf 3440973) (lf 3440973))) (node (node (lf 53328528793629) (lf 1008911881190768684) (lf 53328528793629) (lf 53328528793629)) (node (lf 47834057990211) (lf 1117021358502264932) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071986469458690218) (lf 666609713886167052) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 756690508365234204))) (node (node (node (lf 13221666949) (lf 116557293076564) (lf 13221666949) (lf 13221666949)) (node (lf 10920688686960707141640) (lf 136351522422836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 16040714443) (lf 134705744969760) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437720) (lf 909831583300042774) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288473613) (lf 819740900799725596) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 136347495727162) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 134705745363024) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309863) (lf 7969885242734605287460) (lf 3309863) (lf 3309863))) (node (node (lf 118757994430600) (lf 963875884648546344) (lf 118757994430600) (lf 118757994430600)) (node (lf 1432179319744348190) (lf 131955086458956) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401054597152) (lf 7305676339897124077576) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490135) (lf 127556905418800) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 1008900881376870444) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 666607519896076296) (lf 5436383241) (lf 5436383241)) (node (lf 132507192090799) (lf 7969732107153134878732) (lf 132507192090799) (lf 132507192090799)) (lf 1053934681110429736))) (node (node (node (lf 221195) (lf 123154362843232) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 7822338321638029361206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 1103490771497566246) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 972888576092618774) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 105563586084892) (lf 1543675923) (lf 1543675923)) (node (lf 4094074901) (lf 1008922877649223764) (lf 4094074901) (lf 4094074901)) (node (lf 8120901719) (lf 7453115184498247565320) (lf 8120901719) (lf 8120901719)) (node (lf 3424565) (lf 7969849215037097885734) (lf 3424565) (lf 3424565))) (node (node (lf 10478020865789331144716) (lf 9150539916047970631720) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033746499) (lf 1117009263874326612) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7969849198544423469064) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 1044943978355015748) (lf 3457383) (lf 3457383))) (node (node (lf 55528894275619) (lf 819754094939258932) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893198019) (lf 1103503963624030216) (lf 13893198019) (lf 13893198019)) (node (lf 132507124990184) (lf 1044953870201716748) (lf 132507124990184) (lf 132507124990184)) (lf 963869285364187188))))) (node (node (node (node (node (lf 286725) (lf 12080021511) (lf 286725) (lf 286725)) (node (lf 55528357404677) (lf 963869282075623476) (lf 55528357404677) (lf 55528357404677)) (node (lf 1679437) (lf 666609718919331852) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 972858889278242836) (lf 1007735) (lf 1007735))) (node (node (lf 1400971) (lf 9060532324) (lf 1400971) (lf 1400971)) (node (lf 1053937981860438154) (lf 112162400469046) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 132505178579089) (lf 1103500667102363686) (lf 132505178579089) (lf 132505178579089)) (node (lf 3514795) (lf 1071971067906097174) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751380) (lf 1117009268706312276) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509781) (lf 6051198663690790535176) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227961) (lf 7674728331454972461094) (lf 3227961) (lf 3227961))) (node (node (lf 88521223348365) (lf 8855446054063609479208) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 131955623329876) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 8191237149027105013768) (lf 55531981545509) (lf 55531981545509)) (node (lf 3285391) (lf 1044949475913236548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 1105978) (lf 1597575) (lf 1597575)) (node (lf 810742502202318980) (lf 7822338320538517733428) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301325) (lf 1103469879568367636) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 756690503197851676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119165653132) (lf 131953610063926) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 1103490773108179006) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 7453367395972985421850) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283283) (lf 9150666010240467468316) (lf 117110136283283) (lf 117110136283283)) (node (lf 135252212596902) (lf 128655746220134) (lf 135252212596902) (lf 135252212596902)) (node (lf 122060556353690) (lf 1071931485487022088) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260743) (lf 1044953871946547238) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 100067101294636) (lf 4228112407) (lf 4228112407)) (node (lf 116561924366530) (lf 1053965465221365856) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925227) (lf 1044953869933281288) (lf 1925227) (lf 1925227)) (node (lf 3506553) (lf 8781650092559614853200) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 1573003) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1008905279423381556) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 134703730999318) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 999890383049900054) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 7822230220953321111580) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1008922871206674490) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1103500669249847366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211553) (lf 7453232293481722200100) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044239291965446) (lf 8264961092519480180776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 94905178115550791936065562) (lf 9150593979034708475980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321431) (lf 747672308155727880) (lf 15101321431) (lf 15101321431)) (node (lf 3244369) (lf 1044949474168406058) (lf 3244369) (lf 3244369))) (node (node (lf 15100813471) (lf 1116998272247857196) (lf 15100813471) (lf 15100813471)) (node (lf 113263053914246) (lf 15704342630) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906726093) (lf 7674512144379207122956) (lf 15906726093) (lf 15906726093)) (lf 774711504212951080))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 92919873962120) (lf 1116992771199549494) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843434573) (lf 1103490771363348516) (lf 62127843434573) (lf 62127843434573)) (node (lf 208915397509180) (lf 909834881834975254) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 3288604689) (lf 1008892084880883740) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 15704342586) (lf 3691405331) (lf 3691405331)) (node (lf 999917878962176198) (lf 127557845344344) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244331) (lf 1071984265669754916) (lf 3244331) (lf 3244331))) (node (node (lf 10404098780955983101962) (lf 1116998271979421736) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105565935550622) (lf 9150548947436481200212) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709622460577) (lf 891787497708060680) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473761) (lf 127557845057584) (lf 3473761) (lf 3473761))) (node (node (lf 11476967587) (lf 1053936877919060012) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061658411016) (lf 1103473177297993736) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131957436039342) (lf 7453250294686092181516) (lf 131957436039342) (lf 131957436039342)) (lf 11275427880)))) (node (node (node (node (lf 548875) (lf 100064618299446) (lf 548875) (lf 548875)) (node (lf 95119098552483) (lf 1080962874132086836) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 738667312957390860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 738671705970737172) (lf 1007699) (lf 1007699))) (node (node (lf 80999653353768227677749252) (lf 136347495727115) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8265105215404137693238) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 1103496269324222506) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227913) (lf 7231844337501482516506) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 8265105201110486532124) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405351) (lf 117660629909590) (lf 3691405351) (lf 3691405351)) (node (lf 15101272279) (lf 7305577260705321746440) (lf 15101272279) (lf 15101272279)) (node (lf 3391803) (lf 7674737338654227218470) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084564) (lf 11275108392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 8634085150467459645526) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245796859940) (lf 7674737322161552801800) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3457393) (lf 7969930297422576746566) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 116561118552148) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 112162266251316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 1103489670777962516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 747682203089190934) (lf 2007157) (lf 2007157))) (node (node (lf 385041) (lf 9150341751067296202780) (lf 385041) (lf 385041)) (node (lf 129753983254668) (lf 117660629778490) (lf 129753983254668) (lf 129753983254668)) (node (lf 48933972369477) (lf 1103490773510832196) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211543) (lf 7969885237237047148570) (lf 3211543) (lf 3211543))) (node (node (lf 12147925125) (lf 7822194198753371848744) (lf 12147925125) (lf 12147925125)) (node (lf 8120623145) (lf 15705047146) (lf 8120623145) (lf 8120623145)) (node (lf 1843421) (lf 7305604282303086018568) (lf 1843421) (lf 1843421)) (node (lf 3424585) (lf 127554757722154) (lf 3424585) (lf 3424585))) (node (node (lf 10805829787) (lf 94564711350316) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 15033221216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355992207350703931434) (lf 1071984263790706696) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 1117004866834595916) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 12080414772) (lf 3288670247) (lf 3288670247)) (node (lf 7449862223) (lf 134706147213334) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 107756703318038) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 810733701679185948) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1117009263874179130) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 127556637384774) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195173) (lf 909817289648767012) (lf 3195173) (lf 3195173))) (node (node (lf 14563844233) (lf 105564391030824) (lf 14563844233) (lf 14563844233)) (node (lf 4094074925) (lf 1117004865827799116) (lf 4094074925) (lf 4094074925)) (node (lf 14967038159) (lf 7674593206973476683784) (lf 14967038159) (lf 14967038159)) (node (lf 3424597) (lf 891820483057057840) (lf 3424597) (lf 3424597))) (node (node (lf 106113677893777) (lf 7896161321232462676012) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436399685) (lf 136355146301546) (lf 5436399685) (lf 5436399685)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301)) (lf 105564390883339))) (node (node (node (lf 1630343) (lf 117656804704342) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 963875885588070454) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 1103503965503078436) (lf 6510223437) (lf 6510223437)) (node (lf 16376496348) (lf 1071964470836232214) (lf 16376496348) (lf 16376496348))) (node (node (lf 10805715085) (lf 1116978477548388380) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 954875284074168396) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951430) (lf 130857453920366) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522861) (lf 909818389160394790) (lf 3522861) (lf 3522861))) (node (node (lf 711654513434574986) (lf 918826689671823400) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567392) (lf 9150593983432754987092) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976446263456) (lf 999873890375565320) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391845) (lf 7674737351848366751806) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 128654404042796) (lf 12013854883) (lf 12013854883)) (node (lf 12175328513094859710474) (lf 1103489669972656136) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 202317723713616) (lf 972854491231944716) (lf 202317723713616) (lf 202317723713616)) (lf 98965106671668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 954868686199095348) (lf 95119098552453) (lf 95119098552453)) (node (lf 121510062301387) (lf 1103490769752735756) (lf 121510062301387) (lf 121510062301387)) (node (lf 111830139851395718072385586) (lf 765693303735009300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479126669) (lf 131950455947366) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 134703730999344) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 14362869846) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 765686706262425608) (lf 16711885013) (lf 16711885013)) (node (lf 3211583) (lf 7674755353052736733222) (lf 3211583) (lf 3211583))) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 14362116182) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 8781541966586139164680) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473779) (lf 1044953874094030918) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1089541) (lf 12886007908) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 954862083894837300) (lf 96218610196643) (lf 96218610196643)) (node (lf 8707854107422429315212) (lf 134705744871444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 882795691481792534) (lf 958517) (lf 958517))) (node (node (lf 647215) (lf 7527046286976412385308) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 131954281152570) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 936856482887630916) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162395) (lf 1044953871141240858) (lf 3162395) (lf 3162395))) (node (node (lf 117110136348821) (lf 864790095776350248) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405189058061565992) (lf 954875278034370636) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 7453376411968333201450) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 918839888643194924) (lf 14966579355) (lf 14966579355)) (node (lf 5839118407) (lf 136354475212896) (lf 5839118407) (lf 5839118407)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 128654940913716) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 1103490771094913056) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 15569649686) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7600842271574581133446) (lf 819740897981153308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126824) (lf 123152013983802) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232641372183) (lf 1103500669920936016) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 7969876235535350530084) (lf 3211559) (lf 3211559))) (node (node (lf 14496825492) (lf 1116985074618155048) (lf 14496825492) (lf 14496825492)) (node (lf 34638576148511) (lf 9150639015030982262860) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332689952801) (lf 8781397851398063046664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 936857579513495600) (lf 3359063) (lf 3359063))) (node (node (lf 15101075617) (lf 116559775957036) (lf 15101075617) (lf 15101075617)) (node (lf 5436399625) (lf 16443572347) (lf 5436399625) (lf 5436399625)) (node (lf 62129856897103) (lf 7453178237092054122508) (lf 62129856897103) (lf 62129856897103)) (lf 963862688562855976))) (node (node (node (lf 11342585993) (lf 14362402902) (lf 11342585993) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 1080969475899916342) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223377) (lf 134701314867238) (lf 6510223377) (lf 6510223377)) (node (lf 3252619) (lf 999907975236206614) (lf 3252619) (lf 3252619))) (node (node (lf 14027071633) (lf 963875883843239964) (lf 14027071633) (lf 14027071633)) (node (lf 3557187621) (lf 1117004870659801164) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 5682227753418909384712) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260721) (lf 127554489286694) (lf 3260721) (lf 3260721))) (node (node (lf 15944730714125) (lf 7896161319033439420456) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581216) (lf 14227898452) (lf 1581216) (lf 1581216)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 1044953873557159998) (lf 3539301) (lf 3539301))) (node (node (lf 8338730055520019054755) (lf 864791196093300788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1103492968507588616) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074449) (lf 7969903243938975268876) (lf 132507192074449) (lf 132507192074449)) (lf 105565196288011)))) (node (node (node (node (lf 1335429) (lf 123154362794042) (lf 1335429) (lf 1335429)) (node (lf 810742502202319010) (lf 105565196697652) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793849485) (lf 972854493581082636) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 7305793440084505690132) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 15704612970) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316684945203691532) (lf 12214632502) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916739) (lf 16443572272) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 909811792090628122) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 1116978477548748828) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 15033958496) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832722075) (lf 909801896485765128) (lf 14832722075) (lf 14832722075)) (node (lf 3547567) (lf 8781559997477323096102) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 9150395803058917769260) (lf 6375612447) (lf 6375612447)) (node (lf 6778560517) (lf 9150639020528540401750) (lf 6778560517) (lf 6778560517)) (node (lf 16108036264) (lf 8191291192222633558024) (lf 16108036264) (lf 16108036264)) (node (lf 3408249) (lf 1044949476315889738) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 136352327729163) (lf 4630585349) (lf 4630585349)) (node (lf 783718705347707014) (lf 8265105214304626065460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436465223) (lf 16442064918) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 891803990382395414) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 112156897542202) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 134705745264708) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440925) (lf 1071984265401319456) (lf 3440925) (lf 3440925))) (node (node (lf 47832447049751) (lf 9150395800859894513704) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064422427) (lf 116561923440716) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832803997) (lf 7674584199774221926408) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 7674755355251759988778) (lf 3457357) (lf 3457357))) (node (node (lf 1297054836638056464) (lf 105564659810348) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687948871) (lf 15704342628) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458493610) (lf 7010429357724455305228) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 963856091224653852))) (node (node (node (lf 13221798021) (lf 116557561512020) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 918834384642457654) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 1103473179177041956) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521933528) (lf 972881979022753814) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 819258) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 127557308473424) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326247) (lf 1044943976207532068) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 1008911880922333224) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 136353133035596) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 7453250292487068925960) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 1071967769371164720) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 9150593961442522431532) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 134699301388296) (lf 5973254153) (lf 5973254153)) (node (lf 131957436268750) (lf 7231871351402665394188) (lf 131957436268750) (lf 131957436268750)) (lf 1116985074618007559))) (node (node (node (lf 352267) (lf 123154631278688) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 7896125297933001785398) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595533) (lf 909818392046288934) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326211) (lf 127556905418774) (lf 3326211) (lf 3326211))) (node (node (lf 1812111379) (lf 1116998271174115356) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 116561118265428) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 7674476113383164837896) (lf 6510288981) (lf 6510288981)) (node (lf 3473717) (lf 8191210143922015158310) (lf 3473717) (lf 3473717))) (node (node (lf 10478020867438799912972) (lf 116559507521576) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13356277955) (lf 14227914836) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 7305793433487435923464) (lf 6913024067) (lf 6913024067)) (node (lf 3359083) (lf 8781541999571487998020) (lf 3359083) (lf 3359083))) (node (node (lf 29140078370853) (lf 9150404814656219037748) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509461699) (lf 134705744773128) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507124990160) (lf 1071984264059142156) (lf 132507124990160) (lf 132507124990160)) (lf 98965107015732))))) (node (node (node (node (node (lf 548869) (lf 12080701492) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 1008905279020417076) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 134699569823756) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7231817312605183361044) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 131950455947364) (lf 1663115) (lf 1663115)) (node (lf 1053936882281627786) (lf 8265096208204882935862) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353681) (lf 134705745018918) (lf 132506252353681) (lf 132506252353681)) (node (lf 3383707) (lf 127557845057558) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 954848889755303964) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 14228652116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 6124985639985762959368) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277113) (lf 7969876236634862157862) (lf 3277113) (lf 3277113))) (node (node (lf 121506840682637) (lf 9150593959243499175976) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 136353669906516) (lf 14161600707) (lf 14161600707)) (node (lf 1603345245797105732) (lf 1044942874816839688) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375473) (lf 1044953873959813188) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 475147) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 918833286875807796) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1103472078591655956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7969930269934786052116) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 864783497901178908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129753983303844) (lf 136351656640566) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728707) (lf 1103496270666399806) (lf 1728707) (lf 1728707)) (node (lf 3195157) (lf 7674728324857902694426) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 131951865233436) (lf 10537312389) (lf 10537312389)) (node (lf 135252682399910) (lf 136352327729254) (lf 135252682399910) (lf 135252682399910)) (node (lf 122060556288154) (lf 6125012661583527231496) (lf 122060556288154) (lf 122060556288154)) (node (lf 3293511) (lf 1071984265803972646) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 105564659466284) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 1117015860944076896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 8781623031379431981064) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 1071984268622544976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 954875280248963148) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 9150593965840568942644) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 134704133701654) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 127554489204758) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 7896017197248293535772) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 116555078336570) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 972886379418288198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244321) (lf 1044926384021225508) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 819747497869492264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124085) (lf 123158993305676) (lf 4094124085) (lf 4094124085)) (node (lf 15101321423) (lf 7231871349203642138632) (lf 15101321423) (lf 15101321423)) (node (lf 3342673) (lf 1044953872214982698) (lf 3342673) (lf 3342673))) (node (node (lf 10805813393) (lf 12886310956) (lf 10805813393) (lf 10805813393)) (node (lf 117661100425350) (lf 16107044966) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726061) (lf 7969660049559096819724) (lf 15906726061) (lf 15906726061)) (lf 810740301231980584))) (node (node (node (lf 581639) (lf 1008923973335646294) (lf 581639) (lf 581639)) (node (lf 127554691580068) (lf 12214288438) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223439) (lf 1103492970386636836) (lf 6510223439) (lf 6510223439)) (node (lf 2007277) (lf 936856480001851414) (lf 2007277) (lf 2007277))) (node (node (lf 5436088337) (lf 85768618328092) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 1117024657037197370) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101266) (lf 1103512765085892696) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260715) (lf 7453250308979743342630) (lf 3260715) (lf 3260715))) (node (node (lf 10404224882845061103626) (lf 12886278184) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565935485086) (lf 117661971955796) (lf 105565935485086) (lf 105565935485086)) (node (lf 1013431976714764496) (lf 909801896485978120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490145) (lf 130857453862960) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 1116987273641771052) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1103475376321282056) (lf 1663051) (lf 1663051)) (node (lf 131407344681134) (lf 7674611223571009454092) (lf 131407344681134) (lf 131407344681134)) (lf 810742500255236140)))) (node (node (node (node (lf 286739) (lf 105565331185718) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 1116991671687921716) (lf 99517145063587) (lf 99517145063587)) (node (lf 1495239061920104516) (lf 1103475376589717516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007667) (lf 7305658332095684329492) (lf 1007667) (lf 1007667))) (node (node (lf 81000833945388945089052676) (lf 136348770959460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350187) (lf 963870382527004726) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898670224) (lf 1103512761998884906) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260681) (lf 7453205266386399789082) (lf 3260681) (lf 3260681))) (node (node (lf 46731190509587) (lf 9150548916650155622428) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405335) (lf 1053959973434638422) (lf 3691405335) (lf 3691405335)) (node (lf 16711885015) (lf 7674512142180183867400) (lf 16711885015) (lf 16711885015)) (node (lf 3440955) (lf 7969885243834116915238) (lf 3440955) (lf 3440955))) (node (node (lf 990879889489084556) (lf 11275124776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 7969885227341442498568) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 8191291226307494019142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 116561118584916) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 7896161325630509187124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 1103490770289606676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 84665616777238) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 6641602571436743295004) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 123158187999290) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 891820486613844036) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 7674755346455666966554) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 7895981175048344272936) (lf 14295408773) (lf 14295408773)) (node (lf 8120606761) (lf 1117024661869101168) (lf 8120606761) (lf 8120606761)) (node (lf 1810645) (lf 7453178234893030866952) (lf 1810645) (lf 1810645)) (node (lf 3457353) (lf 7453340383171314171946) (lf 3457353) (lf 3457353))) (node (node (lf 12819112095) (lf 1053936877918699564) (lf 12819112095) (lf 12819112095)) (node (lf 116561924366468) (lf 128657893703776) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407546245347) (lf 666609712141336588) (lf 131407546245347) (lf 131407546245347)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1117004867103031372) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 1080962874132447284) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 1103489671180615706) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 111055640854550) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433759) (lf 8855247889082935050268) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 14227767354) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1103512763877933126) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 972867685371478052) (lf 3227941) (lf 3227941))) (node (node (lf 14563942537) (lf 1008898681950650408) (lf 14563942537) (lf 14563942537)) (node (lf 4094074909) (lf 13691027532) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 7969741112153366380552) (lf 14967038111) (lf 14967038111)) (node (lf 3473749) (lf 936856480001851440) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454621) (lf 8265096202707324796972) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973270597) (lf 136355548954736) (lf 5973270597) (lf 5973270597)) (node (lf 1080994218401956012) (lf 909804095509020684) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 954855489039663144))) (node (node (node (lf 1122313) (lf 1080981567373705302) (lf 1122313) (lf 1122313)) (node (lf 32438613270563) (lf 1008911881861857334) (lf 32438613270563) (lf 32438613270563)) (node (lf 7583965261) (lf 134705745002532) (lf 7583965261) (lf 7583965261)) (node (lf 3162371) (lf 909835981346619414) (lf 3162371) (lf 3162371))) (node (node (lf 14026940557) (lf 10469457948) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 963882483328925772) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 134706148212846) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 936839987327270950) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 8855355982071061905448) (lf 1286173) (lf 1286173)) (node (lf 1581246) (lf 123159530176596) (lf 1581246) (lf 1581246)) (node (lf 1013430876934635680) (lf 127552476020744) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424613) (lf 7969885257028256448574) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 131952938975276) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 882780302010253320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723713584) (lf 7674728317161321299980) (lf 202317723713584) (lf 202317723713584)) (lf 98965375107124)))) (node (node (node (node (lf 1106053) (lf 100064618659894) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 963875885453852724) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082829) (lf 1103492968776024076) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 7453250299084138692628) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 136348770959462) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350181) (lf 123157516910646) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933443) (lf 134704133701680) (lf 5704933443) (lf 5704933443)) (node (lf 3244301) (lf 1044926383350136858) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931262867980292) (lf 85768752889884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7986405399) (lf 123158188032096) (lf 7986405399) (lf 7986405399)) (node (lf 16711950553) (lf 74770012094472) (lf 16711950553) (lf 16711950553)) (node (lf 3244351) (lf 7969903258232626429990) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 864790096044785708) (lf 2214846491) (lf 2214846491)) (node (lf 5704884293) (lf 1080981565830119510) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803241) (lf 7674755336560062316552) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506547) (lf 8781623065464292442182) (lf 3506547) (lf 3506547)))) (node (node (node (lf 872488965) (lf 12886040676) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 8855392017465150701620) (lf 100616656707747) (lf 100616656707747)) (node (lf 8707854109071898083468) (lf 1103512760522489876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 891802890870751254) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 774704904525938716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 136352327729210) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 1103500669115629636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244315) (lf 7453232291282698944544) (lf 3244315) (lf 3244315))) (node (node (lf 117110136283269) (lf 7822230227550390878248) (lf 117110136283269) (lf 117110136283269)) (node (lf 171531867439144) (lf 8634031101774372962380) (lf 171531867439144) (lf 171531867439144)) (node (lf 15101305037) (lf 738665108900970504) (lf 15101305037) (lf 15101305037)) (node (lf 3244363) (lf 7674737340853250474026) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 954868685662224428) (lf 14966841503) (lf 14966841503)) (node (lf 6912860231) (lf 136347495743588) (lf 6912860231) (lf 6912860231)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1008922874092453972) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 9150666023434607001652) (lf 2751766537) (lf 2751766537)) (node (lf 13893198023) (lf 1103496268653133856) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 130849266073622) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 864791194482688028) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1117015860944044090) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 972891876976427088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 8191237164420267802660) (lf 3227943) (lf 3227943))) (node (node (lf 14496727176) (lf 11274764328) (lf 14496727176) (lf 14496727176)) (node (lf 11732412989545260630046) (lf 128656551526476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315920) (lf 765686706665242632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408215) (lf 972886377069330480) (lf 3408215) (lf 3408215))) (node (node (lf 8265006124671624773776) (lf 9150548925446248644652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973270537) (lf 1103458883646619656) (lf 5973270537) (lf 5973270537)) (node (lf 62129856897071) (lf 7231844329804901122060) (lf 62129856897071) (lf 62129856897071)) (lf 92368037249064))) (node (node (node (lf 756683911430455428) (lf 14362001419) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 1116998272918945846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965201) (lf 1103486373450989606) (lf 7583965201) (lf 7583965201)) (node (lf 3260675) (lf 1071965570347876374) (lf 3260675) (lf 3260675))) (node (node (lf 936836693155217544) (lf 1008911880117026844) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3557187605) (lf 13691781196) (lf 3557187605) (lf 3557187605)) (node (lf 6510288983) (lf 6124949611188743929864) (lf 6510288983) (lf 6510288983)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 8265096200508301541416) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1053958868151615572) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 7453340364479616499720) (lf 6778806339) (lf 6778806339)) (node (lf 3359079) (lf 7674737355146901635140) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 1103496267042521096) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057856721) (lf 7969930265536739541004) (lf 132507057856721) (lf 132507057856721)) (lf 105565197000756)))) (node (node (node (node (lf 1597573) (lf 9060515898) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 1080969475765698612) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121510062301381) (lf 1103503963892465676) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 16644104312) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672459788) (lf 1080963973644075062) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916691) (lf 15570264112) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 999883785980215322) (lf 3244303) (lf 3244303))) (node (node (lf 12147925139) (lf 10469818396) (lf 12147925139) (lf 12147925139)) (node (lf 104465887019174) (lf 12885737572) (lf 104465887019174) (lf 104465887019174)) (node (lf 14967005339) (lf 936823494652641288) (lf 14967005339) (lf 14967005339)) (node (lf 3162439) (lf 7969930279830390702118) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 128657222615126) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644907176) (lf 1044949471886704648) (lf 16644907176) (lf 16644907176)) (node (lf 3424633) (lf 8781587038866296668234) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 136352327884920) (lf 1409392645) (lf 1409392645)) (node (lf 819747502366670982) (lf 9150548929844295155764) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6376005711) (lf 134702925594646) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 909818389160312854) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 6715425576528734748700) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 112157031759930) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 1103512763743715396) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522845) (lf 747687701318516772) (lf 3522845) (lf 3522845))) (node (node (lf 10256632915856606773254) (lf 98967321215016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 9150548943038434689100) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 7969732104954111623176) (lf 14832738461) (lf 14832738461)) (node (lf 3490125) (lf 8191264189316566958122) (lf 3490125) (lf 3490125))) (node (node (lf 1297089471455674384) (lf 105564659826732) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 98531217821735768159698950) (lf 16107044964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062978719843958954) (lf 7231790286609372577804) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116978478555529244))) (node (node (node (lf 7231862348606289805445) (lf 1080980467862077524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 963870381587251254) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 1103475378200330276) (lf 16040714439) (lf 16040714439)) (node (lf 136905574121688) (lf 999903577189629974) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 136347495743546) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1103512764549021776) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408169) (lf 7969930278730879074340) (lf 3408169) (lf 3408169))) (node (node (lf 32437673631771) (lf 105564391374888) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372703) (lf 8265105231896812109908) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 7674611221371986198536) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375457) (lf 972891874627551280) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 123156845821996) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 1103466580228128776) (lf 5973352457) (lf 5973352457)) (node (lf 131957436268718) (lf 7453232280287582666764) (lf 131957436268718) (lf 131957436268718)) (lf 1116985075625295912))) (node (node (node (lf 614411) (lf 1080987064931844192) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 918834386253217846) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 1103492970520854566) (lf 132506252353743) (lf 132506252353743)) (node (lf 3350935) (lf 1071967769371164694) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 12886179868) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 116561118281812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 7969624018563054534664) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522869) (lf 1044939578295173158) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 8265105207707556298792) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 9150639019429028773972) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7453367386077380771848) (lf 15772442819) (lf 15772442819)) (node (lf 3391851) (lf 7674755369545411149892) (lf 3391851) (lf 3391851))) (node (node (lf 55528357437477) (lf 100067638165556) (lf 55528357437477) (lf 55528357437477)) (node (lf 15772278987) (lf 1103512759717183496) (lf 15772278987) (lf 15772278987)) (node (lf 132507124957392) (lf 747678904554274836) (lf 132507124957392) (lf 132507124957392)) (lf 98965107032116))))))
set_option maxRecDepth 524288 in
private def p29995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c560d08061056a42bc35787990e2e42f2371c739057e1b8c6978e9d1c620384127871a8dc70afc03d81a121ee0cfc0ef827b0dc61ea438a50f7a1ee3ca21e5c06d079543de15f81a11c96357485fc24f217d43d62a890f3894214a2878c0f509191c663ae87189acf09346b34d779df23d246bb8e5b0566038412790ef833e43b618a90409acf09446b3473986220c4c71f471b834a410235ac71b0e711a4e34987a70d69415e819827120ad43ae07d813ea1d300bc00d83aaa0bb03ec82e50e780d201da872c1010065438e0f1821ea06b034481a46a18d4202da38ac7152179415622980d48d3f091403b469b80c202dc030869b0d3e1e9c3cc86890d5e415403850c780c2431a870c06b0791437e85581bea18b0dec86250dd857240ca86dc555037d1c8639087358f521cd2832c0b720ca050286cc2cf0bcd435e286856ea1ab1b0c0df50d383aa0dca866c1a100f64332868c28b05a5433e18c9040a19b03fc865c3192129432601b8090a18f093c16d8fed20651a9635280b6a18b169c1f750c3851a0b4a346c68d0f321bcc16d50c18d3602da81ac0cf0bcd1ebe81a822e8f271ebc3c98614a17f038482050bd867e0d5a85dd0970de542e606f824f0566410285bc1290325410603090770eba1b6c116800f000a410283bc0610d221acc83b5061a0c240ca824c015016e412433950b58eba1ba2859c1e505511ca638d87288d3b1a7405b5099a13206f2858d0970d2d42be07f813e84eb01f413a470d8f5e1c32856c06101be06640de813f2157419c363474783aa15ba33fc67f0e8d1a1634287508f3f1e843cf50a98d4602da3a5c7af0e950c8611c8320a14f12042fe50a583660daa851c70b06e942860e481928e1703b481546878d0e1c2a84fc45501a9427607589168dc31e9c370509b8f321b5a84cc6c7212f1e64346504f80ca093c827509580c602dc8328146a1271ee4385509181a20daa828c1df0ce309dc370867120a141be371906f05ad1a563d48694a05f40bc16b4fbd8c2a19947de8790a11f162481ec615207a1daa846cfe10b111ec63d88664a1170154050507d80fa01940ef907d04ee1b54844c7a90dc5073e0e78374a10f019483e508587323f8a841c0db05320b5a48bc0810096028245cc8b9119a080c48b467f816e19fc35250818d3e02da391c7990e4541fe36d875d0e4d41f60ef822ea0c3418436c507b86f613541df5079806e0364816506380c6418a33ac06301c2096405b869b0d3e19c433a86890d5e41de0388003027d41d60278fcca0bf03a4220905ea0e7023416990718d2a41be3d486f0a0db03fc831506b810e113c06a5069a0ca02da831d063016d419e3cc86ae847b01ac11e50658d5e1e6434f50638d4241867f3813ea0bf02dc2f586a305b219ee33d86f6a05702040c2902aa0bb018c17e8331027e1c04355c7a70d55416e031803b01be40b603880b7205a1a2282cc1c906e9415e7f682d2a0ab091411d830b027d414e0cf813ea0a31bbc169504f807201c2826c7a70da5412e15482ad010a0b1c0f282888e3f1e9c38f50498f521a72822c07d05620394822504780ca093411681bd0da61e9c3615045837a02dc81686c2a0871ac43c286d8a08304fc038903f8d561e9c34446a78f521a9a81ec7b90f2108960428224a077018c09f50398cf61b6a81bc36705960c923bfc7af0efd40d636d80b70cf61a8a112c2c70509087610e801d044940ce0ef822ca0630b4c817c0b70dde40b63d3869aa057014c0504ff580d60b2c0f1823a8f1b01ac16581e304791a0e341878c86cb01447e2436386ca033c1b1465b83aa0dd2283c50308e63fd20f7c6390a0e196a0f6c1ed03de18aa04ac53f012940a628a90068d0b1a143d250278c7219b27e0c07502b11eb631f86548d031a043d68fc0a04b195431790130f39408e0e38192a007400c38546f98f5e1be2810c129203718ec80d46878d0e1eae3d58664a03f40542ab501d8c8a0ee426b501b85ce0c1280cc1b7201e0d9a80bc64d200d40563b090138d021eb433250118c6e126428381350985403e0698550a01b18e424c85090a7a04ac261500b8a6219b2804c64b0a1e401e31b865aa00b12142fe46bd8d7a1d363d0874ca0071ee43cd500189ae3ffe3a487558f721d5237dc7a10df517ce2f9866c9ffb00b40178582812b073404a818e9ff70b1c1404ff9858a0a0a7fbc5c50a620fe42164ff58caa155c248c79f0f421d8a244c489018212427f9c63309e612542594ff19be20a647a84fef810a07941638282860718ec1814fed8da61e9c37747138f4e1c4a7f5c3d31b253fa63928fe78f0a1ac27f2c0c7019a00ca7f1c6310b1a3f86332876f0f421ec20f3c1e703d218aa1e1c06d08ae0f0a7efc46101a93f7629b84329fb7187c31284e69fb310ec23c4fd78a6e10da7eac5cd0cd9197e31b865e9fa715847e8c453091d3f3e06781d69f9b01a4131807689d7047c108803289cb13ac31084e48ac7158c3364fcb88a23f26036837d07893f1e228848e9f8b01a407980769f8711441e14fc18c5e19927dfc53f0cd93ef63dc87aa9f7707ac1404fb98f3a1db63d7876c9f6f1994375878f0f653ed630d85cd1f6714dc336449f893a127c0194fb183d60b141214faf89ee11b47d54fad89f6140c58446558c5e19525a2c46f08e62d127d5c3b907c1) (ReplayFast.packedGroup 6 0x58c82b8e110d9e3b1483080e901c23c546a589171e35418618580ed01020ac403e8f191a9600e403886890d563f1c71f505f87060e04315505b80aa0a8c21580a49e3b0a8c3364f19861606bc0348e3f00c6067c7e38fe70d4210e406a82cf1e3a11342208f191e2a1584245853121e9415e158870b02920a2c6a580e11c7e067c83b8fc7216a3f9c13b868f000a01c263fc071207e3f1a03bc0771a96096403b8d4b01c203b40b190531d8a015463f8e11030a028c82b814b00e23c5c01e83df1e06108c78a4c7f9d8a038401c807118fe415e348867b00aa03b415890d10141414e07082b100760a340ee904f84ee1b9434fd09700e101de03b82531e363b1471f89170d3e411e0748f1480ef058c03b8c7f83920d8a367c2b1051a0114367407798fe012c076909d01460a2c2e68e3f00ee03a478a9033884a19b2367c1dd05fa09dc10486cf0dc9404606d804105321eda7fdc0f509150c9e84d8fcc863f0c7c31183268d3701ac34d4feb80ca415a3dcc0e5208d19c615886708e2b007c38a47b780f241ca3d7c0650f5d1ed615990c68f67066482d44eb825a13aa3d4c2b505b51e9e03f90c48f430afc8664799888a41ea3cbc19921d51e3e0cc90b88f0b01e48644783857241f23b7c3df1fd501c603080708b5b19842d645ab8cc216aa2d4c6610b51162e318858a845b0194116409180f2024213bc07d04ed059603d816482cf01ec0b3408d80f202321f5c07f07d50efe03383be84670194119422f80ca08ba118c0650461051e03181468283018c0a0414380c6050a0a2c06302890fa603f83e887db01fc1f6408f80f2023a17fc63505fd12e631984b8896f18cc25b44b58c6612d213dc07d04f50fbe03f83ee8683198c1a043458cc60d121a1c663068512ce31984b284f301f413c458d8c6216322c3c6310b0d162631885888e5b1e8439647698f421dba382c7990e091b3e3cc86ce8d531e6435447338f4e4302337c7a70cdd1c763d3873283571c740d547118e3a1c4237fc71d0dfd1bb638e86ec8d7f1c7435f47678ed21d9a3adc7690eb51d463b487508e7f1da439f47318ed21cc23bec78f0f051dee3c7877a8e7b1e3c39e472f8f1e1cba3b8c78f0ee119f63dc867c8eef1ee43be475d8f721dda384c75d0e111b463ae86d08e0f1e1438346c98f0a1b22339c7a90ce51b363d486cc8ccb1edc33247958f6a19923c8c7b30cc918563cb86148d831e5430a467d8f2218520d5c6c10355005633e80148cf319e400a46778cee0052339c673002919be33780148dd7037c03086ea9ff30cfc0d082bb06ad3f4e030819701c2093c01c81710dd53f3603290dc9f8f03fc03190529f8711448704fbb8a7a40420f7c64b03dd3ec60428ff89e9302147fd4f2f80ba3f3277cc06d1f853a8e0798fc69cb703d47e940a9810202a2052c08101490c1e31d8306847701ac11d4403810e100a121c06b048508fe035823e848301ac1204289810a0a22140c08505010a0e0428282850b02141424d77810a3eea143c085050d130e31c84c2878b01b41e240a38102028a050c0810141029e04080a6899318e426444c58c721312260c6390981131e31c84c6860b18ec18243098c760c2232cc6370cb1197631b865c82db020c0b643c780da0f1a1e4c06d07910f0e1c283c2922f03cc83a473980d63ec234fc04b01d601a434f81631d2a012c0758eed1dce01dc14686ae8def109c33646af9d8a3f3478d4077829e3c5c0d7804b01d601a404080ff033e018c77682b100fa19c416990310dee0774379843902de3b143cc80d500ee245c13186af059e0a8c0a08f1d09a2417c78c8f150bf63f4a37bc0ff033e0b4c37b875d0d72059238dc53f0319125e24b8fbc8dd7426403846e98afe00ca371c42309191b6e2e2866c8daf1e3c37546d381c2413a35bcec904c63d02358c5cd054d1a8e15a83ba88cb171421643bb81ca0b4a0b1c6e302c63be47a48f2f1cb63a8c07f819f0566019418a824d20c1058e0b18e9d1dda3ca4727807b067e0afc0ef827b0dca1e64357871682c71adc0b186d71d32392c6f280db07763ae40b981a10e2e42ac0de43bb81e20c6435840b781b6019403481db048e0a64020822d0db61b4c3ae87a70d4619e434c86b30dde02dc00a8091028e0b5c1bb83bb08ca132c79a8fc31e791b5e15a807d03be1b5c39c8e308daf077c03e8065056a0c64374831903be01f403282b5067e1b5c13d46e99baa0a4413b86d78dae1b920b1c2b51dce3a5471f8ddf00fa068419f80ff052209e4374875d0d72058c0b981751d6e052470846b78d6e1c6c74c8e4b063203ac358c7170d621e1436c8065056a093411681db1d9241d47a0471b856a35dc71881a5063204fc38d80e51d1d1c6e18c81a503be019415a813f1d1e40ac36bc7990dae1c6a815c07d01d61b1c37281bd04ee05bc1458916827f077c03e806501d6093481986db0dae1d743cc86b30dca04fc13b80fb051640ac7044d7783be01f415a8739867e09ec37287990dae019415a87390e37093481947178342019418c90ae8d6f3a5471f806303423b9c19f80eb056a1adc0b787170e361b9235bce3f01fe018c0d0833f00fa058c35b871b8f321abc39c90ae8dc71b8c6bb8ea28e2b00c411146e38dc63bb47738d4b1d2a38fc39c87148e2f01f4040827b04f20774145908b1d89)) (q (ReplayFast.packedGroup 6 0x76c1878ec8816f01dc08c824d1d320acc05b8d5d043743bc725418986fa0f2a0c3c2cf1fbd02de08c8e99030e379410d8189016d086e01a804d009e385c76480fd02ea0a6417e8117811a045c3548696816f04640c38de500ee093474c807b056605247258e1701fe0c547e38175007e0ef405b86ad0d663b2434a86a72072023408b822d05160bcc0ec821a884f170c2df43bd81fa01ec1598315016e1ada0c3c16300ee04641268e99056604fc0c38189833e392a0c3c1491c2e03f404080f100f601940c4822d03b63b241de908120ce061a1dec3bd1e7a0c3e48b8f4083131b647f38187a076392a09fc3151c95046603b81df056604fc14882770dca426c08c824d084d046603b81df056604fc14882770dce1b2406d8119032e05cc0de413f80ee061c6ea813f03120664718418981ca09340f08e9100aa077c03e867105160c3c69785d51c1206240778eaf0d320f7c0388eb1007a0f5475284bd1d51175607282b300ca00e436986eb0d121a3c348816f0e661b2433d80a1037e0b6c077846b1d5d0c3e12681df01ca01f4338828b056642740b7830f0f7104fe03b8187049a37540ef82b31d1e04fc385828b04ee38c43728315064d04fe0c38dd51d1e01dc1268163027e34bc2ea8e08827f04fc0a48e091c62093402580ed03be0acc07d8315034e3f3475986d50db242247f3827702860a2c26580a10396072480c413f849a0acc09f81491a5e03848768e30827f3824126813f1a5e17563698689209a109e7e6830f862a38c209fce3105660c5409f418780ee061c1268dce830f046403b8187061e093c0cb80e503be01f42ea8053188a19c4145818901de39e41ef869900e200f41ea8e651cde12f473d43b786160daa0c4c053049e03941598065014202940b78189208a06f437584390d8e1b2c01e909b0cf6421c16d83b708d231f42118427196219b263ecf7f1f923e2a622c24f1bbd1a66072807d0566019434c45d5849e377c7e98e02861f093462242799d6e3f320c3c11900ee058c63e82791a3a093402580eb032e03940ef82b300ca0c3c145828d1c7242740529045025240ac0de843921361b2c843867b05b617a42ea8e7f059e061c2f04d1d80ee09346ef807698fb046403b816f213a0a2c126830e92c70c547e3427981d601dc12682788f07103404746f78a76130a03bce9500ee3b9a370c45109151b3e2fb866c877b0ef421e806d1e691a66344868f0d221ccc364867b1c7d1a2e1be84dd079519be1be83a68afb00c41d441e783ce087a0c3c5c5030d125e31b866c88cb13540a343bd887e0ef40db8f3e877b10e422080d5059e3d0a186c2cf0bc909e608c807703be06e4025830d051609e2187c0e5061d0c36072807d0ce1061e2df85810445046603b824d0232061c070807703be0ac46e78291006e413a08cc1191c6601da13cc279014104660c3811900ed0a8e0f3822284f7117c7e4411981c20464385828b18f9046608c90390d221b4c7084119877a015407681df00ca0ac403e822d210e191c6ef830d08ca1a2434586e10d4e09dc13d828b051e198c050816f1c0603f401c81170cde046431a82a288cb1b4c70143bda0a6377c71c42a38afa125a0c3c077077a036c6e783bd00ee38cc03b8c450292012c07480d700ee119434c86cf030e1bdc151842701491bde6ef89628d9f1a6402580a3084a377c37b46999bbe39e2232cddf1c721b3c70143bd80ee119471981df00ca0ac403e869919f60a443c182770dca42d48338d1d033e03fc0a090a909960ef421c8d8b07960ddc1be8679008635fa34cc1490d313ade36c870706611a666e782910d31373e6ef8dce8d33077c1588277216a1a646ef8e031b9e00fc0ba808c88cb01dc2328e329cfb0ac483782769c67377c719446580ee1194622cddf1a391abe07681c901411196076807700961abc145828d213a02940c381c91bbe119471c4963988a19b2232ce7d04c6245c797846512c51bde62286f71cf138467018ddf862a32067e690431f8d1ede16780d48eb70b3c1b046af80ee0c3e158807d20a101de03b8eb7061e1abc830471b8eb61852362c6ab1f8d1abe12282531d8a013c072819705620cf46ef8173037a1b1434a9089052202340028276867b03ac873430f80ee3adc072830f1a960cf4072819703c23b1402a87b71c2231f41458c81007a3c0c357816f014203bc38d8f149c7f06fc23582da8d5f018407282b1208a06f421c86cb0cf60b6c2f480550e361aba640c06101ca0ac403e80710dd61a24347869102de1ccc364867b014206fc16d80ef08d63c5263ec2b100fa0b4c33886f3000a1a7a3dbc19702e200e4375471b87be0f5478b8f0b097b12f4371c37d07551abe78a80ef0dc50c3e03b8eb701ca0c3c19ecddf02e60a44158807d0f6e001433843178b8e0aa2187ceb701ca03ac02581e10d5d09e638d80a483c301f414681dd0ce101de03b8ddf0522036c0f09061029238440ba80fd007e023434b86a920ce38fc7e38329022d07866ef80db05220ac40f08e1102ea00fc3db41e19bbe036c1488c8118fa0ac40a48d4b006e052c0388e3f1e2e1a240cf80ff18fe1aac370830f062e050413c8277099a0cf40f08fbc9e330c2c1b4407782c60ac403e808101da01dc82b82531d8a09646a58f1b1e32245c823506184b2352a82bc0770616) (ReplayFast.packedGroup 6 0x35c23acd17b0fa61f3c3eb8495073640741f0872f0eb145ee0368069049a09446b24eb7a2a23ada38dc6450e3640723afc495203a155c3aa875ea26f01b40358069004a005c7868d4d07a20eac7824e839e420c547414693819a02ec89b41a385661eba0b2c0dd034605d43c1869302c945e6160822ea2ef3f941e25175818202fc2f3416581fa05d40b2517383da08ea8b8c19f01fe051a8b7c063034e42a20c0c0ed030202828b6c38d0c5545ae05d80b906fe016c0195169857208ca8b3c53107e238228b2c63b1fa916a63c8877d0b51458e035823d005203528b0c79d0eda161a8afc49d075145761cd915b8aea161a8acc64f22af12842918f5909d945561cc8586a2a706bc855515189fa453e1cd8f14895f1844257858aa2970d448a5514d87f210d239fc73f0ee5452e04587910e7a10427a1c5751e8616a28a4c5cd013e0aa235ec17d0d7a12da8a3c5131e2d451602b80a88f171da43c551438102021415251418722131289fc309227b05241ba513b818e031404380850c3e4492760c803022a1f0271ace35062a3b0289cc46f0bd93bf672f83151df944de2fa848ea26b11b42ab513383720dd2898c517200d142e2858f1aa23b14dc88e512f83aa0552896c087010200ac00c85c5224544ae1cf85868c2b1854894c7510965449e29f8432a24b16fc2e085c30bc944762e4911ca2470eac21a46fd8ee21bf2888c081010a4442890c5350a0a3b3288fc6650d7e05ea88ec08701021204219511b8aea162288bc087010614bc88b51198dfe1d4a88bc49b0a51445601b8070a2271e4434185eca223172c154510f8f2244363b88586a21707fc8294ea59d4a16aa884c081010a0aa2187c66306920c3a883c0c3018a44161b5836ea207084c1555101891e10ca87fc027003218ec31c8138a1e7021c04190f2a1fb07241b850fb8102020c29c81cb031d43e634284b49d633ac43d850f79e5212ca877c62f0caa1e74876c76d2026182c2c44979858a07ac11e496992f20e644b450eb8932130427384e908ba3f22187c271061d07c60f881f30c551c860f1825f04790fbe221837b077e1c841f750e18abe154286ec44706f6163c1df50d181fe41927efc5311fbd433603f84450e6543260968308a18f06cc0b650c5835e035220cc537083219b2860c45f079142f685e8d6f04a23bd285ec24d04b2354a270c4a309c20e243154e1b8aea162a425c3970736212a70cc409080e36fa70ace191c36169c70a40158d6a005285cc0f501da3712857c3df07b639a2046d0b1011942ae04282c701a942962e285baa13303ec07f8db0a0cb018c8324277856207741468276a11f034c060908b847a007487350878bd60b6a83ec4dd20f711741e44f5988ae3d62834c19920d205121b0c1b3058e0d82839c53f013e064a837ca11069a26ca830c34f11dd415e3a7877120a5390e1898e42a0a715cc2c45051892a13c425a504f8eba1daa823c573211d411609483049d2b14f474a502b8c46409e0988304a033188c1824fe98a6a13027efc4a10a493f4e080816c9f17126c2604f7f8a223c5a7aec5c30cd93d661c283c49ea7130431090069e87161c7a0c7690f013cfe0fb8302875f016c1d443a5874a007c1d74f3d80ae3cd620d837f074d3ca63a887949e37192c8034f178a5e126c2614f158e961db42c3861109653c2e24d84c69e07193c2764eed85ce3b12773c49909893b3624c84c29d930b9c1834ec58c9e0c8a75dc63b0cd93ae629883f90a453ade3b085569d67193c28484e69d631d3425a4eaf858e0d9a754c2130ce13a963bb87aa9d3b126c2914e99826a0c1a74ac12b09853a461a290930d753a3e3d582e321260d1273fc2e3068939f609a83089cf715d42d64e79858e4292393c0650e4e1c8c81c9081001608ba737c07f088e1cca04ac53f012a0354040818e9ccb14c429446c18ef61b02725c0570145065e07a81969bd7038c06c80e11bd538fe0d880f520a938e603184d50f323fa40a34e338c760882718c5390325385e70b8f5707ba3d3270bc3d107ae3d42708c04b014538262a684a10a45380e2e684349bcb0c4c81d4ddf820a05b2375c19b0dd505fe08081ad02fe05b26eac21d043e0ba41824dcf82da041c2914d5d851a077473e46e98b021ba2697c53b204d347629e866c99630e241c3862a98fb14dc2164c4586321c5c821822c8f730c6407d8fcd208640ea373c2511f991b9682f83a68da711441e246b78a7a063a354c49909811a660d783668d0f117c1e2467185ce0c0a2eac5c50b7d12f618a903a877b0c547e6435b8e320d6a0cbc56103ad061e0d881d6827f06dc0c341198bb2035203bc0771d3a3ca4776813f1ace04620b1c03900e104fe03b8eed1e520ae474e8163077a3aec09f824504923d6c766804f122e3d6487380bf0182065c21e84bd1ea5065e073819700f60194840906712c6393a25ec4411eba179c18683c50b860e242df43bd80ee3bb4078813f048a0924766821b809e439a09fc0771e523bb474e81199bbe393a05bd05f075501de03b81191d3202dc75c813f1aba0acc12680e5043504fe74c813f1d710c3e3438340827f0acc126813f12c6392a09fc19701ca1acc355867b0d860b4c0de828b02de05cc84e8de4816f01dc08c824d1d320acc05b80e901c23cf46ae813f1c963f1c3599039045a))) (q (q (ReplayFast.packedGroup 6 0x2072020c0410121221e0328f8e90ff21fc443514d8a6245323c1c0dd0f0543860d890e09bcb06946f247a981ca1ea23d3c4430f4d1e660338798886f14fc21b512d8a6e44b28dcc2cd04851d6e0db875a832f06c40cb479780c61e5a3c2c0d90f0920a63318828867b012c19e4d77858a35da8dbc05d07513cde79b8f3307a2357a8dac055044546ce23091b185920352345c45d0d1546be2898566a35b18d433183470f2146ae0ea8568a353080c14e4f538cd63d4a8d3c02d003608828d2c1e3047d468e18a919ca34318a4192519f851a1a8a8cec1db049208b28b4c1df22d1466e02c8138a3332aac1a588f2911f0d2c47a484f869e0d444ce47c19006223c3e0884f022a0e7c61651978a6a130a43dc6450c822f2240ec3d51f491dbe40e8d9f0ede369240ec87b103946563278324a3272dec1cf8b50811b00dc046519183b60afc1164e1181d638428c7c1e5043d463624d8524a3170df477c4fb183d63ec2046c0d9011a01c28c4c0df00e1461e2e2857f07ee16e28c1c03901c201c22efc1e3048517762ee80d30bbd219e02b80a090ab219c42a84f910a1219e27f84f510cd45e62c79178a30314fc0c94f139e260f441ea8e66a2ff14ec26350eb8c36185c27650d18ec2156a0d1c1db0345433e36a822ea02b40542ad501d83320394832436186160d82805c1a709aa05027ffc39b09e63de27d2cf7b07b63e427ccc1a50ff93e4e01280170a6212ec1d34f8f80fa077c3394165808e05927c1c06d00d2364c6c383cd1b3d3c4e0348d191b2f0f3468f4d9186321e3a048c299012119fe33f84788d0b1a1432a4d6f8c52188c276489581c2093c159873320ca1a240018070910f3dec1ee8f9490ff0f441eb8f8690f70f5c1ea8fa290f3077c3d7485f8c9e43aa378c6cd0de121666c983cf1b0d212e1e78d64908f00441df4839a13608ba0d1c247034520d60cc81be906318e41d5440b9b2e102c67e482d9096211c1cc8858903b3e441ef8f94903319f43cd47238e4a1c8c7f390810012050240bc6250c3e13a240acd6f1aa5203e31d8fbe8fff0f9439887a48ffb0afc86747f99b661fce0cc8dae8fdb0fe42dc44378b9a027c21b47d986f60fa23e7c19f21a11f26101858c8e3717242e184028d27205c3e484ef0d261f3c2cb871b0fb2145428787ed08e6215443388791f0621ea3f6c025002e0eac036806b10be221c44a886f07360ee473183151e011f6640c88148e371f242878515102e195c277806b064a1fb416f86350fb22154433887910f6207424a85730cc61c6a3ecc7c90a1e145434988170f9e165c277847310be221c44a886f1e2621fc1cd85730ee60bf42c547cf8f9236440368025002e008c3ec85150a1e1f3c407882d10623a0c1d5883504421fcc41c839b07723b4a3f6c7c90a1e145440b865709de01ac74183250ff21fec16f8633092a1fb433187fd0ffe15cc38d47d98f9214546c887c900da01ac01280170f9e20b4287883110720eac41a83b9045245fa3e7c7c909de1f3c28787d70fa61f647c1c39b092a460c80e4f1380d21d443b390510ab2042c6d1c1b902a136463e485151b21205e3498659102e368a6c8cd910f923c460a583749de715cc2c34d919b221a4c01280170756342a43fc87f112a21bc24a901d1ffe41426c8c6931b223bcc349806d00d60f541ed8da91e013bce01c80e30ca601b4012801704a201c43478707066e0c541d583d507b6398a6c8c7c90a1e364406680c900d2009400b85510756361270ec5311d75364634980cd019201b403483cd0aa23642685c06d1a160f541ed8e1c9a1701b40348d0d079a342a76bc86f0b2e21b240cc473103136a601280170755368e03680691f320f546d44d9d8c9619623e4c7c90d2601b40348d9d1b460f547c94e75892a12ca3e4c6931b3a401c03684e50c9a39d41ef87c89ceb204c1e98e749d07193478947f38fe6080441a4e6b80da1264274486d8fa6204c114886c902f0334064864b0aa11f2603680691b46348c2698d908d271a4c036806b00d2367427287c91b46348c6a88d91062a134c80b88128f931a4c80386931b3a01b427280cd0176193432f8e6b0f92165c2478ed71d06205a3e4c7d30f921f641dc8e749cd701ac12882591de5367606680c91e3615420a3c2332086051a3afc0cd0176122c8058759819a02ec24785c909151a4e2878e6b0ebe0334064806d00d601a42a88ed70b2e1a4c6a88f111de609648c046938ebe39ac06480cd0aa23b5c2cb84ef1b3a1a4c28a87589b3b01b40348d9d1f1e09448c04ed7819a032c05d806d00d6123c2f28f211f1e163c7d24e6b8ebe195c06680c9017601b40348025002e145428785511cd63b5c2478d9d1f1e0eac1e88f829daf009400b80230b2e1f6440b885b110a0eac789839b04421ffc1008ed69cd701ac012801710b622141d5839b1e120c547354e8380d63a0a3afc50f0a2a13bc8c291870ebe205a8c3c0c9019a143c2a88e7511320ee443a4e7580da01ac73a83151e21461632686589adf091c6b751839ffe12ca789c06b05ce0c92408c3b91e251d7e40a88130ebe20428c0c3b90fa545fe1cd8f00a2fb01ac8be825904ae3afa8bec06b00d235141298d34a2f7351c12c8ee88eb3009400b83ab00d21d6442d88850fb20e6c12682511ac51d6603487590b1e0ee43e9824d04a2) (ReplayFast.packedGroup 6 0x48e0918032a62f0ba41758032a6270bb498949dd93ba13f44e9531588aa122a989c2ef00654c46229848aa61f179c2ff530d9e8e3dd419f8eb4912b019444a530b891617f24aec95d14314c260b481c10319482e511920b16654c1e32784a505de18aa982c4fd09ee28ba97cd2f9255314049545303872e2e1a980c09f224d4bfe0948308a5fb3c0c28c4a95952a2a2297dd2a5160a13f458d52a58a024a9297ccb8709fa2ed297bc46f1f554bd60b4852896b711b45ad52f383621542901c1c72405380e29f8e02a5e314cc29152ef865a253a4aec95d16354bb623692eca53b18fc5cd5229a4524a72976c39709fa3e0294fc5c70cd94a7694f8a20a4534a7491452eba516201a974c4fb16292d8e28084fb16c54b9e27d8af8a5cb399c68c83d51cc54b8e2c186548b5b09b42d652d5a5aa296a970c5390cd916b61f385aca5bf02fc05e8368a5bb080c1008930a5b7188c80352d986fa0f1a96bd2c906054b5610189f0a3bb174c8ee4ff18b9e19b23c0c26d0f013b567f88ed4a4b7120492d428f8ba60a3a241c48308f60352969c53d09854b463208b94a5070e4494152cf8742131a966c05d07524b2e018821ea593083c10b8032a58f24fc195894aa50b288c1958a78a07b4a1451147ab829613a23bbd03d20a50a3e318828f20261eac90a87890eee17bc14685aa8527085c183428f851e1e243b6877f22360a4c2d547818f0216aa962c0e90bd60adc81751818caa3ee488d4f418eda1d2c88d8f41096939ee1f38e7a9267080c499409b8136460275bc4fd1d6d4b0e3988772926724cc4cf4f41821607dc183429784be1962147c5750bde0a3c14b8f410b5548e63189238a58304ac28a84c28b5715d42d552bf8f1617c275bc4731d6d47be239915123dd4af627e923ca52b0e7c94a52bb99620f2a95cc63124294ade8fe858c881f11bc20752b581821542251c4a30c551e1e3ae8786a56719845e652b188b2100a342c6410d0a3fca957c3971fe54ab63d1877b0b254aae30490f6a4df49bc5105229a45227d240cc62f0c7e15ec40c87aca553140c5b7429b85a20a6a54ac4fd15294a9e544832912f5250e197832b12854a962818afaa5474a8452384fd14714a86281850114612a1e2808a86a53f29dc1948964a53b0cbc1958940a5370cbc4ac529988b21542880c081010e02e40639100a52b125487b4b8f971e13f42819294971f4a642808b8ea5332d7c27d8b6ca52f01a40ab4b8f89e62e3a94ac4f716c94a4e321863f15414a46034806b04d149fe29e812b0a2a49fc261528f835e06320c8c08301020642946c6410c862a32945c32b10354a261bf8402a50f145432f5285869a271a836c06320d9428609590a0a507124c2604a6f96360cac537528184060d347f14c0d8116303293fc621205149f63218aa2a4f70adc8185279869a22ea93bc60f05fd49d61a689bea4e71bec30982fea4e30d3445e526f869a2712936c50909c549ae1a7834d116d251e195832f128d49a629e812b098d499e281858924cb3ee432a5225a44a1ec2930c52f09364982931c32b150949862608f1724bf0dfc1d7525d8a5e126c02e8059098d496e2e485fca4b3172c2fe523d873648f2894d1290ee524ae1018201125548d691a88c2a4af0d3c1a688b2a4ab0d343ca525386562a72928c4fd073612ca927c37f23cd49361cf8f14927724ec19689faa47b48f43a784b285ef0bdc7de524b81da028291fc537247d492626a8dc8a45748ac3b94933840224ca923c7a30ef6164287bc63321ed491619588dea3cb19848f252438c9e139a920c64d247548fe2408566a3cb18cc8f287b0a47b1dc48ad516d871645b291dc5970cb148e62ba8661221d48de1a8899ea46b0d444cb523388b60352918c055014548be5828a6b94d62852916c57522a91bf637e82fe92bb0cbc4ae522b8ea212e22c1c64116290e361c68582a4530cb449a522784d6384415651e1889e4782912c76922a9488e1a7891aa443113c201521fa43e13f45c6521f89e22eba90ec60b0b0d3ca679484b8a43712547585219873e39d290bc38508ae100a90ac6610aea4232909c2cf0bf916a633085750b5112462ac84910ca9439604384c109860dfc87247818f021da48ad52118c5e18c4525520f868e2ad2906c1b306cd482e1978966a413007c1104a6b865629aa903c4a30065481625c84b305fa12ba901c1c101a948063038654a0c30d1c83051ff896e47f63a88772a3f703d424751f9869e23f28fbc34f125147d62b9910ea3e711cc80a51f1869e247a8f7c7890bd947b60e18370a3d7129431551e987363c543ce51e780ba0eaa8f2c76922b9478e23e91e188b617f2747c6351d1d39fe1a38e7ea3bf174c5be51dd877216428edc6550c8229028ecc11520a1475e1cd8ff2a3ab118c2fe51d38c6a045475851d1924a04545c15069868e0d3c4724a0d80c641a2467c8cf069628327a0cf410b11473e3ce8654a39b045449051cb94020d2c46151c9942a0d3c47951c789ee2d8a8e2c1eb058a0a228e1c101027147060d681d691c70d1c1a788e29d1f0d1c3318e8ea37f0d1c1a788e09d230b8c748817aa37b190c4ff51bb94120d2c46550bf89fe13c451f50878cc229527c7c0e9210d217e284885e9c73069c71c47b9834a1ee2622c2bf1889207615990be8f6b03843da409188c6)) (q (ReplayFast.packedGroup 6 0x742be53cd80a602a29e5cffb06e94afe17483029ea30f6c7a851eba3d600ca77ac25704b24afc2c648159dea20546a04ef59dea093c1258ed09deb3b1c12a8ef48de3038415881dd00760a3412a82d30de20822808c2b520214eae9d4825527554f2624c93c78c9e13a29c1c63927054d6633582a88097012c9ac4eb389323aca9e2d15d0a024992890d1210a6a14149e1c05b0981400673a849520014f0629e84c698fb120463e509f810a0b2484f53bf8cd206329dec2cb04754eee1648288a77311441e44e8d9d1a09241298ef49d1b3b441268ec69c17165c32f4dd78c66404a6e9cdd302ea05c46eb4dd39ba605dc7464e079c0e05cc70553b79b7e0f3c6e0493d931624f41018930a76b07f40ff8a4aa75300ec9d453b380560ea29d8c0ff02814ebe0f88280a75b0a4415882d287070e0c1d453aba1760b4a9d4c25500e14e9e36481bea74b080c9c553a38a26056a944c44f25114e8629a85130add4e7e0b6939980364e629cec1b502d9374603e807b1ba1221e15c8886a73736ec6da81e11b714e6601783a8a72f00c401782f120bd437e0cc90df207540c603e82b1051a40c277bc3151ded4e560f582c504754e4e10e90e30f5f0b9c02c83048027003400987aea19f0dfc9584557889a11042ab4887910e433a9c8c5cb054d4e3e1fc8e6494d329a41958a128bb317643db538d80ba088a9a4d3170066047c182533385ce4d24999538b8c6243bc303860521194e26314862309cd4e1e2e284968f1717b43c58586a70b04c41845381873614049bdd2650b191b063608590a6f347842ec85b8a31b070c1af836ca0ab1004291477d8e72099a2d5c5750ee21df42d58588a00701747654f9f888a10fc2268f9e89c738fc22884e29f0706b40b646e7862a1b9a74fc0f300d206dc82a4285810a0b1406a41f3850a0a040f985b888cb069c2324e9b81e615749884e2f9d3638bc26a8e9e913f14bc8c6482580d23e0a3a9c6630696409235fc74b0e5505e643a81792006201c32084ef104a198c1a3902482f321d48018179029605f61ba884082f3227c03481512006220c349851510ca201c42081b900da01a40e487c3069e045482887530d7e05e40be93791a061354686537980da036401b93791c020ee444c537980da01ac26a8e0f04a20c5463f500380d2055c801928b8a5e0334064855109361494010812b02d9400e0348021002e04e40ac81c91081215601b8c7e905b13bc74a88548ab31564420470f87ce16e22acc82d26f615643878855019201a4010816d1f07072409581508e1f15640ae8807105a4a2c31e8353104a3e94387879f0ca915669bd882d1f06033406485510c421494297853310aa008400b8139100e220c0348151037215643b0874b200621d2945d28b00d60c7a7d2c2e3068e0d0a7c1d37b10ea4dec2a08807105a194c310888300d613e4195881b063e22641a988251f060b8c1a38fa50a31400e441806910ca4144085811502a207243e14fa58a8214bc292815d0f5a400c1a14f8380d2008400b815702b207240bf81390a5e149226bc49509ad3bde1898ef6905b4e0444f93790cae185c036882d0cda1d646d48f831f4a02441e88f84905b185c0368f930a621d7c7c1882d01223e129bcc0690042005c9bc8158a7034dec9c0889ea70714bc3365381910601b4035864d1036226443a83b909ee145478783151ce5391618983111c894dfe0e48158a6f7192c9bd889ea6fb045425c537b900e193c945537982ae072409c53778c4e187c1925375a09e16529b9c2df0cf94dc624a90f9a1f219522d5c5ab03ee09b415352c18b9617ea92bc0a3055948d618a84d51e01472e80d8220a37f46fc8e551f9a3f228827c7c2b71f1d207618a881c9c07027c70152118a7a4b028c8d2572469010606d8040a29b17148a64f8b8a5e3e2a7f5c63524211c8e326913084e709cc7f5443180c61c8a217c4310cd610ba86ec311232141fe2c790dd20fe08c29b7c071000a08ba3e7c07b0f9d4db63189012a1db18c4876536b84260c0a1d3c05b074d427e07a909ea6d307dc2c651978a26465a9b3c6630696404a8d5c51323554d96280850316d54d8e040808708694d8604180870a514d7e43f8da4a6bb4834191535b89d24cbc27351eba62647aa9acc0eb01494d5e0a7819294df29bc50c534d8a664d329aac6270c3e0c8a9a9c23703e94d460a68268a69f06dc1b3534da5e214a470481b501a92a56227848a950f2a1c54a534b8a7a04ac0c8529d8176033424544a38c9e128a43dc87b25394d260f19194a68f176c2fe52e78a024b9a9a0c5031271408e1dc8ba29e57198c3308ae49d97021c9a04de98252408a6edcddb1e5637b414a8ece9bb7376c14682991bd1376e6ed82911d954d1622985508f0743d4293404380861e0a9a1c1e5050d4d061bf8032958b140c2808ac4a67f0d241a3899ea67b034c140533b81f60502981d30316b94ce622f84eca66f0b1c14453358c520c12543c503150d4cce8ca8ec526630b2c11e5299a53214a2997c45d07894cb626a87ce9eab35a47a783d11ea94cae36986870bfd05a60b48524a62b180498a85fa930f25ec27e8986a6530d2455c5327a62e4112992c37d22ed4c8e1be9316a643126c978531f942e0cbc4ad531da536285298dc0bf017a0d9a8f5c64f23d54c662df85db0501) (ReplayFast.packedGroup 6 0x17660898375187d120e30b861d064a09840a8447f873e456a19acbfd1286336a089c82d02262d7a139d0b10f09044e23f82731d8218dc333863b0bfa120c400811306de07440e182cf027e035422f90ea82270c84139882d08fe120c08986370c7618e451c8a4b0cce17f41cd833504e611fc241863b0c6e200433385fd0ba23b040d782cf18ee035219ac6370c76292c52885730c7228e42e8861d1d8a0cd2089c6370c7618e451c8a4b0cce17f42e8861d038e23441cd8113121a3b142b9833593fa191c3de82270b263c543bc41138c7218dc31d8a39038e234408980ed01e2035c06080bd017e292c1cd8c3b048a1764038868f0e0e3c6419a45d98cd218e43338bd717da05d41d28fc917be10cc29090ea890709cc31c8637106e218417e82fb0cce17f4760883b0bb2120a41dc2730c6e18e4582483784e618dc08a883712320724535483785fa0bec3169215022a199c2fe82731d8218dc41b87bf124223f42ecc36f03a2070c2ec48378cce186431b81c9107627dc595447f84e63b0430c86370c5a199c31d8a3f172611fc43882fb05fa48545ce883713ef4d1c9bc9202906f2d7c416c2730c6e18ec4168a3f17260bec17e8b990c5a414c5ea8fe0905b199c3008273064220b417e8ce3029e27da416c6370c7620b2139c83704e630fe31d8a22987718dc2cf4837865609cc30b861d0c7230ec5858a71106e2bf41928ec5022a0b2c47c81c7187d30ee19082fb05fa4e2a139cc3b06de06bc30b861d03aa0744139832506ba01ac91481af0cd218dc31c861b187e020c0148019004e00ac04380c721ea45dc97e4c3f8c2e1874192806b035e0c8433380d5187e31dc2fe8b5f189909ce33382730ba217f431b83210b3231366718c9d19b6053c0748bfd04b2058c85d8f8e96bf18dc2cc47b78b32336a139cc3b06de06bc31d92eb04e603141b5427386420dbc0e881af0c32199c63b87b7029e03548a982cb059e16ec6478c8917fe313466f8ca1049a0c540718a6704e62a8a3dbcb5f0f6e339a63bc6370cce30fc2fe859919dd30fe06686170c3604fc99c4c3b839218e431d8a4116ce04544884a579f72414a4fbccdb18de2ff44aec3d507b64fec665494387aa332a416ca5719c6336c239850d148d1fee1e88cb68f7b1ef463b8315187d1ef6189831118750c861909401206e1ef441687fa926f18dc31c863b126e4a9c51c49378c72250c31c863b13ee0cb449b482d821613bc416895d03a24f6491486370c7218ec95193eb27e148a630b861b09ce13a422e86690c3a3b141ae936101a925769ec81d701e2055a416c6690c2e187431b863b0c3606440e481c724523b14192924309d20b2c22e93be8ff740dca0083210c6e18eca0187fb0392257427f8b128ff70c84a0190370ff51ef681b84ef0c6e186c5af87bd105a21c23fdc7fb09fe11faa03c0e301c2325aa02c50312ed4f5e07d8142a06f50040ea832109de187431b863b27ae48a481b8ec4a7af50040e581d527ad1cfe208873f0b1950060859400a80718dc31c863b12ea2d941978a2ea80313bc0aa53f1950e0ca4195897aa7d718dc31c863b2546045427e850112254f6e31d804f0442079410e8667067a0aa2241c6370c724fc2190c483064218dc9f5859927b6196c03993df197a3a8c1ec8cdaa7b713bc085815b03aa4f6a9fdccbd00ba4f7a9f8d3f116fd4fae24193eb06e94fbe63283d518d14fae27786170c6e18e430d84b183aa13a45c74483a7d601cc24193df09624fac039848327be13bc08586170c6e18e430d815509d22e3c0e5847e896313bc30b861b09d24fea241d3eb00ea01a419084ef021619a430b861d0c6e18e4333863b27de32f425883cf07b248bc6658cdb02aa0c947518451091a071411c936309054fbe9f5807520ea09849f786170c3a18dc31c863b18c612c4192922ea7df500417e93eea803187431b86390c764654a0084b1245d500631b86390c7631e417e922f0a0227f418a8c40a7ff0f741ef8cb2a7f30b041598ca0a7ef0f5c65653f3812e0ab29f7c6370c764fec51f53ed88460e92535c637164111fe31b863b27e50c869ed865b27b64fb427793f916be29ac23f8549064203522a4c669038a152c2b4447f8cd2152423f856694d713bc9f74321a7b64fdc277810b0c6e0c849ee8a6b125218dc31c863b14b64ff608a8b8694d718e431d8a6aa7f718e497353f98c6e18e45d1850116cd0c8630b861d06414fde27793db206e0d8a9fac4610bf940de9fa86170c3a40da535c50114d54fd633481c5036e15a29f9ca3f0c6e18e45b28115121d4fc631b86390c5a48545b953ef8c2e186c01580c7078a13a2271d3d916be185c30d84e301a94fb603a93eb89de042c0ab53e98c7618dc31c92a313ba080c9f3cb7309fa2e9a9f1c50127c54f960e88374a1e719a487953e38a062da29f0c0510dc54f7e31c86e2a7bb072c0aa53bfa40603540da93bea7b718dc31c92f8a7b3185c30d81b109cd290e08a8a429d83042c33486370c7218ec0c88ec110c52d7e30b861b00da13a2486c6370c7218ec5bd811514a11fee31c863b121a28f408a8b5e8f7b18e431d88510f7a04543fd53d78c7218ec57c8a17022a23d21a2c2e304e20d1268ec6391a394f5626e83c2a2e70b2c8b953d38c623f829e8c2df06054f3e78a91ce9db334f41eb8ed88afb)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c37a420b8626003c1a981f704163b246e5826106da36ec12981f7126a25e4152420b801e36ec1b6825302862502055c3131b5d00d626980aa801f372c1058dc1001e36f401a8dba841703c41058db704c24fb400f90e6841703c483a8db504ea09141198dbd21ba1b643838fe71b760c446d7820b1b8e36f40d2833709f6051213ac2331b7a03c40a78c8f21ce371c6df801f1b5e1a1c0d28dcd07b237149f88ef8806b24bc6db80352451003e9248dcd04ea36dc6dd800f08aa4a8c6e242b9a33a36d213ac0f104ea050c87342758286007499842338466003a105c1a5056a053c67880e104b20d6c83b414785160b5201ac0f120ea36d412290dd21361bcc36c8fe70daa42246dd8311057e076c9248dcd006a36e404282c9028e03440d692150415051e164808501e201a484f8dc52546035201ad24901e241d46da8c01180a0a3413a82d505a60cec0749112801f03c483a8db503b6089c03481af22a636e415c8035048a003c11686d91fce051c6e092491b9a0b3c06a91b50106082e8b88db0828f01a407891531b7241d46da80351b760ae40ed8245044e06bc007822d0daa422413b81471b9a169c7ac8dc2806b01a407891531b720ae483a8db503b6053c64790e71b8e36fc00f80351b5e0c541248dbb054a08b414686d5276e1b341e5820b1dce0e6c4964233846636dc130908e8467115c228845d087201a407881af028e37346dd82c101e241d46e1807f1b92371412680e91b6a076c113800f1b5e08b481c916e828f0b3c343845f00560352007cdb7062a36ba005c1a500c60c640059081212a426c0078232801700240058146a8173fb46db54098bd217ac2478dc4a8070f5467854018d561ce418581451b5d45c68b88daea7f70f646e353f189960b049f88dcb122e468c6da53f18db23f9c18a8144a7db423c1e253eb86163f1c6d753d987aa0f5c6e2855d1b8d4efe399800b04594e760cd82b50e650aee03e82bb21014d1e2d2939aa673062497ec3db1b7d417e1598dbaa03301ac60193a900e236d401a81e3007a00cc82f8dbe85b3019c21d807f01ce0f346df80511b764bac3f987330d861bbc0df847305b60b641268253051636dc80c8db4a5374a6c6e452a780fe372c6dd92eb240636cc073843d00ce067439992a6a5d70abc15882b31b7236dc0f5826104794a9e9018db30aaa067407390d4a5470acc21e806701d2118422d8dc91b8601fc9018db3033a155439990d4a53713546d7528980620f12932c1e304ba08f2055c253015506a622481a91b913b061e98dc4908f480c6e240ab815636dc42383d719e1211e1e98dc5079e36fc1b2814384c2372a055c2b3062a211c8ce8dcd0db241347f3868922e23b040a181451b6236cc00180ab034a069c04180711b7a37249018cf1059e3a7c6e2492fa4923734078806907620b341308979047a0904390814f1b7200a41768db5054a371c1468daf04a6134c49784e5027e3b12924d1b51b5e36ec4238db704c248a60a78dc701e2323c1e78dbe908f0adc22582470b1e0c5411886d90dba3f9c3948847028546d66d784d323694856078806901aa36bc0d89248a4070f541e98cf1236b053c6e351939f8e36c243cc07d10f1449603e807f1b72370c22790aaa207245c6e54247848e093c6e58db519e23fb448b8dc49fdb0934160858f1b5e0c547c78fed0461435e2099288a163114c1678dcb0bea17920d4c443087a370c6e280871d3d06860d481a11b9241262908db0a06f20746d7501984ba438a7f0c58f06f2112c1df4fbf8126064a6c1c12b1fa5137e26f8d8307aa3e0226fc3cd07a2366a241c5cb0905136e26f84db0c553cd679a82409f7315cc2ca4f3d81be06f279ac5df04d53c6658288fd022a288277ed3131d8905a62998168976f464c5db4ec18332134c0a24e4581f6418a0c2c1851c89321e6778ccb0b1e321a722c0530271355602b86391e69350e31c93ec99bf016c09c4ca18996154c28c4c8f80a2439a3d9c44d0f6531de02b93de989b0dfc1d54c3f9c8a3bf261dc203138d24d649a892b12bd2f7e1ea83cd1b0d212600e87ef80620eaa3f4c84908da21ac1cc8f848fcf1fa43f783490fcd2f56094819097a7021c0428426913b198444e485390a613d427f886890a7214c27c88569657125427a84b494d7020404291028d6f020404186b68fd30d1c1a687e88f07031c061808701061e0a2d4c6310b5119762e68fbe82c3193432e415f82be05848244a4b8cbe053480c86588f3305341824725818e0314043808522491b466a185a71aa919e60cf80ff09aa1e643928fe70281082633c86d1041127de250852a92873d64369843285e300c401782f0921b084c97f48a78b96125a438c6410f0920de01784a71cca20b69ce85228f0b49948ad45d9839204ac83943f187e2151c291448384260a9a089c5d90f0a0cbc089810b0cd218e41ba84832536045441b8193114d120e089810b0bb21e1419082fb05fa0cac1ba8483271629c23c2c5d905fa0bec089810b0cd218dc31c86670c760dd45898b21160a1e1408a8b1b11fa064c41b839b105a01544388cb31e7a0eac01891b526020e92438c63706ea199c2398b2f0c0220ee1318150905b18dc31c8b0516420e6c5e98fe28907120c4168c6e906f0cf40a8482d8c2e1874192815104ba4f6a3c2c66921ad) (ReplayFast.packedGroup 6 0xdec6d8846719e209746da93eb006a1ab46e3873504160eac1f58e191b89119e63f803b1b6a1c846e543bb805e1b543438dcc86af37246e183d506ad0d66157802d05121a8c6dc4357a54e33c215cc3df1b8d076e6db81db1b8245e436e909b20721ca415c929b1b6e37040ed91790db23f9c84d844b058201940078db30336371407387f31b5e420418a83568573112c160858f00ca003c6d983bf001a0ae46e4819b1b8a039c3f990a88573003c6d9819d210203946dd41b19b7606c415c82bf84a636d215cd075017e1c841268db683634bac2f4800f1b661fcc21e80e700ce06c46da9075017e1c846d78db705b60c5437986ef21364efa0d8d2eb0bd2003c6d982d91b8610f4073806700d206c415c8db9057e37342c78db704c225e215fc5b522e906c622c8087087a039c03380df01aa06c46db858f1b9a0b248188db88363037c14282cd1b72373403e828d2589066e0bd8dc1001e36cc22980f30336371c3f9855d091e372c48b8db51b76094c0078db31b7603942fa8dcd056e112c48b8db50bd203cc033806901be06c46db82851b720ae603e828d205d06c66dd85f51b9a0adc48b8db501e60ae20cdcdcb1b76245c6da80f308a605ec6e0800f1b66039497581b106ca09141308db70572373485885f51b7a123c0cd90dd0aa64e9c36c42b9801e36cc0ed80e500d2037c8bc86d921361b2437983bb05b636e4a0490ab0aa636f40cd81be83634edc0bdc00f265e0df41c281ad02f605520d6c37d1b7e371483e93fa82f7157474d8ea30b9214c421a40ff801e36cc6d7819927e1037e0ca80ff1b6e0ae46e280e701be33c40078db302f637240db81b51b5e36f46d89099057e0c6403d906308ce437a0bdcdaf0572371421f80df19e2003c6d980e702f6370407f8db701a206b40d98dbd057e0c641e48f590996370c03f8a0c835b03fc6db905f1b6201ec84c82b91b8a10fc07380ff1b6e065418a906281cf038c073835882f736bc15c8dc5087a03fc6db8195035a36cc073817b09aa37240db81b51b7a36c484c82bf06321c4a0bdc2b91b8a06b46d980e7087a05ec6de81b31b6231143e7417b857237141ea8cf1097a371c05e8dcb20ea05ec6da41ad8572371421e80ff1b6e003c0d681b1035e33c46d88dc91b7a038c26a87a0897b3b0415ccdcb01be33c40078db301fe36dc6dd82b301ca03fc6db87171b9224bc35d807b001236c40d98daf1b7a12f418c82b88e2f36bc0da8db1036e36f407f8db706321c5c15cd043057124be224892f1b810ae607f8db701be33c448b82b88d7703fc6db8065032a1a847f38daf01be33c448b8db501fe36dc0328195097a42640d9835b1b7912f607f8db7032a12f206fc0ff1b6e1aec6de81b31b5e36c406f8fe712c5037e35d8dbd036e37240d981af1b66037c4a08dc1125e36c403d80ff1b6e01940ca8c450d4124be22684451b9a24bc6e14c4581fe253682f8db692831aec6de81b31b6201ec0db8dc91b5e03fc6db81950892135444a8dba925f0e1434346bb9b5e03fc6db825101fe36dc0ca86bb0ff907c60f8828881ff03fc6dd492d81a202f424740ff81fe1b3607280e106b336cc0078cf081ff03fc3799097125903fe07f86cd06b209d46da87391b720ac4861492d925a24bc67843bb85620a341dd492f82861b32496c6cd1b96097c6dd8db505bb03849d440ff8d9a03fc13ac25f1b9503fe6da8dbb01fe33c401d830b06b2038403886890d560b7413a8dbc85bb06cc8c98dae84eb038415a93ab05160a3449640ff8d9a0c2c0ca800f04ba36cc6da8daf01fe37340aa82750d663f1c0a28db1099606cc8608dbd02f6370213ac6cd01fe37346dd80e51b6a08dc1ac867b05ba36f413a919f125b35dc6dc42dd9b76034418690d90bd2169416e939b05163d223d9c3c91b811b3636680bd003a439c6d186cd1b6606bc6de81ad1b620d640f58db9067e070c4a6435986b2091405e80cf21150d660678cf11b961c841ac46d5856e36ea366c0cf04790af66d18db281ff091407f81af057a36ca07fc14301fd0b0e34486ab1bc903fe6788dbd0586368c6d981ad036236c46e4844d01fe1aee0708dba857b06cc6d8807b028633c415e86cd0d761b52366c1b71b9211340d98db100f642640ca80d1019e33c406f82bd265a1b346e0471380f6418a37aca0d00fa25e46dc46d583c636d207fc0ff00f606541899062857b034405e80c9057a0b0c6dc8dbd22a60542366c07b0f9e1a6c265803d031236fa35dc1af036e36cc3d98dc88d470ac46dd435984ae36d219dc3d51b81082e0bd8dbd001e36cc0cc820b1b6e0d6436c8fe7028a40ec26584d5067642621acd05f2339082e0a182cb01e6422a0bdc20b1b8a05ec1298dba837b0f346df417b80ce003c6d98199087a039c18986a30daa1acc83387190e121b1c15d8331037a0be40bd807b0d9905ee0bd86bb212639fc1ac46d5801e36cc0cc806720760024366c6a1056a36ea351c00f1b66039c0cc8c01180a3f9c36487071f8e06f4198834f223d0d6e18981db04920afc11686d921363f9c8408357801240ea105c313001e36cc0cc820b1b6e076c12482bf045a311436c8db11fce051426584d5067737240da855d268909d607282b5062607dc0cc828b054a1a8c13686f30dde1bd483387050e261b247e3833106ae06f417c8e908467)) (q (ReplayFast.packedGroup 6 0x40ec0d482db001211ac854400d81563714073800f1b6636bc0cc80631b764bac0838dcd001a37043438f59035a370c6e490cd0aaa4352006c0ab1b8a003c6d982d91b8636bc00684d51b92050403d9048828336ec9758daf00c6003c6d9819901563714073843d0e661b0c00684d51b92132c0838dcd05b2370c22d80df037e154c2a8400d801e36cc6d780ab1b8a039c6dd92eb087a003450683cd061636fc64780bf048212f2006cdbb25d636bc0558dc5087a003c6d9819901ce10c40838dcd05b2370c22d807d001200346dc8141077e0b242da90670bc21b1c0d890db1b91041e6dd81671b8202ac6e281431b6e091c0834167815637142208dbb25d6039c0078db31b5e0664031817b1b9215540d486cb0d8619ec3998f8f00fa00241268db921be36dc1859394815736ec0098dcd1b5e003c6d980f30336372422689171b6a0664031806901be1b349758167015609846db8315233a0d6c84d8dbd224a4202055c0131b9a03cc873801f1df24fb40554167a5d61b340098dcd1b5e003c6d9819b1b9211340cc8dc102ce135400e8051086236fc7f08db704c21bd4185823e83531b340df41678026373448b8db501e6439c122826103b5050e0078db305b2370c1d88dbb037a01a400580511d96078c15f81079b82502c0078db3056e10f403380e702863e3c33d8daf033242a41ba87cc820b069c6d740ffa0fa0ae2055c0ff1b6d01968638db08027372c2fa8455002602fc2f240139b7617d422a80131b8e179436682af059e0b241668dbd1b7236dc188824d1f9a426c37982d3051a36d448b8cf107ba0f5c6df827b1b81004e2fa8455091e12346dd86cd01be15742b28dc91b6624bc0ce80ab1b6e0194126810500260b3c1648dbd1b720c4419382ba8027178400980d4820b01a4056d03719e102ae6dd86cd01be01ac1669163050a097c2f08245268d00d62468537091d004e89685110b31002e2338dc102ce36c400584490886041c6e4400b9b5e00d407c8021004e037c0558dc90352002c0098dcd015a118406a8105217236cc80e8dba820b002c0558dc9002637340568105035236bc01a80f9041636cc0cc90648027004c6dd420b88ce480c6e0401388ce37041058db70b1e02ac6e4800b020a06a46d780350042009c123801303320d646d9400b8352082c6db80ab1b92059c6d88daf006a03e42908dc300fe1c4c0058dcd059e36f40d290ca80171c4c0b38db1015637242908dc30352082c6db84671b8236bc01a858f00160fbc6de85a7058e36e20d4c71308ce37046d784d31b8e132c0558dc90042009c0d481991b660c641acce3f108d0c6606990e0835336bc1058db7062a02ac6e481671b6206a435c8dae841702ac6e4820b058a36e41668dcd00fa00d46dd86cd1b5e018c1658dbd034a1a9435a81671b62119c6e085210f4e370a105c20b19e200b40a1823c8417119c6e083d50156372408281671b62119c6e08daf00c600d407c802f0042009c01680df1b8a38fc2298db301aa06640798cf10a42370c03f837b0d3a1a6c39a803d00760fa46df8db5080a46da0d4c07f020f14846e141058042009c06f80d701ce03542298dc481571c4c0b38db1015604141858e791b7201f46d781a708ce370426a803501f24192082c1a91b6e02ac1658daf034e119c6e084d502ce36c40838105006a03e40168c030e26425403e807f1b72370c8e282430b6e0c7431540ab8e2636f42338dc101f236bc055846520ce06a46db81a709aa059c6d8810500c600d40169095057636e416282431d8a21da0d4c1a91b7502b6016807d00fe36e40568dc2835336bc0d384671b82135401a80f90d9a06a46e69065005a01f403f8db91b8616d49dd41a98d9a36bc0d384671b82135401a858f048e004e3938013077d068e224932c82cf082c6de80271b76059c01080df034603543508db708ce37046d78319087a06a485c8cf11b660edc3c74319841636f40b380df076e36ec36686ba841736ec3508db71b5e0c641ac41a3834637342338dc108b6118422a820a86b3059c36686a11b6e1aec2338dc11b5e008401380df087210f406a8dc501e642e46788d911b65059e0d18dcd0d4236dc6d7819f01f20b3c1648dbd1b720cfc1ac816683471a846db8daf033e01ec2338dc1006a163c22587171b761b340d186d519e20c643518dbc8e2f119c6e086a11b6e163c6d78719062a1c5a38ccdaf0d4236dc18a86d48e2f119c6e08daf01f2008401380df01ae039c06a8dc508a6113c6e48e391b851a86389815d0e3236bc38b82cb0d4236f238bc15d005a1c5a38cc4671b8200b42258dcd059a1c5e12182ef09520422389c6cd1b751b562338dc108961aee6d7807b033e1ae607c803520c51a860cf807b00c600d407c86a11fce02ac81d46a3858e36ec6dc86cd049e21e2233c02f078a119c1858daf005a034c12184bd862a36da233c46708ba37246d78439034e11446e280e701f200d422b8dc300fe418a233c02f07890eee6e484dd05710d6635c871906323fe20d1c6cd0b1e068c6da8fed220637121abc24d1b75082e1ab8dc4816b100c2988524815b16d41444035855e00b44a6824305de0c2c36a8dcd077637041ac85a5129a02d405682af005e006c0108027005a300c11e82451b760ac415a8db91b7a16cc2da831d0c56370c6d7849f020e) (ReplayFast.packedGroup 6 0x12c0a8446b895a3ef2233c1f725fd119627e85530a06277427b90091399111e80d8671025a438a218c4fd07364812213c6e9084d0fbe1cd839916710d0e1a18fa50692267a1ddc8b3069223821dbc351069626c21c1c06d26450d863198f2886b736042048d7e86af0d5c4b6839712d10d6602d80b686af0e6c4b4434581da029a19dc0e10d1a4622193c2550dd50c6690e87b085b30f6c6d241038206481a161c1d11f810afe11c835d063d0af627d83b9248e1eb215dc5c7092d0ae62e593828147014c051428799620f1a13bc5c50fd909d60188281050e0b248c3424789fe4092118c581001908be21286ce803700b400d821e841717247d941ed8b96085415641eb8b96180208cc5db02310786313830683b71ebc33841cd85ce04b418341bf8c12181475841bd80b2013c0ab41b185ce46520d6c5cd055906a629a856e8343021c03582cd2465066e26f83db1b1d041e2b9878a820b170c1c185b881ff0e443c240e785c60d3c101834504e246a40ba82fe81bf142476640d78ba617b2059c4f5243102be1c89368815b188c8224065836e1542006c3f90ba9002e07780a0801317349804007859e4312002c5dd0bca116c2df4001801a05440028007217200346788dbb0676000415a8dbd056236e41598db70162001c06b80c101720034678800b18061ce418d831d2576132c80c94010d110006003800100ca002485c4065801a0af2004c0091b820034678843f01fe3722004c007001a10f485c82bc800b00340028cf0800300346788001000b09646dd4001816600240008db7000a36bc00380d7001a33c4030902d000600ec8318db5061602b2002cc0300fa01fc03d8db91b8636c40f58f49238a171c28e866c80030d5c0048daf000e035c0068cf100c230046028dbb015e0004344868f0d220194364867b1b660b4c0cc8f3d0e660d4403d911e80030d5c00380d7001a33c403880b300020012032c6ab1b5e001c00581cd12c60192057c357001202bc00280b3800e36bc0cc8db32172069c6e4800d19e20f6c6df920307be37043458dc6800b36ec1ab8daf000e035c060800d19e20184840902d112a426c00284cb045e0ee43d940af9b5e001c06b800d19e201f403d80af1b7236c41b09040801336ec059800d19e2002412a824f020a36d40f18db68013001c06b800d19e236bc6de81a500121ff46db4009816600346788009007636d4056c1e3000e02fc05640099b5e36f40d2800d19e2018400380d7205a02cc6de8daf00fa00040048db901be36d40f281050586039a082c007017e00346788245049e08ec6db40e7800e035c006807119e1037e6de800d19e200246d781a5000e035c1898104816736f40598db701ce037c6df800b00fa36e40f5807f1b86001c05d90031b6a00241858daf034a035c0068cf11b76041681d903f2751037e073807b1b6200241858daf000e0034678800b01be041485c8db3215a05bc0b64105801a0f6c67840e79b5e06940068cf1061619d46dd40b3844e0c7a056c2750475004e27c84ff15f1001e0038dc1015a004c22e80e6802702cc0098dc5000e3704006933919e102ce05680131b8a001c6e0800d19e236bc0d383ba8027004c0038dc1001a33c46dd81051b6e093c3668fcb1b7e00f4059869f0e6d02ce0038dc108a20f141bb81071b86373406f806d0342066c8558db90b4e372c0598c0307d6101424686e10bee06a46e4819d0ac636ca0d4c5610ff106866dd81051b6e0acc36681071b8601fc0068cf100c202cc0038dc1049e3f2c6df803d2059066e6de81a51b5d041e0038f591b81039e6d781a71b91001e00380b3816602b2003cdaf000e041425e4007820a36dc0738dc5020e00346788dbb049e0acc118904d0d121b7439480ad0d9a0f5c6e38071000e1fcc1df8db3099636bc0d38dc908a64382083c58f00263732056cdbb020a36dc00680ac820b003467881071b8a0cec0838dc5020a034c0068cf11f924bf2083cdcb020a0b146dc807d059636f41668dcd055e36ec0068cf1020e37047ac8dc3088e169c0cd825f234a0c2c6d781a50ce9066e6dc86cd001a33c46da825503c1041e08282c51b7201f41658dbd059a37341578dbb0d9a003467880610896066c0838dc321ae0dfc20985a50752068402e90a91b6a42d413b4107820a0b146dc82cd1b9a36ec36685a7020e091412f939a820f04141628db9059a37342d3819b1b761b34083939b03c601748e591a4833700340cd8cf0820f003412c8cf0820b01ac6dd800d19e2037c0838dc520d6370c0d48dc104b204120d4c1071b8a01ac06f845101aa00ac3694105820e37140358dbb01be0f9c0828dc908a60a1406a8db9002637342d381a908a6003467893d9091d06a60098dcb1b721b342f485f71aba16f46da825f0fb504160838dc51b76372c0098dcd020a0adc366800d19e2018473786890e424ea46da41079b9606a4083400f8562003a0d4cdbb0d9a003467880610e4203fc6da8dc90076095421f81a91b9a0adc0828f591b8601fc81641a981be117c0a0419b87a236fa0bdc4130919059e84d9168828714d41d2414180da035401583c4820f3704073c00d280502ae0f6823c801f0a3416b400d9b96003c6d98daf00c606640558dc501ce0034122826104c636ec6db8db525d60c548ce86d9213640e47f386c90de6))) (q (q (ReplayFast.packedGroup 6 0x239e0988f1691cb070c1b5481f8b7216fc16493ae901b0b1c0f847cb81a60daa3b2c2cf06d51cfe3318fe2807f196c8138629026200fc345c52f098d12ee1cc937a812312ec0488bdf1b2512ee6cf8f8507a23e4201fc8e50262406c88390270c4640a418481f705d618a47fc82f30722017425d828b1e7a1f2c4b6876515b62554560846d0e7e1634044876d0f121a2c4068ae70b463bd471485f11b3e093401f8eb11bd23a5a406c59f03d51a2e24483650b960aa42cf868a8ecb239409883091ff2406c81386290c460bac814910700ba12ec79e87cb12da0e0c1c881f70a0620342818a5d14c64dec3b286410a8249b452f480d8c860cb49bd89508f9700cc40687cb104112ee098830900ba239480d9107204e0bac7fc88ed0976207c01947cb865a1f2a25dc1310722409c311902905d618a44b6837f157a12b44d68adb08da239c8a285030c5e022c8a58c1d097631fa476c131061201741c888e52036441c8138623205207dc17586291ff226844d88821006625b42568ac111da26ae236808b0e7d268609883092036441c81382eb0c523fe44d044ad826214f40e484ad0325268602e839103ee140c4d59003006625b453087651342150499049ab93562032530ca5d1357190c9bd49a18a0618c42c6937b0ee21814321879113420d4446a48e58262406c813862320520c240fb8a6115ae2394321839115aa4dec2778f1691cb409c098901b14c2188c8148ad711ca3cf497748e582620c2481386290c4640a456b84c52782239427789ab06a22b54805c1f727153fe6174902691d70d3c475424b8ae6092a7f6c53d09913f860a7856a93530d1c4d4425d809e097487380bf24c93f766dc83749fb73e1c7ca83cd1f4523ae9be811511d53cee15882b71e753dce03d906c9ee3030c1b348178c9e13a440b86291c9d2dce318863316e5395e24f84c69c9f128c8f541a380f6068a724ce4909aa13447b74e499ee2134c7b9495b94da2c4c196895a86470b9c191495f9c92395c2d38e4e895312a4253803281fb29c4590832d12bd00fe06d803f01f93f3627a84ff12fd092e3b8872f0ef6162c1f1824b0b293f0632690289f7b10a47254fb794260d3c47848d186960d1c4684fb3890e17f27bbc66315d53d162e3858104fe16ea79ec21306113ca604291b29df306cc6ef4b49966a0e6c5a44ecd86de0dd40e880069d8315cc100858a9cd715fc2c08c449c1339ac1e28f590b7a19ac7044da39b463f6a758d0e7017e08ea730c3151cc122c61a388b09d3b221c748c93f1cff07fc100899e9cdf12842734b4b87de2d2a735c57f0802170271cc66b0b7d16c631285b10a5105d67a28df905223d8208bc03f01b60a4407ec0fd02ea045a70cc533032537a6184830504260cf410d80bd1bbe14cc6f44de580fa0ac48404dd1873e48ac8954dcd899e134472c48678866219c21646bf89e63fcc35f83e09b9715cc8aa4dc984fe16049a94dc785de04226e2c27f0b0207d26e1c63126cd370608580de9b7f11c42f84dbd808241c48414dbb8932037c284894d188a0df42604db981e2086a6dbc019276536d61e28f028a97152c9214db3a4260d9a6d8c36502b136be017801f0271368e99788169b2329e4196896691df28444778115159d363610682150065360606d82d29afb036488a4d5d89323fa2481cb3b022a240a678d1c50549281e5348af48ab3156473548eba2320bfa0f8c6230c3a18a40f848cf919e0d1c1a788ea93f3140c4fc4a05869e0d2c50248c9a0d2281c4644c7f905a14a2503d0690696281a63ec34720253116090812f00651b3607a86cc906f0fd441b4c0581b64eb2601c63f1f7130060ea93a294eb143c0ab4a0d8b864de23ecc4430fb11ebe30c87ae939b173470e496d8a764b3a1f8c52d07e125a62e48c7c929b14249e4428580d60a1243dc65310f525062978e9c80f301e46e849338932448230ac6330c291f0631d87c0925f12849a648e18b864c62459c2c120fd0a3e330828e910f0bcc49948798a664c22423c5c923c51ff61e1918b08651fe62dc85bf08be46c23f9c19f27611fbe29b856e8fdb018c0d290a88f9b015c1bf841b075105ee227817a89bf18848d0419b8336137c1eb83d3079e36020cdc19b0f9a0f741ec8d8c8f9b3ddc1ef8d7c8337066c7bc47b38a6a14442b347af8c3e189c14347a7859609023d0c39f09fe4f3a3c7c13101bd1e2e31787b1204a1da430391548ecb140c89a87610ec61db43cf920122a91cce9618fae8e5319241dc857304521652393c72f0ec91c7e81286550c16458238cc5c927051c5e36191d68e2715c42c346f58256056a375c5131d291b761e686a28dab421c81246cd88aa001a363c6310d8d1b2e1e38f948d8f15cc91246c3a3fa161a35dc3510f611ae629a91aa8d4715cc2c8419b83363e32350c05d0fde088a34fc3a50756015c7ee469d88e63eaa224ca1f14ea0cac59743bfa50a2cca115cbc9179e174c5e6414580f2018483c401181b200dc03886890d561c7c03c8061034e112480584d5205a00440a2822b077d1a6e583811511fd0ffe9a683ff01aa05a62a781688d1b0d440458fb7053d1a2e1228979217919d62df85b9059217922f6c53b098117862b28ffa8b6f0b8c1a382fe81570c8c19282cb01551556132851d8596090a0efc1df110d12f696d8302895b) (ReplayFast.packedGroup 6 0x39ba54dc4810fdd2a3e20085b893471724407492f80aa0882473c631221d220e02e849e815304c4054888291cb19ac15648b782623b2245ac13120351c4e389862a913302fc7e7440b82461702010c0210816101c2068cfa912306cc947451f8a7a1bac0958513039615a428f818c802f005c72b488d802e3ca240bc017102d12a600b84a89117005c7274889802e3b32442c0171cd5220e00b88e490eb005c6dd486f802e3632436c01718891fe600b87f887ff005c1ff46cd802e1b32213c017084d040e00b81028233005c08c486b802e41aa432c0172005001e00b800690c3005c77e485b802e4c9a428c0172691213600b892e9083005c7654825802e4c5a410c0172625206e00b92c89027005c8724807802e454a400c0172155025600b80948fd3005c71f413f802e04fa275c01709d5035600b80d48067005c019449f802e127a3efd2170a551f5e0fb911a8fa7373c2934609873e18243af47c384b2351a3dfc5cd092d1eee31d82e725751d8e1cf87a10c13181c30491290b0d1d7e92691ce8eb3042c764473f890214dc3a346e98a7e4e1a349cf111e7915662e6809f0555119e233911a892314bc1adc6391eb905f600b84a920aa00ca0bcc62b0247005c37440cd8a123c5a05dc01725ad01b689591fd243101ae0eb815880d314c436d403f874217b2011c0170266048a010c35b19f1005e0be884106ea00840118017097a052c1844023916a008200bc021151e40240bc8021151e1a4c2a08883201218dc74184910a2a005c409803f00da01a432c86210ebe008c2988f930fd101a6428802100d601a46d4859710d61f4c1cd917a80db17a40108e831dae4a44436403f9106033405d886f091e11cc89b83151b5200fa012c3d11e09005e0108a8f0922145401086931d0618dc40d875f10ca01b40358025002e0eac448803f073648d2248c021151e220c0fb929711ce042c24888651132224482b9050892300848048874876f15ec8ee413d8c0a183487c40c9873638d2010c8410cb6008406487591a5e4a72064c8831082008423180c91116218427e80cb86ea453c0dc90d08193220c420846306ea06e4281855b0ec61e7c3b0874b0f5a1954442885b0c124942011c0cd004a148c38d8eba8043008c54d8020807f01b40348f1325ca2af473840218046032424883b700460084034815709de210441281790612406c01f81f7027a032c3dd834b21de1f5a065c0cb108112461db80230042210406587de876f008c064928b004701b4034873f10823c44420806902a207240dc855902ae14642778883076e36a401187bf20360c1456a85410922190c40d47bf900e219408a87c28e7f36a40cd4559908201a40ea8150876f21041db90590f7d0ede430806d00d201ac01087df04ca36a40cd88411e2207dc01087df0046045440089a310420edc445839b0e7d008e03680691a16388c70f83d11a1d0086010817d1106008c444855908da14c44264889804619a40be875e8ab3223403580691dde09446b44023848a01ac03490bd1112008c2d1417d82fa2102010c841004205f60ea817c8043008403585590a3222dc56b825904a23bc22acc32d10360cbc03581b1100d00860108a9b019205e419681312036204a064c5090ab23c5a010ca9b110613e432084cb10820324034802102f22094098816d02a206e42488541113d2b0609a8e990c52130a011c01700462b0439d821e95af01a40358d4f049a35aa56ac06d1add2b0600b802304412226444825122f92236035806904b222324d1c06b00d2268a55ec3db1a351c5e1cd85730e2d2a3e28b8a8e9537144c547c84100d229f60ea815894c714bc78548158b362052530ce491cbd297e1c88f8a94bb027c0d649ab92321d3a40cc6611031156609885589347084c13249198ae64432476c135266a4f02465c633243522de28084fb10a122d68048178911b09346a6488980d245f41248741849a34da39dc5cb1d751cb618983111c8d1bb62b992ac8d1714d42b344ad9cc23bfa1dac52d1eb90d5677b8e59062238f214ec2770c4a3ae2137c4f51ce906ee7248e5c835718c48fa415fa4d6266c1a888ca81cf1dac3ba90930dda1bfc07340cb815201a494b8c010a1205e2054d027061223b480d82eb01524b2406580c9220904f63208643102502a679e8309042e409c314896d095a02a41bb88e70a12145428984ef03ee406c01f8245116a22dc4d18a9b111222345d38b4d1726278448c808b000204f41c8868a827b022c23684110e761d0439686ed07ca0f8414f829d0072460c1da82b101c209bc84b8de502be150c1aa81bb027a06aa4d1c03f1e7a239c28a8309204e18a44b684ad116e198c0fb908516b92686335881e91b30e644d548b786920d2c45e48b59e7a409c314896d095a239c2848513007e198c80d862f116a1904321928d151e29f44d188d908da0e648a548b586123cf4813862912da12b447384ef007e198c0fb902513420d241a588b5073222da4d0c663204a0d241a5937b116d239647290270c5204c4184852f098e254602e8dd491cb409c4768131061223941758ff904320dd40e881c906de18a4019896d2462189c4a885c70b7216ec1fe915292a318a440693591cae400c63f48e5a7ca2544098901b06123cf410d836f11ca05424a8c2cf06dd23b6098901b220d)) (q (ReplayFast.packedGroup 6 0x82632186530412286c9e2922e8413286c19587f70fe21fd450b80af11860cb41f885350a26198432186530c5e13ec43891810caa0e441cc839d07261e743cd84c1140e1db46ae853903b20b9456a82088a7319842ba8587250619f21f8c0af0c860fc4196880f1f5a198432a879d0eda256429c9031137a457447945399f5a19543ce876d0fae1d2c33085392061256632980fd22ba2562407c3f11f5a02bc32186610c5e19543ce880f0776404a407c1310ca63cf49c2902701f91f5e585915d15f114e679e810b165646621f8c0af0c863eb419588c30caa1e743179367140103fe7a08bde81d715d4330876d0f26456c2499140815f02bc0e5853901fe04a418292ff21f6064c0c68ec90c52189c412815101d637a405283f507e20f241c7905b101d03fe19580af0c86285c50d84fb0ca64f14917812b0a2603fc7f647778956457457846eb839614e40c9809920e61bac289915f1fd9091e81b8afc816707dc52e40af8c8602bc00987770caa1e743b6874b016639f412340b38c8602bc05987778cc2194c3178afb161229bc24a8129060a0c2416f81f716322c5c2bd8776848f19843218653048e48bc57e87d7061102ce32180af002619543ce877f0eda02cc816899722363a940fb92ff207902ce32180af002619543ce80b31c9e2c2a059c653015e0cb45578643002619543ce874b0f360cac330862f20a2042c4cb89c101652abe917895902523cf45574af195fa2c2c9578af0a06f48b4576502d8e9639f60858129065628548288a169c9f2bbc9268af8815f3eb432180af0d0319543ce86610d0102be32186550f3a1dfc3b6812b0ca6265c2ba918122b602bc0fb8391207a15649168a06932f194c7278a1b1e7a03f249ac52d0e7502be0578e7c801310dc4208008925724ac49a81ff132d02ce50b8a1301662852802c63f048d2cde5bb8dcb166d035e23980d69f6f2aac13889b69e8348b47db4efd88e62d0a752d1810aea1e140fb83910ab12ab655689a89c470f1c1c384c08dbb174c36e80d68f8318dc3e047638b92401237ac5130de913fe27f876296e70d2477e4ac18a7a2b022d8c66b0b6120de298883694e718bc5b9496d893a25b24eec6611d490c6631883188c07018481641bf8c0606fa3e0d0ff0f810ffe25083fe8677096419d432780760c9a4e7c0e5273921c627d8870935f03849d544e381ea138a474ca73164d16b647489dc876f19141db45598ab216b470148e98a02140c4e748bb91760d441a488e8917726bc1a588ba955f26dc1a48aaa955b26e41a888f4938315d44e048f791ee0d2c557488f911e2ab24e0c49526e63d024dac9c106922aca479c9b706a223ca478c8f106a226d2554caa90ebe4662554caa9069623c222cc5cd27e5100e711840301a23f4c22c50319f5a409253dc39b14f52aee1cd839915750a4e31d8359052602da057c0af11d92d8e95c8b62a04f07dc8c04f71818a3dc280ccf2b2049400e247842e903704c499a9196824b049440d83089baf3d1c13c8f249353375c57c40bb904a02ea4ccc9a913320d2450149a9869a26a2558d275143923e647c8ab0943f483c50f48f9869623e27fed3e5014902ee428802d0175230610b90c8915f48dc457834911813fe608a8b2a9f9f13fc27a8a3c91f728741a788fa97bf2f7c47c4fcd830605420f6c09903d93f1600e820d24ad39662e58e5927213cd679a8268937b26f447c4a7394e60cac50e48a3869e0d3445145df84d609a42ef82cb06dd28262508523242e13920d9cef9036626b67e9830482674cfc83740238266085c107802282670c0c18481331049266e0db84e48efb26b450483491335008e41280230609120e24182130ef93e4e72c82a69e5303b41544f139c463c5a697c5cd1a5d2ad628484990a7600fc43680de937b0d444de473f8a261cfa4e1c9c306922ad2785c60d09653bfe2968c7e9dfb0d441a688c09def0b8c4754b6189f614045b04a1b8656286a4d6c347069a26b2777c04b03253b5e03a826a9d9b25e41534ecb812e10ca764c05500b2064a055c6270155397e2528e5e9d7712a42914e99893e3a62758c661132125d67e689749d3321b48cb4e978a6a11848d74e83823217fa735c663159d39861af831e82a704740a9401380262c2427a8afa9cbf193c9ad4e59a4620aa20f5d2c103d6395e366836e88fb121423e80d483af030406881d69c9f26f41a48ab09c930d3c8e94e479ffa4c1a71fceb91779269e296866c87770eec1a58351134d38f6018801f043d116644f84591c4505a6250816883e707cc2de404d82aa05640268fc48353144c0ea81a89c6b298c9cf889e9c47126c080c52f18fe04042944e1f8942153c7814de5817a4ad26e7c887127d36ee4c68da9865e2932315c5230cd218aa4bac97509f225da409c6670c0104de69b8812824b04dc0924d938a7635746c6c4c309820e844364d5d8a76127424f886d07461322685c551036a14a2497c2a7125e0aa2499c9331a1534de9e184c29a170ea46ae4c018936300267dc1b701a91bd60e586f4988b074c0034125824a00ca60ec2ef0649300631c925d05452f7e1a78a1a974f19845de4b938a823aca5a6c1f7021616da0e6c217039913ae173901b09d60c0a573c48114ba0024927843695b717ec2ff85c91ff52b5e2828d5c95ab0d449b64abd8a8a) (q (ReplayFast.packedGroup 6 0xc241128f11097a23e46998bbb12422e745bf8ae307361254331834b21ed037669981f7044a352c06e89ad048a0bcc1128d3306721c1c34787050de6196c47c8213042e07dc46193e50bba02845178d7d1796223c6fb40dd935a09141798d3306721c1437987010d56196c109825f042e146446193e506ea0dbc05081c316d6052c7f785cf0366258c08b80dd0bba256c1b5806507920abc57881a305a63e3c18a8d16943749f481249ad935a0bcc50d8d570ce20c242d189538de2254a6abc9ad1436168c05881589437167432f49ad935a286a534d2cb075526b64d681f7044a29a46a5cb9d16fe21c45dd4a698b3a29a269ec2e727260c92694cff506dd1b167c38da526be0f6c9dc8fa284773c1c1e88f0e844b089411d86c5227e345632982f304ba196c5c785191e4a3d941268fdd042634547ba83112686375a68acf251fde11ac6eb4d1384c63f7211dc23b0d8a09ac17982250ca608ec33883090d8a344c378c1d5029605fc5c78eb51d0e3694771819f1eca1bc440e8f47272a3c92689c65312a7196c28c81588d8b34cc11242d3866209e43808d150d8a34a211dc2250ca60bcc6998d3d03a207545c785190162091410b820f04260284687868f0e0e0cc41858e87062a0c4c792851d1ee902c60ea8519171e36941798f6504b202c40de8e8721c6463c68940b19eca038412c81d503860bcc1458211016208ec79282b305a61bcc382833108d70c54743423b9fea4e5411d846b01a60b3498691fb1412254a384c0e105660b4c379909721364dba058c0e104b20bcc18583310e0a1c2474386f320ee02c41694d3d82b208944d6c653135934ce32985989a4b3a1c689cf25062a375a4d6c65b0a31089632d8225135a2ed2687cda51afa37ea3ddc2e70c761eec6588fe4844b089455446939fba1a4a686c25904ae094475f4d019a7634f41e68d38980b30146a64cf586123c4425e4c059a8e0f346a445a79ace35c42d38d56974b0e948b2842926b10896112859c834734046928d331b4236546d580dd0345009601283db07aa3c02012c0251e192e366f083db1bb900e601c803700012dae173864d06492cae6b08da70b4e366257ecd63079a3592578cd131a4e35240d18d508da31b446a54ad584d226a628e836e91874ee432d88c1118612244cb9007018e113c310861f017626a41c742258cb60892557cd591b12169c6bf487f87b60f4473845558aaa0dba2e7c87f0d1e1c1c19c438180b6017418441179ad234c46af81171a1d08961c0824505e60ce438087050e0e1c2435586f30d1e2aa44608819044a405c80391070c42187c05d837506de070c2e7819b0f960f22556c3dd07be35f46f7481984c61a4e25e814d0611173e4cb93b9089e0e3a28dc03d1be1089634988c315aa173c46093e50d260284122863b05e60dd41b781c3029619b4182901b10fe441c11281b30c52189c17488250a3a258c03c88190786146c1fd8aad01aa03741578aae9033206429548c3a7ca24b41ba836f0296406c4614ad591824f9434980a1085e021c1fa80ba955f2abc6b28d2d1ab6045c6864aaf879a10f4972916f1b09258e6798cf712c633d2556cf371eaa301467e4aa98cbe29a632c86231e220c121c0c3a50a620e02517cd9b1ad63e3c6d3438191820eac1bf8381005e31fa50dcf11061121fe6f581639afa058c000485990fe2162504cfa91eca17ac7d14a018c4e0e3a4e0c75d0e9109c613889d2935b2e1c5d18bc1092a4af24d4c421083e125a4cbd1fb06e9256e069909080cb06dc3e5806492b313bc0549009200e188c182913d14fa23e690f91c716d5230e3e5848e911f11cc5c68b6b174a21c61cd92b723ad206683e838e901f18cc3c887710736161c30890f68fef48ac77947f188de1fc23fac3970d7d1fc61cb83b90d7d1f5e327850d15791bae09586ea8f4320dc41040fd8c8203f23c9c2550c051dde0df902489f3190427c90248d03101c2068df4815f02bc53c454587220e4a18cc79d0f3e1db418c40af815e2cb229cc5870c2212da233c4f50ebd03ae0428081055502be5919285015e03ac1f88467160d11ae6ef89ac88cf190c9e243f18a761e3a0e3c1c71f7d0e4e28484990bd903ae07580af0a1a14b42a28a0881d703ac32992fb015e03ac281865314de03fe09880cc81d7190c3408393015e03fc47c86430caa1e748c081f71552142407543938cc2190c81280ff0252190c4cb86550f3a1db423340ff81fe190c3298a6f143648bc3d08a6881ff190c34080af201a190c32a879d0eda03fa075c62f02624f4407542e59f9e28bc27c8a30848f0e445314209851a26ba07ec57b057902be05786610c86194c10482e5048e2c2c07e8afd092a13d458f8819204a0b7c9b589bc848f0b9410480af0c8618bc12383f1072614e43ce865509ea26e4588828f16190e4e2ba864307250fc62ba86610ca618bc1f885390f3a195427a895b26d6223c16f846b247114e63308539092a223c4d443f18aea0e4e57c8b0315fe174c15e424785ca08241f880af0c8624d412387770aea19843b68aad0726446a123c2e50c861ddc1f8820905ca24d412347778f3a4b9c32a45398aea19843b6879322360b7c79f42478aea1db43bf85870722091c7db8e7b12d10e4e0fb86430c5e12549e88792848f1d2c3b68777048d0b96104881b07e1) (ReplayFast.packedGroup 6 0x33f41488d5e90970f6c1ea8f4c85b30b6442583dd07b2367a425cd8707be3e1240cc81908da11cc4b74819930a11bc4b547cb9eba4c3a008d05900211eee37883a51b6e15f409a8ac11106130a385c451132d0b667c382d91f451bc629e853f07491b4672b83748c031c641d4401181520042206c3c30da107ae0f5837487f70fec06a4301a2e60dba08bc31501634b9443f80b080cb019479040b19b2e346a032cd5107b63c22008c011061244f4032401180ca02c4109909d022e00420d1c08707ee02ea08bc65b022e2e3c28c826305a637ec0d18489074a3e8c7c3840d079a3e548608a091695068e13182d3022e196c5c7851900ea084c107804f060218041d5802f0afe068c7a4836e8c033e8c7c3842f079a0f0c7ca4301891e031c22a9187017509e67a485c1000e0dd2117cd49079e351a032c0b100ca08ba0d1c3a510821752032c0b1002218ec10780650b863d741ba865b27ca068c13c85fb262a1804385814b2182107c37841a386ea070c9f2865b06de170c109820f1182165c12f851902ae047c18081a3220e02ec08c81230bfa461c5068ffa8347170c1928f490c3e14ac5e98a0d11110196058820f00ca196c134870b0a322e3c0d189a88e17461456a440b891a115443580c708151bc65c7935e8da343042e040658b3202c412f8213041e230400888c316d60dbc88380bb00ca1b441d285c51c391b462bf819b078643047a485c08cf319e46a683dd1e0919e61ef83d91a8d019600880b111820dd412f8b6b220e02ec2bf821306de083c0a583050c5201947a48679074a31342ea4679802215fc200838e81631a4c0584293968a2d645c192ed176102c636880b105260dd2058c0b10da209e408f812d0022170c1ba81d1038607ac33c81190052087a368c0110162167c32d863b1eba170c1ba81d103861bc40a590070c3e44ec36846f18c763d742e1901b060a441c31386d182321aee2dc80db0bf919e68c7852a816302c433882f3061219e44a985a30cf302c467a4005800a16ea2d3ca7b14fd0b26164828081630dd42ce8aa9016114ae2dd85bd010e048a28dc1490611105669f8edf07aa3b6a119c05b075503767a88f5e80230374008823305a744f432d837506de406c0e1910705a61d942ff42d38d9a1f2c56d4233802208cc1ba826b05270c0c13c86710c46196417986f08467004413c811f00b20c04119865b06de0dd4107814b04d2197c5c78ad5063a1eec149935e84f30c14311865902a2075428c815684670dbc06e801106ea052c32f81d500b20bcc0f58fef171e438c85e8d2483d744440f540db882a2a52008c0111a2644fa008c01101b608be338830305d2155206dc36f0366037400888c127ca084c050836f1fde097c2cb865b0a322e3c17980db043243040cd83ab106e0e9210cc2450bfa17241d280b5043201dc18a90af1d01036e31d86cf01b6107c1d240118022167a06dc2330bd20bcc9dc823b01b608666908211862a0b4a06dce170566173c01b851a816b353c78383db1e3d01de128827906621c1c3478d7d1bc60f6c6f34011802233d2032c95b0791004606e80db0cb600444ac837506de08446ea801f078e406c694830512a218a40d991071fde074410c802500ca256c05a80070a5601da10cc36f036618ec10c822e8a572644128824d1a2e35946b88d6d1a56163c33c422f80ca14aa108c0590296438c119899081b7037410886ba80230374329801109de405c8038d290c460c1402c8375045e087c534918f0e1600c40ec83c701b50ce612682510b4d086636886ce81b713bc2f4863b05e6066c2fa86cf0da2086440c82b3049a0ce43808705209a1bcc11682db062a038406d8cf2903313bc70b884b155d1b4620a9220843313bc368821907ae3cec70b422f86de13bc1ba81d10386405c31d822e8037006c6a683d31a91006e1eb83df1e19004606e801b202e401c6948623060a016435d8159043e29a48c78031002108ce119824d04a235aa119cd4f04b23bc2008d017200e188c18283c706de1c2c0e186210cb6194c2f482f3033617d411d817f00ca256c1b580b500220abc595824d01c208ca11dc23b1a9d2036406831506223972406ce431df51aee80b863b06ea0dbc0e181d1045f1f2c11740119ad6394c7ab8f631bda094400843339a9e3c3c1ea8f1e845f172c8888807000e0aa47c9822f24b1006e06e865b0ca617a417986570422006c69e8d291e220c146ea93430c52254400f8055078e0dd41b781c31f0601941b5895b016a0abc16783328b9f0384127841d85b642ec038433384320ccc12683390e021c1435586f305b6038406d8962866738544af831506661c043558fc71c5e4f5a10cc6d10432038412c823385b608cc19c42199dd20f44775421181ba44441ba82110432172c1b781d10296214418286290c4e20344538e59174a0aa4212841d24b20896860838e81bb196c06e913f044a037447c81170a32173c34982131a2a29cc5dd89eb12422e745bf8ce523ae1d3435d46939fba44fa2e7c0dd0b9e098c89f45cf81ba44fc7ee80dc822f1a4c40c8a4a81bb196c06e89ad04d6089447c81170a3226b406e821319ca068c47c88bb14362f320d1c21311820914179830b06621c1c3478d0f0586028208bc0dd135a19648c286230606083c56a4025804a301206ec65b01ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec254802f0431102e09288c100ee102c80386210c4644ec18280bb023e0862205c07710360e9409280110776102c0fb869309c9102e46083030c4e17fa092c07710360044277850d0a2e175409285991182189c2bf87af060a02ec08f814d010a02e406180c50816045a2eac3bb015e4acc33c92390ba917fe314862305d617fa272c4e50cc62aec65c4693966614045834125802201dc28b851309de0eec09281f709ca198c3028f7715764dea272c4e5061319e47f1412591820c24181811f0c52188c2ff40778dca049400880770d260eec79586310f621d343b4830902162c1c1cd85388dcb0044591469383ee0eec232cf2b0c621ec43b4905316fa45745e2435996462ca49e9846480ef0d6409286930a0a083c10b8077034648ec30f83828a0b0c24181812d0c52188c31385048d27049400883bb164618c459484650ee61dc43a887910cc61834583925115b119be0088b23165211943b98751160e475c58a45d596fe2d5494a8b9c85a70b4c41b802710a10d6633785ac80ef085c107863b0346171416486270c3e15fc182835900ee2142164c5c50baa0b242dc466f824a00441dd866f03ee2c8c97c938a8cf30e641cd8b3a8cdf0c0c31386230c520c24096811f0b5a004405785ff8c7617fc0438401017517fe4d08c7e8b9f13743ef45ad80222cca282c63b0346171440f44e58f16203c59e4125802204c41828623024a40a4599412582620c141758629270a083c00880af222e0e0409244db937a23c430488f286a30d4447e446d827a1dda232c5730b0e372c1cd8aec87f7203453b438d8c6242321c1c5c311c216e21c0c02f0a5e100463f43399af60f447b7430f87924cf42064301a236414c5e142d3906e14c43c18032852711944ed427990a6218c44084f110e508662008efe842315fc2958fe50bc905d61fb85d480cb15fc2e0404fa5321492012c16907f62132010c66315b9004632d8021002244f480d4011804a4164008402586ea00840a480f1061241d41694011804200443498021227a3cf2008c02104223f74010821104ba013c883909d00220bcc1228263041e367410c83050c520b7c3118627104a02a403a8a7306de0d4c7a483011d4600941e08f59085e09e41ba814f1a4a16b4032829302e90c061ba814f09d1086689e8020842344fc01041db8b8a0012010d059004106ce13d876e8043196c01040b78a0a2b5c1be8932804300448048020812300ac1d580768073167c0f54021807219c40108ea92666004203bc08104224402010c0110072193c17381db203619c4010863b00ee02441ba836f0e32052c1ae80b70e420c94015825f26562162048c0390022193c17381db203619c4010863b041e02a405b80911dda06cc10c8081010e02e406390028433222c081838d1cc90246008864f05ce18ec0ed80b70ce2083c80d85c50cda428c10880911115084604380b9018e00d421740918afe02ea03cc5c52202048a03bd0e3036100e601c8077004101969b2830f158900e601c80a90042441c7ac870b00ca0c241828025085e0154108406580ca168404880590dc601e2048c0650b42441c008830305d2009409688510782265c03ccf1105b100e6010803900ef172470e4039802201942d0807700f2017404883751cb600e203cd10700f200841828211906e20920b2d29326f501e605480650b42008441b83ab00f10516280940480f33c4442c407780220c2418186290c4601e2032c06500ee0c0a032c2e900c9029e165836a804300448048011014e19c4010933305ce0044327863b1962076c338820f22ee4cbc01384a5028a490a010c0a70022193c17381db0042122431d859901521b9404840a7814e402400841458c76136c1c48850822f0e9404840b1968a2d642368bb0814f008405480a7016201dc18440b189120e942cc8f3504d20b2c1b6814b05b1029e05383050c76008405486230c52168c0588301217902c624483a506ae20647c240a781520084244812d0b460dd40a5866e80f31eac1ba4077841e01962cc8ad4804300448048020807300e46b783048073052c272402587020e0a010c0110c760dd41b781d1004219c480d81db05ce06c41ae814b12421c8406391112726097c98a866b0f95008605483a506ea0dbc0e8801112b63fec0d7836b059e17f42e182c71cb2029c16582af036602a42f484cb05e601e41848157004200e401284dd242e019403b85cf1c9a0f6c72840659bd601945c68f9f0162069c3e7814504b23a4a058cdff1c7639040b28e2c804b009408b87b48043170c33582f3016243d401088bb1186084418a8339150102c62e1871b242e38f401280b1048a084205ac679016901e67fd85fd03a2396405380790b8619ac2ff85e90996052c0cd80dd242e43d42cf8245043221fc6f587f290ff21fc2d649218dc24c4427247b5804a24841ea83db1e621ed47a649219e6e1ed47aa407785e60c5403b48c39a06348c68c8cf31a22059468f48bb80ca35346838d2719ee05946a347218c9e0c940f188170e4232c499547f38cf20acc16d86f30cf6425c8338aad0fe60f6468c8d85087e45ba3f9cd1f0fe634c206ec0dd11760f741ef8f4e917735a41ec8d6281bb03746b5488f80ba29a2337c76f0cde0b6242cc85926bd21fe43f83d91ab2358c1488cf8910739e44fb487f9ad2) (ReplayFast.packedGroup 6 0x4477681b1081a08e408f84a5241a0422029c01100a60e1c107821708d6176c140802320420eec10c811f10f618ec2e18653134e0c1c5c78829204911ae10c811f070e085c10780530b86078222dc02b07564d8a213c12305d200ca206c1cd05ce004431d8eed03623dc411b812311151006906934f0a490c1e0198401084d0786295808502462a3c0194053804622d401181cd00a613bc17380110c7607843278eed03620c1c7b88237102e32c401941e18022008c02981e120422d841dd838703ee2d8a1c5cb6316c10c1e173811f07160c1a205caf3073e2bfa10cd01b0045078601181cd00a6194c0f08387041e406c08f82190106021406280c70e4a16c42f2852a843307348108219171d0ff6331860d15860844567438b983a09740ab4053804622d402943878ce2008a029c0232042014a1c2c5730b250b26230867480a700441dd802303c221ec32a879d0c5e404c164866315ba2b3c029875f15850b26317876d2026182c3318661174e162456481f70eb204f20f0c0111dda06c425082391aee0d9c9a7920d01a2387c9218fdf0bca38242e740538caa0fe4877831903ee0e447fb914d0016007402981e105910d6655c834b11fd0d469308f12867345d47d9430f86a22712147cf5912824cbc270907a84e3459c109c3f90ce908461cf91ff225506461cf91f483171ebc206417d81a6090a0b2c4811fae3134433415ba1824ee42fc4129806e0cea056c03108b501de2c08076814b02b40528338815b3da46b983d71ed502961ee83cf1ae901de0918211010a14aa032ccb11fca4aea011c02300ca01dc094851727b9008e2828077208a019403b86270e4a008c00f890d0252072c056840b1c6202940258358815b04a497f81cb1075019603b8065004600449a58bd50a7e19ac53580850032009c0ad852b02c9019603b806502b605f40c58011015e02b4599418b8906062a0bec07700ca056c0be418b803e00bc01891870b86116c29583fd050202fc985417d8022165c5998b29164602bc2e1857f0b720dfc4768693160e47a43d641358ae616448278588822f2dfc1388acc80cb01dc032815b230e084c00881350722045a09ac01100ee056c03291871646084c4768b070736045e591863116523cac4e38ef30ee2045c3188791051e26d208bcf2b13861e42032c11706fa01dc4768065002224340b240658912045c1c4837d026a01dc4768191003e00c40ad80110b72019433585c705021ce418780bf04d2029409490090326053c97d846a826b01dc486807702b6045c0c8837d11da004409a81659e56059209ac389003e00bc01580310b72166433585c7061e3c6c83e817c822f01dc0c581170c7604d21acc0bf1e69045e08b807705d6411209ac6f1074a04d479e8ff085d718a4500418b803e00bc015803102b601dc2bf84010b72019433585c70502033c06984a702fa0e3c2a8818b1f760e920c5c01f02b615fc20085b90b8e01946bb8031050219ac03b80bf014a166413382690d02053c85b4165938e4ca41ac411786fe045c03b88ed002240245918b07162a1c5c594411786fe0e2c03b88ed0912166408b84bd0a320534822890d0c46062a0adc07702b606440b2853f17aa008c1be82eb134617720b2c15b0d0e01dc0ad819100620e248dc8165070a1414705923b0b2e188c9a88304870b24341c1416582b6059422f9009079105962ee80770252007c486863b02b606441c4838700224114311881f0cd616641be88ed006246e4244848b02ca02940c9814f0d2611aa0c8c087070a008a0adc07702b6268c0c8447f8f220d8487b8771095d084e1098a5c85d7171429f93631c06008c2bf82e984ea05d20c8c07702b614fc31d86db0bb9056e03b847f02b602b6056923a82b711fc0ad80771182411409486290c4e0ba41759211074a0e3c42d8fe5010a03140c88e390bc5122e05f80c10bc908462ee81230b6616bc062821088ff004403b90450c4e24340ad82e909160e0c23f448b80ee4bfc245868189121eec340466f9eee3f8c5e0448b8b3201dc094890d208a056c24586f102ca012c9ab448b8c4e18a41c780230e4a177222dc57f0705059679a82cd04d1056e03b90450c46056c803815b0a1e01dc043802306fe23b4337415b80ee4bfc094808700460dfc22d81650d02122c7fd807502b50596277801100ee4bfc0fb808700460dfc47681648317012c0a7818b0a4213b20b2cb2316662c1c1cd81648d03066c13184bc8cf34f8c9f345ff970a477c5c045a780ea074c0ac44bd9fb612f47c283d31ef512f61ec83cf1f2101ae06080d100d511ae1d28fdb1f463e1c7928f590d0211ac2d34125829a099203bc01100ee084c9c28f3d024a12f408585fe897b145c25e45ff96462c1c594863107363bcc3b987690ea212e425b84fd0c1a23dc3d8412580ee004410993851e7a042c092446588520ab2092cb2316662c1c349839b09721d3c3a887710f4a1954303858680ef01dc09284650a2e382a232c01108fe01dc092863b0769049603b81250816206c00885050a2e12f40fb83bb08ca2c8a282c01108ff02bc599440b903623040d1912d0a0a02ec107857f059104963728077103600441dd812508163cac23f84bd03ee175631884e58f624ae47f1876907362cda23fcf2b015e18c43d88769179a2e1c23f8b5c8433)) (q (ReplayFast.packedGroup 6 0x4543bb47e58c7214dc7ae47bba2220dbc1ba81af0372074408c91d50ab517fe0ea87e50351176e58e8b070bfe414458a44a9a23a173429883f900d2186c30c85231cca09dc0da85db023211f47654471a2da0e3a1c3c4a908e1084610887bb070d078608c81e090ff2eb427f8b7c90b724049b38abe8f770044108c7bb0422498a3ddca2d04234a14108885b06560d3c32d87bb152d216e32d80b703ee46f45248a530ae6499a41dc57d2719084692288d2816f084405b8b228f5f08dc8ca40b78f5e19c405b40a381460ab2233c64108cd02de10891bf016d1e2e1cd838a8d0b2bb43428aee816f084457b80b704221eec58e44f5a54a181205bc2110f5e13d405b883b162913d63d782110fae4b9c30241918046064441d8af8832318bc3c584f5142e23d40c88b0c816f02dc4a647af84221ebc6c8483b89f618123daca17065629b23d7c2110ca60e2601183be84230e2433887af1b5208444c687af87121ed43d78671065e20ec1c486710f5e0cbc4694853918a0d2c50147af87121ed410887af0ce224fa3ddc5030c091ed610883890ce21eec19787b50cc628423dac62f0f621da43da47bb927e1eec392c6630e491eee4b986c7131d18264c4832f14911246748938a871308441c487ba8347170c06782c7034511c64f9834b117d084632d860904222ea448d8503004629341a78b4f175218bc2488bbf08e20cac54e8add0cc613e480f8b93172912460118a4d069e1244812863f177112462488ba68c1318242778351042121461018c0c88db11b413582671c2233c2425c5031491182630490610c12008c469883b86962842304c2110cb618143048663158518265a3862f0f22409427c87710c0e2d042c3850914bd11b62e392268423084432d86530cf2084430492230c12084448d8b75022a11b2304c21100462932108c65b255218220c8c5730322045410848258b8e103a304c82510760d3c304890490774e2c3028b3d05fa11b23c5c39f071518161cc83190caa18143c54829a716080c38748258046196c40fca49147613fc51646098c12242a40cd1db11a628446e1879c902f221c9c543fda04a4e2c30582fd07f91a161cd868482ab0754286815502b200bc03981388fbf1f7c0ac4815928e24ea405d2771fc51fce91191ba8fcb144c6d88f8a8423183410846dd8dba48b451347df81e612323ddc7bb258d1f2e3f2832f10151eee197832d13fd08662b98218804b00ac012438189360e02017c02f1cbd0a8e011933282eb15fc0ba403f893a00fa0f3c1e70545067e0cf8f72857b190415e47b5945a372c52947af869e0d1c45247ab975e13fc5c047598722005a392c32f12ad1c864bc88148e37289c1cf8a348e1f277c4e584ff13a91c2e1688dbe8de3057c80942f185e245b2342c5010d091b96280839707151b6e4208eba8d372b4c56192f715d1103e89c840f0ba21c3a349c961065e2872340d1bf204a1984596466f90da298a314c53510bd189e3308b9e871718bc1c5879d0caa1814955438b8e960e2a2ffc69b144517e628085fe8bc714340ab45cf8ca6482a055c625015516ce71582fd1dc913b628184ec8b6314f485045af94b20d1c57445a18c820cbc4c04593915e2dcc1a788b08a5714bc42f45058aa24d149fa44f182ae4f1c028932482ab0754286815489db13ec5c844e18f3a1e8c386872f09c23e945698ae115863ebc56c44e194a629045168faf149111be277937e882311bc20844af940a231a254c34f068e2352253c4a9065e0cac25344a9a6820cb44fc44a78a062512250ca55069e49e452a448388e611bc5a3427384e635f222dcb1507722ca2212c1b501a90fd61fc82770cea122c1ddc45510cd0e2e785901281470a9c05180bf05110e260088387804636421bdcb7d16ea25f488589d4842f085c4b2430190b217d40cd41e7804618ec0f342e98a123b9a10bc217165d0b4e28c85a11ec90a5e08f812d006500561bd80150fb102366d2808d1bf50866323822926ea442a10bc2d11389083e2e580bf058e3e4c15484250bf9060e011823f234a4afa045c9d701162cfa029c8fd06962ada011c053052e008a084cf5510962bf205dd34510cd014e22d8052814314fc25483f51cca4bc497a8183268a449a029c38900a6008c754838b01760e1c107821705a6172405040bb80a6008c754838b02120e1a029c38703ee014c05d822b0bba00440118ea9077616646768f770f621da41808bc081770e2c2e280231d52086408f812d00ee1c9417480ba8717116c1c5446ba41a1a640c7445ba042008a213c46f1df90e2e011838b052f193414b83868717014c0118ea907123ddc00883bb070e07dc1c54135877204d2206cb5d0d8e2f2214bc29716d50e2e53987910cde1dc45db905317810e26098821887072fbc65a83d5195d0c1e5cc8b7b09e22eaa000cdd31c0e0002140c58b1c3615cc5e141cd93d648e44f0405380a63aa401141658032116a050c53701420ce40b240a186720282029c023116a008c1408053070e083c008863b1dda06c411c825d0d32054472381cc8503008c810801100a60e1c0fb83bb07160044029887b077640620e6c64f05ce004431d81cd1dda3dc49a7888b020600cc1c484ec834704642dd4109842e083c008901b023e068c21383831ee24d52029c023021222d4029410985ce) (ReplayFast.packedGroup 6 0x4a92110c1bd038202dc0fb92a505de22fa0e0c153016e08342978874837b070404281bd2696452445841bd837a44440e041bd8b06002411081c10b063eb432a879d0eda06f42e6853b220107060e085ce84fb0be452741bd837a02da0f0d05315e61d7c57f41c183c2070400985830caa1e743b688b111763c541c88a5d03ee414c13e9181164909f604f914c83c3070400980090ca618c497181e10f39088600986530caa1e7431881e1a37e404c28c8ce48383160c110812b0a7a0b7c0f68fad0caa1e743b681c1165a0bac8ad82370eb1070611082df038e04ac00481e120e645240e0827d08fa3a0a0f0c22105be07b42e581c70256298c43c857d2732078216fc53d025618e42c18fad0caa1e743d1879b0eda1dfc3bd8683253e2cb433085752236456c0fb83910ab218c41c883990b0a4f04249867d05ea295436e8a28850b19543ce876d20a612ec57942219a5e230202fc07300bd06f60fb8780830f027407541798f1a0c920bac643037a2184410878d2329002632980090b3d05a61ba81d11cb104e640c85a12049027601480190441002604e80091a66172c286802f0b4e05a43148139016e0a9c7da90a7247e152c44641698a1a072c19c815904c2465209cc5cb0046085412f8263232a178c19c8138801302740048d3306de0d7c1ae911127ca03548b38093a7ca41642e580b71f8a085412f8174801305a4049809d0012089c12f826108b229749528b0707362ca43d6879d0f461d2c3bd84b30972300c249810b076205440c38f02801302740498d33004605a495285cd063e46541a982df0012297415391bf04da2c1c1cd83a30e561cbc38687a306821eb45704009a32a0bb430e864f183a08540bc853f0d9e00220bcc64f0046097c131831f183a466c34c815082d3024c04e81538a76217a049c17902a6027469985cb05de0e8415682a7012614cc0b491590a9a2004142831e87470c7c26f8265058e01bc9a78f0307620f8a1c4c5871de618441c443a1a54a19543ce874b0eda07dc25d83730b1618442b9838989662cd2177c63f071105e60a9900d0139054e04e8023016e07dc0a991bf254a4e2a0a9c50906a1027604e865305de173404f83a30742073c0e485d9055a05e428c9073013608340a980a1814200ca1d0c2ef013a194c1d092e707ee2b9c69943f787420e8c04f8405048a0a2c28c865d183609cc5fc43a384c629721d0c12b20e6070452e914904be3abc18f42ef813a4164177437387360e6457641c78a7a04ac0e343398c3a4b82177c2ef00464b9c2c186310caa1e74342875f06e62852177c09d0ca616642e5851f0a7a0d6c175825f047208dc14482a685d73eb42c18b2d0f0a0e4426f9268813b027417585cd231a196c01186530b3221ec1b7911127ca0d7423e85fd0ba204646978b8f0caa1e743d1874b0b5629545cf8b811ff2248a175c09d016e097c329820d042a16640bad18d0b960dbc88893e51f260d7406a9337141a187c60e812281230064048409d813a194c2cc85cb02ea0bac85382ef0952172c8538583067240d40d0896907224b9c32a87850f3a2c3c3a58e7516010bbe25490350902172c6d9831e85d7008c04e92e70b0619543ce874b0bb505e60428019005602040439359224505d60118583013a4b9c05b81f70d0a05d43af91c882eb4b9c9c5409d8ca616642e588c3013a447424090a70a261fbc74b8c450fca179c11c831e813b230c32985990046160c7d68179222e05d412f8261047208dc04e82ea82eb008c0ba826500ea01cc46382eba37e1b520bac0230b9607dc131918114aa05d444c41798046160c7d688c30ca6166442286f9119a098411c82370d0202760bc805f813a04bc1d1805e82f3127c46281790c3e0894436815103ae438475c42258742461c1fb822482f3127c0bc82ef02424d746e34179893e18e401981790742461c1fb90c105d523360118fad0b062114132807500e61a04463c8c705da3712463c49f118a05344b6831f26ee00cc0d1920d1b8d1be67d685830caa21143ce86f91186194c2cc81f72302098c12f85cb03ee22644b68175021616dc5594899841a21b40a8831f0d33226434c41758a7605d41d083f7054210d2462c53b1b19230e01191bf016e07dc974938a91833eb405b81f70b0622fe32a879d0eda1e021fec87b0caa1e743b683fd05f2414c1c448bb8f3a1db457f80b320a504f6812938b05fa04f2458c5830026119e32a879d1c9e2c1c2338af6915f0be43d848a585f2222a1a5c6550f3a1db482990ed119a0d2c505488b8e961db4829858921da18441a782fb096a241a443c66311de30a23c0d05311f64e2a0c8c023237e064457b41f58c42187c26081f507221e02440c05107550b2616485b890ff05340a7907286e7181c5554127839214fc04f818f024e0dca414c7b124e60e32387c70f103e0d34414484b83ca09923fdd059042109c62e28270824f39e48a4409b824e026a172c975065e0b923d5c7fb19891d4e1cf8ac68c8700c490446078cc631f22a2c7ab16ad0e2643f8b5284230844195438794ae1eb2195c65307123642108c01104220cac1c3865b10950e1e108832b0c8628443a988d28423196c1088503152d084644083870cb608444ff8a9714ce198c8d684f9204a1dc454886070a8a161a440c38713fe237c5338a8b0cc6))) (q (q (ReplayFast.packedGroup 6 0x1e143e48a548027004c98f864109f6195400486930f3a1db4495905280270094009805900cb18e410540598b063eb432a800900ca01641c88fad0b060194009800914c604bc046807903ee088c8c081e504622cb2046c237106e19ba03ccf8b024a298a02cd19106310096012931f00ca002427d919112564e2a012c0130ca600942898d93046e166413381f725d2160c32a879d0eda16341c881e0804b3eb42c186550f3a1db43298599048a0024012800900ca464431c80130616016409787a1051e02341018a1d143201e450b408d937e26e44dd80798772333427c406580260024329812b12da019410e931f12561a4c2cf83c707723b72032c51f1f5a04ac004830b048a160c32a879d0eda009402ccfad0b0619543d1877b0f3a1db402c8a1d142e0cc42b983b9057a1c042ca82c1209a467202cc203137e091c7794025a716414c55840138012004c012902125ce02dc0fb84db27150096009800925ce1a1481e86048027002400985130a6a009401188b702624b3426440258026002401280b70a6a144c41d8fe90992127443681e309bd009629a81cb02563bbc37a4013916a3eb42c182390b063eb400480b702561954009879d15621db48298dcb05f2284a009c655048e0c62004c0090022002433882a30b0618ec009805900be00940fb92e723024e04580405f8a6e4a7a02cc0090022002433882a3004a07dc43d92e70caa1e743b6858d070e102a012c01310360022009c0090022004c2e685c70049004e00489cd00260096004867103ee408480d81310a8a4ae48cc8b1d09fe2bda009d1090012406c098811f0ce2016409184eb05ce18ec2518013204207dc1ac938a8013009432d802520b20194004805f004a02dc2e681c106be17340e082ad054e025c8b3880080cb002402f802503ee04e4277905900f10026046809100ca194c004808d00be00940f580b70b9a2e3c28c8ee305160b4c15682a7067a25e46d28f25056626ba046c06503ee02343298b8f00f104e604e81748123017c03282e514ba0ff440f408da0b2009203cc38702b9019602f8065201a25347598153265e190c05b4065804a41641458009004a019402f80b70b9a0ab419e82a712f2194c0f5872110f613b432a879d0eda01e401280b70ca600240f585cd055a0cf41538721011a0be449f408d82721c9440c40799da2350476390530e11019602f8643004a01942ec81c90a7a3b241d4849b24d1019602f84ed10f607dc1c3834b27160cbc1a788aa80bf009403282bf0012017c8c681eb0282173404880791dae459c06a40798282009403282bf0012017c11081eb231a07dc10a808d070e05740e491490a7e41cc144811d00f209c20aed38b23e2294a0a0c02500ca002402f814120b211b20a0c2ef231a18c40fb808d0caa1e743b690530b1a1c6c5a486070ea5023615f84ef005e0b0c046825d02ae11bc8cd408da32a137c9c493c7265e0f040a040658012009402f865303d609141458631061621ec5c785190caa3d9467287a30f3e1dec032808d04ce3b8c1138bc7070a0adc16a86f30e0a22bc198408d80ca0024012805f03d607dc329887b171e19543ce876d20a62f1a032c009004a01942e6805f0ca621ec5c786550f461dec3ce879f0a323394671808d03ee099c1568a5d044e05741c285d1206628220aec6310f622294529408d80120094032865310f6017c5c786550f3a1db428c918d048a0a2c2c6839102ba05bc87e809f1c0610dc1ae808d00ea21aa0aec6550f3a222c1a5406580be194c5c7851903d612241d28f8707de282486084bc80bf07ac295815d0b9a14ec880887b0442364c27786550f3a1db41108d930a7618e4032805f04ce09ac24f814d029e131c1b68391063a0c6c38940658442364c31c81f7042a16242c6849f0ae20e448bf814b26a20484436836d063a0c6c032847082bb14ac43d8221032207242d890fd025614f435b818d01320d4c00b815d1e2e0e4427784e10ca9064629580b703ee21ec31884ed0caa1e743b690530976216a059c75124a1009601287d7004a0644375826f01660b7a137c02503221bac973858308cd06462c180250012064498f84fb0caa1e743a582850d260ee419c931d073609ba19cc513007e1b2a142c0b7047307dc14241918b060094004828b048a064420285cd0a6e08e4040808702ca4d8c21985130722118c41984fb1bf6195413987fe847306442c1823925ce4b8c3ce876d06720d061cd8b0686733bcc47d871e85bf160c9c08b06847308e4163c21500bd08e600480250a2600fc74c8221846e083413341e189be17b20c8c191004a06f62898350804b194c012920a806745240198239058e0c7a019c09f0a7e11ac0f08ec4804b09140de8033201a00241458025080a027c952865d19c6308443f827317f9078630e865c804b00cc01285330f0500960de8033201a4a94327800905de19543ce876d03c207dc76b82eb07fe14cc4269157004a4ac2019c6530066482a0e0cecd063d00ce0de803300520064013802b0102021c05c80c7222246fc8bb848f129a0eac27a842f105500ce00481bd044207042e682df05d609ac13382a700e6089c8e280330ba22ca431f86ed0f590bae11c826680673d148c388610066129417542f5829a09aa175c367269e03446da42dfa37e402c0e0c1bd0382) (ReplayFast.packedGroup 6 0x3cca000c0130096008c8c884ef074a18c428c8657011a053484e814f063e0c9477c80650002025445c8ef323ea1dcc33187310d350236009804b0046464413281f700ca13bc04a404b811a0534025814f1c3102360048013004609940fb808d0a1e028c01f90530ee218c481e87910cc62aea051c4ef207a02562c687730e623f8c331869b1651023624483a5260649bc0588cb51fc501961cd83991679011679585d5247206c201fc3991691004e00985350a2604e4009803f00ca004c39180230012147c8fc8f77081900fe0098009008a02341638513007e20846c981c100f208dc10687230a6a17741158599078e3e6c7d48095232e030c0fa8e8b09a62e72046c013008a1bac0de404580260024022851f0a26364c11b9147004607841c8872324de07fc04640458026147c0de40138026028c022918d1fa614ac027c52f009d01160518013021e011438c811a825f172423e80d5108e219a08dd18d023607b4335849b14c638d40279399219e20b2022c10f1f820024122830b066e1c1c34787010d56011411185990bba08ac1108e2b1ece364c8c18dad1d16053c3cb8ebc808b00247e0810f048a0c2c19b87030e6a004c0118045080a14ec4b680df256616642ee822b078e3e6c53187d907223d0c2508024821f028c009812f021d071e4688aea825f170c38c811ba31a07b42828e34821f16940518fc10012091418583370e0a1bcc3818735008a101429d896d01be043c163918d1042070424f85991d720fe49a28551087211841f68fa11eb63e3c7ce410f808a14ec06f80130b8a14ec24d8eb907f237947e88866808b004c022828b1f820024122830b066e1c1c34787050de6122405885991c5211b47b091831b3e09747088f231bf20acc6c040459f82004c00480b10912091418583370e061a9c255802314c620ec2cc81c71c523b8442782fb008a046a061c12f018621b2051c10f1a5e028a061c8210185054e24e82248147054c08780130462081400492410c62008c8fc92b30f621bec2e5810b14b6100c0188aeb0b6e07dc05142318012004c0878153040a088e7e0821f8bba12242cc822b01623e9a102c381024204bc436886f104237220e0c20d1b91054e009802300123f048fc82470c623ddc8fa8bc8821f054c38c810e801b3ae413b800d271e37940da888c82a7043c00480131f82054a0d8ca55040627b20a9c15303fe042c0119191256607040fb81b083ff14ec44285c507e9054e24d81530046464478b896d22fe14541e383910b32009466681cda0462f22046d239011a0732041c4890b32020c0588cdc821f3f0408741f9a4723f8c8fa8a55040627920e0c6310f221dc4829817514a1043e0098009004607e49e6810f038224a45da89f116ba07dc46c410fa322020e012810f010507e60048013004646440e341ed80f2126428482e9005e13c2087c6310f221dc40129053021e0e644e441c794c60e4441d9145004a07064948a5b13e221445ae41b18b32008c8c881b1004a0e4417a8f8a83634b5463840258c6200948fa89e6821f080c2c291551455013e24d804e80274164009810f032314f431c8fd4821f004c087820d042a127c095853d002e4e64432921103ee403431c8009032214f400b839100120d6c14087730e620e445da8bc917463ebc5ae41918912166494f822b0bba3c747d38fa11bfa2d142048b58821f49fc00981c70256403429e863900460024531849b10f24e642be810f05d6100418f81b10322296a0d8c5cb03da0a9c36d8841238a22340824191a53e177411585b2821f298c2be93990a7a16642e581ed054e0d6c36d900f0511004e82c8012818708dc1924095846e137a048c5c51d720fe416440258c620092046d2b3021d004e004801302563c5c28a89f080270024009408387322d42012d1f525022942009c02302563c5c531851507223ddc9408a20801300240098025003200a410f86710f950096041865b0049020e0c892a90322004c0048023004a091418580910046020c06380c50186072404a870e804b002400980190052008c111808d036220bc280882f0fd6006401482230102021487d80b7225a376c28688330c820e6c01241b1a1f602dc0a980810a261fac0428ddb09f620ca046c023011a064688b8012828b18c4823410fa5022952009c0130022004c32d810e827307542b48747057e056474f836c824b03542fe835d059a0c7a087c10f027204940a2832f254105761018174824b002408781250b260572087c10f02724aa209ec64f057e39bc161854d0a9e0352087c139048a0494004830b0123164c9c5809114762024402899f0662234c508838b040a07e43818663072a19cc087877681234e2c048813d05fa06fc4ea413d812204f44ea4139801204e402c84ec8273049400480590b2604e42c9809113be276427c8663136505d6318882882bb205c2484141901e28ea09cca491482284433184f8824b41640094091869a4e92009c013001202440d881238046111a048c0130fae0242046c0090119047e3b6874b24090246009800900b20236952903d271630ec3c58a3a80f30bb43d7405982a6403445a864f180202da009c01300b2160c81092e70046002432a879d12ce01e40ff938b229e23ca03cd14f136d016645a801380264b9c97191e9160d009632a879d0eda)) (q (ReplayFast.packedGroup 6 0x5060a081f3972221c45b741418022164c31881411cd605c61cd8160828300442c9863102820e34332837102ea184c388835311de0d0c318880f12162e140b891f283db004474e41c18002405c008821d0c9a40a431b81c303a2052c0a781ed0156070473f836f06ba164c0f9888701aa05ac11e801d00620eac92585d508fa211c21741c18002193480b81ed029e004410e902900120c2c19b87070d1e07d40e085c90a62125a0fac0111b9d07ce7ae81190b861aea0f6c0010b3a46120f0cb91175e004c5b741c1874a0d141ab8dd91afa34e20dece0d04b234120c5c25304ae34220b5c16b1a1a1d0469a416b84a6092412b8d4481070024041403f9fc60e342b9803e827b03041f983bb03e5046e37e905281bb170c06a811923c207ca059c2ed0381028e2e280c107e611ec43340858b8a09c49c7816b00ed01961cc87331b9500be37b83a9098900060118009000200bc032865b20b20214326902901650216468882280cb00bc01180010fce444400491bf21f64d2c583883f0736028a017c0dd0cb6000406380b9010e02040158019010a18c4032924120121934814848f075610bc0178317228622740fb84e481bb03743918001021f002445040dd80ca402400080b9018e0194920848f010e0204015801901ba0eac217810f0236215c38b8868823700cc417410f90ba21f401f810e81bb3f04032c0010012225c01188031046198c06e802b004e00640149177129a019443140dd90e619142b986310cc6445c431827901b90006000865b001200043918b3281af13cc0ce40c38c623f8c3d882fd0ed21d3429c40258ae6035a009c49509e648f2000c01300020094059c0b3202e13bc920802320b20dd446788c90372030c239914f21a1030e4718852816700240119059038d026e1cd80c2812b020c4ce8349141d020e1a68347136100960048013004a49047bb81ed00cb0e6c31891f5101e13f45d5402580120004009802520123ddc5c3880f09de04f2022c1c9013500960048013004a405c277804500662eb438b880f0cc62b42022c0130002002401283750372405c2778b851cd62dbc31891f2804b14645c78599004a339440740338736043a012c519171e16645c18b6516f602cc012402f801218c4017901709de00cc1cd80451de61dcc3b48751096618343d840458736008c087818a806712241d2802300ca00cc51a8a31144a28dc2398cb50d8d00ce24483a50c6200cc041809523e900ce24483a513a22de404a9280805f12241d285190089000600480230002490408d8013160a47e4937802f00662c9c510857305f64bec6e88af4805f002401180130236000492081bd005e1d3c48c8b26823707841cd811a83c300240009241176a00240098001248207b40f08bc883db49045c341858a7e027c1fb81851f290786011808d14b5046e00980012482046a0dec39b1609035e101838c8003000400983408097012c06b40dd892a0bdc4654025971e14645b68b6516f60ee423986c51f2a3a8c7d14001804a40240008013004606f481e828b01b906f60118a1e800300948048001021e06f40d586630e2e2b420decb8b09e63fcc40781b18e9e182c886419d892a191430a418b948a2e2c4ed820310e1043e318810f0f621d343c887710b0e1844928418587861ff421a4001804a0004009818516de11cc91c819d0a1e2df40838b810ba2062c13b419d88e62df45b38ef309ee4b0c7d5418b8afe368a0c2cb790ae6008c51b85870ee246b45654025802600240128b2f160a061458d402f96362c140c5802f1cea28fa0c5c2fb20a22c4a0c2c02324de0a2c122883d0185058623f860b0c1a44a42c540258026008c004811b176a043c27e8024823700245c3410f8c161834361925081670ee496c8f94811b13f40468ef30c1a02cc3b9408d8c620d8417e847e8003004c032800080971e1c1db40018096004c000808d0147028c145900901bb091458380dd0e2e2e4438b887701850376122889b1632030e2398eb722a247bc27e872b0ec21e242ab83e50ab617c403080e1033a49ea051c0231606402458884f31cea1d3c3b888711de609f2046c04b002600048048489074a020c04a808d1fc502562418cb4811b008c31887b10e9a1e44341873d0ee206ac91c85870ae2184404a88f90b8e028c25b82fd0119028e2078b34812b161c308857109660e244128b76810712241d28083196a2d6c5d940838c621e443d887710e9a3bcc5cb8ff316f1012e2448013074a002498180b10b323e12017ca47217e28e2012c6310f221ec43b8874d1de62dec9028a50800300240098001012a01940118025207a00bc24483a50046020c0b0826104be29d406e8159030a012c0518bef07be32d2051c6310f2247d47f187710e7a0a4c3e48299144e10445274095804a01e4327831f232a137c9bb938926363d249e3813f1eb21704803821e804b0194011903d012a05845c78ce50049025680b8598811b4c14522404b8c6232e476a880f23ea2742022d303171e02c47c04001802600040048023008a143c9378082808b14648c284ef00460984032903d1aee012c0c58044809712241d28631070647d43c8880f0ee228d43e489d080030024009804b011a14640009184811b12241d28245061601e418f91950a1e3d2477c93030162399c7828ea71902) (q (ReplayFast.packedGroup 6 0x12c5de409981660b1c24f80011d7215045df8bc1175221ec2834039800219348149017000a13bc1ba87f3007100660008b230032026c0008dba8033006404c81cf00f202e40aa40998002026c00c809916c21df401092d1204902e629a8874814700049208bc0813700643918052813314d4289813880b32e545df8b75169e1fc45dc401980be016400080210efa00645dc900516e9016604c80590031026600c850310f619543ce800116460064317800100424164378408d8af62772041c47d0865017e0008ba880330064029c0011781010e22b87f88033006401fc0011645006600c803f2482087201cc1b9004200e200cd05906ea00fc326902900860e94000901700420014804815f248213bc31b81b90296053c1b7891b131a05ac00c831b050e014c231901514862da2029c10904a60964680404386ea00fc0e181d106de0d74298812e807f000480b864d00421df4814800509de0dd40dc8039975247cc5df4009923600245264019831606f2004c11516e900163198635146500060008019021d000601c8043000a24d400c80090072000402180830132001401f85dd0456166c4b2805304ba36b412c808c80a717741158f27049a023201fd01b026207dc810863b00be3ddc029803e800b02640fb80830072408402180190c7600040048e3d013604b4098829703d2001405c92b304160c3c01f4005a31e07dc1da830f0b36085c64f83090a6e171405190a5061a0e34002857315bd02e62cd82170119010e01c8671054600e4338901b021600640418009204204c40fb8f7700a6010a046c5dd0119026e80d8038813319c401c40059e963cb419f8ea11fa6033c0689355000a1794046c22b1ecd020e0088038808718c41c687b10c2215cc3a68b7b060e12d201cc0010032482c32d80010032482c00c800914b6416402180190002002401c8083021a4b747bb8175071a15cc5bd81151239020e08692dd043a27c42cf809a808700640048a5b0086020a034c3912299010e0218069011a002400c8099068e2baa04cc009000200640e48f77013208047f18175021641cc98140998c6225ec4aa83470cca030c37f839f12e229745a69072811b16c42ec8099093604ac00c800100124f042d1857d016212248e58e2905fa3b82041c0190002482a034c019001201a47bb8631038e1ec43a687910ee2020c48984311211020e00c8009038e00044ca820127fa05d2034c00900323ddc00c800900d247dc0ba808d1fc501a600c8001001208044ca4043808600640048a5a808702e400c80690106002400c8f7700024b74185811721da05bc31881750f220e347f180470dae15dc2bc857302222f3c3c486df05a20a6c2f8829f00860f6c34b816704b5044619b87dd0fc225ec38181110ce5045e00c800913e101a605c8009003200041858068821b213c9384069a5ba18c404a8f7702ea01a495c8791071a1b5c2b8811f23a20a6c08691cd022d04363c886830dae0a6c168810d04da17bc2e890a51205047e4e98115117902e6004801914b6002400c80950002087405c89f0821b0b44385868d122502e696e85a3013731c40ae9281011b042c1234069a5ba0cdc3ee87e11262255445687030cc64a040ba838d008e04342bb85790ce500660468fc1000201a404e80c501720064014900921ce026c11e816a81371f1c3e887d500260e6c8eb87db0e9e1dc43e487c50b8e061a034c72300d20236338864d00020b9c0bc832280d319340008fc100d2401c80484ef011a026c57d811f073605c451e8a4501cf475c1dc864501cd05c61cd8b1916123b048fe91d6823f260c38b897e81371934804863706de0dd48c6835d03a203540558a0d03c1023608f808d0136193480384ef201205c4520839b23ae1d3c52983b90c8a092a0b8d009162a0e6c8eb874f0ee23b04594411f811a3f04583408d81361934034900709de402404685cb1f8218dc000836f06ea463482c850506ba074406a80ab23c2283408f817114aa479400984ae82e30e6c100906123ca2b9477b8922823f2d9c5be8065167a14c43e9409b9f824024326900709de026c000830b127e0e6c08f872b0eae1de44c0898f092a0ee432284d70ae63eac1f184d90d4616542a18475058241020b0c98100262642034d00900d1048e27e8122813700044be40699f820234000901709de01a404d8b6f14922e4409ac20110e1026e4a789771272198c0b04069a02e13bc145809b00d204d452c85af040205c20b0c347101d04d680b84ef024501a680b84ef0c6e28ec1008069068e2b3a034d2b9170201a459e83990269026e0008993000225f43f1809a828343dc30888e682470e6c8a884730e563bd41f240bb812e03da046c0bb0119039e125874e81770b9c32681230649023605d80e71f8240240b08141160e0e6c4388a17161a0d34046416195f621c45844141936e21c44dc41358c6205847358fe28177193480b84ef205202ec09a8011028204cc0b8c63102e1050600889991cd63f8c95c839917021ba459e41358022039e0008e9c817700040e081ed202e1934814900909de05040f9901700221934814900909de000405d839b10e224445698ef7148102ee567890b16fa28ec1bd89d516ce15cc3b580e700ca19141dc81350eba2e0459e85950ba2170c113829d0ec614c41fc8e610175) (ReplayFast.packedGroup 6 0x12c1008f8d02fa3c7c18a8e8084030ee427b8553277224b42448f79268a17b40fe839b1c7d07fe70783151c0102d6179900703c202d43108f1b03fe196c0c2cb91030a2ea205ac5e903c2401c30f865f1e36405c10680b50bae174c1048f59078e055c1008158841302d410a820f0e72088410f82171e7239cc18980a50f4e097c1048eda84430ee453e8b90843f1ce40cd8d1b1ab60c4c05287a704be34ec6b2828d02b2075424486b113bd085e39c83dd07ae3cc47318313014a1e9c12f8ed30413082470b4215862a163c7398d1b07ba398a107c23b045e0f741eb8f00841b3c6c860848b0336115432d848e816b02d41068f971f120f446d3420d841a3df41eb8d88841b0f3c1ee8d94816b4ee40be80b5062a39b474483d91d0908060e4865b1b5e2ebc7a985b882fb0f1c1e4803102f907fe89e84c483c3196c0ff8f1b03c2382c5cd8bb9175a2f1c27b837508e606e42ad876122a23e2c5be41e1931e078480b8329154107fe0ff839103c2073c80b820d04022ee2106c1e1069a27a2100c2010f9227a2100c201040627a2100c7750dfe0bfc1708aa083ff196c5d6865b03fe382c1068f1b0402073c5e384731c4e13dc5cd420d8912107c3df420183fe0dd41c881e105e6073c80b8149040234bc2be855503ee08342c68bb8841b1dd437f85b715c108161a792388403081411941ff83c20bcc31b81f303fe080410283a70f7e19742e6842919be469c1564205a6fe36ba100c1f302ad07fe32f81f30b3a229c25f815683eb2a84194898e83c3004452941cf83c2401c311810b060a073c52941e183ea073c82c891f022a2df20e7cf1b039e07840858f1716cd07ce0428374839f078408581cf200e188c1828f171475073e0f98e0b03c2042c803861f0c42196c0e786f716de07f65c2804b01222e020e7c65b03c2073c0fe8b6e839f042c0f98f1b200e18840e7865f098a4b640ab826104c60ee417e8ec3062a38da0fecb7500ca2cf20fccb3900ca2dc20f9c1e1039e401c311810b060a07cc0fac10b1e2d07ce4be8329147507c63d3836e83c3078408a81f11e36416448841f1a00e188c085830520b212ac38b800883db12545268729138249420f0d0070c46042c1828f1b14821c5c52641cfa00e188c0858305202e27fc82c88df022a3c5c54541c184aa04720dfc1bf1ac6094477441bf849a1f0a0d1cbc900021fec0294027805a009c6c990e8818b03140d141bd80020efa092c0f50249059e31f8166822304442e741bb80020caa0d9c001126d064601d879283170b3c107404d8a2e01342b74187800229ba0c2c71716dd05e631a92548117022c487417599960f4465e40b7880a02da0b8d3951fea0a9a07ec0fd13f9059e3228ba282c30004503415f9d3a26344f181fd1499057600093bd06dd0556000844882730d8c05f880d14f102fe4b380bf04b2095c8d28ece817f04e411f8241003a02fc87341399ad6094c8d28d3e825f18048f3412d88c24362092c5612621047e3d489cf0ddd047614c8272822f30d4336411180021fec40a407f80021fea00ac06700fe0052087c329021b00045534109882605ec244857d074a4e648b58f7e820706cc16c40ab804636e428d4039815600e207ec8dd022a2a2201fc03f0375030e00087b5162502e62298cfa81671cb425640ab87be0f5c7b640a380360cca050c0010485026e49e809b276a4b744ce409b93164ed44f0409980020d8a049ce0b0b2e0dd40a785de810f105476c83df07a634ea042c0f1191d01e648b85fc80d30204043843280bf0b64369885880a70004474403f9b9a298201ccd7507a635e200bc98d02c225f2002c63103f1000600280011125001601f80110002005c0028723007100160008b2320b2001200ccf291f2500160008b23000a00640f580170b3e0dbc1af835d06ea18dc326804f02d20744055897901aa0c9450681f0800b005c0028001201200e66dd8bc0800b005c0008dbb00a60004591864d0032000480b84ef205200143f98021009e1e543a8805f00722e2202fd133202a109c5df404f8a621efa00bc0011646013c00c80690b96005c1ba836f035e0d7402f81d108fa459c0924069807e196c0278001002e01a48068079149a2dd45a78add068e1b92034c04f0002194c00b852b00d101e600b8019012600fc04f85cd00f2072487e804520e6412c081808481270004027801700f22ad432980698cf200843f9902516ea00240df405990de0a92027c001002e40245e0401780022c8c32d80011646013c00b801900b2017e04981ea80b3005c00c836f06ba0dd40d7804f10f6000492085cb08fa49642e88d2f171e19543ce87a500be2e545268bb916ea1d2c3b3905901fa3fe43dd8922809f028c00bc00100d2005a01ccb43255e2da200bc0170072000402c4017802e000482c8b22802f00045918001177e006401c8fc10b3211b41108215231a0004027809b0a5e360c1c083a9002d00e601c800100d3196c591403980022efc00c8039013201a4050851900022c2c58b84f70b9a06141dc8b1e8143064400c4099813e17340e48045055a41cc106811d014101a60008b9500022ea400c8039000249fc04f847317722dd402583b9177a01a435f4039807e000401c8099171e2f045ca800916ea21ec9b84099803200e404c8001177e026e5d48b951772))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee03d811e82b701ec722413980f6064209ac07b0fd9048e03d8602821f01ec80e410d80f62252073c07b0cfd02fe03d9064815701ec33b40a580f61a9204cc07b205d01ae24585dd08aa05ec33a404d83aa1ae428981a908a61f7a00dc04d0002060c073832d0156296c055806b1492006c0268245000204bc28a80bf1e3613dc50b406b803602ac289806b003609142ff920a803702ac00d8a59014a039c055832d14b628ec009851701322932052c0ab1445013600d82450b3a013204cc123149101ae0098a22809b039c0268315049a3952026c04d00de42f2026c04d01ce00041b180b2809b4f941228d5304363a3200dc10d0022006a01cd2cd05d1006e00d80e7065a2cca00dc10d021e188c00d865f0f32006c0868001030642f200dc245021a006c0268b23026a043431d80010306082c1b983a5037d006e0878657021a000412286230c9604e409a80e703060c0c00d821b01824b7c6f283c9187e0d542678af909fa2c2200dc10d021e188c18180010306195c122864b0272411409a80e7013201ac1e4801b00721cec447401b80720e9420f801a8073083c18880a4803700e400d410f96462ca4803850f162a043409a8b0701ce1ca44e091d6821b02ac511810d01ce02ac122859f0026402409785171492294c52081ed147504360558245000204343d3836f14450436122810d0b96043a086c0e701560cb4086824503d6043e10e8e8c821b288450e8d9d0452285c0ad881081570cbc087404d815614b402640e781ce0914000810d002206ec599850b0a2e04d45488a8b09e604e2086c245000227fc088810e81cf00040868653021e27fc000810d152e04d454584fd15422a74804839b01ce2a42086c245021a057c008811082bf2c8c03f810c826b40ac814410f821e057c1948001201204bc54e8a8b026a2a420afc329000229e2097c5150025005e00b82950532322a00bcc5f05223182006c269217a04bc32d89950cb2367494386210c3e26340068016825f004413490bd03d6196c00083750372129c304863f132619543d2876708e6156a08dc3411645041e2298424818b031405c40d78022024203dc07b108503360008738816b145c009407d9122035203dc011104e202403d807d1d1d01fe03f81ba814730c461585eb186d024606681310379021e85982ac810b47e41088bde804b0d34012402f80ba00ba032c3a50756015c0d6404b8ede4b6416c40138022004c78d8a410cbe012c0088597002624fc02580110026078480b89ff149a0ee410c90590236267a025c01103c2004c78d8a41010a401c30f8621149a196c5248065009628b40488a54810b004452c80139e36004c0428ba10146021c27984f70169021e042801301460784803861f0c42021c32d8b6f03fa07e205ac65b16dd021e0f0810705c2021c06b80130169035e2b9839b1972035a083c013010a405c55240a3810e3e2a009c65f0026165c4c68013202e0ca454e4013a00e1884043865b0cbe41640f0861f1e36405c009811b020e04bc0af910b0ee61d441948a9123ae028a0afc329134904be1948a9682370dbc1ba88a7035e062c1b541078b2e00364c0898900ca00344b94013a00e1884043865b0cbe165c0f08f1b002626044c4801700ca17b44b94013a02e401c0f0865b0c42021c78d832915462a5c54880130147019454585ed1509021e179865f1e36028c2cb81f325b24164013815719be12fc453821d020e17dc0af8086820f028c32f859703e6009c0ab905905e6337c25f84968147028c05ac085177d028e042901701462a9405182f30cbe405c2cb81f3016a0dbc2e58171020e05ac02e8643025d041e2cb894a816b197c80b859703e6028c179821d03e205ac4a540a387220bcc32f83290146165c0f99059004e055c66f84bf0cbe165c45388a303c218dc7ae8eb10355028e0f08573072202140e780a30b161dd437f85b715d1028e0428329132607dc10189ef01461efc2e6846481470dd48038621202e0e942be8555029203c496984c31f7a2392042c65f016a028c042865b1e364b640be81e1039e401c310811b17220ee42798b6f020e12fc0f9826103fd046e05180851e3613dc27e8b670a5e401c3108107a27a130a051c08502fa0b8405a839103c2073c78d81590392028c27b84fd12222d9c1a78b9502ae15cc08d820311ce12fc4ec82bb0c4d028e0be80b50cb605640e48f1b039e07841708329202e24544c48185069e2ea40ab811b040612fc0fb89df0f7e15f42aa4039862200e2042c08502b2021432d817d016a0e4417981e11e3606e4051832913122604239869d0e4e156a051c1c903c23c6c31b802702ae337c25f80a3092e197c12f90170e7217a40f090070c3e3c6c1b78555059615f40ed87bf0856376c4ef89d9009627b2051d2d9072217a4336820d020e028a106c4210911041e18a8e731a420ee42c783d5020e2e52013c027273102160be80b5039e197c1ba80850292098470983151c090826101811a84030c4c18a8f6f0a3a3c3a0becf1b202e2a4405a839103c22a742b985870ee61cc432d8a9709ee1a7205ac1e1200e188478d9017016a2a4454e817d152e3fa438b8a8a82fb019454287170bda2a2a05ad0070c4202d40f081cf0c3e3c6c80b817d172a15cc7c58b6709fa0e6c915858682fb17a423984f70772) (ReplayFast.packedGroup 6 0x1a7c668803106ee110c03d808f18d101ee0188c57192e000c00685e90c76190c9c68245017601ec09f8ca6811f315c64b9407080a0184001800d0bd2095416e807b0d121a44653871d0cf604fc16783eb001e02ec2d282831919020e62b8c97000618e41bf8d550466479c60c80f7186231a409f8177064e329a01bc63907aa047420286370a3200dc64b8c47010633441bf8d5523ce30640e08c6881070f5400686670bfa204c31c866902ca000c1f384430866015c1d58031192e501c265861d0c6e167c0508245190646547cc810d194e06643ad813f03a2315a01bc6390cce19a40b28003001a1214209842301b2020c2fd8c9d1842312c669813f006e110c65582b5034a04e4091815118dd020e1ea811d0846036420986370c72000c28c90e90cce19a40b28405001a186c2a78c7f010605bc15780a5192a305c01b808f0d2e425c16e8d7d18ce05461228086814b0364030863708861f6439b86b5212e02942cf82451afa058c603814b0332302208ec003001a19a430b861b19aa114c240841309d2342a08dc58f179101c63d583dd27ed010665b8c2d09e60c82001c041034200342f486170c36054426584e721d611440388003007a006c87981f306de0dd40e881c30322052c06a82af059602fc61e8c751856322c0d3933b20861b9a05fc0e10839000e00681a10082185c30d815109ce43ac03884510996046c64880e10036000462081a7103a31e40ff8cbf056e113405f80030245046e0d081511f9643aa038c4510c72326c00d811b080a01c465d8c7706fa479c60f811d18d901c600d8c9b01c217a401e807119d21a442fa867b19d60adc16d411b8c720e942f0811b1975054602081a1001a05440b08ce12772332431b86390a320f4424083a5197505860a8804103420f5c664918b07ba32ea0a8c041034205fc0a8816107ae310a0b0d18b07ba31020a8c17f0082068400686370c72054462481610a320f4424083a5188105fe02081a1001a069c0a884d109aa058464c8cc5103a3f0c64241618c6e18e428c84630c6e18e431d84810cb605843fa8b0682a3054433486370c7218ec30d80c306ea1464292817f02ad054632d86370c76030a020c6690c2e18dc31c863b0c362fec5ee804117f2139c2688b8f0ad2075406140418342010400686370c7214642408565074a2fb408dc37503e101065fd81a121d6143422884cb17ba069c31c90f302a22f840a58ffb17b2101499d86ad0d661a5481c804117da046c07a801b06de070c0c880d517ce0b2c1de8be480832fa431c8c7706fa479c5eb804117c5054631c81b906ea05445838b230736060c5f641a183422f7400686670bfa06840d18c4721d609ec1ed8c408347068400686670bfa43045ee8c4707aa310a0d0c00d0cce17f40f190c1041608440d186370c7218ec0d08bfb17f2074c5f841a18cce17f486086370c7218ec0d083d519aa33640e9c51909aa196c06141a1800219a431b86390cce33246628c93034e146440e856b038a074c63d82cd04860684018869e842332b465983d517d9082e00686670bfa078c86086370c720e4418085190cb6046a0f1c1e30422082c0d38cd907b62fea108cc9707b62fa2105c6390cce19a400690eb1eb217f413d842d0c6e078c98186870062132c1058bf717ea101c03f8b4e84170f6c66c8cd1088a02840868c8283c7003433385fd21d61a1c018827b099632cc5f68c91197610fc0d3810d18f2028616680a0834719a430b86370c72186c277856709ce2e3a0c2d40701d22fa202dc6370c720c842658b8e801b068c006805b0c6e1eda02dc63700b616644ae405b842218dc006805b030a078c2d18cda83c718dc2d1895c830b18dc0c2405b8c6e016c0c2c5a317f9016e31b800d0416168c66d818500b50176333863b03c60172108cb5f04d5083e3578374809318dc31d80491641082e00686370b460cd20fec5b51f61005e00b8c1118160a34607419181ea201a02dcc6f0c6e199c31d82ad03210036006863703fa166402d41ed85962f9202dcbfd18de338c02d81ec83ff4a248dc41b7836e0da20fec1fd03b70dd40ed41fd8c6e18e407a8e5b0aca123c28c845121d507e66498ca5202230520f6c63907ba0f5c6568c93074a108c12a8405023a30520c4c63925524fa202dc4510cd2199c0f6818927be132c02d8321022d036607080d9182101261018a20807700ec5f6804917c50176497821c801b07dc231800d00ba2fb40fe83b108a207e430b86370c7218ec5918b070b1a1dcc39883e109de4bec2798abd018507f631b859902e9017602e81a38c6e16645fe405d8c720e9431d805d0e2a0a2c00d8637080a108c13985991841017602e8830810f017431c86670c7608743218e33075a108c043400d83fa18ec10e86370002006c90581111a52262c2d1800d034507f631c811b06de00040fe81e30a3907f631b859904d107e632d899683e718e408d41f18c6e18e431d8b23160e0e7c0b041ed87ba32f201dc03d0076318a0c2cc77030907ae04d8c6a83c30c4c53b41db8c6e18ec0de41cf8c6e27120dfc1cb035b36bc11941918222026a0c2c3db1979060e02d86e282fb2f945f8858f17fd05ee31c83db07aa32b4089837f046630ba0b8c8d7022a27d20b5c53702c9057e4d58e7480cb479c03240bf834e02fa08fc4fd101d)) (q (ReplayFast.packedGroup 6 0x187430d84e7198a0f0c3154037806e338c1d890eb0077000c33486370c723f8428c4037800e199c2fe8b5e800f001c32d81bb000618ec31b80070cb6482c03a80730c722c1c0f980010cd2185c30d800f006e072c01d814d0ade15a409f800d0dc6350c274818f0186041c27982cd07f500ee0038037039618dc31d86390cb62c1c0078003241601d40f986691c6200ec2b584551a860034167807c8077000c0038037039619a40c686370c7618e432d8b07001e482c03a800108c204fc0da80d5059a1ef453b4037800e18dc31d86390cb62c1c0078003241601d403980010c2e186c01b90e90dc6337c01d814f09d2030c2798c33198a312407e84d50626338409f8ca8807718e431d8637000e196c78c8639000618ec31b80070cb6482c039803707560ddc8748cdf0dc600cc0008085160e2c8c0f985531856309461780e500ce29dc51088fd05c200ec277850d11d6030c611820703f604ec41a86c9015500ee5e8863b0c6e001c32d85d10cd218b42b78a9b08c6444c0aa4037800e18dc31d86390cb62c1c0078003241601d40f98669006e3c64616814d0ad204fc0064037806e000a019c0030c722c1c0f983a51c22304c0198c53006f053c0a480408067000c31d8637241601cc31c8f1911fa30b40b991c3189d003e31c866702d643ec6db87c0800f18dc00380030c76053c1ba81bc801b000431b8c4103c2328a003c0010006185c31b86390c36003403a8007171e4bec1b79107027e139a003c003001a01d4000800f00fe2c8c8838006801f000c00680750c7218dc31d800f0102001c0c38b23160e00dc9378032800f000c1b786d106ea04fc0a4800719c230cc624845f0226135466240378006003403986370c7218ec0f98cb7074a0eac63b809f084633146d78c3302260ee45e4400f8006003403a8667183600dc00782ac806f326400186370c7600dc6358299133a073c17e8375029230ca01bc003001f41d4671400d8036000c31b86390cce18ec19e93db02220ab44c381ea8017000c31c93e08007000c01d800b001e0f5c1ee83df001a00dc2408cc2800700ec005800f09de000c006803d0ac2056201ec667007900ee005800f09de003430b86370c72199c30d8b8f09d200ec01ec5fd04f64ffa01dc00b09de055c005861709de18e431b8b8f0c36000c27484530c764bec0ac81c91b5e0f12007cbdd001e002c00686670bfa2fdc1e983d917e209ec5f6400f801613bc0ac8001000619a431b86390cce15840928b8f25f62a1c0b284e306de0c540f6400b8006003431b863900162fe401e8bf1001e2fb41e6837917fa2fdc229855d0bea14648798bdd003607cc1ba836f02961fa40c88bd905962f9c02380fb17ca05f40ef400f80162f7431c83a500162fe401e8bf100ce2fa400686670076015402e842300ae35542fe8bf707560614030800f05660ac45f280cd17cd003e5f18bf5087609145f48003001a17a430c866700ca09d45f385bf001e04b433d813517d501961228003001a17a4333828b08b20a9c04c81951119018631c80570756003433383a5084617f401d82450cd2059487480030c761c5412f8097013e0a845f2813f19be2f9c5f587b917b1017602a800b0076091431c83a5080a2fe401e8bf117d200342f486190c6e199c31d8bd700ba17f45ff925b08260adc28c8bf50b7236f42658be323ce1c5412f803105522f9499b87bd116501765eb8639074a10145f4800d0bd219a433385f508660dfc8f3806517c636f415982b117ca07f45f3405580162ff201dc6370b3e2ff2005c0030016117401d803d1f9232da01ec003001a199c26e805d0aba43042fe403b8016000c31b863907b6015401d8c9909ba157428c403b8006002c1ed8055001a00ec240805d19c617d467382b7007a17a431b859f048a02fa02ec6370c72137428c40558006003433385fd19aa1374860403b807a000c005800d0bd2049402a8ce318b217d401d8ce680ab1174334861b27aa13742ae8d0a8017000c00685e90c72002c1d28175006e0f6c01e83d11986324c09285f518aa333c01dc2b7067500de31c83a500e205d4001800d0bd2084464881250aba4c442fa8c5301de32fc60982b70251002e01b800b07a2324c006817507b6330c2fa8ccf056e17a400d83d1192600f405f400b80e205d431c86670cd20594001800d0c6e08446488cad0aba121407085f50a3232fc26582b7089631043e78c4f020e002c1228255049e318c63c82c500b9002e648800d0bea32fc15b85e9001600ec05f400b992200342fa8cbf056e038400185e90c7218ec0308c1300aa002c145809f05ae470c3798c2d212e460a005c055001606047e640618cd2199c0448521086900de20286390c7600dc6628c9300c2108c60a807b04e60a2c14c86a118c901ee649824504aa021c63240619926038431c86670cd20594001800d0c6e17f466180610a32132c621807b0866330402b843b075600c40508c7b049e3e640868ca5033204fc0768c5480f718e431b8519099605ec6614061801a199c2fe8c930c7219a40b280030abe31540308cc106fe355411991e701ee305461793ef027e05dc12a81f880c3154c661800d0cce324c0708639080a17a41f3843b1fb21a7c3a183770e6a0fa201bc6390cce19a40b28061000600341ea811d006e12042af925b0106) (ReplayFast.packedGroup 6 0x442489e93e5035e0064437819b0782200202bc02700820e4408581ef0022014480681f7001616343ba86ff00fe202a020c1ef00220144806802703ee002c174839100f2015c7f1402f8022142401384990c86010401782e88083009c0088643013a07bc01580170b460144284900d001621b40f481e5227a017c1c883af0082173402a85bb00d6040a01cc1ef0cb60242015c0270056008c1f88131007100ae0f7802703ee002c04080850ae60e34055852f1b81009e9c280b1004e118c0d4802a8083015c91c402b83de00ac013807d08c614ec02085cd00d240349c2805100160e4c06f8ab500ca0e4405c847300aa08140374041a70a02c4015802708c607bc0d480af00f900ae9c280b1270a019c0f78017015d009e07f804103de002c24c80890a7640340158073016e14241c98d370722009c20984212472026c02a847b00ee19d205bc719011100ae044900d005607bc29d804100160004284839301be0e442118413084202dc00b84850102441c91c8055110a250c2dc8119133647b205bc65b01370e4c1c8853b01be07bc0059101156a02ec0574089808202dc244806783de02240058067013502de32d80b08083010429d878f03de0e4c1c8900d01be002c05b85cd01d62ad405dc0b900aa01fc91c40b98b9a03ac13f88850556106c2df40b7808214ec3c780af83de0e4c1c8809b8016020403c8fe30136002a020c0410a5e0122020c1ef01ae403402081ef00fd015e1a78056808302bc0f78391001648e402a852f01be497c02040b183de06f204dc09b00a1010628481ef093214bc69b859900820412057c1ef1dc214bc024878f0722002c042857319ba239c17c805080cf0e6403340ab8c1e014c1048050814b37cc1ea8cfe8147028c75583df1a59028e1e980a2811b0214046805481470f5c698408d80ea0232050c01100a1027e2a385668087034406080c70085026e1018052813314c41fc8526801f1714007408b8afe054a015c02b0115025e2898d92812b2c5422d8b071ffe2c8a047c43d0876362a02ec2e305c20172044c017012101ee04481bc802f196c2e5836f06ea06bc00080170eca17f200bc08f000202141b78375035e4f9482c82b92222172c36680170316036c06a847d08a205a403d83a50e72220c5c785191ef23c1c2c78f88811f4f9482c836f2222172c09f92590172062c00b408b80622ad2005c00b1781022600585ac810f002c045408580162f22041c00b03990206005809480ff002c0e3407d801602c203dc00b260501e60058f7680eb002c1154073801647e2038c00b114101be005892480cf002c5ae406580162ed2031c00b154d01860058b8680bb002c532405b80162b3202bc00b125101560058bcc80a7002c4f840518016296a001c6510005002e000800a8093142435440478fde050c2b7400380060bc2020c0030be500f600181e68077000c9cb403780061062019c0030ac5005e001866c8017002c0dd400f81a604f2006c513225d002e00587fb24a5002e00887fb1499001e00d89668007005c00380030c72199c00585fd001e003402886e316be332c1e98cda801f002c00b84ef000619a41ec81f306ea1d1c0a4805b186100360038667001617f431b863b196632fc64880370bd6196c0aa400b8002005c27780030c6e18e431d80f30066002c228803b25f607cc583850109e6003c06185491882003406a8a77062a0b2c63c403b8066114400180f306ea072432d86e1106e0f12019c01709de185c31b86390c3600cc01d81f309620dd2019c00301e6005c00386370c72199c02883a50756461c019825d1e5e17ec6438bc90bf233ba019c00306ca18e41d28033002e001c00186370c7231cc6328c6f16be098492d8c5d2552046a01dc007000618dc31d8cad197a00dc32d920b04c231e4029858f197d00de00b80030c6e18e402d92fb227a30b2019c001002e001c00186390cce01441d283ab1a86461c15681890cb602bc02481ce802f005c6718b5f000e005c6738c99056e312400186670bd217ec2fe807901e631ac01d824504c232148d1807321361bcc8418c1b1a8632dc0f98147041d005e01b80070006199c01e80170bf600cc0038667000619a431b863919de312c64e8cdb19960adc22080630bd603a41e68cbd074a053c202814d18b6045c0cc80fb01ce3284087403381e615747e84017807a00dc00380030cd2187431b86390cce2d7c2f485fd00f203cc2ae814d1d3600ec28c814f048a09840398375232a005c1d58041082e064c01981f318c5010600386670c3216e405786371665005e00180070cce17f4231806f0c3218dc30d9187015e2f2400b838f07220f94395876d1de62c8a00bc6370cce105c1568275002e271201ed07d006f00dc00181db029e338a01bc003006e03cc48b803b04c2001c023804118c231cc6358c3918da317461382b7029e0c540d3844d007a3142023c0030292076a020c003006e03cc48b803b04c209140ed814f189233846198c85062a069c82e403d81ca056a019c03d006607cc609403d83e63242019c00700660adc9fc8c88806736f420280b7006500ee001833d21ce323c00e8667055a18dc31d80010036044490581b31292262c04d815d019100de00380030c6e199c31d85fd006e00ec265814f029a0dd408980a302a900de01b86170c32))) (q (q (ReplayFast.packedGroup 6 0x19c0008025004e015c01883c90072072c01b80130292012a02bc3b900a9012e0378e2480732a942398b6f151a00e45494037801a055c0d6819a806300040338245001a00c401383df07a600dc26584f309ee0f24009852f007a072c0e2806d0b4e01a4310919726c2052406a8bf31a360abc025805715322a7c46786c71506364c0ec82351a92018c11680590db2023c7f385211f8e028a031c3d307be03a46b24059855e091423c8a830e8a364c84d81d9046a08b46a4405781aa012c1578d1b08d211dc0cf8fd31a59012e68d8011062a0b2c6a4403780aa005c00a802109fa004a018c06723f6005402a806723f601b431080f5006a43c4279801300621302019c4f3002500c62108032804700c41e28022805b14a401b925e8053018400683c71b5e055a011c84900c201ca00ec52d013d0016002801d018200c44408061078a01ca002c01d01e6001406080bd005a005c297856f0aa2008c0b6889e804704ac78b401d82b2001601880c1000a01841e5400581e203d4002801d002e012a00ec8490335001607a80f10336212407a80f103360014018801d0c021672002c0ed005a00a401880750182005c1e580f101ea012c0cd801d0752015c031807700b2122c1c880230266002c30f90a51e560014022407781e21ce4425407581ea03c4060803110920f140cd400f80260e6c02240098012003a039c009012901c6004845a80df00240b840038212000a036d131000501ae00481d680d31ecc00140679c16000a032c0092381018e80b800280c33c6c001405f8012065a02ec50f0005016e32f800280af165c001405580122c52029c00915e501460048a22809f0024538404d801229e2024c009166101160048b228087002459640418a2a000a01dc5c50425009e0048003004e143c01d8b14804f00240208cd7001a2ca45118b23004e2c541dc8f8d25b2007c1a08f80804f002400b8b070736009c17d81408083000c0048041002e142c58384fd00410106020800900062c542798b070a5e13dc1eb83b909a62c6489893a10c42130c0a48d1e8083000c0048b1509e62c1c00f8001007a1ecc7388a790012000418a83131e1a3db416581b6807b13dc010403b800600242778515160e2c8c1cd8e750e9e1cbc7d5802580122ca2003c009000d00860048b1c803f14bc00b92d91c45006e00185110d1604244a040158a16000a009cb070013000c00a865b06ea06e40048b6f002613bc00d84730ab61d8400f8041069e2dd4735936c8037005401e8b850013000c00990090cb613bc00d803b004a00841cb839b17522d3c0278008804b196c5c880251729008673a80210e9d00ee32d8bad004a2ee2010c72f0ee23bcc7d584731751006e001801306ea052c0a781b9007a4024000801b048a416400f84ef0076249c5528bc7177e2e841a782e10c8e0e6c2b9806d092a23ac30a86bd040609cc5ed4009802a416400f800d00122e54828875113c600840bc4041802a4164485403d80060004049801a80730e6c0af401b8006402400d8981003600544be803d0036416401c80030e921d543a7877b092a0104324830b0036007c00984ef03ea0ee426c83151f72263201ec003003600f2020c01b0002252a01cc003003e004c2778038807b02d44c4403ba0b2007c00a8b85022a249a01cce7523b20e6c454402f8c8e174c2bd83b90d81009e1cd87f6803f007c0068a4c803f000c00f80272482024a013c00d003624fa00fc003001a02d4524801f004a003400a8a3a804b000c239801309de032a00fc00d14b100668048002802b04bc00140119a360c4c6ba400f962a2c1c22d84f3200100360088023000d002e803800380f6009c00682b900a60104005800300aa1984042802500a10036042800300aa19840208027002e059c2ee8075001a10140058feb0b320004328800f024e04ac02280511c56017417e81451dca124c01e400f80ea009c00b808502ce01542bd866100fe023480981ab0b524ae43bc839d07ce07742c88015093603e402b400d8006196c03a85dd091201f42cc8fa68007000c0138017078e00342e285c30cb61664244807d00310036013800d005e1cfc013800d005e0ae429d8d1d001e14ec00b849b07f2342c00f402f8002003432d8599004e14ec00b849b005e0fe4031801f1a160b2401c84610b0216f41218e790165007e1fc8940801b009c006804d001a01f42448027002e000c1e385990033020c7c8400d804e006400081a90d7200348699107090e22140624019804e0ae400c80c701a6030406880dc80334f2c00c85fc8007009c2bf8003003e16e401d8675057202b201dc02708c2250200fc0270076000c2bf8513002e022c021849d071e007c04285c30b8e083403e85991ffa37e47c885b10091010e013801720f6250201dc0030afe009c24e801700760e3c26083c90cd6010a01dc0010075015e2978c7e8077009c02080170ca200ea001c0270082005c000800280930ee404340418152009a01cc0cf201d009e03d80a10092009c56c805b00820bcc03f80790071012603d865b00ca002c1a38663023e0182020d05900f500e608f800a805f0fe42e280990a521894164402b8926148a013c65b00f500660388888802f07bc0488509007200ac806802703de126400b802f0082048402b85ed00921224335836f06ea) (ReplayFast.packedGroup 4 0x9c72d844f091214fc00980210ab61d843a5802b09650046002803300320152004c00b0c7a0054001800500220e441d2853708f6159c2a080088023072c02d8005002a015401980130006256c008839b072e005c130880d009d005e00180050052066c23d8b4e8023072c0088005002a015401980130006256c7b58e21001a39a4189806e8023003400281bf002a05240e5802900e5001600b8071002e000c002801108c6015400e803c8023001402d801f002e000c0698067004e396c00d830b12b60d54130824300220f7402a803f007a0c4c23d857d1cc5006e000804c800b007c00180d1000200dc026400380ce09140008031000614bc00f80050396071403685a70c42465c260814900364d8402f80d5004e008c73980371b1e038c01685210f9a3ab442a80a4805b04048cb40238a5e4d84260801b002e01548cb814903960f5421e8057076600b42908d990046392c67f840900a5008e1578245080a025c1f481d9046a1cdc41c8d4e800b000c00b92f30a5e126c44f89411d2a04dc002806480070064018800100ce00341e48025004603d48fd8e5b006a072c0e2806d0c42015400983b9006e00e41cd8f790006148a01cccc7092a27ec72488da806f39cc18983151ede029c7874023804a000401883c90046015c7398201001a)) (q (ReplayFast.packedGroup 2 0x14431882e1001e00444ad8354802300ec246400f8bba010c33085d3005e3e5c2668e768007000c0ac400980ce0122002c06108c6000c0338005002215b42b7907b0a5e01ca002c06708c6000c0238010800700040018005001d000e00480670006004601084730091000e0088003001201ac00280670372) (q (ReplayFast.packedGroup 1 0x11417085730082004c24a839b096606c40ce4003800e00040308055004a0ee402d800304c2001401380f30016187c02a93b90012019c0068045009a) (ReplayFast.packedGroup 0 0x4001800500ba0152002c00309de0034026802500a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29995 : (runProg 6 (evenMask 217) (s29995,get4 s29995 0) p29995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h75 h76 h88 h93 h94 h100 h109 h114 h115 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5327 u32 32) u93 93),Z879,Z879⟩,⟨(R u109 Z1914 109),Z6029,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7046 u75 75),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4668,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),Z5460,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2070,Z6427,Z2070,Z2070⟩,⟨Z3331,(R Z7283 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z418 65),(R Z5007 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z5613 u32 32),Z1322,Z1322⟩,⟨(R u36 Z2256 36),Z6730,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3581,Z7605,Z3581,Z3581⟩⟩,⟨⟨Z680,(R (R Z5164 u63 63) u127 127),Z680,Z680⟩,⟨(R u65 Z1694 65),(R (R Z5785 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6858,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3805,Z7808,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4414 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u114 114),(R Z5350 u32 32),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1962,(R Z6094 u52 52),Z1962,Z1962⟩,⟨(R u121 Z2956 121),Z7148,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R (R Z4732 u63 63) u127 127),Z294,Z294⟩,⟨Z1108,(R (R (R Z5502 u63 63) u115 115) u127 127),Z1108,Z1108⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6530 u88 88),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3386,(R (R Z7351 u52 52) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z470 76),Z5052,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1389 u92 92),(R (R Z5641 u32 32) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u109 Z2336 109),(R Z6760 u75 75),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3644,Z7624,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z5208 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R (R Z5815 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R Z2717 u100 100) u115 115),Z6877,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3861,(R Z7842 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4466 u32 32) u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u115 115),(R (R Z5389 u63 63) u127 127),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u7 Z1987 7),(R Z6202 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R Z7222 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4938 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5540 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,Z6630,Z2183,Z2183⟩,⟨Z3467,Z7493,Z3467,Z3467⟩⟩,⟨⟨(R Z515 u12 12),(R Z5089 u32 32),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1469,(R (R Z5724 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2401,(R Z6804 u52 52),Z2401,Z2401⟩,⟨Z3679,(R Z7676 u52 52),Z3679,Z3679⟩⟩,⟨⟨(R u76 Z785 76),(R Z5243 u32 32),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1802,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1802,Z1802⟩,⟨(R Z2771 u125 125),Z6894,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4582,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1006,(R Z5424 u93 93),Z1006,Z1006⟩,⟨(R u71 Z2023 71),(R Z6358 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7263 u52 52) u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4966 u32 32) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5580 u63 63) u93 93) u115 115) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z6690,Z2232,Z2232⟩,⟨Z3517,(R Z7559 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z605,(R (R Z5122 u32 32) u115 115),Z605,Z605⟩,⟨(R Z1600 u93 93),(R Z5755 u114 114),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2489,Z6825,Z2489,Z2489⟩,⟨Z3759,(R (R Z7725 u52 52) u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z830 1),(R Z5301 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5970,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2874 u115 115),Z6966,(R Z2874 u115 115),(R Z2874 u115 115)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4311 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R (R Z5334 u93 93) u114 114),Z885,Z885⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,(R Z4685 u114 114),Z247,Z247⟩,⟨(R Z1075 u93 93),Z5471,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2077 u100 100),Z6446,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3351,(R Z7289 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R Z436 u75 75),Z5019,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5618 u32 32),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),(R Z6737 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3586,Z7609,Z3586,Z3586⟩⟩,⟨⟨Z696,(R (R Z5177 u63 63) u127 127),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z5796 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6862,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3827,Z7814,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z5370,Z926,Z926⟩,⟨Z1968,Z6115,Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z7165 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R Z4915 u114 114),Z298,Z298⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5510 u32 32) u93 93),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6586,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3415,Z7377,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5056 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1396 28),(R (R (R (R Z5646 u32 32) u63 63) u115 115) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6767,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3651,(R Z7637 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z5225 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5842 u63 63) u114 114) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2740 u54 54),(R Z6881 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3868,(R Z7851 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4518,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z972 28),(R (R Z5402 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1995 7),(R Z6218 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R (R Z7227 u75 75) u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4945,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5547 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6642,Z2188,Z2188⟩,⟨Z3472,Z7506,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z583 76),Z5100,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1509 62),(R (R Z5738 u114 114) u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z6811,Z2432,Z2432⟩,⟨Z3707,(R Z7699 u88 88),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z796 76),Z5266,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R (R Z5868 u63 63) u115 115) u127 127),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 Z2812 126),Z6898,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4130⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5432 u32 32),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2036 36),Z6382,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 Z3205 126),(R Z7268 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4975 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u75 75),(R Z6702 u52 52),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3524,(R Z7580 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u109 Z629 109),Z5138,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1604 u127 127),(R Z5768 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2503 u128 128),(R Z6834 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3763,Z7769,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u45 45),(R Z5986 u88 88),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2878,Z6978,Z2878,Z2878⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4330,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R (R (R Z5339 u63 63) u93 93) u127 127),Z895,Z895⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6058 u88 88),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7101,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R (R Z4690 u63 63) u114 114) u127 127),Z270,Z270⟩,⟨Z1079,(R (R Z5480 u63 63) u127 127),Z1079,Z1079⟩,⟨(R Z2082 u100 100),(R Z6502 u88 88),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3357,Z7314,Z3357,Z3357⟩⟩,⟨⟨Z450,(R (R Z5028 u63 63) u127 127),Z450,Z450⟩,⟨(R u28 Z1346 28),(R Z5622 u32 32),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,(R Z6748 u75 75),Z2280,Z2280⟩,⟨Z3596,Z7615,Z3596,Z3596⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5189 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5801 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z6866,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3833,(R Z7825 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4434 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z5375,Z942,Z942⟩,⟨Z1973,Z6150,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7182 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4923 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5515 u32 32) u93 93) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6606,Z2151,Z2151⟩,⟨Z3427,Z7384,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z482 76),Z5071,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R (R Z5651 u32 32) u63 63) u127 127),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6774,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3658,Z7660,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z740 71),(R Z5233 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z5850,Z1765,Z1765⟩,⟨Z2751,Z6885,Z2751,Z2751⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4554,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),(R Z5410 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2010 71),Z6294,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u115 115) u127 127),(R (R Z7243 u75 75) u88 88),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4950,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R Z5552 u93 93),Z1195,Z1195⟩,⟨Z2196,Z6654,Z2196,Z2196⟩,⟨Z3495,(R (R Z7520 u52 52) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R Z5109 u93 93) u114 114),(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨(R u62 Z1520 62),(R Z5745 u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2452 u127 127),Z6815,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,(R Z7708 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z801 76),(R Z5272 u115 115),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1822 36),Z5883,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2825,Z6920,Z2825,Z2825⟩,Z4152⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1032,(R (R Z5437 u32 32) u114 114),Z1032,Z1032⟩,⟨Z2044,(R Z6395 u52 52),Z2044,Z2044⟩,⟨Z3318,(R Z7273 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),(R Z4980 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u93 93),(R (R Z5602 u32 32) u114 114),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2243,Z6713,Z2243,Z2243⟩,⟨Z3546,(R Z7584 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z653,Z5146,Z653,Z653⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5776 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2507,(R Z6838 u88 88),Z2507,Z2507⟩,⟨Z3780,Z7779,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5312 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1899 109),Z6002,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7012,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4261 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5345 u32 32),Z907,Z907⟩,⟨Z1956,Z6082,Z1956,Z1956⟩,⟨(R u121 Z2951 121),(R Z7122 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z290,(R (R (R Z4706 u63 63) u115 115) u127 127),Z290,Z290⟩,⟨Z1088,(R Z5496 u114 114),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z6518 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,Z7337,Z3378,Z3378⟩⟩,⟨⟨(R Z462 u12 12),(R Z5045 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R (R Z5633 u32 32) u115 115),Z1358,Z1358⟩,⟨(R Z2289 u100 100),(R Z6756 u75 75),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3611,Z7620,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),Z5198,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1724 36),(R Z5809 u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6870,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3854,(R Z7830 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4450 u32 32) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z5380,Z948,Z948⟩,⟨Z1977,(R Z6178 u75 75),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7209 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4932 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5520 u32 32) u63 63) u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z6615,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3447,Z7428,Z3447,Z3447⟩⟩,⟨⟨Z491,Z5081,Z491,Z491⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z5714,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R u126 Z2390 126),Z6798,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3670,Z7669,Z3670,Z3670⟩⟩,⟨⟨Z758,(R Z5238 u32 32),Z758,Z758⟩,⟨(R u36 Z1773 36),(R (R (R (R Z5856 u63 63) u114 114) u115 115) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2766 u125 125),Z6889,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4566 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z987 28),(R (R Z5416 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2018 71),Z6334,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7258 u75 75),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4957,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u32 32),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2213,Z6678,Z2213,Z2213⟩,⟨Z3503,Z7547,Z3503,Z3503⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),(R Z5117 u32 32),(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R (R Z1576 u32 32) u63 63),Z5750,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6821,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3721,(R Z7718 u88 88),Z3721,Z3721⟩⟩,⟨⟨Z811,(R (R Z5284 u63 63) u127 127),Z811,Z811⟩,⟨(R u36 Z1829 36),Z5958,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2854,Z6951,Z2854,Z2854⟩,(R Z4170 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4650 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R (R Z5442 u32 32) u63 63) u127 127),Z1047,Z1047⟩,⟨Z2054,Z6418,Z2054,Z2054⟩,⟨Z3325,(R Z7278 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z387,(R (R Z4985 u32 32) u114 114),Z387,Z387⟩,⟨(R u28 Z1299 28),(R Z5608 u32 32),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2248,Z6723,Z2248,Z2248⟩,⟨Z3564,Z7599,Z3564,Z3564⟩⟩,⟨⟨(R Z675 u46 46),(R Z5151 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1663 1),(R Z5780 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z6851,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3786,Z7799,Z3786,Z3786⟩⟩,⟨⟨Z871,Z5320,Z871,Z871⟩,⟨(R u109 Z1905 109),Z6014,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2925 u128 128),(R Z7029 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5330 u93 93),Z882,Z882⟩,⟨Z1920,Z6030,Z1920,Z1920⟩,⟨(R u57 Z2933 57),(R Z7047 u75 75),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4670 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5461,Z1072,Z1072⟩,⟨Z2071,Z6430,Z2071,Z2071⟩,⟨Z3335,(R Z7284 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5614 u32 32),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2259 36),(R Z6731 u75 75),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3582,Z7606,Z3582,Z3582⟩⟩,⟨⟨Z683,(R Z5173 u115 115),Z683,Z683⟩,⟨(R u65 Z1695 65),Z5786,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6859,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3806,Z7809,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4416 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),(R (R (R Z5351 u32 32) u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1963,(R Z6102 u75 75),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7153,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4904,Z295,Z295⟩,⟨Z1121,(R (R Z5505 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,Z7364,Z3388,Z3388⟩⟩,⟨⟨Z472,(R (R Z5053 u63 63) u127 127),Z472,Z472⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R (R Z5642 u32 32) u63 63) u114 114) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6761 u75 75),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3645,(R Z7625 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),Z5213,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R (R Z5816 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2718 u100 100) u114 114),Z6878,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3862,(R Z7844 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4467 u32 32) u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u115 115),(R Z5397 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1990 7),(R Z6206 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7223 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4939 u32 32),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,Z6634,Z2185,Z2185⟩,⟨Z3469,Z7494,Z3469,Z3469⟩⟩,⟨⟨(R Z517 u12 12),Z5092,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1470,(R Z5732 u114 114),Z1470,Z1470⟩,⟨Z2408,Z6806,Z2408,Z2408⟩,⟨Z3690,Z7677,Z3690,Z3690⟩⟩,⟨⟨(R u76 Z790 76),(R Z5244 u32 32),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1813 u100 100),(R Z5864 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2800 126),Z6895,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4584,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1012,(R (R Z5425 u93 93) u114 114),Z1012,Z1012⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7265 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4969 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5582 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z6694 u52 52),Z2236,Z2236⟩,⟨Z3519,(R Z7562 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z5123 u32 32),Z620,Z620⟩,⟨(R (R Z1601 u93 93) u127 127),Z5757,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2495,(R Z6831 u88 88),Z2495,Z2495⟩,⟨Z3760,(R Z7727 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5974,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2875 u127 127),Z6974,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4312 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R (R Z5335 u93 93) u115 115),Z887,Z887⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R u57 Z2942 57),Z7074,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z267,(R Z4686 u114 114),Z267,Z267⟩,⟨Z1076,(R (R Z5472 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z2078 u100 100),(R Z6450 u88 88),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3352,(R (R Z7292 u52 52) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z440,(R (R Z5020 u63 63) u127 127),Z440,Z440⟩,⟨Z1341,(R (R Z5619 u32 32) u114 114),Z1341,Z1341⟩,⟨Z2274,Z6740,Z2274,Z2274⟩,⟨Z3589,Z7612,Z3589,Z3589⟩⟩,⟨⟨(R Z699 u94 94),(R Z5181 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5797 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u54 54),Z6863,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3828,Z7818,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4428 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5371,Z935,Z935⟩,⟨Z1969,(R Z6126 u88 88),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7172 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4916 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R (R Z5511 u32 32) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z6594 u52 52),Z2136,Z2136⟩,⟨Z3422,Z7378,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z479 76),(R Z5060 u32 32),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1398 28),(R Z5648 u32 32),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6768 u88 88),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3653,(R Z7639 u88 88),Z3653,Z3653⟩⟩,⟨⟨Z728,(R Z5228 u93 93),Z728,Z728⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5845 u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2741 u54 54),Z6882,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4530 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5406 u114 114),Z973,Z973⟩,⟨(R u7 Z1996 7),(R (R Z6226 u52 52) u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),(R Z7232 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4946 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5548 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z6646 u52 52),Z2189,Z2189⟩,⟨Z3473,Z7508,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5101 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1510 62),(R Z5740 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2434,Z6812,Z2434,Z2434⟩,⟨Z3708,(R (R Z7703 u52 52) u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5267 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1817 u115 115),(R (R Z5870 u63 63) u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z2813 126),(R Z6899 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4134 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4598 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5433 u32 32),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2038,Z6386,Z2038,Z2038⟩,⟨(R u126 Z3207 126),(R Z7269 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4976 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u75 75),Z6706,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3531,(R Z7581 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u109 Z632 109),Z5141,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5770,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2504 u128 128),(R Z6835 u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3775,Z7772,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),Z5308,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨Z2888,(R Z6987 u88 88),Z2888,Z2888⟩,(R Z4204 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4334,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z901,(R Z5341 u32 32),Z901,Z901⟩,⟨Z1951,Z6070,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7103,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R (R (R Z4692 u63 63) u114 114) u127 127),Z287,Z287⟩,⟨Z1081,(R Z5488 u114 114),Z1081,Z1081⟩,⟨Z2083,(R Z6506 u88 88),Z2083,Z2083⟩,⟨Z3372,(R Z7321 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z458,Z5040,Z458,Z458⟩,⟨(R u28 Z1347 28),(R Z5623 u32 32),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2281 76),(R Z6751 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3606,(R Z7616 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5191 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1715 36),(R Z5805 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2635 u52 52),(R Z6867 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3835,Z7827,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4436 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5376 u114 114),Z943,Z943⟩,⟨Z1974,Z6154,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7196 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4924 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5517 u32 32) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z6610,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3428,Z7385,Z3428,Z3428⟩⟩,⟨⟨Z483,(R (R Z5072 u63 63) u127 127),Z483,Z483⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R (R Z5652 u32 32) u63 63) u127 127),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6778,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3661,Z7662,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1767 36),(R (R Z5851 u63 63) u127 127),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2758,Z6886,Z2758,Z2758⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4556,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z981 28),(R (R (R Z5411 u63 63) u115 115) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2012 71),Z6318,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R (R Z7244 u75 75) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4951 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u32 32),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R Z6666 u52 52),Z2198,Z2198⟩,⟨Z3498,Z7539,Z3498,Z3498⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z5112 u93 93),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1553,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1553,Z1553⟩,⟨Z2454,(R Z6816 u52 52),Z2454,Z2454⟩,⟨Z3715,(R Z7712 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z802 76),Z5275,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1823 36),Z5899,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2826,Z6924,Z2826,Z2826⟩,Z4154⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4616,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1038,(R (R Z5438 u32 32) u115 115),Z1038,Z1038⟩,⟨(R u36 Z2047 36),Z6398,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3319,(R Z7274 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),(R Z4981 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R (R Z5603 u32 32) u115 115),Z1288,Z1288⟩,⟨(R u36 Z2244 36),(R Z6714 u75 75),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3547,(R Z7585 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z654,(R (R Z5147 u63 63) u127 127),Z654,Z654⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5777 u114 114),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,Z7791,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R Z5313 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z6003,Z1900,Z1900⟩,⟨Z2905,Z7018,Z2905,Z2905⟩,(R Z4262 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4366 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R (R Z5346 u32 32) u114 114),Z911,Z911⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7127 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z291,(R (R (R Z4707 u63 63) u115 115) u127 127),Z291,Z291⟩,⟨(R Z1098 u54 54),(R Z5497 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6522 u88 88),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3382,(R Z7346 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1378,(R Z5636 u32 32),Z1378,Z1378⟩,⟨(R u109 Z2323 109),(R Z6757 u75 75),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3613,(R Z7621 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R Z5202 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1726 36),(R (R (R Z5810 u63 63) u115 115) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6874,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3858,(R Z7832 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4462 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R (R Z5381 u63 63) u127 127),Z964,Z964⟩,⟨(R u7 Z1981 7),(R Z6182 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7219 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4933,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5532 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z6618,Z2173,Z2173⟩,⟨Z3451,(R Z7438 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z509,(R Z5082 u114 114),Z509,Z509⟩,⟨Z1449,Z5715,Z1449,Z1449⟩,⟨(R u126 Z2391 126),Z6799,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3674,Z7672,Z3674,Z3674⟩⟩,⟨⟨Z762,(R Z5240 u32 32),Z762,Z762⟩,⟨Z1776,(R Z5858 u114 114),Z1776,Z1776⟩,⟨(R Z2767 u125 125),(R Z6890 u88 88),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4570 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z993 u52 52),(R (R Z5417 u63 63) u127 127),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u71 Z2019 71),(R Z6342 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7259 u75 75),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4960 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),(R (R Z5575 u93 93) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,(R Z6682 u52 52),Z2217,Z2217⟩,⟨Z3505,Z7548,Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5118 u32 32),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5751 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6822,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3722,(R (R Z7721 u52 52) u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),(R Z5293 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),Z5959,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2855,Z6955,Z2855,Z2855⟩,Z4176⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4654 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5454,Z1049,Z1049⟩,⟨Z2058,Z6422,Z2058,Z2058⟩,⟨Z3326,(R Z7279 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4986 u32 32) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1300 28),(R Z5610 u32 32),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2250 36),Z6725,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3566,Z7601,Z3566,Z3566⟩⟩,⟨⟨(R Z677 u46 46),Z5155,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5781 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,(R Z7801 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z873,(R Z5321 u114 114),Z873,Z873⟩,⟨(R u109 Z1908 109),Z6018,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z7032 u52 52),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4309 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,(R Z5331 u93 93),Z883,Z883⟩,⟨Z1924,Z6031,Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R Z7049 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4674 u114 114) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u93 93),(R (R Z5463 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2072,Z6434,Z2072,Z2072⟩,⟨Z3337,(R Z7286 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5011 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5615 u32 32),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2269,Z6734,Z2269,Z2269⟩,⟨Z3583,Z7607,Z3583,Z3583⟩⟩,⟨⟨Z689,Z5175,Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z6860,Z2570,Z2570⟩,⟨Z3823,(R Z7810 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u114 114),Z5363,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1965,Z6110,Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z4907 u93 93),Z296,Z296⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5507 u63 63) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),Z6574,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,Z7371,Z3390,Z3390⟩⟩,⟨⟨Z476,Z5054,Z476,Z476⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5643 u32 32) u115 115),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6763 u75 75),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3647,(R Z7628 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5221 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5839 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2719,(R Z6879 u52 52),Z2719,Z2719⟩,⟨Z3863,Z7847,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4468 u32 32) u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R Z5398 u115 115),Z970,Z970⟩,⟨(R u7 Z1992 7),(R Z6210 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z7224 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4942,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5544 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6638,Z2186,Z2186⟩,⟨Z3470,Z7495,Z3470,Z3470⟩⟩,⟨⟨(R Z518 u12 12),Z5095,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1472,Z5736,Z1472,Z1472⟩,⟨(R u109 Z2428 109),(R Z6807 u88 88),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3691,(R Z7680 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z791 76),(R Z5245 u32 32),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R (R Z5865 u63 63) u115 115) u127 127),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 Z2806 126),Z6896,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4124⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4586 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5429 u93 93),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2033,Z6374,Z2033,Z2033⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7266 u75 75),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4972 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2237 u75 75),(R Z6695 u52 52),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3521,(R Z7566 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R Z621 u45 45),(R Z5125 u32 32),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5759,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2498,(R Z6832 u88 88),Z2498,Z2498⟩,⟨Z3761,(R (R Z7728 u52 52) u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z843 65),(R Z5303 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5978,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6976,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4314 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z891,(R Z5337 u93 93),Z891,Z891⟩,⟨Z1937,Z6047,Z1937,Z1937⟩,⟨(R u57 Z2943 57),(R Z7084 u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z268,(R Z4687 u114 114),Z268,Z268⟩,⟨Z1077,Z5474,Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6474,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3353,Z7299,Z3353,Z3353⟩⟩,⟨⟨Z446,Z5022,Z446,Z446⟩,⟨(R u28 Z1343 28),(R (R Z5620 u32 32) u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2275 76),Z6741,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3591,Z7613,Z3591,Z3591⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5182 u63 63) u114 114) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),Z5798,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6864,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3829,Z7823,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4430 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5372 u63 63) u127 127),Z938,Z938⟩,⟨Z1971,Z6138,Z1971,Z1971⟩,⟨Z2965,(R Z7175 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z305 7),Z4919,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5512 u32 32) u93 93),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2138,Z6602,Z2138,Z2138⟩,⟨Z3424,Z7379,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z480 76),Z5063,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1403 28),(R (R (R Z5649 u32 32) u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6772,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3654,(R (R Z7641 u52 52) u88 88),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5229 u93 93) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u114 114),(R (R (R Z5846 u63 63) u115 115) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2744 u54 54),(R Z6883 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z975 28),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1997 7),(R Z6230 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R (R Z7240 u75 75) u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4947 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5549 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,(R Z6647 u52 52),Z2193,Z2193⟩,⟨Z3489,(R Z7516 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5102 u32 32) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1518 62),(R Z5741 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u109 Z2438 109),Z6813,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3710,(R Z7705 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z798,Z5268,Z798,Z798⟩,⟨(R u36 Z1819 36),(R (R Z5871 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4139 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4602 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5434 u32 32),Z1023,Z1023⟩,⟨(R u36 Z2041 36),Z6390,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7271 u75 75),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4977 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5598 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u75 75),(R Z6709 u52 52),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3534,(R Z7582 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R Z646 u93 93),(R Z5142 u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5772,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2505 u128 128),(R Z6836 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3776,Z7777,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5309 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u45 45),Z5998,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6988 u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z902,(R Z5342 u32 32),Z902,Z902⟩,⟨Z1952,Z6074,Z1952,Z1952⟩,⟨(R u57 Z2948 57),(R Z7107 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z288,(R Z4698 u115 115),Z288,Z288⟩,⟨Z1082,Z5492,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z6510 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z5041 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 Z1349 28),(R (R (R Z5624 u32 32) u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2284 76),(R Z6752 u75 75),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3608,Z7618,Z3608,Z3608⟩⟩,⟨⟨Z705,(R (R Z5192 u63 63) u127 127),Z705,Z705⟩,⟨Z1720,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1720,Z1720⟩,⟨(R Z2637 u52 52),Z6868,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3839,(R Z7828 u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4446 u32 32) u114 114),Z35,Z35⟩,⟨Z944,(R Z5377 u115 115),Z944,Z944⟩,⟨Z1975,(R Z6162 u52 52),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7207 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4926,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5518 u32 32) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z6611,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3441,(R Z7393 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z485,(R Z5075 u32 32),Z485,Z485⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5712 u115 115),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u126 Z2386 126),Z6793,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,Z7667,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R Z5236 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1770 36),(R (R Z5852 u63 63) u127 127),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2761,Z6887,Z2761,Z2761⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R Z5414 u63 63) u127 127),Z982,Z982⟩,⟨(R u71 Z2013 71),Z6322,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z7246 u52 52) u75 75) u88 88),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4952 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1204 u32 32),(R (R Z5566 u93 93) u114 114),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2207,Z6674,Z2207,Z2207⟩,⟨Z3500,Z7542,Z3500,Z3500⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),(R Z5113 u93 93),(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨Z1565,Z5748,Z1565,Z1565⟩,⟨Z2463,Z6817,Z2463,Z2463⟩,⟨Z3716,(R Z7713 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5276 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1825 36),(R Z5947 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2831,Z6926,Z2831,Z2831⟩,Z4156⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4618 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1044,(R Z5440 u32 32),Z1044,Z1044⟩,⟨(R u36 Z2048 36),(R Z6406 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3322,(R Z7275 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z369 71),(R Z4982 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1290 28),(R Z5606 u32 32),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z6715,Z2245,Z2245⟩,⟨Z3548,(R (R Z7586 u52 52) u88 88),Z3548,Z3548⟩⟩,⟨⟨Z657,Z5148,Z657,Z657⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,(R Z7792 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z859,(R Z5314 u32 32),Z859,Z859⟩,⟨(R u109 Z1902 109),Z6006,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2910,Z7023,Z2910,Z2910⟩,(R Z4263 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4394 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u114 114),(R (R Z5347 u32 32) u115 115),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1959,Z6087,Z1959,Z1959⟩,⟨(R u121 Z2953 121),Z7145,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,(R (R Z4720 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1101 u54 54),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2117 121),(R (R Z6526 u52 52) u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R Z7347 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z467 76),(R Z5049 u115 115),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,(R (R (R Z5637 u32 32) u63 63) u127 127),Z1385,Z1385⟩,⟨(R u109 Z2330 109),(R Z6758 u75 75),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3620,Z7622,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),Z5206,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1728 36),Z5812,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6875,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3859,(R Z7835 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4463 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u115 115),Z5383,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u7 Z1984 7),(R (R Z6190 u75 75) u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7220 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4935,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5536 u93 93) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6622 u52 52),Z2177,Z2177⟩,⟨Z3454,(R Z7488 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z512,Z5086,Z512,Z512⟩,⟨Z1455,(R (R Z5716 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u126 Z2393 126),Z6801,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3675,Z7673,Z3675,Z3675⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5241 u32 32) u114 114),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1782,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1782,Z1782⟩,⟨(R Z2769 u125 125),Z6892,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4572 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R Z5420 u93 93),Z999,Z999⟩,⟨(R u71 Z2021 71),Z6350,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3121 u92 92),(R Z7261 u75 75),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,(R Z6683 u52 52),Z2220,Z2220⟩,⟨Z3506,(R Z7550 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z5120 u32 32),Z599,Z599⟩,⟨Z1584,(R (R Z5752 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2485,Z6823,Z2485,Z2485⟩,⟨Z3756,(R Z7722 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),Z5296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),(R Z5962 u75 75),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2872 u115 115) u127 127),Z6963,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,Z4181⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4656 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z5455,Z1053,Z1053⟩,⟨Z2059,Z6425,Z2059,Z2059⟩,⟨Z3327,(R (R Z7281 u52 52) u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z392 1),(R Z4989 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1302 28),(R (R Z5611 u32 32) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2253 36),Z6726,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3568,Z7602,Z3568,Z3568⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z5156 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z5782 u63 63) u115 115) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6856,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3801,Z7802,Z3801,Z3801⟩⟩,⟨⟨Z875,Z5325,Z875,Z875⟩,⟨Z1909,(R Z6022 u52 52),Z1909,Z1909⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7036 u52 52),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,(R Z4290 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4310 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z5333 u93 93),Z884,Z884⟩,⟨Z1925,(R Z6034 u75 75),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z7060,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4682 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u93 93),Z5466,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2076,(R Z6442 u52 52),Z2076,Z2076⟩,⟨Z3341,(R (R Z7288 u52 52) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R Z5016 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5616 u32 32) u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,Z6735,Z2271,Z2271⟩,⟨Z3585,Z7608,Z3585,Z3585⟩⟩,⟨⟨Z693,Z5176,Z693,Z693⟩,⟨(R u65 Z1700 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6861 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3826,(R Z7813 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5368 u115 115),Z917,Z917⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7163,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,(R Z4908 u32 32),Z297,Z297⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5508 u63 63) u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6582,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3413,Z7372,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5055 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5645 u32 32) u115 115),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6766,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3649,(R Z7632 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5222 u32 32) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R Z5841 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,Z6880,Z2735,Z2735⟩,⟨Z3866,(R Z7848 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4514,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,Z5401,Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z6214 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R (R Z7225 u52 52) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4943,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5546 u93 93) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6639,Z2187,Z2187⟩,⟨Z3471,(R Z7499 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z519,(R Z5096 u114 114),Z519,Z519⟩,⟨(R u62 Z1507 62),(R (R Z5737 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2429 109),Z6810,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3696,(R Z7683 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5246 u32 32) u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R (R Z5867 u63 63) u115 115) u127 127),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 Z2807 126),Z6897,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4128⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4594,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u36 Z2035 36),Z6378,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3204 126),(R Z7267 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4973 u93 93) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R Z5584 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u75 75),Z6698,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3522,Z7572,Z3522,Z3522⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5126 u32 32) u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5760 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2501 u128 128),(R Z6833 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3762,(R (R Z7732 u52 52) u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R Z5305 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R (R Z2877 u115 115) u127 127),Z6977,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4318 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z5338 u93 93),Z892,Z892⟩,⟨(R (R Z1945 u46 46) u54 54),Z6054,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z7100,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z269,(R Z4688 u114 114),Z269,Z269⟩,⟨Z1078,(R Z5475 u114 114),Z1078,Z1078⟩,⟨(R Z2081 u100 100),Z6490,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3355,Z7301,Z3355,Z3355⟩⟩,⟨⟨Z447,Z5027,Z447,Z447⟩,⟨(R u28 Z1344 28),(R Z5621 u32 32),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u76 Z2278 76),Z6743,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3593,Z7614,Z3593,Z3593⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5186 u63 63) u115 115) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨Z2632,Z6865,Z2632,Z2632⟩,⟨Z3830,Z7824,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4432 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5373,Z940,Z940⟩,⟨Z1972,Z6142,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7177 u75 75) u88 88),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4921,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R Z5514 u32 32) u93 93),Z1129,Z1129⟩,⟨Z2145,Z6603,Z2145,Z2145⟩,⟨Z3425,Z7383,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z481 76),Z5064,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1409 28),(R Z5650 u32 32),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6773,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3656,Z7654,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z739 71),(R Z5231 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5849 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2746,(R Z6884 u75 75),Z2746,Z2746⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4548,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5409 u115 115),Z976,Z976⟩,⟨(R u71 Z2007 71),Z6262,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),(R (R Z7242 u75 75) u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4949,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6650,Z2194,Z2194⟩,⟨Z3491,(R Z7518 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z590 76),(R Z5108 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1519 62),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2440 109),Z6814,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3712,(R Z7707 u88 88),Z3712,Z3712⟩⟩,⟨⟨Z800,Z5270,Z800,Z800⟩,⟨(R u36 Z1820 36),(R (R Z5872 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2821 u114 114),(R Z6911 u75 75),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4150⟩⟩,⟨⟨⟨Z141,Z4610,Z141,Z141⟩,⟨Z1028,(R Z5436 u32 32),Z1028,Z1028⟩,⟨(R u36 Z2042 36),(R Z6394 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3317,(R Z7272 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5599 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z6710 u52 52),Z2242,Z2242⟩,⟨Z3545,(R Z7583 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z652,Z5145,Z652,Z652⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R Z5773 u63 63) u127 127),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2506 u128 128),(R (R Z6837 u52 52) u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3778,Z7778,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5311 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u45 45),Z5999,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7011,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4350 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,(R Z5343 u32 32),Z904,Z904⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z7112,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,(R Z4704 u115 115),Z289,Z289⟩,⟨Z1087,(R (R Z5493 u63 63) u127 127),Z1087,Z1087⟩,⟨(R u57 Z2091 57),(R Z6514 u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3375,(R Z7330 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5042 u114 114) u115 115),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1351 28),(R (R Z5632 u32 32) u114 114),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u76 Z2287 76),(R (R Z6753 u75 75) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3609,Z7619,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R Z5195 u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1723 36),(R Z5808 u115 115),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2710,Z6869,Z2710,Z2710⟩,⟨Z3840,Z7829,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4448 u32 32) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,Z5379,Z945,Z945⟩,⟨Z1976,Z6166,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7208 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4931 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5519 u32 32) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),Z6614,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3445,Z7417,Z3445,Z3445⟩⟩,⟨⟨Z486,Z5078,Z486,Z486⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5713,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u126 Z2388 126),(R Z6795 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3665,Z7668,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R Z5237 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1771 36),(R (R Z5855 u114 114) u115 115),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2764,Z6888,Z2764,Z2764⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z984 28),Z5415,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2016 71),Z6330,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R (R Z7247 u75 75) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z334,(R Z4953 u32 32),Z334,Z334⟩,⟨Z1205,(R Z5570 u93 93),Z1205,Z1205⟩,⟨Z2210,Z6675,Z2210,Z2210⟩,⟨Z3501,Z7543,Z3501,Z3501⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R (R Z5114 u63 63) u93 93) u127 127),(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R Z1574 u32 32),(R (R Z5749 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6818 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3718,(R Z7714 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z808,Z5283,Z808,Z808⟩,⟨(R u36 Z1827 36),Z5954,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2832,Z6938,Z2832,Z2832⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4619 u63 63) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1046,(R Z5441 u32 32),Z1046,Z1046⟩,⟨(R u36 Z2049 36),Z6414,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3323,(R Z7277 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z386 u88 88),(R Z4984 u32 32),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u28 Z1291 28),(R (R (R Z5607 u32 32) u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2247 36),Z6718,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩,⟨⟨Z663,Z5150,Z663,Z663⟩,⟨Z1659,(R Z5779 u115 115),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3784,Z7798,Z3784,Z3784⟩⟩,⟨⟨Z864,Z5317,Z864,Z864⟩,⟨Z1903,Z6010,Z1903,Z1903⟩,⟨Z2916,Z7027,Z2916,Z2916⟩,(R Z4264 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4398 u93 93) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),(R Z5349 u32 32),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1961,Z6090,Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4730 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1102 u54 54),(R Z5500 u115 115),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2119 121),(R (R Z6527 u52 52) u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z7350 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5050 u63 63) u115 115) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R (R Z5638 u32 32) u114 114) u115 115),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u109 Z2334 109),(R Z6759 u75 75),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3642,Z7623,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5207 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R Z5813 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z6876 u52 52),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3860,Z7836,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4464 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u115 115),Z5388,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u7 Z1986 7),(R Z6198 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z7221 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4937,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5537 u93 93) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,Z6626,Z2180,Z2180⟩,⟨Z3458,(R Z7490 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5087 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,Z5723,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6802,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3677,Z7675,Z3677,Z3677⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5242 u32 32) u115 115),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1791,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1791,Z1791⟩,⟨(R Z2770 u125 125),Z6893,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4114⟩⟩,⟨⟨⟨Z87,Z4578,Z87,Z87⟩,⟨Z1000,(R Z5422 u93 93),Z1000,Z1000⟩,⟨(R u71 Z2022 71),Z6354,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7262 u75 75),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4965 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5579 u93 93) u115 115),Z1235,Z1235⟩,⟨Z2223,Z6686,Z2223,Z2223⟩,⟨Z3509,Z7557,Z3509,Z3509⟩⟩,⟨⟨Z602,(R (R Z5121 u32 32) u114 114),Z602,Z602⟩,⟨Z1585,Z5754,Z1585,Z1585⟩,⟨Z2487,Z6824,Z2487,Z2487⟩,⟨Z3758,(R Z7723 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5297 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),Z5966,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2873 u115 115) u127 127),Z6965,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,Z4182⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4662,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5458 u114 114),Z1056,Z1056⟩,⟨Z2064,Z6426,Z2064,Z2064⟩,⟨Z3328,(R Z7282 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4990 u32 32) u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R (R Z5612 u32 32) u115 115),Z1313,Z1313⟩,⟨Z2254,Z6727,Z2254,Z2254⟩,⟨Z3570,(R Z7603 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z679,Z5158,Z679,Z679⟩,⟨(R u65 Z1692 65),Z5784,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6857,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3803,Z7803,Z3803,Z3803⟩⟩,⟨⟨Z877,(R (R Z5326 u63 63) u127 127),Z877,Z877⟩,⟨(R u109 Z1911 109),Z6026,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7040 u75 75),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R Z4294 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29995 ok29995)
