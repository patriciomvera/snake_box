import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37137 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506539) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 7527082322370501181480) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 1117021358502264922) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880550) (lf 7969669056758351577100) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 352267) (lf 1053934678895296523) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 8633913990591875072044) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1130525561656688652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124990160) (lf 1071984264596013076) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14026940553) (lf 116557561495636) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8855446060660679245876) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785941) (lf 1130514568150859812) (lf 121510330785941) (lf 121510330785941)) (node (lf 3318163) (lf 8781650066171335786528) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 9150341751067296202780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 1053947873035321408) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966964382) (lf 138004280197194) (lf 14966964382) (lf 14966964382)) (node (lf 3522869) (lf 7674737355146901635140) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 7527136365566029725736) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 1117024657037197412) (lf 5973270537) (lf 5973270537)) (node (lf 9224444023324234498250) (lf 127552744456204) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552835717) (lf 837768495797583924) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827026571307) (lf 1035922479141044268) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 1130493676490096662) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 7969849206241004863510) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 131950724382810) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491191824) (lf 8855301948771138011194) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1540282755513466950) (lf 138000118186026) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3211535) (lf 7969876236634862157862) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 7084387479601361141788) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592315) (lf 1035940071327088716) (lf 4362592315) (lf 4362592315)) (node (lf 123709622460577) (lf 6051198663690790535176) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408201) (lf 8781587036667273412678) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063587) (lf 9150539916047970631720) (lf 99517145063587) (lf 99517145063587)) (node (lf 99740291233317385855918090) (lf 1130484879457419272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 1044957168736649228) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647215) (lf 918836583665713159) (lf 647215) (lf 647215)) (node (lf 6862972516324592599178) (lf 837768493448773684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395921) (lf 1130496975293464602) (lf 53331750395921) (lf 53331750395921)) (node (lf 2040055) (lf 7969714100451206758426) (lf 2040055) (lf 2040055))) (node (node (lf 12147925125) (lf 126450683117579) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 9150593969139103825978) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 134704670638128) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 8781541985277836836906) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 116554944168020) (lf 4362477601) (lf 4362477601)) (node (lf 15772442787) (lf 747672308155727880) (lf 15772442787) (lf 15772442787)) (node (lf 3539285) (lf 1071984269562069086) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 774711497837576199) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 9150620980841263448104) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12248998395249496195084) (lf 138004279656456) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411994799) (lf 1071938082557001748) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 105559827677191) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 954862083089530932) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 1130511269347491872) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007261) (lf 7969849211738563002400) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 1117019160485757030) (lf 10805747849) (lf 10805747849)) (node (lf 104465551376534) (lf 954868680830386240) (lf 104465551376534) (lf 104465551376534)) (node (lf 1008927826794610844) (lf 1130517868833275972) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195179) (lf 1071965570347876400) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843104918) (lf 8855473069064303984668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 8855491114249139077204) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1044942874816839688) (lf 131407277777095) (lf 131407277777095)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 810740298614734888) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1080987063388242016) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 6051252709085342334988) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1400971) (lf 1116985075893731368) (lf 1400971) (lf 1400971)) (node (lf 10920688686960707141640) (lf 8265006130714777223212) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8707854109071898083468) (lf 1130488178797658132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 7231862349700968775702) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1053958868151468039) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 1080962874132430900) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1130496976098770982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 999889283538354212) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 774704904525938716) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 8855473088855513284672) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 1130525566220091472) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277113) (lf 7969930296323065118788) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8633941009990616088616) (lf 12013887651) (lf 12013887651)) (node (lf 5973352457) (lf 9150666053121420951658) (lf 5973352457) (lf 5973352457)) (node (lf 9224444022773874507946) (lf 7674737324360576057356) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7527046280383705464964) (lf 98965106933812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831861283) (lf 8486511174787770613804) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 1130507970141470742) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 123154362826848) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8265096210403906191418) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 1130514568553513002) (lf 6510288981) (lf 6510288981)) (node (lf 3178773) (lf 8191291208715307974694) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397517) (lf 8633913981795782049820) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575611) (lf 1008918473428697164) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976446263456) (lf 6124994647185017716744) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260747) (lf 1044957172628963398) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 1080956277062582312) (lf 99517145063557) (lf 99517145063557)) (node (lf 129206375243971) (lf 1130493675550572552) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 6051225691885624573972) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 1008908580172857402) (lf 1302673) (lf 1302673)) (node (lf 8633913990596238000266) (lf 7822284277342989189172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192721) (lf 1130512368456482842) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775456473) (lf 7674737332057157451802) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117110136348821) (lf 131950455947364) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716796102272647188) (lf 1116994970223149114) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 16846225456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 8781623050071129653290) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 1035913683048022044) (lf 6375596055) (lf 6375596055)) (node (lf 12953567392) (lf 1008922871475208276) (lf 12953567392) (lf 12953567392)) (node (lf 1603336999258325028) (lf 882780298319101960) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473751))) (node (node (node (lf 1368199) (lf 954855489039663144) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 6862999537914772619308) (lf 11745435815) (lf 11745435815)) (node (lf 114912724082885) (lf 1130488178260787212) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 7674737328758622568468) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 1035933474257108999) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 8634031088580233429044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1130517866417356832) (lf 6107603027) (lf 6107603027)) (node (lf 25636487262) (lf 8191237162221244547104) (lf 25636487262) (lf 25636487262))) (node (node (lf 87970997764232) (lf 1117021358502264839) (lf 87970997764232) (lf 87970997764232)) (node (lf 135252682260630) (lf 9150539929242110165056) (lf 135252682260630) (lf 135252682260630)) (node (lf 794719) (lf 138004280148036) (lf 794719) (lf 794719)) (node (lf 3440941) (lf 1071971067906097200) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808796176) (lf 9150666010240467468316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 1035951066443415642) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1044943974328483848) (lf 131407143526567) (lf 131407143526567)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 9150395800859894513704) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 8855491120846208843872) (lf 126457193447558) (lf 126457193447558)) (node (lf 58830516477995) (lf 765688905688498188) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 94567060422700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 8633995055385167888428) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 137998641790996) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 765694403246637078) (lf 2056437) (lf 2056437))) (node (node (lf 3422773267) (lf 1117009264881107028) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605737) (lf 8855491096656953032756) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 1130512369261789222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 8191246171619522560036) (lf 3227913) (lf 3227913))) (node (node (lf 837755303000948874) (lf 7527082315773431414812) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911211163) (lf 9150666030031676768320) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 1130525566756962392) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440955) (lf 1044953873959813188) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 918826689671823400) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 137999850315814) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 8191264172823892541452) (lf 16175177933) (lf 16175177933))) (node (node (lf 139271) (lf 1035926879402246196) (lf 139271) (lf 139271)) (node (lf 90068884532267569981440010) (lf 1080958476085919788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130517865746268182) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7969930271034297679894) (lf 991349) (lf 991349))) (node (node (lf 10537312403) (lf 1035951066443415563) (lf 10537312403) (lf 10537312403)) (node (lf 12550840499) (lf 1008908577555562554) (lf 12550840499) (lf 12550840499)) (node (lf 8120967257) (lf 138004279935018) (lf 8120967257) (lf 8120967257)) (node (lf 3211543) (lf 1044957170481479718) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489084556) (lf 8486367050803601473564) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575583) (lf 1035940071327170636) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 6272586614173472079880) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 8191327257303536304202) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 98965106622475) (lf 13221601413) (lf 13221601413)) (node (lf 774711505958748292) (lf 8634085125178692206632) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1053955576194228362) (lf 1130507969201946632) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7449927727) (lf 7305649324896429572116) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433739) (lf 1116994971229945914) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 8486367063997741006900) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 1130525562596212762) (lf 132506252353743) (lf 132506252353743)) (node (lf 1121531563521933528) (lf 8191291202118238208026) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237139) (lf 136348502524004) (lf 1237139) (lf 1237139)) (node (lf 1098977826827436180) (lf 8855491099955487916090) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 1130514569895690302) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 972881979022753840) (lf 3195173) (lf 3195173))) (node (node (lf 12819112095) (lf 8486511165991677591580) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 127552476020744) (lf 61029808365607) (lf 61029808365607)) (lf 3440987))) (node (node (node (lf 2751602697) (lf 92365687947271) (lf 2751602697) (lf 2751602697)) (node (lf 8486285992611741450374) (lf 810742497637990444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 1130496974353940492) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713616) (lf 8781541973183208931348) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957257) (lf 1116998268757737479) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 98962758123572) (lf 3288719399) (lf 3288719399)) (node (lf 116562394103954) (lf 138004279853088) (lf 116562394103954) (lf 116562394103954)) (node (lf 3162371) (lf 8781541979780278698016) (lf 3162371) (lf 3162371))) (node (node (lf 118757994430600) (lf 1117024658043895920) (lf 118757994430600) (lf 118757994430600)) (node (lf 8120606761) (lf 1053947873035239488) (lf 8120606761) (lf 8120606761)) (node (lf 6376087583) (lf 1130522267014070342) (lf 6376087583) (lf 6376087583)) (node (lf 3211569) (lf 127558247759920) (lf 3211569) (lf 3211569))) (node (node (lf 10805829789) (lf 7822194198753371848744) (lf 10805829789) (lf 10805829789)) (node (lf 5704884293) (lf 126450683117658) (lf 5704884293) (lf 5704884293)) (node (lf 8781695141208057757862) (lf 1044949471886704648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 8486340035802906968104) (lf 6644129827) (lf 6644129827)) (node (lf 5973270597) (lf 1080990361923141732) (lf 5973270597) (lf 5973270597)) (node (lf 1630361895557480490) (lf 8781415867995595816972) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 1035922481624170540) (lf 112710479126669) (lf 112710479126669)) (node (lf 127554691580040) (lf 8486457131592242069548) (lf 127554691580040) (lf 127554691580040)) (node (lf 7449731147) (lf 1103500665894404116) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 936831191234248726) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 126450683035659) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446953) (lf 864793389076840506) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973270551) (lf 1130522264866586662) (lf 5973270551) (lf 5973270551)) (node (lf 3195149) (lf 1044957170347261988) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 810733701544968220) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998013082) (lf 8855392030659290234956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179297) (lf 130857453920366) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 7674755370644922777670) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 8265096200508301541416) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 138001997799494) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 8781587004781436207116) (lf 1957999) (lf 1957999))) (node (node (lf 253959) (lf 1080962875944468532) (lf 253959) (lf 253959)) (node (lf 129204227498147) (lf 9150620983040286703660) (lf 129204227498147) (lf 129204227498147)) (node (lf 7583965263) (lf 1130534358420930582) (lf 7583965263) (lf 7583965263)) (node (lf 2040053) (lf 8781623039076013375510) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 1080987065200279648) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466531) (lf 1080966172667232314) (lf 1466531) (lf 1466531)) (node (lf 8120901717) (lf 138001997414448) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 972870983906361386) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 9150503880653881835548) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 9150621000632472748108) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 6125057697579801018376) (lf 15772475619) (lf 15772475619)) (node (lf 3391829) (lf 1044957173300052048) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7231862348606289805445) (lf 810733703893778460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1080956277062664232) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130517864806744072) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 8781415872393642328084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 105562176700480) (lf 1695879) (lf 1695879)) (node (lf 1351104630041640972) (lf 8265060178308352278580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353681) (lf 1130494776672829472) (lf 132506252353681) (lf 132506252353681)) (node (lf 3113076) (lf 855771894291759136) (lf 3113076) (lf 3113076))) (node (node (lf 14563860629) (lf 1053968763756265483) (lf 14563860629) (lf 14563860629)) (node (lf 12013854871) (lf 918839883811356736) (lf 12013854871) (lf 12013854871)) (node (lf 15101304989) (lf 138004280098878) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 972885277557686320) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 1053928081826021404) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1117009263874310228) (lf 13356277955) (lf 13356277955)) (node (lf 1612345298024710182) (lf 7305793433487435923464) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3318163))) (node (node (node (lf 756683911430455428) (lf 1035920282332479528) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 22542605918217) (lf 7084387488397454164012) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1130512367516958732) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 8781587009179482718228) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731940489) (lf 1035940071326973963) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1116991671688183860) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 137999715532836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227907) (lf 8191327234213792120864) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 7822176177757792567324) (lf 50031738740763) (lf 50031738740763)) (node (lf 171531867521064) (lf 8486511185782886891584) (lf 171531867521064) (lf 171531867521064)) (node (lf 123160269275294) (lf 1130517869235929162) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 7674737351848366751806) (lf 3375413) (lf 3375413))) (node (node (lf 10805813393) (lf 8486276985408123666472) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 1053968763756265562) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 1044957168468213768) (lf 136905372803303) (lf 136905372803303)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 7822230227550390878248) (lf 123708011454621) (lf 123708011454621)) (node (lf 112163408068740) (lf 1117024657037197402) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 8781325796003048243212) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 614411) (lf 1053934681110429736) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 9150422824656682041388) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 138004279689228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507124957392) (lf 7305631311597431685142) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14027071633) (lf 1035944471588290644) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 9150593965840568942644) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1130517866685792292) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 1071984265401319456) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957988797898440714) (lf 6641602571436743295004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 1080969471202197568) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1130534361910591562) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 7969885260326791331908) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 7822284270745919422504) (lf 11476983971) (lf 11476983971)) (node (lf 5973352517) (lf 8855491124144743727206) (lf 5973352517) (lf 5973352517)) (node (lf 9224444023324234498218) (lf 1071933684510490636) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112711552966797) (lf 864790093561856052) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 1053936877918961708) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 1130494776001740822) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 7305793441184017317910) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 136348502523994) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491159056) (lf 9150449853951027707962) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1540282755513466902) (lf 1130507971483648042) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3244303) (lf 7969885243834116915238) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 7527109337371195686940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592287) (lf 1053954470105006156) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 7231790284410349322248) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457353) (lf 8191327255104513048646) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 92365688356904) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 1071984264059142156) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723245044590002182) (lf 102260621656071) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695816810658) (lf 8633913994989921583156) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7584096337) (lf 137999044444186) (lf 7584096337) (lf 7584096337)) (node (lf 2023655) (lf 8191120065332397817882) (lf 2023655) (lf 2023655))) (node (node (lf 14295408773) (lf 126453166162020) (lf 14295408773) (lf 14295408773)) (node (lf 3557187621) (lf 1035930175722520634) (lf 3557187621) (lf 3557187621)) (node (lf 16711950553) (lf 138003205521456) (lf 16711950553) (lf 16711950553)) (node (lf 3391773) (lf 8191291210914331230250) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 1053958868151517268) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 55531981545509) (lf 7969741112153366380552) (lf 55531981545509) (lf 55531981545509)) (lf 3359063))) (node (node (node (lf 581639) (lf 774711497837576203) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8855491090059883266088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 1130534357481406472) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317913796814) (lf 7305793440084505690132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 105562176782400) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 8265096207105371308084) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898653840) (lf 1130512368859136032) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1941725) (lf 7305793446681575456800) (lf 1941725) (lf 1941725))) (node (node (lf 14563942549) (lf 1117019159478976523) (lf 14563942549) (lf 14563942549)) (node (lf 135252682358950) (lf 8486457142587358347328) (lf 135252682358950) (lf 135252682358950)) (node (lf 1826911) (lf 1103500669115629636) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 972891874627551280) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 9150620974244193681436) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 9150639019429028773972) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7674737322161552801800) (lf 131407277777063) (lf 131407277777063)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 8486313014205142695976) (lf 123708011454609) (lf 123708011454609)) (node (lf 843847) (lf 1117015860944076896) (lf 843847) (lf 843847)) (node (lf 1925227) (lf 7969714092754625363980) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 837764098019508268) (lf 1663115) (lf 1663115)) (node (lf 92919941079177) (lf 864785693166534700) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 1130491477332590612) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7305658333195195957270) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1053958870097805396) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 1116991671688265780) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 137999849750566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 127554355068964) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 8486276978811053899804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 9150620994035402981440) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 138004280246352) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309881) (lf 8191291225207982391364) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8855301938875533361192) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658427460) (lf 137998105485324) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175177963) (lf 7969885229540465754124) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046286980976582794) (lf 1008905281637974068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 8634085127377715462188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1130512368188047382) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 123152013983755) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959840803) (lf 954865382295502906) (lf 3959840803) (lf 3959840803)) (node (lf 729173) (lf 1130517867088445482) (lf 729173) (lf 729173)) (node (lf 3195157) (lf 1044949473899970598) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 8486511192379956658252) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013430876934635680) (lf 6272568599774962565128) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293515) (lf 8781650087062056714310) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 1116985074618417192) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206509461699) (lf 1130494775062216712) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449960527) (lf 6051252713483388846100) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 1053944574500093959) (lf 1433745) (lf 1433745)) (node (lf 8633913991695749628042) (lf 864790090541957172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298487312) (lf 1130514567479771162) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1121531563521933528) (lf 8781541976481743814682) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7822230220957683957892) (lf 131948912345099) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 8634112156672061128762) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 138004682096688) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 8781650071668893925418) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 1053928081825939484) (lf 6375858207) (lf 6375858207)) (node (lf 12953567392) (lf 8486511196778003169364) (lf 12953567392) (lf 12953567392)) (node (lf 13134604253569890156580) (lf 891787497708060680) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490135))) (node (node (node (lf 1630343) (lf 954855489308098600) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 7822230229749414133804) (lf 15503532199) (lf 15503532199)) (node (lf 121510062301387) (lf 1130491476795719692) (lf 121510062301387) (lf 121510062301387)) (node (lf 1076488969238724782) (lf 7969885233938512265236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 5435957261) (lf 5435957261)) (node (lf 129753983254668) (lf 8855392017465150701620) (lf 129753983254668) (lf 129753983254668)) (node (lf 745555) (lf 1103500666699710496) (lf 745555) (lf 745555)) (node (lf 25636487230) (lf 7674737335355692335136) (lf 25636487230) (lf 25636487230))) (node (node (lf 118757994446996) (lf 1117021359509012586) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989973884518550) (lf 1008911876090445888) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 999917870841004080) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884652048) (lf 6641602578033813061672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 1053965465221333082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 7969903241739952013320) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 7084387486198430908456) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250566) (lf 9150639026026098540640) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545429098570) (lf 7231889365801174908940) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 94567328858156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919873962120) (lf 9150503889449974857772) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7969759134248457289750) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 1117009265149542484) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 9150639001836842729524) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376071251) (lf 1130514568285077542) (lf 6376071251) (lf 6376071251)) (node (lf 3260681) (lf 1044943976207532068) (lf 3260681) (lf 3260681))) (node (node (lf 837756402512576650) (lf 7822230220953321111580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 8265096220299510841420) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738332016672) (lf 1130534362850115672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473723) (lf 8781623064364780814404) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 8633995053186144632872) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829174317131) (lf 138000118751274) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 7969930265536739541004) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 1035926877187244043) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 1116987273641754668) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1130522263792844822) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 8781587010278994346006) (lf 958565) (lf 958565))) (node (node (lf 12147925139) (lf 1035951068926492768) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 102261293006906) (lf 12148170915) (lf 12148170915)) (node (lf 991321) (lf 1130534359763107882) (lf 991321) (lf 991321)) (node (lf 3227927) (lf 1071984265803972646) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 8633941003393546321948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 1080976068271964236) (lf 12819325103) (lf 12819325103)) (node (lf 6778806339) (lf 7231844327605877866504) (lf 6778806339) (lf 6778806339)) (node (lf 3539277) (lf 8191327260602071187536) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 11074183301) (lf 11074183301)) (node (lf 810740302977712260) (lf 9150593959243499175976) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1053954476615417994) (lf 1130512367248523272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110620845065368920025317422) (lf 8191102047635353419796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 8633941016587685855284) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 138004279803930) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905574121688) (lf 8191327230915257237530) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1302679) (lf 136347495727115) (lf 1302679) (lf 1302679)) (node (lf 134152566636692) (lf 9150639005135377612858) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765570287405265141786) (lf 1130517868430622782) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162407) (lf 127556100014128) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 8634085118581622439964) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1035944469373681748) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7231979435594699227144) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 9740061023700435124228) (lf 92368037249064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 8486313016404165951532) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 137998104920076) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723713584) (lf 8191264177221939052564) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 1035926877187555380) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1130534359092019232) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7969930276531855818784) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1117024658312331376) (lf 1269787) (lf 1269787)) (node (lf 8120705065) (lf 1080969471202115648) (lf 8120705065) (lf 8120705065)) (node (lf 778319) (lf 1130525565549002822) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 130857453862960) (lf 3244337) (lf 3244337))) (node (node (lf 123705863954589) (lf 774711500924616744) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778626117) (lf 128649974808666) (lf 6778626117) (lf 6778626117)) (node (lf 9076843046387410583718) (lf 8191327221019652587528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 8633913988392851816488) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 1117019159478976612) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245347) (lf 855760899175481356) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552868493) (lf 1053936880133685292) (lf 112711552868493) (lf 112711552868493)) (node (lf 127554691563656) (lf 9150539918246993887276) (lf 127554691563656) (lf 127554691563656)) (node (lf 6375989319) (lf 1130534358286712852) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 972859988790083606) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 128649974726663) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 8265006138411358617658) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376022087) (lf 1130525563401519142) (lf 6376022087) (lf 6376022087)) (node (lf 3244301) (lf 972868784883105830) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 9150539935839179931724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025113761) (lf 134706148212846) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 7969930297422576746566) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 954855486690852904) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979607107) (lf 138002266234954) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 8191327223218675843084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385031) (lf 1116991672695062580) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 8855491092258906521644) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223437) (lf 1130491477735243802) (lf 6510223437) (lf 6510223437)) (node (lf 2007253) (lf 1044957169407737878) (lf 2007253) (lf 2007253))) (node (node (lf 10537312389) (lf 1117015861950873696) (lf 10537312389) (lf 10537312389)) (node (lf 1466515) (lf 1116994970223067194) (lf 1466515) (lf 1466515)) (node (lf 8120967257) (lf 138002265882672) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 127554757722154) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 4362592305) (lf 9150639015030982262860) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 738665108900970504) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 8781650092559614853200) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1035913683047514123) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 1116985074618499112) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 42336231399437) (lf 1103500665089097736) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058063) (lf 855765297221992468) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 1008911876090232839) (lf 1433759) (lf 1433759)) (node (lf 1351106279510409228) (lf 918833286741590068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898670284) (lf 1130496975696117792) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056429) (lf 891800691847594016) (lf 2056429) (lf 2056429))) (node (node (lf 10805764233) (lf 1080990363466727526) (lf 10805764233) (lf 10805764233)) (node (lf 12819161239) (lf 9150503900445091135552) (lf 12819161239) (lf 12819161239)) (node (lf 14832804045) (lf 1130534361105285182) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 936857579513495600) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1080949679992897564) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8634112170965712289876) (lf 13624713411) (lf 13624713411)) (node (lf 1612349146650951718) (lf 7674728314962298044424) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3375457))) (node (node (node (lf 1138699) (lf 1035920280117379083) (lf 1138699) (lf 1138699)) (node (lf 3288670247) (lf 837764094731173932) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 1130514566540247052) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856721) (lf 1044953870738587668) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715085) (lf 1008922873824018516) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1008905279289163828) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 1130507971080994852) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 1044953871543894048) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 8264898035527627112476) (lf 50031738707987) (lf 50031738707987)) (node (lf 1405189058732654632) (lf 8634085138372831739968) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15034212510) (lf 1130522267282505802) (lf 15034212510) (lf 15034212510)) (node (lf 3391797) (lf 7969885257028256448574) (lf 3391797) (lf 3391797))) (node (node (lf 12953329821) (lf 8633850937998068514856) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289283) (lf 1080990361923141722) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404841) (lf 1071984263790706696) (lf 132506789404841) (lf 132506789404841)) (lf 3391851))))) (node (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (node (lf 12953329809) (lf 810740297943646248) (lf 12953329809) (lf 12953329809)) (node (lf 116561454579844) (lf 1035951066443448416) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 6051225687487578062860) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1155211) (lf 1080956278606266408) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 7822284272944942678060) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132620) (lf 1130534357749841932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506990739664) (lf 7969714098252183502870) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 936836693155217544) (lf 1035944469373550603) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819226795) (lf 1035926877187637300) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130525563267301412) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 747687701318516772) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 7084324429206577840156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 1116998268758032448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018385) (lf 972891876573773904) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211577) (lf 1044943978355015748) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 8265006128515753967656) (lf 12013854883) (lf 12013854883)) (node (lf 5436383241) (lf 9150639029324633423974) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234301610) (lf 7305793435686459179020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 954862086109429812) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747488291) (lf 1116987273641672748) (lf 32438747488291) (lf 32438747488291)) (node (lf 14966989007) (lf 1130496975025029142) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 7674728322658879438870) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 136348770959450) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645356941328) (lf 918836584605384762) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1540279456575832086) (lf 1130511270018580522) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3260687) (lf 8191246172719034187814) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 837755298638151708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228341791) (lf 1080976068271882316) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976714764448) (lf 7305577260705321746440) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490121) (lf 1044953874094030918) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 1035920280117788712) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813212455107) (lf 1130488177992351752) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211023) (lf 7305586274501646270484) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187979) (lf 102263641817146) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 9150422829054728552500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223377) (lf 1130507970409906202) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 127553683980314) (lf 2039929) (lf 2039929))) (node (node (lf 14295670933) (lf 128652189450340) (lf 14295670933) (lf 14295670933)) (node (lf 3557187605) (lf 1053944574500438074) (lf 3557187605) (lf 3557187605)) (node (lf 136354476007636) (lf 122053643190320) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490077) (lf 8191327239711350259754) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 1008892084881145884) (lf 6375596059) (lf 6375596059)) (node (lf 12953567392) (lf 1080980466318393428) (lf 12953567392) (lf 12953567392)) (node (lf 1603345245797105732) (lf 1044926382142177288) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408215))) (node (node (node (lf 1122439) (lf 774711504212951080) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 9150638995239772962856) (lf 11342766243) (lf 11342766243)) (node (lf 1495237412451287052) (lf 1130484879725854732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913796782) (lf 7969876226739257507860) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 105559827677195) (lf 1140957193) (lf 1140957193)) (node (lf 129753983303844) (lf 954862083760619572) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728595) (lf 1130514567882424352) (lf 1728595) (lf 1728595)) (node (lf 137455329968348) (lf 7674728328156437577760) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14563844233) (lf 1117019160754192486) (lf 14563844233) (lf 14563844233)) (node (lf 135252682358934) (lf 8634031095177303195712) (lf 135252682358934) (lf 135252682358934)) (node (lf 6510338139) (lf 1130522266879852612) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 999913472794427440) (lf 3375405) (lf 3375405))) (node (node (lf 53328528793629) (lf 8855491083462813499420) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235342531) (lf 9150666041026793046100) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 7969885227341442498568) (lf 135805324288199) (lf 135805324288199)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 8633886966795087544360) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113263053914246) (lf 8634112177562782056544) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801099) (lf 8191075021639542636556) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 864785690750451719) (lf 1155085) (lf 1155085)) (node (lf 128104447402149) (lf 8633941012189639344172) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465227) (lf 1130493676355878932) (lf 5436465227) (lf 5436465227)) (node (lf 1666395640378834994) (lf 7674593214670058078230) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8634112153373526245428) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130507971215212582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 8633850931400998748188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911276715) (lf 8855491103254022799424) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457315920) (lf 1130534362313244752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 1044949475913236548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 9150449844055423057960) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229060987322376) (lf 137999045009434) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 15906726093) (lf 1044943974596919308) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 98965107015732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 9150593961442522431532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 8191246163922941165590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836931262867980292) (lf 123154631262304) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840787) (lf 8634031091878768312378) (lf 3959840787) (lf 3959840787)) (node (lf 8120901717) (lf 1130522265135022122) (lf 8120901717) (lf 8120901717)) (node (lf 3227925) (lf 8191327237512327004198) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 864776896402423836) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 8634085144969901506636) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 7305586267904576503816) (lf 1859683) (lf 1859683)) (node (lf 3375437) (lf 1071984267951456326) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 1008898682219397160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 927853687049044106) (lf 1130496974085505032) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960495) (lf 738671705970737172) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695889) (lf 1053944576715079738) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 1130517866014703642) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708437736) (lf 8191264180520473935898) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1237015) (lf 131950724382820) (lf 1237015) (lf 1237015)) (node (lf 134152566751396) (lf 8855473085556978401338) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224275482) (lf 1130511271360757822) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 1071984266072408106) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 1116978477548650524) (lf 10805829787) (lf 10805829787)) (node (lf 1581216) (lf 8634085149367948017748) (lf 1581216) (lf 1581216)) (node (lf 1603345245796859940) (lf 936823494652854280) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3359067))) (node (node (node (lf 1122313) (lf 92368305602600) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 810742496966901804) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 1130493675819008012) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 8191246162823429537812) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 1080969472745799744) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 9150539922645040398388) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1103503965234642976) (lf 14295916739) (lf 14295916739)) (node (lf 25636356158) (lf 7969885240535582031904) (lf 25636356158) (lf 25636356158))) (node (node (lf 118757323341960) (lf 1117021358502264843) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362510377) (lf 105559827890240) (lf 4362510377) (lf 4362510377)) (node (lf 778331) (lf 1130514570432561222) (lf 778331) (lf 778331)) (node (lf 3522861) (lf 127557845057584) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 6862963506918730334248) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 1080987063388209242) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 7969930263337716285448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 837761895707918376) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 9150666047623862812768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 7674611223571009454092) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 94567328940076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127554691580068) (lf 954857685043019820) (lf 127554691580068) (lf 127554691580068)) (node (lf 5302214727) (lf 1130514567077117972) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8781415873493153955862) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 9060515930) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 9150666023434607001652) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376071239) (lf 1103496269055787046) (lf 6376071239) (lf 6376071239)) (node (lf 3293449) (lf 8191291207615796346916) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 810733700873879580) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078634) (lf 8486457149184428113996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401054597152) (lf 138004280361054) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506491) (lf 1044957172494745668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 9150503887250951602216) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 16845283376) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 8191291194421656813580) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 1053941278180196404) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 8634112148975479734316) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1130525562327777302) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 8191327228716233981974) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 1053965467167572064) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 1035930175722438714) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 138001460478000) (lf 6510288981) (lf 6510288981)) (node (lf 3277079) (lf 855777391849898026) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489035404) (lf 9150449837458353291292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325087) (lf 1117004865827799116) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 7305631303900850290696) (lf 6778806307) (lf 6778806307)) (node (lf 3178833) (lf 1044953874765119568) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 1035920280117870632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053955576127045770) (lf 1130514566271811592) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090855) (lf 765693303735009300) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 954868683179196480) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 9150449850652492824628) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 1130534358689366042) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056427) (lf 765699900804775968) (lf 2056427) (lf 2056427))) (node (node (lf 10805764245) (lf 136348770959460) (lf 10805764245) (lf 10805764245)) (node (lf 12819259559) (lf 9150666026733141884986) (lf 12819259559) (lf 12819259559)) (node (lf 15101305045) (lf 1103500668712976446) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 891820483057057840) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 9150593952646429409308) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 1053958868151599188) (lf 5570650179) (lf 5570650179)) (node (lf 1612349146651181126) (lf 7305766411889671651336) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3490139))) (node (node (node (lf 11342520453) (lf 92365687947275) (lf 11342520453) (lf 11342520453)) (node (lf 26940786663461) (lf 8633886968994110799916) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301381) (lf 1130507969470382092) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792661942320) (lf 8191291198819703324692) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 1116998270033264704) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 1053941275965472820) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1130494776941264932) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 8191291205416773091360) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 6346436651858344083484) (lf 32437673631771) (lf 32437673631771)) (node (lf 171528109326376) (lf 1116998268757950528) (lf 171528109326376) (lf 171528109326376)) (node (lf 778271) (lf 138004280164422) (lf 778271) (lf 778271)) (node (lf 3260721) (lf 7305793463174249873470) (lf 3260721) (lf 3260721))) (node (node (lf 12953329823) (lf 8264916056523206393896) (lf 12953329823) (lf 12953329823)) (node (lf 6778691653) (lf 131948912345178) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 1044953869933281288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 8855274917277769089064) (lf 11476967587) (lf 11476967587)) (node (lf 5973352519) (lf 1080992560946430052) (lf 5973352519) (lf 5973352519)) (node (lf 131407411962027) (lf 891789696731316236) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293049477) (lf 1080958477897957420) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 1008900880974168108) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130488178931875862) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1071939182068629526) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 128651921014874) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 8486367067296275890234) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376022039) (lf 138004279902246) (lf 6376022039) (lf 6376022039)) (node (lf 3293453) (lf 127554489286694) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 8633886960198017777692) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 1008918473160212556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 138004683096174) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522881) (lf 8191291226307494019142) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8634031081983163662376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 138003608412254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 1044953870201716748) (lf 7584211051) (lf 7584211051))) (node (node (lf 385055) (lf 1116991672963498036) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 9150638997438796218412) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965261) (lf 1130493676758532122) (lf 7583965261) (lf 7583965261)) (node (lf 2007221) (lf 1071984264730230806) (lf 2007221) (lf 2007221))) (node (node (lf 12147990677) (lf 1117015862219309152) (lf 12147990677) (lf 12147990677)) (node (lf 12550824099) (lf 1008908577824047162) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 134704133701680) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 7969876238833885413418) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 954848889621086236) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 9150666036628746534988) (lf 4362592289) (lf 4362592289)) (node (lf 15504007331) (lf 7231862342004387381256) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 1071984268622544976) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8634112146776456478760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1130522262853320712) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 891794094777827348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 1008911878707740736) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 8633995059783214399540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 137999447097376) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056413) (lf 972865486348222496) (lf 2056413) (lf 2056413))) (node (node (lf 14563942551) (lf 1080990361923141643) (lf 14563942551) (lf 14563942551)) (node (lf 16577454247) (lf 954868680159297600) (lf 16577454247) (lf 16577454247)) (node (lf 14832803997) (lf 1130512371275055172) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 972886377069330480) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 1116978477548732444) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8855473099850629562452) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 7969876220142187741192) (lf 128108608643239) (lf 128108608643239)) (lf 3408225))) (node (node (node (lf 106507) (lf 1035920282600914984) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 837764095402262572) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 1130517865075179532) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587536) (lf 8781623037976501747732) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940557) (lf 1008922874092453972) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8486511179185817124916) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 1130511269615927332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3285391) (lf 8781623044573571514400) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 756690506016423964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150593972437638709312) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 999910175803162698) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 8191291221909447508030) (lf 3424565) (lf 3424565))) (node (node (lf 15100813469) (lf 8855211866882985787432) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289221) (lf 1117019159478976602) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915945) (lf 6051198665889813790732) (lf 136904835915945) (lf 136904835915945)) (lf 3441003))))) (node (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (node (lf 15100813457) (lf 8264952085320225423400) (lf 15100813457) (lf 15100813457)) (node (lf 116561924366468) (lf 1053965465221365856) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355080093864) (lf 7969687071156861091852) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1269899) (lf 1116985075625295912) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 864785692495446060) (lf 3288670217) (lf 3288670217)) (node (lf 8707854107422429315212) (lf 1130485979774369812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 8781370837496880168982) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1035944471856726100) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 1053941275965554740) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 8191102056431446442020) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 774704903854850076) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 8634112159970596012096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 1130522267685158992) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227961) (lf 8781541999571487998020) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 864783494143279144) (lf 15235080355) (lf 15235080355)) (node (lf 5973254153) (lf 9150666050922397696102) (lf 5973254153) (lf 5973254153)) (node (lf 9224435015574619766954) (lf 7969876222341210996748) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7526974222789667537028) (lf 954862086377865268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831894059) (lf 1008900881242652716) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 137998776008726) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7969876227838769135638) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 123152013983751) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 9150503897146556252218) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130512369530224682) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7969930279830390702118) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 837755299309240348) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 1117004865827717196) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1013431976714698912) (lf 1044916486537379848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195211) (lf 8781623065464292442182) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 1053934678895706152) (lf 95119098552453) (lf 95119098552453)) (node (lf 129206509478091) (lf 1130491476527284232) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 8781325800401094754324) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187975) (lf 102263910252602) (lf 1187975) (lf 1187975)) (node (lf 8633913991695816810634) (lf 7527136372163099492404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965201) (lf 1130511268944838682) (lf 7583965201) (lf 7583965201)) (node (lf 206716307144792) (lf 7969876230037792391194) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 117108525670533) (lf 131948912345095) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 1080966172667314234) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 138003608223792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 1044953872214982698) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 85768618590236) (lf 4228112407) (lf 4228112407)) (node (lf 1581246) (lf 1117009263874228308) (lf 1581246) (lf 1581246)) (node (lf 1603345245797105700) (lf 7969759126551875895304) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3424599))) (node (node (node (lf 1237127) (lf 810740301231980584) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 9150666016837537234984) (lf 127004935774371) (lf 127004935774371)) (node (lf 1495239061920055308) (lf 1130485979237498892) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317913600174) (lf 8191237155624174780436) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 2214731789) (lf 105562445217856) (lf 2214731789) (lf 2214731789)) (node (lf 129753983303820) (lf 8486457135990288580660) (lf 129753983303820) (lf 129753983303820)) (node (lf 696403) (lf 1103496268653133856) (lf 696403) (lf 696403)) (node (lf 7449862207) (lf 7969876233336327274528) (lf 7449862207) (lf 7449862207))) (node (node (lf 14563942537) (lf 1080992560946429959) (lf 14563942537) (lf 14563942537)) (node (lf 135251876954262) (lf 8855392024062220468288) (lf 135251876954262) (lf 135251876954262)) (node (lf 6510338139) (lf 1130525565414785092) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 127557308121136) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 9150638988642703196188) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 123152013983834) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8855247895680004816936) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 9150621011627589025888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 7231862344203410636812) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 94564040146951) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 9150449846254446313516) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 1130496974890811412) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1044926383081701398) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 1117009263874179079) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 9150620987438333214772) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002017000365523092) (lf 1130511269750145062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 8191237164420267802660) (lf 3211529) (lf 3211529))) (node (node (lf 837756402579759242) (lf 9150359765465805717532) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911276699) (lf 9150639008433912496192) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 1103503968992739416) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 8781587035567761784900) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7822338313941447966760) (lf 1351717) (lf 1351717)) (node (lf 1477229061658411016) (lf 137999716098084) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 15906726061) (lf 8781541968785162420236) (lf 15906726061) (lf 15906726061))) (node (node (lf 139275) (lf 98965375451188) (lf 139275) (lf 139275)) (node (lf 90068884532267570048622602) (lf 1035922479141126188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1103496267982045206) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 8781541974282720559126) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 1035951068658057312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482931) (lf 9150539925943575281722) (lf 1482931) (lf 1482931)) (node (lf 794713) (lf 1130525563669954602) (lf 794713) (lf 794713)) (node (lf 3162391) (lf 1044953871946547238) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084564) (lf 864776897073512476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575599) (lf 9150593979034708475980) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 8191291228506517274698) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 810742502202319010) (lf 8486511172588747358248) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8634004080183119200394) (lf 137997836484616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927759) (lf 7231862348601457147924) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 1080966174479351866) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 864790091213045812) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 1130522264061280282) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708437720) (lf 7969930273233320935450) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1252017190627065862) (lf 136347495727111) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566751380) (lf 9150620990736868098106) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224209946) (lf 1130512370872401982) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 936853181466918960) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 1008892085149630492) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 972852292208689160) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 2751537157) (lf 1008898684568207400) (lf 2751537157) (lf 2751537157)) (node (lf 15503581351) (lf 8264952087519248678956) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849541) (lf 1130494775330652172) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 1044943975133790228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 1080969471201902603) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1008905279020679220) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1130525562998865952) (lf 14295916691) (lf 14295916691)) (node (lf 210014103650366) (lf 8191246169420499304480) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118757994446984) (lf 1117021359777448042) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120705077) (lf 1035933474257322048) (lf 8120705077) (lf 8120705077)) (node (lf 6376087631) (lf 1130517868967493702) (lf 6376087631) (lf 6376087631)) (node (lf 3178801) (lf 1071975465952673840) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225552) (lf 7084324435803647606824) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5704818755) (lf 1117015860944044122) (lf 5704818755) (lf 5704818755)) (node (lf 9076870068535266394278) (lf 8191291192222633558024) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 8264979106917989695528) (lf 3422904355) (lf 3422904355)) (node (lf 5436399685) (lf 1053968763756265572) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545428901930) (lf 8191120057635816423436) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 954857685714108460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 1130517865612050452) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 891795194289455126) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 9328951386) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 7822284280641524072506) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376071191) (lf 1130517866820010022) (lf 6376071191) (lf 6376071191)) (node (lf 3178765) (lf 1044949473765752868) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 8264952078723155656732) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 8634031101774372962380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179345) (lf 1130534363252768862) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 1071984267817238596) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 954855486019764264) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 138001460928574) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994218401956012) (lf 1044949472155140108) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 253963) (lf 1080962875676033076) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 8855473077860397006892) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223439) (lf 138004279771158) (lf 6510223439) (lf 6510223439)) (node (lf 958517) (lf 1044953870872805398) (lf 958517) (lf 958517))) (node (node (lf 117108525670547) (lf 1080987064931844192) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 1053944574500356154) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 138001863180336) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 891806189405732906) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 918820091930968092) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 8634112166567665778764) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 7674566185375712411656) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 8781623070961850581072) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 774704907143184412) (lf 13221798021) (lf 13221798021)) (node (lf 810742502202318980) (lf 1053934678895788072) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1679437) (lf 1103496267042521096) (lf 1679437) (lf 1679437)) (node (lf 132507192090831) (lf 8191120062033862934548) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 954868683447631936) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 7822338320538517733428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132505178579089) (lf 1130493677161185312) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056379) (lf 8781415878990712094752) (lf 2056379) (lf 2056379))) (node (node (lf 10134659209) (lf 1053968763756265479) (lf 10134659209) (lf 10134659209)) (node (lf 12819259543) (lf 7822338327135587500096) (lf 12819259543) (lf 12819259543)) (node (lf 15101305037) (lf 1130525565012131902) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 936856480001851440) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1035913683048103964) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 1080980466318475348) (lf 6644392003) (lf 6644392003)) (node (lf 1612349146651181094) (lf 7969849198544423469064) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3539291))) (node (node (node (lf 11342585993) (lf 92368305684520) (lf 11342585993) (lf 11342585993)) (node (lf 2751782949) (lf 9150395803058917769260) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 1130511268005314572) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723467824) (lf 1044949472692011028) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5436219409) (lf 112159514984524) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 1080962874132348980) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 1130496975964553252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3219847) (lf 8781587015776552484896) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 6641584557038233780252) (lf 50031738724379) (lf 50031738724379)) (node (lf 171531867422760) (lf 1008911876358930496) (lf 171531867422760) (lf 171531867422760)) (node (lf 15034212558) (lf 1130534361642156102) (lf 15034212558) (lf 15034212558)) (node (lf 3309873) (lf 7969876249829001691198) (lf 3309873) (lf 3309873))) (node (node (lf 15100813471) (lf 774711501595705384) (lf 15100813471) (lf 15100813471)) (node (lf 5704818693) (lf 136347495727194) (lf 5704818693) (lf 5704818693)) (node (lf 9076870067985174806694) (lf 8781623031379431981064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 9150422822457658785832) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 1117021358502264932) (lf 5436399625) (lf 5436399625)) (node (lf 131407411765419) (lf 936825693676109836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479093893) (lf 1116987274648551468) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 94564711612460) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 1130491477466808342) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7674701301061115166742) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 128652189450330) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 8633941019886220738618) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6375923735) (lf 1130534359494672422) (lf 6375923735) (lf 6375923735)) (node (lf 3162383) (lf 7305793449980110340134) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 9150395794262824747036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 112156897656908) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 7969624018563054534664) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 1044949476047454278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552483) (lf 8855392010868080934952) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 8781623033578455236620) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 864793387331960839) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 9150666019036560490540) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 1130494776270176282) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 6051252716781923729434) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 126452897726564) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 8634085135074296856634) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 138002668585008) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 7969885246033140170794) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 8634031075386093895708) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1008922871206723668) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 8191093033839028895752) (lf 15772442819) (lf 15772442819)) (node (lf 3490133) (lf 1071984269159415896) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 1116978478823964700) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 8855473075661373751336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495239061920104516) (lf 1130525561388253192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994831) (lf 127553281327124) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 1008911876090232843) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 9150503893848021368884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118928) (lf 1130507970812559392) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007277) (lf 1071944679626768416) (lf 2007277) (lf 2007277))) (node (node (lf 14563860617) (lf 1080990363735162982) (lf 14563860617) (lf 14563860617)) (node (lf 16577257623) (lf 8265096213702441074752) (lf 16577257623) (lf 16577257623)) (node (lf 14832738461) (lf 1130514570298343492) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 127556636950576) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 8634112140179386712092) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 8191237149027105013768) (lf 135805726957799) (lf 135805726957799)) (lf 3440993))) (node (node (node (lf 221195) (lf 1053934680841994280) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 8486340038001930223660) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 1103500665357533196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124990184) (lf 1044957169273520148) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805715081) (lf 116557293060180) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 8634085131775761973300) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 1130512369127571492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293443) (lf 1044957170078826528) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 8633832917002489233436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 1035933474257403968) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 1130525565817438282) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 8781623061066245931070) (lf 3506485) (lf 3506485))) (node (node (lf 106113677893777) (lf 9150359772062875484200) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561924366530) (lf 1080992560946430042) (lf 116561924366530) (lf 116561924366530)) (node (lf 136905372803241) (lf 7305586270103599759372) (lf 136905372803241) (lf 136905372803241)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p37137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ee2d88613216741d43fc425793e6095c4f7c1df0ada365a12bc9ef0dae1a9434c825721570edc18483668ff72124385c83b0ff5095e38586d513f61b5c4f68865216634cc153825707991c2e43286d713da27cc4ba818f0e1527be43281db214e335485583cd13dd42e63ad80c30e021c9a4f7c86503b6429c66a90ab19e627bc1e08d4aa14f1b5c85350ab83b621948598d3306b642ac68f50b38dae1b54857c305058d42ae4f986d713da05dc4ba886110c6219436a89fb016e0854153825b0eae1bec391825713de0edc06f8d4b14d2365c84985670a8e030c4fa8d83063603dc22889fd09a63632534c1fd0af9095e430886313e602dc1dc82031a9627d484e85671b1a02e62cd8d96816f1b5c05c80bd016e33540e08cb904ae42bc3b7835b0de6347c6a5875304b642cc855820f1a66219481e4257a16e33cc05b8cd5038232e4382815504e61a943488a69069e093e127801704ad29a636b86a50d22341c1a8823714da05e453440b7a16e33cc0db80b701661c1436b8087031e064c0d381950352005401481071936321401d80910e321c6c37b86fb0ee21cb4857827304a2341c11b812ca15f06dc05e80b30dae42bc1db83b9063a352a85bc1b70dae06e40dd8cd5197242d604390a6a1571b5c0db8273215e0edc1dc80bd016e02cc36a831d079a1dbc3b886f30dee1d4c38c90ab01a60b1c8548d331b2e12942558d8d1b0642cc68f835b1972070466a818f034e06a464d8c8508b200ec04a50b3817a02e4858c21504b542ae0db90ab19aa071485650ab836e021c85590a90afa365a857c1b701a2037c85490ad8b02365a855c6d7031e064c101811d19e606ec65c50a98dae07240e28cb919aa429e08e8192a14b0c74851c0c321431dbc84fc8330e3d427636a80f7063a1dbc379871f018612342479090a1371b5c079831d0ede1dd437986fd0e3e1d3c06190931b2e15f42c181ed032a425c0c78cd4a13333546799097212601fc36e86d70daa151c5518a7b054e261c0bf81b1035e1cec39f804d01521bdc37e84570e421ea421e80c307a203d46b584791b19425e0ca81970332326c6429095809a0292849c6d50936125c848cd77205a360a847c0690612086c13848138ce61c1e3838812a11b032c845c3cd076d42263758aaf9faa3f1254fccd5152f1b5c53ec0870325225625785808e1705dc66a47058e161c143e1c6a50d320d9a385c7c315660e7c37588450e1620948448d930dae29f454f88950dba1a8c34881db02a2064c2968cd5152e05dc285813f13111c166ce87c315660e7c37588450e162094844884b0e0a1fd412c835b211610242f385db155d422e65c8d930a3235da844c5271f891f0e3e185430d321a4436747c3953e2a9c2b387c31b2d421e10483cca10b1b5c36a830d0cd603741db50838db61b541d7867f0d0a129c33542278a76130c81b4225844a089c35650418abe4102840c54120b11c26384882ea0ff1aec37247c3873e2a9c2b187c315661bb4422870b104a14ec7e2507d80ee05ba83dc3ed091141e67e286b120ef1c0c413477b90761dea82fc13d15631af482f47c3a0d6149c36086b9154e158c2a08a970d6a139c3668ab1155e41b43e190758e1641ce41b86d8956317e45589071898641be833858ca0db102c290505f865e0d3a41cc6d90b22417c41c506b8d824162834c58f20cf1f74381c70310721b62830d0610b1d1b2e35c86caa0cb40640175063827a1ae4198834ea0c31ee482fc83b0fb9417635d8331028a0d3a82dc64308163e8282cc6b90d9d207640e868c8f7720ac3dd47cd8f9a211c3a05057894a038408183cca0ab0d3c0298250a0a71ae42fc86bf0d9941463ea87e30f29413e3db904d908e1f32825c7cd108e2092365c5f90d95412629090478f6e411642387c2a0871b5c1cb8399067a0b123bec82b0ef941060ff8099036140fe35086931fd940f618282c0a0770c0c16250398dd219c44228847101940de7e2858d09c720a441587de89b7136c06684e2a06b1ad429584e709ed40ce02a8406843f087c10e839aa0630e5c1cd902f8112087418282c4a05b022c25483e108a940ae35e834ca0530c7c813c75310661dba1cdc6d7073515e625781dd0af1409620e8de8a04701ac206502186620d3280fc0d301b200ba80ec6b30b9a406e36c87e9105620f280cc21f04421ab280bc06b0952103280ac4ab08a9404e25980e0a023046c278500f8aae1212806c6bf0da1402e01583dd07be052c1a586aca013159c2c850078b363fe2802c5570911400e06380d50419400631a86e48da71ae43694fff8c12181435f86ce9ffb019414880789ff704cc121802e8b3f167c3724ff998aa151c62f4ff181160f6c7f8457b894601ac1ec840e8aef15ec06e85769fef128c2704ff580ca3fce08080788b37074c2cd84a50af93fc623484a108993fbe251840c9fdb157c3724feb886e152c7f4c6d90f9a3f9e42388369fcb0c1c1634fe384460b027f0c8270fcf20ec3f34fdf85ae3f7636c876b102a20fa7edc5570dc93f66355869d04d60d9a7ebc6ab0d3a07540eb83649fab20947e9c84710891a5634e86950a861b3a7e8c12103193f3e298852d179d190627684ef005d18fe31f864101853f3618a86769f971594275854a9f9314bc5be4fc7862a0b5a7e2c6b10d8d3f0e25e84c3175d) (ReplayFast.packedGroup 6 0x20416686d7213606548698cd5215608c418483b706b60ee41e68cb9216e017c0e08c6301de02e2118d0c318c6347c11890d719e508c654f80b71a96430c63180ef05ba34cc68f821521560bbc68f80610d4a1a641b3825b21c608c43a940b9a13a42946c690930171430e54f80b705ba34cc68f82152156426c0ca90d319aa352c17790df058701840ad8cb90586070486150dfa13606548698cd50d4a1a64679819706ce055c64d50ab9a9642ac13d8d1ea157352c14390b718c5426e6a590df18c60a1c54f909b19e6439c66a90df18c6017405b8d4b05ba34cc17790ab0de61cbc3a990b11a3e0d6c65c82c321d307040a750ab953e02dc6a590df18c603bc84d8cf305ba34cc17782cd0dae1a9434c870d0ede438c18e83b92155439e0d490d2a1cb00d403950e380ba055403980351935437e84d8cf3216e1a9434c815b06cd42de54f804f00ca095c1458078a1372a7c05b8d4b05ba34cc17790b701e6426c1848d1f042a437a86bca9f016e352c13e82dd1a66085403080f305de0b3486b50e187820c7286bc3c121930c74813825aa15320cc3a9509b83c6422e36b908a953f02dc534c6db0dae1b5417387a985d6022418282a084af02dc36d86d70daa0314065825705ce1cfe17582a1843a0b2a12bc6d70192032c0c1c3b701f60f3205bd0af1a6602dc1508d4b05a2321407d90af1a660a846a580b705a2321404282cf1a0e013c05281a919aa065405b90af1a660a846a582d1190a02141678d07009e02940d68c9b01520bbc040810b153e060c65c805f0382053c39986fb0e46030c2bc90931b06365c246825683072a7c05b90af1a660a846a582d1190a02141678d07009e029405481d1030615e46c185471b2e074436b85810aee037c10183b68af31b54816847108da35dc6b584171b19060e6a582d1190a06b464d810b05de020436a81831b0640b42368d771b1a018c24785791b2e07140bf80c30e761bf641a87208af312ac53441839a960b4464281ad1936042c22b82ef010a020436d86d521363634340848d000e42a46cb85790f521bf439f818305462ffc0fd831516e115e6040843d07a635dc0fe8578800f05fc39d873f0dee1bf439087a90186001c21e509b88ae166c23c8d971ad6424c0e290c8953f0a846a580f71b1a166c6cb909b19722a7c6a5509b816602c415081d1215e34cc04086d50586053c39886f70e7605fc2a3909a854302dc8578d33010233cc85b90d70192033c0ef81db03ae365c65c8cd52126425c08682a101ce03b407a8c8518c6363402280a908ae11b423c8d831ad6151c864c3d102fe10f439cc73f10121ea2150c10d00be020436b86d52192030c14f82a102fa2cdc39c85670de61d240f550c9821a432286dc08105de0f0407990dca1af33cc36b90d7032a434c1e68cd5076e032c84b50bda17a1c9a846c6d72119435e36b908d215e34cc86b835b1a3e0bdc10a8cf3216e436c6a590df80c209ec1e0825b03d21d4c4198748a1bb07a4061909f0e91436e86b8cf30dba039c0768c8518c6021402290a7014a43660ab81aea1af1b5c352869906ce0c2484550d5808a01e2869c6d721a3021c0c75097a12e06640428c84a19f1a9434c806700d20d9a866c6f30e1a01ca865c10d0186432638f87210de61bdc3a4873b03d615940bf50c783ae2a5a862c06104fa430e0a7825b21331cd44048758912303bc447c14f00e60a9e397823190661c3205bc0b704e608c41278d070502352a118c0b704e61a9434c8691069a0d3c02982510436347c1b3827f02ae318a05bc0b7215e34cc04086d70daa08c44478aa314f60aa4153909911220edc54380df0612347c6a5825b0eae1bec39190c3078233cc44785811b2e424c54f80c2a18708c484c88910dae430284cc893111e02dc8578d330daa03240ef81db03ae07446cb8cb919aa043484c909b9b0640b48614891912242bc84d8d3291230f3465c83af077242bc69986d7046229ec36a8aa3054e2244449888f016e02046a5909d1b1a166c0818d9701c2128c861c51f1aed08c685782311a6543061db83090f8542fe4238818a15f1b5c36a8705811242ba118c7050462426e1dc835b1a3e018410a82f704b61d4c379876f1a960c746a583cd153f03bc0ad8c6293df11b42284705846227bc05b86d70daa0edc1ad80d101be0bb41828d1f214e352c6998061042a096c66a80810eae1bec39185811b2e424c2a380c31b0603dc07484511b1a11b4642423193de1b5c2b68d9704620edc21ac0df0b010b0e083810d153d08c62b68d971972017c4f780b7077208c406580d101be0bb41828d4b1a66020484d909d19e6095e2cd8d8c84630ee42b68d97197227bc12b80b70e0a1b5c36a86a50d320d9c0348265058634cc85f8cd5021a2a4411883cf086a360c80ac08b202910d636a843b113610d2118c7310dee1bd439786f30e2e0434040805f046200c400782131a0e014c027828b1936321463180e503360242548c05f029d08c61dc805f0e5e1cc437986f70f061bd4860825506ea2a446838231001d43061dc834106e92a4612a83750476341a21accd50dae1b5421d83d3086a2a046bb8a9102ee12bc4c6904101c142fe02f86d70d4a1a440438193002a041c08b8c9b069e09540a78d070e5e0d1c379878306e908f61a38041047942f612d87010eb5)) (q (ReplayFast.packedGroup 6 0x438662980850172310410d804f00d209c487182f52226179c12882cd2232017c8708cef1ae6127488d50e1893e017c17a8c4121c2446e07983c12149446664f8cb501e60f0424f8004a22f0f046715115878233ba889c3cd0db619fc5159111878233c2515c6d5145218f4515510f80d201e2886c73310461c8a629c0850172086c027806904e609c4871910f0bce01e48818287221a314a887c27300f244161438c60a1c7310466e8cc31a42329c6a382fb00be043424f814f0e661bec39180c301da4442018c3090306001c10d804f010a02e403480b70dae0edc07083b9079a0d6c24590e700620b3462090e304e609c48829107221e348465382fb00be043403c8c4f029e1ccc37d872300e2030a888c079189d443e139848b00d21a8434c910f0bda128c03c910300be0a1c885510f84e601a42f3807922060a1c02f848b18a6442c252910d8a3e317a885c2f501623164884c0c30cde1c06393832186421c043bb510784e6330c14380791889441613990ff00f2440c0e082871889440e1438c42a1c71b6c36b86d521c643f487f90f90b3612ac3409103038232c4656866f0c1e2d440bc8bfea2071b546668ccb0cde183c5319101851a334a87cd0f919a2072464e50f98382071465a50e3a1c6330c653810d21f20a346a450f980be086c0a7872f0de61e0c1ba834104a5438e620848b043601a43508699000a03dc07790e3189a34ac1458ffd094617b413850e381de438c145828d18c1438e07780690daa01e462280b10942401c62a860f148d001617a86d5063a42943b7800500be018c3798ca519561d7c81682ad0c1e32b2620c07f01023302058c0f701de3162018c21b009e1a943489095069e0952003c309010a02e403480b70db61b5c352869105ca001c05883b707720d6c1a68183079a03848738c8d212a00c487190f9068e1a9435181231922321c64482f50382310287cc6d513d629d4135864914e5310603f848b00be043485280f701de224404286a30d42310464b80450942128c054901f08f20faa871ccbd21f2438a018c03121f243f416790ff9986070465350fd9982070465250f99942070465e40318db60b941e69095077243d40188cbd21c701fc87150f5998633e46538c91021a224284ac085035a4252448c05f068e0dd40a790d50f0500c604282cf1982329402f810d03f60294018804511223132871c48b0db60b9404286a50d4633e46508cbd19ee017c08690e30152029422b81ad0246407c1e78445029e3404398860f0dee43c63d3843ea1c7017c01880451122312286ac8330e5d323687a804521e102c636d8309010a02e41728069016e03240db81df03b6075c0e890e301020bec64680b104e643548774cd78502330a646ccf9194232f466b8d0501e6127c8658085032a065c052804d191902c605b8309010a02e487182fb010207440eb81db03be06dc06486db05ca1b540588cdd1986329c6a3849f21f2313c02280a9014a065486580f51a7e11b469d860f0a8e291c87dc28f1a91432e02f90caa1f3017c01b80ed213f01cc446c0c3213e1c32058c0b70612021405c90e3042607440eb81db03be06dc06e86db05ca0b3c05883cd111902c604286d5016203cc07b90f719d227bc672488d8daa223464f8cef00be43dc672902d21c3147c671488d85f60204870876f0de61c7c3af82ad0782223432580c2a1c30bec87050e383a2075c0ed81df036e34846608ca51a5e336c17a807f19fb043402f849f01e62a7e06187398e461bec399814e800f1b6c184808501720b9405b86d5002e00a401690c719fa43d406480dd036e077c0e880a9014a115422b8195000e076c54f40078052431c04082fb21c6001c1408cc31a8e34ec086849f0a8e183c220873902fd43de17d80810daa12643078aa3055a1d8437b8721018603cc65d854719dd001e67c8cbd19ae3414680810d01e6001a87ac6db0612021405c82e50dae0edc879c183079a07ec05250f1a1de33e41438c48a1df0a041428c4ea1c70d6c6538281194133f61328cfc953f2a7c6524cfd802e1b6c184808501720b9403480b70dae1a94348835b04da0d3486f8cfd143232940c180a9014a115c87180dd21db0edc875c1fb0799060e36b80c90305438e042802d0daa115401490c7061202e466081c1002e01a405280e1032a077c0e88a9e99fb437c0168017010a1b6c36a8a5d141a190c531868101fa02a4267847900f2103c67e823914ad33f667e8c49083633fa50cc6d70546192450c50df8daa27ec32489f8953f336c6908cc11a5e34a407982f500fe0434003c49f0a8e001a05cc6d70daa437a05bc6db0dae1b5405b8a9f010a02e412b830905ca437e11182ca84af02e46838d1f04ee02e46838d1f0422018405b82cd0db61b5c12b80b3017a06dc6a582e5060a0edc86bc3b92191095e12b8d4aa187030c85ec72305871bec3ab90b084af02e46838d1f04222a7c04280b70db61b5c36a82f105ca0c141658029218e335403f8257216e03cc0778cf318c6074416142578dae0c1436a8a9f010a0b2c00f82570916424c07081df1b2d42de1788061215742f4061509b8eae096a05cc0b9036e2a7c05b82dd1a6602046a582ef03be365c84981db1972017c0e88cf301e6030c39186fb0e66075c66a8231821a053a05cca9f016e352c16e8d3305de) (q (ReplayFast.packedGroup 6 0x173c2e98d39205a33f469d80c30c1e1c8437b87a70b02351c2a38443079e103a55bc0311986319c17f80610eae1bec3918ab7018543fe0028d0b016e001c87d8d21042a021487b8c6705fe018413986d70daa1a943508699219e060c1b3825b01c200c43ab8cc30df61c8c06181c51a8e12bc25585f71a7234ec2e9860f169605e45fc50fb810a1b5c36a86a50d320c1416382dd076e0d9c1e6815b052543de36b86d500fe02046618d21152e0c1487ac029059543be63382ff00c209cc853c0c30e461bec3ab909f80c21b5c36a825b2162083c69083050595362e0428d8b21fe415e8738cdc9b1706e40dd8cc3214e329a67ec03119862ade0e285811a8d1dc60198072800f00146858a69215e348410a8c73016e319c17f806104e6096c3ab86fb0e46001c03e81b703a2030c0738cdc800f001c69f8d0b14d242bc690821505fe09cc030825b0eae1bec3918c7300fa319c35286990ee2030c0738cdd156e0d9a633c6d509321274629cd3b205a34e255bcc7300fa166c6a3849f018603940ad8c4e9117127c25084a31a7634e430783d30a8e110a3b8c7c30062330c0e281b91a8e166c66e40079a1629a48578d21042a0bfc139806104b61d5c37d872318e601f40758493018606dc3e18031198607140038d468063021c853400780c201f424982ff0eae1bec39180eb018606dc3aa86f70f4e160425584af1a7634e4307845907a610fa002c0b70dae0c240038a690e6200c400281b7076e0d6c13583cd0ee2444c87f4771879a0ee40db80b305f60204139806911160b4444c831d0ede1dc437986f70ebe1c6455b859b020643e407090d3034e12840ca8091000600ec156860f19292ade0db86db0d02224c3378cb11b160704146828f199a340c869819521dd224e36a8ab70c922aea445c3cd036e222c6334005816e00c417d80810e6209cc0038a69215e0c2403486d7112607441db83b906b609ac629800518ce33f41678c6d051630fc8858493093e31f42cd8c8099fb319c02f82fb0102226482b8c7d0b36040c64080e10946147c63c400587720b44002848b0926127c44c80e10206082c2be8d8891331b5444d86491131314e17d808104e631cc6538c530b3634fc2498cfd21f6313a629cca705f602041398d47093e33f4627828b18a633e454b90d3034e041c4488c9099fb017c01980e5213d314e139828b02c243d2449ca69215e0c2436b83cd076e0d6c0ef81d71126314c63948938dba06c417d808104e6224c16880e9222a446424f805f01861c8c37d873319f9001604082d101d2001242bd02d1ae500c6398800714d242bc05b8d2118e2215c01880e900fa0bd413983090dae074487b83b707720d6c652800522160b54626828b19ed215e0038a69215e31c418480b70dae06dc1db835b220e00c2398c00714d242bc18480b70dae1cc46908c7105ea01f4074803103a20edc1ad8ca510ae43dc54f9107a22643f254fc05f153d43de249849f1a56166c6974857820e04348638cc080633484074807d05ea0c2436b83cd19b60edc1ad81b703be075c6528d2f00623302398c0b7000e29a418486dd0dae020417d873110ae0f341db835b036e077c0eb81b111260b4488a849f01d20b4487b8c9f193a0f04883511599de334488a91078332261287bc05f05f6020406187230df61ccc0a78cfd021a334267ec05f0daa053c004810d0a3e43dc50eccc9205a332a449cc6b18ce320467e8c6890af1cc405b82fb0102001c53490af061201a436d86d70daa07441db835b10ae319c88382cf18da44843408c7d0cde224c61f828714c60a8c50e489381fe224a890c59b1902127c0e4910b187e01247fa510b80be03bc14380c30e3e1c8c37986fb0e1a1ccc884c0730002053a883c05f07720bec040888b20ae31f40819109050e441c61f51098daa21944fd80e10c1e128463d51078502320c6368ffd80923ff282bc0f709264422380c7010185222e0e0911318d1215e1dc82fb010201a436d86d505a203a442b8cd710ca27ec4f9888b0c7a15c44fe8cb520ae1a0266bc06922060a0407f8ca11127012403c488b8daa27ec430864b2149215e07482d107720204034805f19ae05cc0e09121050e215c08180ff2216124c62c485781d20b4417d80810dae441c0708893111605dc0fd8856a20f04340e0805f09162a7a66bc0e900d2444c890828719ae311465e80ff0092441a890c3b90db61b5443289fb0c7a192c4fe80050d02415c87c50ef81d200f4877911f81220c7438c88350ee11cc605b8007061201a436b8c7318a607441db835b0e62329c02f82fb0102166c69f80eb0926444c66190ff223b043454f4731994e0bec0408d47093e1cc4661911383f6434a398c1c900be043488987330e621bec0cd87231922030c0728161189d444e0e48a908e631cc439986f70df61cec391817f0186151c07180eb1a7634fc870c08b219712840704c5385f6020418486d7079a33741db80e706b606dc0ef81d7194e351c6618031893e06648654007800e013c1848085017202dc0c18031036e077c0ed81d703a2314c870828b051a32dc6ca849f1882017c8898cdd19863484627810d05f603b454f511ba21a030a889c05f1882021417a911322360b340528d31032a436a889c05f1976311c08680ef153d438e411873297131b545c686491711) (ReplayFast.packedGroup 6 0x21436a8723018607142b581bf0ae232f46668beb19762dc402780fd04060292402c0811902341468d8d89010a013c03080fd015202bc22b84790eaa359c37b83d121e1079644a803105ea09cc0f284990c1e194c40386fb0eae201468d8061015d201613986db0daa259c33f85fb12ae20145fc49678daa259c5ff8805815e0aa62a38cbe83cb0b4416782cd0102225436a902d00620bd463d8ccb1a2634046bf8061015e013c24f81c50eaa1d5c37b86fb0e761c8c40380c30ca603dc1518d79010a1b54816803119960bd407e84a3014a16040ca8d7f093e0714061817d01e6042c6729095192905d60ed8031016e001c17a8273000a1b6c35086990bee05d40f2808505520b341678a7f131619fc34080fd13de20143078d6d1a02013c14880a918aa11e420d8d5e900b448c040909f0daa194c60b8805100e1bdc37d87a70eae02bc6888d1307a610fc5dbc3f3203929fe16782cd0102427c17a82730daa19bc8948315062e0a8c5c38bf914fe191407e89ef176e030c0bc857119a2308e2cd83cc976f0214040909f0e421c8c37b86fb0f4e1d5c0578d111a2633d41e9843f009e429a53fc081213e345c6b78ccd015e127487f875693171b5c36a8d8b18450aa60f281750102001484f86990d4217dc0ed8031016e001c17a82730db60aa465f8215015e1d4c3aa86f30dee1dbc3b082ad0c1e332c4f78681199a03dc33790ee85531b6c0ba829d05520b9411781e50102001484f86990d4217dc05b800705ea09cc4c5868114fe2edc6c8866f1a2e085405787550dee1d8431e82ac9b2302140ed803105ea1b5c36a89e118462fec5a690d90146192c058845101be2ada5dbc0810dae35e48918d1301ee19bc10a90b717f605e45a6498b8db605d414e82a905ca08bc0f28081000a427c34c86a10bee076c01880b7000e0bd4139839f13de262c53f8d13042a02bc3aa86f70ec20ab431e89e121b2168253fc6d70daa183c5a58bf9182e05dc80e89df07e6028c5db498b8db60a7417282f504e61b54336867f052216843078bf9182e151c35988998dda224e83a88448b43344c62a80af01de40a2154c1e502ea020400286990d4217dc0ed8031000e09cc05b86db0dae1b545508a7f156a224c154860f0c961a044f78d13199605e40bb90b7131603cc07790d9200e33920f2c1750102001484f86990d4217dc0ed8031016e001c17a82730dba1b6c36b86d514d236440d89115225a0b440748aa114fe2ad42d0889313160aa406f868102ee226465f8cbb1552079485b512d810231bc6348c6b015e03cc0dc90b891331b5c36a8899154229fc55a88931316183c269817708a2332a88ac6d50916124c24f849d224631e46b78d7301161144168857d09a6224a6c8c007016e44546c88493093e12746b7859b1ae5445607780e902b630fa6c8ca6902ea001434c86a10bee076c018800704e602dc36d8d910d02224c1688c7918d231f4337841f13c2436461f48938daa2ad431e88929b23427c0ed803105ea1a64348859b13920b44550815d0d9e2ae42b685331b2127260408c6f18d2320488a80ae8b430bd436b86d5154229fc55a863d156d05d6002909f0d321a842fb81db006202dc00382f502ea43ec6938c4d093a03bc2d08c710066107c210841b1a5634b46928ff11a5205746388cc118821b7436a81b119b6066489289df086e2722892c1b90332030c04991218e3e20cc38b45a18b4205d400290fb189a349c042841f083634ac69280fd08f2014405445a1800e05d400290fb189a03bc05b8d27093a342484f81db00620bd413986dd0db629a41728085009e107c210841b1a5634b469280fd08f2448420380a701be141426e85a1035d43ee36b86d501120c1416390fb14d105d60ed86d702ea084618283b702b60f320bac005213e1a6435085f703b600c405b800705ea09cc36d8c411a123304693849d224a040486c817513c219fc14882e519ee084412e87530de61dbc8958c7101d20b5418f512b810a0114052417585ea09cc36d86d51a620a441728cf7042209743ab86fb0e4644a40ba863d13bd05d60ba817701860c5c55051298dae1b5431e8b4a93c31b5c5fd8b4d02ee278286cc6dd02b64362893c6dd008a011c0d951259a4e34ac20e815f1a5927be25089eea247126424e8d6ca1ff1bec0bc90fea243076c0188cc11882019c07084a52233098469791158eae0714883c6fb21ff1c8c06150fb810a1b5c36a8305058e0b741494ab783b600c436b83b707720c8c3b786f30e3e1d4c0618261156d43be36b86d518462d34151831ea13f01840318d10956f05e465f488b89561602057c21504b9001e1398005016e342c0038ab7015e038c67e81db21f63484877888b1a7e03d40ad8cdc9117011410a81db0062330c04282ff213e1d5437b888b1a8e43de2528580a13f0bfc84f50ef9a16076c87d8d21042a00c466180e3015e021417f8273189e03b40788cdd1a7e166c1498d47009e222c37b8755213d222e0428c670ec21e9c44589ef1a76183c2a382ad08820b34853c457015127be04286d513dd362e1518b4c99fb00143e14ab7800e021405b8c67000a342c17f806104e62adc0db81d7198601fc8534ab7800e02140028d0b016e43dc87d8d2121fe035c06f8ab71b1643ba55bc21518ce0bfc03082730daa00c46618ab704ba)))) (q (q (ReplayFast.packedGroup 6 0x227636b830d016a0edc05890cf215e0e7c36a835b113a199433582710cda122c25884a7096600a410d90c7188243e463689f313f215b42058d7298db1b5c1ad83b7079a0ee466b8c8d00be0a0467b8c6d1a060bbc0758700913b0f3431c86910d3217ac2f186cd213e227466b909f1b2a147c6ba489d93fe1ac4375884910761f3c40d889ca13f1b6c36a859b09661a14333489d8daa27ec4f986d713da0f342b68d2f113a444c668489d89d605dc1c189750d1a080c3088fcb13e902d618686d501ba076c0ef81d10cd60f343e185e322222a1c2b68d94816342bc1928007061a433c35286990daa1b5c1b381db076e0ee41e680b1096219ac2f0815b053102c60188c41227a09cc84f889d01c602d407480f7227e450406984ad094e12cc0588d1718fa33346c48d791ade42c402280a907a6151c3ad84570fb21eac21e51418d421a6436a866b0cce17ec2f9513f98e234ac04284a701c144f617782f11a112276018815b04e60c743b988230eae427c62086d50532227413090b10b9e313469386650cf2429e20f8d2a913b427c36a8cbf1a22312c44e866d0cce122c25990a5038a346a44ec41f1a2e040c33c84a7113a0382621c4b30af90c96003830d04e61b5489b83b904d60d6c332866b0cda420c33c84b109660a3414780b118860c943b988230df244f417790a6a27b34bc89dc51f1a4d429e02f830d0daa19ac25984b1095a020485390f90392431c6b98c5f1a0a35fc0838213006e44e61e9800e988732c4655841f188544de1359084a26b126c24b8d8aa26703e48955131822e431a632d131226631940cb8c68a26706740cc8c88a263322c65d819b18d5429e36a86650cd619b42458700993f0c3417880610daa085485b848b0cd6199c2e7866d205202ba108c211193a06e464f46fd855a030c37e876083cb429c0f28c708ee31dc4618512f8daa34a48168d26a25b018417a90c2a233022418286d70daa0b2c10790b6a22b1b542288c3108ae00cc04950ff842a174c13150fb80c242c413085d31a4d43c64118756a1df053c65250bf8daa1a8434c90df13f617bc2fc863d13f9429e16a82d119ed428e41187109fcf018413e90e49b231b5424c849d1b17344c8168d109abf147c2c08d1a99fb18f41914c95908e1e32618c6d5011640b42288c7908da35ba5c4c0f301de311a3afcc8321ce334a2e8c6d5170e190c5c442a9842a018441e42118376070465d41e5859e31b2003ccfd000a1b5c36a8211000d05d668985d31ad9001e0ba81db006202dc0028c4103ca174448d82a91a2619240034755906a1c62379d0a3063d001e00280070eaa02dc68e86430de51d5607b80e91a2e27bc63746f3816e001436a902d1a22127484f800705ea09cc36d8755063e1dbc379875f15462ffc53489ef0d011d5636a902d1a220b3c1688cf518de0a444f78c4b083e345a154c0b7000a076c01881750ba2246c0f28c41000e09cc15480b70ba60854030800705ea09cc6b68c31192a20f237bc7610dee1d548584c958c9202da618c0b70ba635d400382f504e61b6c16782d119fe31e414889ef0d0235bc05884930cde192403086d70daa2ffc5a881792185246e36a8cbf1996174c8168cc88ba307940ed803102ea173c00280b70db61b5430785d1197e174c664889519a2190c48d86810ada2ffa48dc0671929174605b81e503b605d40038005073e17440188c410c1e246c6188898923712642e7806705ea1b6c36a81c50a8e190c5ff86811236344464ac4a30825246e36a891b07a6110c3d386f70e42030c07980ef19b2305e0ad8c4a8ebf1c7c3af82ad055e084c0bc8cf501860a440778c4a8ba302dc0ed8175073e174c2e888991872225461e4a7f8d1a1b647f3881893933f4c3f2498b9ade22546c44967a00e311a402c68d217e1f922e8c175016e17440f2821500c2183c0ed80311882001c17a82730db61b542a3864317fe19fc2ff8c0117e61ac4402883d855a1d8437b875504b5201616786fba036171a18dc83d0db107960ed8031188205d405b800705ea09cc00286d51a12330403085d31a4e40b444a88051a5234bc24c81c50a8e030c39087230dee1bec3d3875704b61b542e98d27205a34a424c800d0c92110a0bac1db006202dc00382f504e6001436a8175205a22540f2831b1a1234bc6608d29093e255e041880500c2076c44a91188ad715ac061480581e603bc66d815b189915ae39186fb0eae098218dc6d70daa08460448305058e0b2c87d823f052a076c36d86d70522084417241e583b605d444a8031016e001c17a8273000a0794154860f0ad632fc18d8d1a8ad702040308215015e0ab43aa88350ec10c6e05b800504e6001c0ba81db03ca0aa43078499053a020417a86db0daa1a8434c81c50a8e246c5fc8aa30bde17f42fd82e5048a30045ff829115ea0c6c1b790a486371b5448f81db00ce038c18d80b116e2128c1d780e0855302040ed88950daa40b40188ccb1a2635fc0e28215093e42dc07980ef19ca056c62a41e58102225436a902d00620bd413982cd059e0b440f2866d0cde0c5418b82a91996344c6bf81c500c202bc24f90b8855309cc36a84990c1e20142b580610552246a2b5c2730932183c40280810daa2724042856b0df61d5c0578d17197e33d407e84a30a8e013c2708b71014a201e10183cc8ad7) (ReplayFast.packedGroup 6 0x3ff44f78316853f2adc14f8cc500820e1c34c86a5031e05341b38731075e074436a8a4710fe220c104820514a203842b384b319a10a7e1c386d50082220c36b829e956f063c0a686a50d320e7c1b24829905620a20c7c3870daa010434886a50d32063c506834f156e05541b24ab78daa01040c78a0d0d4a1a441a78125156e0e1a5a8c72701852ade0aa8a8c913733140188ca8831f0d041c386d50dae010450d8883113632740e690e70326063c0148015022e321c1a38ca1049a07ec51483a114d232a244dc031070e010436e86910d321b54351815d02aa1b3c667850b14ca14b451e43878daa1b5c0208a1b11360e7c1d083869137010444d884910761f3c36a8041148e13ac2b6854c951b32748988c8695031f2c3f1884e8f7320ec3dc489b8daa291c2b686ec870f0f2451440b186520e1a020c0b10e56010241ec6db0daa0384333866b01fa17ec34243d18596348a020c04101621a9434c826906c50c963378b50817301846608c41042a20f2020c0b1008202e41928cbe817333141e886d50dae02e444d8a8107420f1c546489b8db64404172432584b20c921e8c6db0daa022404282e711350c9605882a98d4a1a641b140b180821b5436b8861000e0f446618325197e018417880b1076e421406e81d10b9e199c65d82610cda03cc81440b180820f446618325197e0bc403080b114d2021400388610daa1b5c1dc90cf03060f340e880e1095a129c6658ccd010603dc154831d19821dcc1658823041e426a192c0b114d2021443080b906490f4643086d7010e0f423c6c26b06c50106020878d0e5601043c686d50dae331466183c707762c7a422c6db106f134c34046f78dee0ac23c6c2cd215e1e346608cc3059e0b4465e8c69009e001c43086a50d321b5c41b83b7226e076c1b348378daa1b5c46690f28f1b218436a86d7119a0f460eb90ed031d010616686a50d321b5436b83d1215e2184020803103ae15c41b383b704d6001c4228d210cca0b4c841828d19f10106020878d108e20dc55b4c3b8ad21bb255bcc2d0db10f461e8872b1989283e352869906d51dc66a884991ab50f463b8839f0d4a1a6409682cd0daa1b5c66083d101120cae10782c8808301041cf877107160cac39583d093db0d3c0e6811703250f4616686d50dae330404482c9058e005c016821d0446032c06f82ed060e115465e8cbf1986335466582d500c2096c041849918d21d6c05487d908ae1c9c3d5843f07a2331c23c8ccd01ee0e940614771873e1dc44f686a50d3244041b149ed997a0b3c6614771873e1cae018832d8d4a1a641b2429f839a07ec0c74041870e0e241968329053e0102096c03106c9010614e872b008227b4622889d10c20b343b88cc305a231a4096912a8ee332ec3b881b703b6327402f814f0e5e20cc3c183750782330a3b8c861211504b636b81d103f60eda020c2cd198a31445078c75006232a407c912b0352337c0dd81ab1926017c0a7872f0e6a20cc40487290eb204b485880411a1a0a2c67d472b8ee2331455b8cdf039a439c63a80e50e552ade076872a80630754018472b93fa017416680730e1e20d4395812d18ea283e1688d34825b021c36b81ab192604b40ca818f0322032400a80a48357021c36b81aa93fb021c36b8033006a31d464981ab822e06ac0c8477180ba0a7404086d710c227b44fe83b701ba06dc0ed81df03a232746688cbb01da053c39787351066202438687250186126c24b84910ee2332a4fec861059a330c16882cf18d232f4027808521e527b643086dd0dae021c0eb9131031e15c41db8845011a22060fd81b490c30c34003484583ae2184639457183ae00c435286990daa1b5c003830d076e0d9c13583cd0cca439c841828d03c90d3607d9094862f259c05b8317016a42bc36e86910daa1a8c35a8c33187630b4168860f010e431c8988c2b147a005428780fd08f202a218bc967000a02dc05a839f0daa0d3418a83170c7a1914514888120e6211c3c6884507121bb41688571225a0ec46378cbf10c3439c1e6434d873e0d344308329070e27ae83a878c869b259c05b90af0d221a941a791311882332c24c834c92cf1b5418684a70cf2199a1a6c0b5215e1a4435286d5016e00141a6834f00a644c460b8cbf19823114531888305a203bc634912d01fa06dc63680a9094a134c2be4863908e21143764861816a42bc36a86d7141e28344338679054600146848c4d198203bc0eb90c72262063c0838c8f032a00d40968fe70e5620d438740b5a15e1a9435086990db61b5436b80b1016a02dc00282f5156e27b44f989fb10c6218486f90bf0c7a192c2f785f713fe27f481686b10d0227dc2d889eb12ce305c0eb803106cd259e0bc86f301de03cc4b34c179982183c66549eb93e61b5c4f690cf0dba1a4435286a3113a3ff403c834d008e012c4f5850f065227c42748a7e956f02d400280b1219e09ec140828719ea312c0248079113b032407f908c816b1a9434c86d7061a02d41db83cd113a0d9c55b827b050e305a66bc27b197d32367fc8c44956f42bc05a86990d4a0c3436b889d06ce00c4620913d076e0f341dc80b1219e1b544f689f310ca2184646866b0cce03842e7866d01c607fc1058ab712ea15f42b7817719a1323624584ad094e12cc63690a501ee36246bc8547199931b60bc857119a1)) (q (ReplayFast.packedGroup 6 0x1fc061871f10661c3484b8d330596087485f8d06a12f000466a807f036e017484980c30e4220d43b0873b01ba032406786d50702085415582cd212e06042a38d83205a11546bb83db21e7106c6b5406fa2961f0c0ed914500021b540378d1b1aae33448798d2f0702445424c849d10af215c6bf5115a1e634bc10a800119a201fc0db80dd019e017436a80c30e4220d43b082b10c1e437a879c00119a201fc0db80dd01b60354067805d0daa1b5c165802d041e087422a8d051afe09e424c90b90b9e174c2078d7280df452c3e181db00de445487980db228e44fc13e82790541451e0ed86e707a144fe24f81b700ba01fc061871f10661dbc0ed90b90dce036c06786d50dae348c69a82c7059a190c18f51158f86076c00086e7198901be3e181db039e0f2c24f8001036e02040378cbf198a32ec661821504fa0efc89f4c7787b6106c6634c6f8a3629fa037c49f229606dc02e807f01861c8c41187570e4220d43d3871f10661c5c3e181cf03b6037406786d5228e40b4228845508ae453c1ed84b513de4544637806f18f2066488a4c6f80fe343c63780390332024a037c07f00ba174c057806f0836449463b515199c6338620d8ce0a29f1f0c36a81db093e06dc02e807f01861c8441a87a7228e40b43738d53083e353a8a3c07f093e1b5436b86e7186e35442a3860f166e110c1c19146a29b183c59b514b8f86073c447514981de337285cd0b904b9451e1ea83d714fd4516352869903be07741b551438daa126424e8ff8a26b44d413051418c1e348a89fc2ff00ba03bc061871f0e4620cc411876f0eae0c8c12e866d0c76173c2e8513785e2037406d86d50cd6199c2e7866d04ba44d68138322a2630b2c66d512183a6077c66f511b9076206e40d868ca2270e7c1b5511181de1cda884c7330461440666881d3197543ce3738d0ca17f017413c8cd7806e01ca645c381074d1d7e851877287a3036c06786d50dae083c10a83d0881b0f64206473581da09f41788736835705343e140018d4a1a6401881d706d61d7c06e80db0daa322485f81ab1ffa00020d5c0810106147c8974001991207340eb81b700ba00046918cdb01da1cd40d580c28e6b3224397c2f31a4106ae3af81cd1912336c07681d71a461c7c391883310461d243998cd7077e3482000cc8b0ebe075c0db805d035600044fe814f05f2446a0d5cc8b217e1d7c0eb81b701b60354067805d0dae06ac0c88029020e053c397873510662024386872500e6030c13982f905f609c46ad85eb21c7147c6a74c8b839a223e036888e83570734036888f03ae43b40ca90bf039a06dc02e80c30e3e06ac41990e30e920b446458cdca1db0be41778d3483571d7c0e681b700ba1c7c391883310461d24399814f021206ac645c56903d506ae63581ab1915438e07290bf0ebe075c0db80dd01aa01740488719106a1c84061851f05f20bec6a78d5b0bd6104a85fcc890ebe07340ec81d7036e01746ab8cef1a5e03b404082f9217e030c38f87231066208c3a48733077a335a85fc1d901ba033c36a90bf21bf35fc81690c188aa35cc1ed841b1acd42fe06e80db0daa125424c8d731b2e427e2f5866aa137178468e50958836343a846c6d522693ff624f849b21263ff4335508b97123562842c3011a65420e1df83229ffb17ac5c48d748ebf00c40ec8cb503ae32a47fe8ca30ebe41d665b8b8981ba036c36a85e30cd5223e0768b8919b91cde02e87150fb21d6c12d80090006223a38ac05d0e2a1cdc8845029893e424a7fec03103ae1a9434c825906d53fe6672902d19c53f563738d3299af06dc067805d0dae053c0f48107032a0642150c6d50dae33e46908089054132f666a83811a65328689080c2991f34841c08d349913022443f4c87a1461c6a634c4eb13db15942a6488381020aaa020c5170082220c01886a50d3207348738a6906c901064f68c6900820a1c67c49ed8a2e021c02082730d221a9436b8c87191209344f68882991300c435286990052086c863836a990f021c36e86d7002a014c0278191032607340da4c69850a0102625c6db05d521fe36a86d710fd220e28b806d00621a9434c816922620d923c7c83b0f1d1d3602e80ed037607a40a78599a1c61d3228bccc30b3232240208883188a05940ab8cd7193a145c669488391060102616c597156f107c66647638ec61f6438e451780d2333c28b851919a2332425785e708251b3e2b382268b33049402086dd0daa16641b683710d9e2adc0d783cd171e26cc2a0812916c92ade0b38c4511070a1c66146cf824a1b7434886990daa1a8c28586cf17c62e3c09489e703f606ba2ccc1250d4a1a441a786dd0daa1a8c4418b130b32142c667853915d11b1e10485aa8b331b54020888316260dcc5698af5185a15b466885770daa2bd42b685270b320f241cf86ed1faa1b1a441c6d515ea1a4434c86cf0a8615dc2b68cd090ff088c18182ca8f9f078c1e4475f8dce32e2398cccd083e3322384c6390bed0e1e38487be862f074434886a52262431c873834f00520054534824c853f15340c7c849017320ec3e74041831e0534352869906ca1b5c1c38041039a0a7c0c7814d2181010636a80410dae286c14f8a2907420e1c52386db198a07441db8cc301960bb41828309061a330465f80b9059a0c5416782d10ebe298c65e8c690d02) (q (ReplayFast.packedGroup 6 0xf5c38847998daa42423a6c6d51a9e355c81685471aa11c9689785471a5d1c4669182fb1ab50cb620d83db1a99073e0e7832c8d23115c22846458432085c53f463f808217ae60b8cd48ba331ec64285470887183c221443b8dce360a1ebc2f9210906ae20d8d2480df1154694400180de06ac0008d3507ae0012000c06f035600046338d4b07af2e246a443d58daa427a1e8c2f90702002c006818508760ac2000c00100de322462081ab1a420be40db805d0186352439188230e6600040d58cc300de06dc02e8b891a961b9c6a381dd0462329a1d3c6e71a8d06ae03780dd01b61b541d3866b171217ac0d581cf03a635d46ca851f196d06ae1d3806f171206ac67843a7835600040378c89188206dc02e8005217e0f441ea806f1912001485f81ab00021b5436b83a707ae18fc65d8cdb07960e0458f860f0ba10f5e24c83d68c7f074c0d5806f000a322485f83d5074e000462081b700ba030c39288090f321b9c8808c8b1a5d0e9e000806f191231040db805d19e632f40e98d972126030c39288090f320e9a1eac05d000201bc0d58005191242fc1dd83d48ba3037406786d50dce17440e98ce5205a115467183db19c1174606e80cf0daa437a1ebc6d52286127c24e81d310ad0f566448c41036e0f468908cdf198a30dc6ad8d231aae073c88a8ca90186043439088350e761e9c1e8860f0a8e110c1ea818507ae0e0c53f43d18daa354481690e283570f040d5806f01ba1b5406d8667000a078c1e583d10ba2322485f8001188206dc02e86db0dae191431f8cd51a6632f453c8b19163e0b9c14390a5213a10e46c689ef1b0518fe000806f191231040db805d0c7d1916000806f191231040db805d1ab618fe32282872149174606e86d501b6199c0378c89062a0c4c2e88d5b1a4628ac1678d59051a33ea2e8c313062a037436a80db0cce01bc64480010dae18fc58f8a29197a09ac2e8463f86260c5406e86d501b6199c0378c890dae18fc509863d1a660b3c683828d1b3918fe189831501ba1b5406d8667000201bc6448c41036e017465e82a30c7e28ac38f8d31051a20cc67b870d19ad0f460f1806f01ba1b5406d81ab0cce00141e58c8900021b5c1e883c116e62c845c682a31a66330469186e702f605dc69781dd0e9a32921e8c06f1912037436a80db0356199c00290bf03c60f2c00081b700ba0f0462086d50dae1c045908b8d0c9632f46ad41ab800201bc6448c41036e036c06a805d0db619b41e881ab000a1a0433f90bf0d220b3417282e704360a344f782710bce336406187010e460efc4118cc522121c4266cd1231aee12546c147119aae077465446918cda01bc6448691063f017401b828300e61c444118773063e420c1678d228d2301bc34881dd06591a46682828d0d212c6e38f80c2835701bc5c4806d220a06ac66c82d10db601bc5c4868501ba036c36a866b0bd619b40008c89188206dc02e8d751636320c24a89ef1b013ff64f78d5099b301bc5c48c891a6106ae0378b89191234c436d806f17121a146448ffd05ce27bc06e80db0daa19ac2f583d10cda000462081b700ba0bbc0d581df19b241541df8cc91996125438041ab80de037406d86d50cd617ac5c48001191231040db805d035635cc6bf84950de5415617786db00de2e243428c891ffa0b9c4f786d50cda078c0008c41036e017436b83cb19b20efc1c0870116322c7c21c8d809ffb01bc5c481e31912000436b80b5079633646698a791a613366845806e94f30efc1c08a7887a301bc06e80db0daa3ff4336800100de322462081b700ba336400290bf050e0f42348c6910d4a086c82a824e99b300040378c89188206dc02e8b89035633641e890bfa1da0bcc691507581861bcc38f88330ede420c69182cf19f5336603780dd01b61b5433585eb03b6322466c82ef2276329266cc00100de322462081b7221641d258dcc891a620bbc1e8c0c30e3e20cc3b783c1064506ae036910480df00040db80dd01b6033c02e86dd0daa1b5c8a287c303b6073c03786670cda42fc0d58cbf19b2343468d908d00fe03b41e58d0b077e1c041668d1d058e19e468485a71a2e0e042c48b1a8357036c36a806f0f86073c8a280cf00ba1b5c0d583d119de03b489f8d47077e44dc1078215059634ba1e8d0bf01ba036c36a806f0cd6173c3e181cf000206dc067805d0dae44fc1e88cbb01da28747fc82cb005a083c22a90b90106332a7fccc411982085485c4a1d8daa125c24d8a1c87a344fc85f80dd01b61b54037866b0b9e1f0c0e781b700ba01fc1e890cd229242e424b849b1ff1433606d80cf0daa1b5c107821522614286866871e87a303b403f913f035642fc06e86d501b601bc333866d036e01748a583d101860efc8508322a297037406d86d50cd6033c36b84970936451c1df9137041e0854165912ea28f35242f08d38a27f09f41e8c0dd0daa036c03786670cd635242f086791a72107c69f41aba17e037406d86d500de19ac2e787c3039e076c8a281ab036e017444d8cdf07a2355c03f80ed222a42e413e8d34a22b1b5424b849b1aa240b46a750bf8f86076c85f82fd05e234d285fc7c303b634341798d0a80df1f0c0ed806f212f425c17f83011a19425e68f82fd1ab501be8a587c3039e076c8a28001036e036c067805d0daa1b5c0378d1f19aa33cc6ad8d972126) (ReplayFast.packedGroup 6 0x6ac65b856f0cf235d420d8d688adf017436a86630b9e335c6888d3904fa15ba66bc05d0936441c41e4cb781de0394639483d80ba1d5c20d8d0f1a6e085413e825c8357151c0d5912e83070c1c18582ed01be01746948d3b1a2603bc13e81830adf085436a86630b9e15bc85c417980de0c340bc874d083e354a0bcc06f06160bb406f80d10a8e071403f86d502f220f4816845507b632dc20f84251ab932de66b8d6e991709f485c483d80ba35e469d8d1301e21244392c2150df309f4855417980de0c1c06b854702f101be2a380010daa1be403746f58daa1bd2037c06f00021b7436d86d5191632dc392808b205a114422a802d004200641ed80e10912026c41e82511a9a107c66bc41b1ac11c9636a8cb70cd6199c0378c8b0a8e071403f87251456043436d86851a76178c1778d13042a431265bc06f1916151c0e2807f096212b46b687250a3e28aa645c547038a01fc6458ce1196d322e6a88d791a5203c4248808910fe344c69d827d223101be2a380010daa01bc37cc4a70cce0c7c37ac08b08aa0084397431f894e1b5433381838cf236020bdc6d50dae0224165801f0df101be1cf80010dba1b6c36a806f053a0be40bd808b205a12b422884550cce19ac016802100320f6c33680e10912038c07d809b107a1a142f182510dea33fc671831f1a7105ee03782f90a8e071403f805d0daa35e4078849101861c8c4118757030619ac2e7841f1ada0f54689821504c501be2a381c500fe1b54037817b011612b4010845498f731ec173877785a229e2397c6d501163ff422846f98db61b5436b8089058e0b2c070821d19e11bd60e2807f00ba126c20f8d031a2e33a469f827920e9060e6bc84b1083e35b20bdc547038a01fc0378ce102f344bc645872e80df1b5436b8d29011221fc16581cf041e087466b401b82f205ec0c1806f0036035c18686f51aad006e65a807f00021b5436b801b1aae0edc1dc87c31912351c69780ef050e0bbc38a910b0fb2122c3bb86670cda0c8a00dc6d50dae0e0437a8d2f003e006c165406f82ee05e403f805d00de1be425a905505da0c341838b891a46445469a80e500660b446508090a0ab1be425380010daa199c82a808b08a2115426b802101c1415637c84a70daa199c33c85471b011be603786dd0db61b5437c808b095a114422a83db0912023482a830d1712107c3a650558db61b5437c808b095a114436e845507b6122400c8021005a3384816806f0a8e0004070809b107a094465b8d4d083e340c6a98cf71a7d35363a68cff1a7233de16780b4996f429c89746f98a8e060c0bc807f145635e424887c3191234ec69482a585de442a037c5470daa1b5c1c08cb7003e006c01080d701b20b2c037418382f605e4000805d0daa1b5c03382a50dea355c18683b706b60ee468d827f0306129c333866b0cda173c6a68d46830709fc000830d00ba1b7436d86d51b1203c437c81831afd1be66c4807f091a1be469782f721851be66c4848d00fe44646a346f580fe000436d86d50dae0e04697808910fe0c1c1638ce10596346c6bf820f043a0bf46828279006e1bd46c484a719ed1bd602e86d501e2123485c80c30b9e1c84335883509621bd489c8d72854b019c36a8547196e0a943a686f92122259c8168d809a9b03bc17891348df3019c65b82a50e9a0c34000854702f201fc36e86db0daa1be43928183811612b4228845501c20f6c0c184888e4b35e424890848df30a940338cb70a8e05e46a68725092233846bc42a580ce32dc2a3817b02ee05e403f805d0daa102424d9055211612d425390911712354407280330116114422a8457079e024c38d8719104620d437c8721001e0a940615091894e1a8434c86d5061a259c335835b0be5422e0bc854700ce32dc204849b20aa01fc36e86db0daa421404584ad08a211541ed8489011a422c186841f1711422e36d86d500fe05e42a3849b210a022c25684510dba11541ed848900ce0004070841f0306354a842c05d1aa235e4078835b1a260bdc10a827f2155415603380010daa35342538ca91a52348c0458451061a199c7fec4d701c1353603380010dba1b6c36a8d4d011612b42288ce108aa348c1ed830d0912060c0704d4d80fe1b5436b8d291aa235e4044830510fe03c41658d13041e09fc85b8d3a996f151c0bc807f00021b6c36a86d7070232dc392808910fe0c1c16382cb041e08746708d6d19ae128c67bc0e119e303f41754ce18dae022436a8307059600b4256845499af017436a8d6d1af2344c68084b101e2124417e82790cd6173c85c4cb78702151c0bb817900fe000402e86d50812126c3978c8b096a040c2538ca91a52223c045845101ca00cc070845701260bb46504c8b8a8e000436e86db0daa073c04584ad08a211541ed848901f6107c07083071a551cbe24d84090a8e01fc02e86d5191612d42538ca91a52336c447808b08a203b401984570e5e4492654c4a70d421a6436a808910fe0c1c333866b0cf217ca645c5470dba1b6c36a86d7039e022c256845108aa00b41ed8489011a107c44783070595073e20f8d78800300040e881ce987b365c28f8cb8982f32144f78d8c9713355c6a98c750a8e3ff2447cd2f18e234ac2a389ef1a51000644780008c8b0e0430785470a920ac461e8644945732d42a38cac942744bc24c8d328e23))))) (q (q (q (ReplayFast.packedGroup 6 0x107c00085810e5f12942598d8c8507006c14184358002222a0d5c4ab086206ac897428380360004037874d003600041418c89107a322421a81ab800215f4210841f035510d664484a5214d0a0e397801b0f6a0a0c21a4a2b912a35b221ac01b038601fc21a89e1800222546884435860201740618001086a022400086d50dae0b2c10788950e46208c3ab830100ba34e413e825a85070c040e1807f00ba030c00089e11a1600dc06f857d0842107c68c85971a2d00de044871f10661c3402e86d50dae0b2c10e8cf5006e0a0c03949e18112017400086d50dae174c20f858101be12941658d3f041e322a3dac0010f6a20f644a8d268f6b000420f90f71a551cbe00d806f0e5d1d3644a8cd88e5f000439788951aed1cbe0008421083e364c6c684a50b2e15f237bc66b0bc634c237ac27d0e6d1a463228d6d1a4e12346548d6e8c8b102424a848f1a5232a46bc457985e60bf4685443b8db61b5418386670cd617840bd868485ff017436a86d71a22349c69c8089060e0b2c13e820f04b901be000806e835734ac2cb8d2c80df12cc2c0401b80de006c0bac6d5205a35cc20d841f1ace3fc46c4401b80de006c0778d468037006c0378d971afe126403f817300ba05d46ab81791a5e0bec30781ab1a360d6c87c911d145506ae00d806f1b2e05e4697807f02e61b5436b8d47000e09f48968c6d143505e6000805d0daa1b5c044887f060a42bc68d82cb076e0b3417f820f043a0ee4682827904b61d4c419876f063a351a0bac01b00de365c24c807f00ba070c18080c30e4220d43b08175191219146974175803601bc6cb849900fe070c02e830101861c8441a87611a3605d4697860f07020854158417580de346c00d8d97093201fc0e1805d0602351c13e81750cda19bc6c481790196037c26f845703550cb63068a7e835712640618721106a1e9c31e8643087e003485c41799a8e09f4044800100ba1b5436b82cb02f6083c25190b90ba635ca0bac0890602030c39188230eae1b5436b86f3059a0b24107825a80df006c037817502f206ac19680e501e200145c4432d82ea006c0378179035633a417d808b2052071403f805d0daa030c38f88330e2e001469a874d083e354c1968b8885db0b4417641ab838a01fc0d586e720520be402e80c30e3e20cc38b86d5205a35dc6a5841f01161b5460b8d8d065b0b4425082ed8d2210e20bcc06f18f2006c037817502f20cb4674808b0daa037c22a83db05da40b481481c500fe10ec66b85d321290cb604586d501be11541ed902d0e5d06ae07280f10dce305a0bcc06f18f205d400d817919d20bec36a806f205a40a40e2807f00ba030c391882308761d5c17d808b00021b542b3841f065a3fc425081ab08a2115401080e1107a13543248643182110ee6748d110dee34e2196c2fb00ba43fc68b4179803601bc0ba81c500fe0e0437381788357128437a417982f203940788c1682f3347c10a82f90daa40b4045902900ba030c39088350ec20aac6a5857905a20f6c642847108a505d600d817502f232240028d2282f305d4037808b0daa06ac0bc80df060a1154196874c82f306ac00d817519d201bc21d817909970bd417f8d0a82f31b5404586d7059600b4229845708aa128416382cd0d3240b435085f72052071403f805d0db6030c38f88330e2e1ed421c817901461a042b38cf113c2132c68b85d31add33c636a863d0c8644a40bb89de99d302dc6ad41ab8daa01bc816801b2052071403f805d1a66342417f81ab0876441c44741ab80de022c36a80df08aa0f6c0d5488f8eae0bfc13f90fa82eb05d406f888e98f303bc0788cb713de34fa447c01b0daa01bc816808b08aa0f6c397c6e70af343cc6bb417580de006c21d817519123f5221dc08b00021b5436b80e301de0394078888f0596007c07084a11a7d05d600d839f212e01bc81481c500fe0174061871f10661c5c3738174887300cc04a417998fa107c63c4175811601fc36a86d71a660b1c16582cd005a08742298d0708ae15e401b8095190901be2a3801b2052071403f8d8300de05d469481791aa20c24671872e82f3151c00d843a82eb01bc00d8547087101be00d85471b0601bc69482fb2052071403f805d02ea338c06141758036151c6c1806f1a520bec0e2805d0e46208c3998757087605e46a8406f8036151c6c19029038a01fc671806f02e9338e0778d3a8e5f344c69d86f784fa44b221ccd83060a1b9c6a8417580ba1b5436b808910fe0b2c689801f005a083c10e82ff1a0209e485c85cf081e05d20bcc43902f2344a21cc05d04fe42c2037c0d30036151c6c19029038a01fc02e86d50dae21fc1658d13043a0bfc68080c304f200dc850401b8daa01bc00d808b205a12b48604231811612b436a84550042060e3978666803701bc00d807f00ba35fc0c18ce305da0c2c18683071a8e346c6ab8d2f01de085413e81c3046210e437b4231894e017436a90b90b9e08c43314ce38306129c03786d50cce08c633c8d94830701bc6bf807f00ba3624078848d03060bb4185830d060e351c68d8d571a5e09f40e190c2830701bc6c48183046115be13e8323204e42c2118c6d50cd601bc20f8d730bc236520c1c06f1b1212c420f8d7282f30d6c1188a2a80df05e4037830706160bb406f80d10a8e071403f86d5030640b422889ef08d2) (ReplayFast.packedGroup 6 0x9e412d42a58daa40b469d801b00fe183c22084bd17fd044e25a86db02221a0420f801b0002044c1d382a5191210f417f86e719fd0bfe08882a519121c4403f805d0036107c25a86db0d02044c21e81c301861c8441a87a70ec21cec0b986d705fd0a961d380011a02044484b8113096a1b6c340841f003601fc02e86d50dae0a946748d0d087a19bc5fd827d0112173c37990b9059a0caa152c111212e01fc02e80c30e3e20cc3b78113096a1b6c340841f00361b5c152866f0dce2ce41d0832304fa278468d42a58222006c20f84b50db61a0408982a500d60e9c212840d1ad50e9e08984b50db60444340841f00360f446448711087a070c1d3443d8daa33a46a78d230cde40b469b43a780fe01740618721106a1e9c3b0873b191212d436d81110d02107c00d81730dae10f425783a6887b1b5c6bb8d270cde0e0459c43d1822612d436d81110d02107c00d82a5095e33c436a801b083e044425a86db0d02044c152902d212e037c069807f00ba1b5c1e88ce91a1a3544337827d17fe1bcc30782cd058e348a1e8c01b083e044425a86db0d020a9425780df01a61b5436b83d10596083c611807f00ba1be21e8c07f00ba030c39088350f4e1d8439d84b50db60444340841f003605cc36b83a799ea1b9c17fc7991a6632f41e88b39097a10f2152c6a10d3235dc2fb8bfa8227044420f8d351a72352c08983d5074d044e25783a68223107c25a807f02e6044408982ff191210d41ad84b3096243e465582a51a4d0bfe089800105fe2e2489e82f10876344217fc07f00ba12cc2588d111ae609f417881c52232030c85e8d268227000469c84b108760a0c5c48d131a41044620f84b5003601fc02e86d50dae04440898c89086a42fc25984ad096233c461c8d6d1a9e349c06183810e422cdc41a8611185d044e20f81110002044c680841f0222044c00d807f0002017436a82ff1a9e3434816843b04fa0bc46a88d230186085439082af106a19ac331873b0f4e0344065866d0de60b3416882cf18ea33ec02780a9014a115c0ca84410546060217fc4b5083e044431c801b00fe017436d86d50dae0bcc0618721106a1cec3b0881b0d0a0bfc1c08b37030a109400482ab059e349459a85b70baa1fc442387e50b922cca692c5e1055e344217fc4b50db6206c342807f00ba107c08882f301861c8c411875702260bfc693806b0bc2109420783d91a490bfe00086d5060e10ec33585cf05fd206e03f805d083e044417980c30e4220d43d3873b0226006c36a86d70cc6206c1c081851672002c00484bd055e10f46c5481b883e044408986d50cc6173c333830700fe0174061872310461d5c17f85e11a61044e03f805d0daa1b5c06980df096612c46788d111a9e0bf413e80c30e46208c3ab81130b9e199433686f3059a0b1c8588d268227344402e80af05fd044631c801b00fe000402e86d50dae34d469c8c35038640b4258843b1a760a0c6908c8f1a1615e410a8b37055e030c3088b350e4220d42ea873b0fe6061441d81130222206a5fdc66f17f5350e69a83a71a9510d636d86d5086934de6a8860f17fd34b631e8b389a3f351c28f8ca697f71b545ff864917f5292633782871491132e84b84cb04ad346606f80d30daa1b5c16582c7041e0b348644d1385ee342a648cca71a86056464847b58f6a343c6898d190dce33d268ccd530946353a689cd0f1b1a128c6bb4d0f894e12c46b74d058966129c6c44d018b0233c267fc58119eb1b5436b8d731a5e365c8168381229a35fa0bac01b00fe365c697817507a635fa2ccc59903dd0f4e1e98442985f1cec617818499e3070c0e28d5682f305e46974cd785ee42c248fc6d50112450448f4c8b912a165e24580010afa33646b78ff10b2e35742138d7098f336243738d8c98db2cdc0c28611185f044c0888a7e88a3022c2284c2b8daa124424688569847346c3738d1e982f33a418680010dae308c1db4a5d896a1b6c34086a10d321b546888d390bee09f43378a5c9713000402e86db0daa1b5c18683b70cce19ac1dc866d0d0a173c2f091471a2209f489a417d9aa6166c66f401b803600040be8580969b1b54531c08b08a9297e86780e0919b19b4321883c82fb05f400d86a10d321b6c36a84a5095e12cc67488cd1a9e1ed469c8681000a001c3378d110bee09f452eca5f0c92298a466c17d003612cc67484af094a1a8434c86db0daa107c6a98d3f0d0200140038d170bee174c13e8a5d0c7a297a41ec6d722522d323dac4a5095e35ba0bec01b02fa03b407880ef0e9b33742cd8d3e886b0c2c3da86668563022c36a84ab08aa0f6c00082b10af905f60be843500350f5600085808563108420d8d650b2e35820bec01b000205f4245858085070c2c1ea421784120f2a0e7c3bf163d05f614182f90386006c03f800100ba030c39088350e761d843d381cf042e05f45154217839e006c00082170b010abe02e85cf217209f48a34217895e12cc6bb41cf85060be403f81c300ba030c39088350f4e1d8439d801b00021d340be81cf0afa108420f8d7b0b2e35e20e7c28305f201fc0e1805d01861c8441a873b0ec21e9c3a6817d003612940e7417d87020be40e1807f0daa1b5c2a483d10c1e10fc15888cd055e115c00482130432085c166817d032a023c53f8c2b185e013c05647b58cd6178c342474d8036)) (q (ReplayFast.packedGroup 6 0x1b9c0d5411189160024020805d02220204061872310461ccc0ba860f029e32b20bac05d029e32e2088c48b01be034c02e801b0106030c88690ee80e3071c65c8cad00df183c6524037801233543738cd0801b021c006401b8012000436a86d7199634a4006d0f50325002e0e381cb196a00c4668400980021b5400d800901c603bc078800b196e34fc04289ef19c6003405b8007054234e425182ff1a42183c0388a46801b0c342538a5e8017002407880ef01da002c3a68d428017000400584a7001203c4077800d1a6a0e0436b801b01c632dc04288c501c20c2c154400b801203c40778d3e8013006c000800909160304037800b016e0014003817902f612746c882ff142609f40ba400b80de002424581110036000403686d50dae18e418683b70cd6199c1dc866d001600dc4b38231038a01a413583cd0206166c07080bf220a21b20e2c39f0182305c05f8185211a346a0c2c05d0add02fe69d84971a8d00de088800900de002c36a848b061a199c33580bf003601fc36d86d71a7e10d43428d170bf609f464f8a150546291a005c30d0c720e7c2458001001a00dc00582311a52125c60b8d2e80df002400d86d50dae01bc0c2902902f205ec0e28381166e192c6cb859b079633cc12bc3bf1631071600481852052044436a877119d2355c816849d0b2d06160378009091600040c282a900d20a0c1858231038a353c24a8d50838b1b542458667000208c400d86d707020c7c59b88c70866038426b8b24837316046ab41858012044400086d5030a35bc8168d79092e262a0c2c0090222125424d8d7905623622037c009022200040379029030a127424c8c8b03571b5442b41858d4a1a64699808910fe0d8a0bdc0092052044436a8d8d1b12127424c8597205a35e20bccc671a9501be0048001006e05e4897849700de34ba0bcc49b0c8a06ac69740378916338421d8690801b34fc690830702f5002600d82570012003405b8005000e132c01b828702eb017403686a10d321b5436b8a15148e1924151860f0c7a29142d0902d0bed00de004800d000a132c00380b704ae044400d807f02e6000402e86a10d321b54005803705fe342413e8a470c9229142fb8409225e255c87e856a806f044412b80090016003400284cb016e01fc02e84a5006e030c0e28178806f000400486d701be0edc1dc811104ae002c251800d000a132c05b8723104605d401b818180ba09f468c4175911e3422005cd2b060a002a006c00904ae044400d800100da1b5436b830d076e00340ba84a712ce19ac0c0806904d60f34882886d020603820c0c009022200340ba89671a3905d668b835b086a32c4687851f1a09003612b800d05de000400486d7061a0edc1dc811100fe017436a827d21621d6c3a987d910661c9c3b780c3064607143368d050ccd00360008009061a095c088800b094e259c17f8d308017000436b83b70772017436a8d2b011221fc85782cb1a2e0b34107827d05e24322004c2570222006c03f800100ba1b540dc82a9191242fc0618721106a1cec3b087a707aa10340ba80091aa633a46a7902d1aa2247c30784430882002c006845702fe0ab40ca82cd05a231d407e80aa80131ed485f81b900fe1b5436b8381166e231c0c28181087a0024085819505560b3416882cf18620f44373860f145633d20bac40d07aa04440dc807f00ba095c1548c89217e030c39088350f4e1c7c419871700361b540ba8d5319d20f4c6a8808b13de12841768c7482eb10341ea8111037201fc02e82570552322485f80c30e4220d43d387610e76006c00086d70702231c0c2818100160024085819505560b3416882cf087a17241e886e70b0205d21e8cc9b190a341c02983d08b931b5c00d8381118e01fc06684a5094205d42e886e7014a326c0298d06887b1b5c36a8b370db61a046968d8c881b0f5408881b900fe017412b82a9191242fc061871f10661dbc00d8d331a4642fc36a83c707760a1c67e8b7087ab04440dc807f00ba095c1548c89217e030c39088350ec21cec36a830b07aa10346a984a70cd6178c6ac440d861601a4088801b00fe000436a86d70702231c0c281810012042c0ca82ab059a0b44167840d094e19ac07085e301fa320a206cc9718fa340c21a8053019a02921eac30b19121b5469584a70ded0f4607e80a4874f0b2416686f2806f037c01b432b8cf23562152c05d0e4906e60e181b902fa33c212bc1110036000436a8d3f04ae0a946a58005000e342c1508d390226128c17f8d210c1e09fc52342ff860a05ea150c0051a16001c6a586a10d321b6c36a86d70812174c2fb8bf9166a291413c82a1053a183c1518d3b154227bc17342a19a420c1415042a584ae044469f89671a91095e12b81111a7e350c25283d484af044469f86d5094e095c18586670cf2352212bc1111a7e129c69a81c3186a006c03f800100ba1b5436b857901861c8441a873b04ae34e4089843b1a42323c63642579a6a070c0888d3f003601fc2048ca9191e0614210810b021a3242088c111091e124c2468c2b00de1e62089c6d518a5044625a801b0db604443408113000a095c0038a49083e0444089800504ae001c52e84cb096a1b6c340807f0002017468582a50186071444a8d46854b017436a86d70e421c8c41a88230f4e1d5c1528d2101120c1416582a1041e) (q (ReplayFast.packedGroup 6 0x16245f540079b2e1b742d380071b19002e2f58516800f1b5c1c086e71662162467940018036001c005800100e1006e005800700021b5c18483b7191200dc1e690e714d2006c05a8571062e079200dc007001600140008037010e0c2403490d30dae0edc1e681ff01c212cc1ad801b194e07246a340378016001c1ad8c890036084487c811302f500262598434800f01bc01b808b003602cc05e800b0012000436a86d7197e330c0038cc1060a0edc16583b9005a060422a40078012330c65f827d0daa00dc8168cc90862002c02086a10d3201b405b80070bee246c50c89f914d227bc55b406d803602cc05e800b00021b5436b830d095a0edc33383b90cda061201bc06f003602cc05e800b0012000402e86d50dae32fc661827d006e0224857830505960b341db820f21ad00de004801b016602f400580010daa1b5c0bd8cc1061a0edc1dc81850cda0714333401b8016000400d803700da01c6057800480db01bc00d86d5205a002c004805d0d421a6465f8cc9198609f41788071016e001c2fb849d0ba63fe443d91188037006c01bc2b1017d006e005803700021b5c18483b71912006c03690eb21a501b60048cc105de330a00dc00b006e000436b8309076e01a402e8111010e434c0c98107079a07fc070848b00da030c0408083003501b602e871f0e4620cc411870d0e66053c005835b001201740368a8d194e440c8724111801600dc1ad8c890012332c0bd8c41193a330c885848b092a0a0c66440378d4a1a6401b8111017f03bc0048cc2806f1a9434c8037017e04460188366817f002465f82f1198500de01b806f80621f0a01bc00b073e00246618ccb197e00dc24b8499091a334460b8ccc806f09f40048ccb0106002c02e80c322321c8c1618cc08017002400086d50dae002c66280870062064c01580371aa240b422a80bf1a9d00de004800b1136331436b80870002064c08382b10082020c01b8d0d1912348c150860f19d201bc08881c90376355c66f81138966166c21a411180ba0444061406f891612541418d4e806f020c004800b1136331436b80870002064c08b8c9321a6065415889fd1a6a3f9c38788350e3200dc0e481bb1aae337c0be90e718ea11640494037801634d40048cc50dae021c0008193022e324c1588fe70e1a20cc38f82f101060174061848b092e06e2005c00100de002c05786d5205a022c218800900021b5c01b87991992064c0158455095605d205fc4a10956107c658851f1b1102be03486d5095a0c2c0c18434801701bc0048001015e222c00540af8af21b54037902d08620024057811319923444077803107a502be0378071006f1b5404580010dae00dc0c9802b08aa107c25084ab18f100de0388009006e31dc5a64037895600da038c6d5205a002400084ad169a00ac1ed8a97198e106c664406f8012010405780bf191205ec0188071015e02fc644817b0dae021c0008193020e0ac401883d700ba01bc6568d2901020444061848b205216046bf411180ba1ce2037c0af017e32240bd86d7010e00040c9810700560ac401883d700de017404181110186122c24b84992159044600480411912017439188230e66044430790ee822301a46bb8d9d0bce104205fc0af212e01bc17f8009000233540bd8cc31996332465f8083093202fc44a800a817f09f407780890012010402e86d50dae030c39188230eae15ac12d863b041e0e9a037c0af017e3224037800102221602037c17b00620024020823100de05e43078c3c82f3147c697406f80de32e205fc009017e002c1768111883e05e205fc0af212e02fc36b80870002064c083802900620ac40888581015e425c05f808700620ac436b8001032600a40838111055a02bc84b80bf00620a94158840919b206ac68f42a5810608c6656851f1afd06ae13e805d0356174c2b541118daa1b5c06f82cb022102fe20486990d4217dc66c80090db633546658cbf0ba602fc0de800b1976166c34083a5107902fe2e980830012330c13e80ef00ba15aa057c00900021b5c11882ab015e01a421a830b0506332404390d30326038408b83d0815f08c417682310002160411882ab054a021c00086d70326007401580af1a22426c20740af84620aac15280870062000486982b10dae064c00e811707aa0c1c0158579017e09f418f82af081e02bc39b8cac855f1cdc65540af842a020402e85cf055e02bc24b875b196a1f6438a40bf9a7634e404180bf08290f562bc80010db61b54335866701c20f4434285e1228e344417683d38dea32aa1e8c6dd07a10c7e39b8ca4817f348405f8215055d0a962bc80090002332c65f858100120004664843b1982020c66180ef0016334450e82a4855708c400086dd0dae0aac04390d30326007408b831f086a0c2c07083d1820603f40da431f85560bfe0188a0e85db0024000858100150ac600080ed01de415c65b42ad9abe328a155c23100121b5466582ab061619ac2f18cd2855700246618001055615f42108c2d199d0aae0048cbf04fa0aac1838cc1042a125404182f301de017400590aa8557102400486a10d321b5433586670be619e455b42318e5608c2150d0ed217e3482118c009038b129c2588730835700c461e417b801218fa0bcc0df01a6002402080010daa1b5c252872f095633346bc81930c1e00a41658d2a82eb) (ReplayFast.packedGroup 6 0x1f52286c7e30f95142e3f187be8a131f8c3d844cb8fc61e9224dc7e30e89125e40a87fe891b20543fb4459902a1eba22ac8150f45114e40a87ea87af211c1eb444f908e1fe2226c8470fe1110e3ec880a88831f643c5443d90121e2221dc8090e9d10ce41a8750882b210c36c441390821b62208c83f0db1103e410868c881b207c34643d790321a32007c6ff001d0f56378800e87a7018466b43d1821a017c87443a7811240ea1d2c08920790e7635c900c873301ac7f7439782023fda1cac08b089902b604280ac8153021405443518d7a0d421c1c08b089d0dfe045845286a71b54311427180d209c2165c08905950b0604482c0858b022416242c781120b1a1a7c0891fc50b2604482c8865b1b5c1cb432b8d76142a192c6d50c4d029e04280a6814b021405240ab810a02aa18fc6bb0a210c5e35d850c85ff1aec28442f98d76143a176c6d50c490b0e36a862885631b5431042af8d7a0d3a156c6bd06a50aae35c86cc85531ae436842a58dae0e72150c6d707310a0e36b839484b7021c7e8418d810e06320c5c08703150646043819084af01ac208423180d6104a108c6bf0d9507fe35e902083cb0f8480b40018002318a0eec00118bd073e0008c5c838b00046274181800231320bec001189105d60008c3e829f000462841118b7e00ba061c62d0dc902fe40a876a816703bc7f340af8c6a11fa03cc06b082901b60e98580807b09f488840378212053a003c72b000d006e08488908017019403c4007855232240038ccb0016071466484950036000401b8c44803732246208cc5197606f40e28cc900c6330417c8cc301e6030c38f88330e920efc0008c450d4a1a641b281ef02be14bc667400994da2a941b78a86800f00240038001006e3142004c0070d4a1a6400d803d0702001c1548c8900021b5c627806d078e00241dd8b18801300046469007001101b60008c4f18aa1b6c631806d0b361a040c0403d800e0aa464480010d4a1a6400d8c4c806f1a9434c801b82b60d92003c2a9191201a400086db0daa001c6288d511a6a348c00d8ce90c1e00dc080803d00f2011c0248045224e0b940f28c65131900f60008c51051e356201bc0071aa20aa46448d23003633a43078cdf1a6a0f2c36d86d50d02354c33783c11719006e36a830b0036129c19586668037337c64481c51a9e348c61b86dd0dae354c21a84b30b4e355c2a3858900362cc4308838318dd001e1e582a9191201a400086db0daa1b5c0038c551a76339469480bf077e0e0402280f9163e044401b8d830c7a19245908b1d022619fa01bc045191201a436d86d5061612cc21a8667039e3fcc14582e4800f0f2c1548c8900d21a9434c86db015e02cc0038101006e0e040ba803d094601e4147828b0cfe0b9426f817d03ba44aa0bec6dd0db6121c135857a807b0aa464482a1079602bc0598007006e0e040ba8cd9007a040436d817d05160b9489586990d4a077686c836482fb02bc1c0817502f905e60a88122807b0e040e18c8918821a8434c817d04e60a3c14585ed03ba00f40bc417d8202443a0bcc6db05ce1b5c6a58cf303ca29e2037c21b04a100de08083cb191201a46908d3319b60efc01b804500f20a3c698403799b630cc36e86d50dae06c40bc8c70800f02cc15483cb015e070c64482a10db6001c01b838102ea05f4147828b05ca01bc11881ff01f20842118c48d09323632108c6dd0db60214054912b08fe06bc1ec813f080907fe1548c89079602cc01b83810dba1b6c36a86d7090a07fc46188cb086e23020ffc2a919120f2c057817d05160a3c13980b3006e0e040e182a1188209ac0ff406f8db60b9434c827318821a8466c85ed03ba07fc07c912b0dba06bc0b2806e83ff367401ec8cd007905f615483cb015e32240598037070205d4003806900f201c606480cd0b0100de36d86810daa1b5c6908d331866336c69583bf0cde2e345b980371641001e03880070702351c67783bf02f902ce15483cb015e322403486d5061602cc25386670cd619e4698838102ea09ac7f9403d807a07fc66e80e918d507fe07980e718e5077636b8063117e445c69c41cf8202021405484d30aed00f6061871f10661c5c0e78cdd19f231cc0cc803d05a602420e7c1e50de505d636e86db0daa1b5c0238045224e012c6328487134a26a421b89a281670aa418583cb015e322403486db0daa10d406684b3016601140ba86650d0a0a3c03c417580d209ac03c40af9912000436a8c4f015e05d418584b3086a199c33c8c608393000463041c589620a0a0dcc1dd112906ae0448fe483270c1c33541838a9229fa0c0c0010daa1b5c6268c590702183c192406d800201b20bec6d50dae2c6458f85470c1e365a0bdc0890db61b5436b873f058d05e60cc89ad134200dc4d9417580021b5436b8c63189a311c3078381039d044e2fd807882231b5c58c856d1afd02fe6948d3b0db61b5c63d40b38dba1b6c36b82e7036202cc1c080bf0222151c67787771901044636b8b1914f60efc1688c6a817f1b5c66e8c731a8e06642a389a4816734846388cdb1a5e06641df8547135902be00086d7189a313c6238c8d0702095a038c6dd0b4e348466d8d2f1a560efc2a3858916d5001e2a386e7000d01be2d5857680db1b9c62f40419942025201bc37f0a920cb200dcd5719be1b7436a85a71aa6)))) (q (q (ReplayFast.packedGroup 6 0x6d24acc39f0f9d25063219038926315a4836491b8b5e171a48cc4e70a5213e2482c5af0c86171c2eb88f9889a1f923fcc4e70ff1233627385290ad2418427c48b3909216bc3f385c6912f14a4445c56910b730ec2c787ff8a22213a3fcc529187613e43dd884a827b04f415747f78aba1fe23ecc145055d1f5634f82ae8f7f155437247b58aaa0bfa3d6c1170315118e31e86ea80f71eb403d85110a1a142c46589630a4e1ed4498854108c624123dac8cb0a86258a231c56909ce40d4231858c8afb15f43ee47ad92821acc20944638a4e105c2904407892e210a0d1c62b0dc9020e1f0807880f701fc041807d080e24c403d87f7120a156c47c8463123101ee03d88cb12c6068c3ec8918880f101c3da8896880f25043d688cb12c61ae4041807d0faa1b9431a86330c5e23e44ae895907e6101a3dac7ad00f6250435987b5120a1ece1fa87b28f6b01f404082ff0d561ffc3e980bf0f6a1efc16c47d580f61a8c3ea82ff07ea24123d6c5550fee24120d1c90505fe1a7482c407b83461eb44828941119a141c03d88970c6a0fb446589630d721b943eac6d512b216c43ea88558b8a166c3fe47d980fe020c48d87b080f723340d1807b0f5a24123d9c9a120691eb61f6852b119a04943b2c6b5134213fa03dc05507da049442a807b0a0e0fec4a087ad116604e401783330f6a1d943d9844f0daa222a3dac07d01020b64117902a8f67232c4b186b90eca113c3ec47ad80fa020411c82d90ed21df42cd834908c31a2421f4407897a11820d1c8cd11f2101c28383ed1196258c35c808300fa11943d687b3089e145c2a389410faa256436a87b5024a01fc03e808103460b6442d8239029222ca203d03311990ffe1ff8019080d247e261884188221c1c33b446188c221043ea48039006151c7e348cd919a241403f8083123e259a4d0c50b0825255e1fa85c4923f2334482891b9236255c3e847f7923e24c43fb85570fa223e44c6c7bb13170fc481a491f80fe020c48f89678f6224624abc7bb2069247e48c87d10f7614d427484f712370fd44a048cd80fe020c03e8919119a156c2aa88f91262118e25d883d0fa6116423148cd86561a74465905912c5232e2999078918f159c2c748c586620e6a461c7b90fce171434384f68aa715b42a948c189ce1ee427b438987420e2245fc6d50dc9202e051880a91370cc41574617a0e6113c30b48918822223e24b86188fb31f64372488b8faa256243fc6bd0dc921ee15d839a90db149c2d1485789f2142c423c82f1f89210e31e86169083113c3d6483f8f7215a43ee858c907b159c2a747ff80fe020c27287fe90771ec441ac4e910671f44415c7bb09f1208e29b8fc490430c141db481f8a2e105240ec2450eb1206e0a382f8903312d42c648158a6e13e427b812507da202e0da848903c612d42ca48098d1e1b923ffc5511231080610081f301c11fe609f832a8fef01fc041855512321ec44824741992a1d023fac2bb06a51fc68398329192a0e2a3f5d0771f891fa615d82828fc70ca41c547e1843a0b123ecc62d12b225043eac08301021f1a3e5c8290ff91f1e2d886188f7f08e445947b5912e18bc37247b189d2154239bc55f2082038404281b0812307a439b80908f5f014405347a788a2298c1ed90048f4b03c407280ef1c3d1e8e17a83011c351e7e01d805f01ce1e6401b879da1aa1c5a3ccc19d01211e5e2dc82b08f1703a422d803f00811e262ac81b48f0f1e1c7ae84271ea91e1e20d84211eb11e0602280a68eef075408e818a8ee318d4243476f81221cdc0f5409581d600fc22e809482231704088476d8ab641fa3b5c55d0dc90f961f283e30d591d9e23b86e48ec7155c23f44018c9610023b0c1d1076d1d6e25880788eb30cbc8154757892215c23a9c06703b603823a8c62d06491d3e2ad86e48e9b0cdc1cd4747875a0382397c1df0e5d1d162dc83248e87195c070473f894608c239dc03500b91ce60f580930e6f1d543a547358092002a399c64b08091cc64f583848e5f0c34809472d895e08c2395c62b06491bce37983d28e4f0ca41c2472588ba024a391c55b06551c8625184dc8e3f19ec3724719805a100a388d01904a11c3e35c86e48e1b0c3433446ff864a170412a46f98ec6024237bd01904a91bd62b784148de71d64378c43d06e91b661e9909907a1103e286840e8da343541e846cd81f2002a365c3d908051a4607e847901511a3631782e68c970f7c1ee86ac85c30b8437242a780ba0a9c1e8464591261ba231fc5110b190da6284841286c30d8434f83688c5301f488f404180fa0102313c0552015061617881848c4b05047fd462385e6420a310c6d7206117ae2998fc8806f06ec01b411380ca044a2e5c1bb0e6910e603e843880e710a4812405d80ba01ca21fc6b30b95025603e809482ff01fc0bf409180fa024212fc083087d0186030825e84c70184131425d80c20972130c06104c1024e03e809286931adc1a444fb8d6a13ea27fc6b509fd13f635a84fc89f31ad427c44f78d6a13da2e6c6b30b99171635985c48b8f1acc2e345d1905620722e4c82b0fe9168641587c68b3720ac3f4459790761d9a2bec83b0e8515ee41187868af3208c396457190662c6a1eac83307a915be3cf879c8ad71e7c3cb45498f3e1e022a3c79f0ed9145e3cf87468a231f8c3f0450f8fc6) (q (ReplayFast.packedGroup 6 0x14b46194ca987f2286258cc52d09ce14924adcca916323b0246ac555065521ce20f895a80e721cc6f880731be921ce46a887299c704a43fc4ce197be0fe45dc478181f21e0266fc21d04a13376356864b19b716f40174aaf955e1ba266cc3d907310e9e11183a68243048453e498981da01724bbc62d0b7e1124158497592ea25dc4c18237131125de1198235133125d64ba897d047225da456c5591159335e01a80ef00b91996045806706be0d6411286ad07d200ba331c66301be199266ac2bb05c9334e02880a499a314b429888fa999f157c0da4ccd8ab60be20d4c1a9014d332e3dc8cc98fba165239cc03b0e71330e8338594996f1674372409181ce0242658c40b116132a60ce81971c0d256e7c284251f3d25260ce80e701251cf601d819b025d15e62bc873c921b18d40524739833a1ce2476cdb31b6e105c6da44cb8c861752215c4cb085523ae7c284271f49238e20d84211f212356210841f1f6922de6f484191bc122b631986e4914b06ec0f7488599ee060243ccee3083e3b92439cf9f08523e92265c4cb105d17d642e81e711e517c62fa869b0be121a631a80a309111f2611c85cc81e341ac2a08cb101e217f4364852700d2019c1b38879064e1adc3e488fb125224bc27388728f9341ac2a087c9196203c42ff85fd0a4e130c486894912b6332466183f50b5e1fb41a3843e81e341ac65880f10f9201ac0108011003e1504434888511ba23542618cb911da17e420288e304a632dc47583f508163c32442c36d10f341ac2a08cb10d92149c3e4806900ce32e41b388ab114a0c9c26186b509ce22dc2fc88ad116221ce2d7840e90d332c483585270f9221bc434888510e621e41fa84e7195241b2664c06700ca142c65ec5111232163c09281e302d103c6835854101e132c63e48cb1197903c6078906b198f058c1e64cc58b5e1712660c4e720d903c607887c9004200442028cc0998724dc4ad84e720da411c48c40f187721f2466180f10f9201ac034841f084a32fc78f40f1806a03c4362827f00ba1c4c21e83789987330c06c80d500ca0084008857f080a377a661c7c901b203540358065082e15fc6f34cc180d6330420f84251cc5330603580651b4a105c6d148858bfa17e44424cbf804200442024cbd80d601947d4841f1bf1221626188849977139c27b4cb98d82329a65bc8a3046e238a65ac06b00ce01946f98daf0a32379a3e4c7c920d532c606c80d50afd32b606c80c709c218c426e493f9f52174c7e047c9927e036406a806b00d215fc3e4840b1e491f26655893f01aa03642bf8cad0bfe173c29385410f9132b62e780d901ae031c035806909c219a47948f9d0ba63eea49fccab0d92036406a80c700d6019401080110a8215fc49f84e11bde3e74202841b1f1524fe0108011003e17fc2fc8879120624fc2028ca707ea094c45882371e1d18fe376863f109d32ae36082aa9953411c27b4ca780d2019c19783668f930084008840500ca1f24481893f10f20fd413d827f1b911f262058ca710d221cc27383f520da10ac22a87c8994f01ac032827b04fe372a207c40f20d93296273906d0b1a41143ed4ca38d4e1aac1164ca185960cdc1964c9fa03e01e264ec0cd019619aa64dc1bd077a43720bfc10b033605fa64bc0a51fda02a217bc0fb03520292131c2f704c530fe61f865299271af4800420b841613542d34c9183621e2408b8a7c840313541008c80991f125c3e947cd80d209c401280e0834315343e681a0991b1b5c3724c8b89da100a642c3f5190716c42e24c818ab2169a63ec3f30b8931ee0e88a129347159c4d1868718f3184c3fd86e89347159c4d18c7098ef14d463ac3f5118513d634384f5087d31ce2d785c508be14243f64467811e104422c846690ab18f42d888550c2531c62b3854a98df18d405182e68e8b022c044874498db166c4084c6b8b621bea633c22f07ea1732632c2ad18c705841e64c61a08a148a62fc0d301a2022c044869b0d7e311a4abc5ad12ad317625e867098b316bc3598a7e98ab1afc1554c5389761632007c441001d31462a190589873155c61c4c4f9fa61baa626c22f203931260fd81b0988f0c94161862b0cd1311631c86ea98830fd427b4c398c6230e2615c085011230aa61bc085010e30da61fc44316a1066672581991bf930f661e8233047221da61ec867046a22ba61cc08b010a134c2424c378ab2080c0d84c35886e152a619d04709f130c62a487c0985f00cc02e4c2d88221c1c3384c2b8c660b9a611c4970f25305e409841097f7104422985c497f342cc30a4b898c7229ea5b9c5b10b8d2ce62b38fea966b07ec1e44b31810a021c2ac8b2583fa06c2590c4e9163f20ac18d4b1d934213da58dc3ed20392c660cd8e0a956f0c0c1118270952f01440544a2f94760fcc5174a8d8c9229ee38188490dd508a6114822b0d5929e67e585310aca29b605c87dd0b1d297e0a082ac94bb07440704a49896208c2522c21d058128ae5158dd104fe3c72515c27b050e3712431c863104928761fa901c943316c421f4a1594260384043839a9427022418280e0941f18b41a949fd823e29f2441c057005d084e10982d3110527e62dd86c30d5927be06680cb0ccd27863378322810712a404149a58c2a0e7c14e82829347143c42789678c7a1ba24b1c3a9066e0a0a4aec55f0146) (ReplayFast.packedGroup 6 0x358e2b490689aab272c4ec856709860fd47c545cb88621b5c35c86e50aae11cc63386b70b962f344e98beb025213a418d87bb09f23446293906a8b9710c481686d70d721b942ab847318ce11bc1e383cd073e078c2e581250ff234445f048978ace41a22e5c5cb112e3442633cb0715fe2ba457a84e918e21f442cd8c6705d535061da83649a531afc2f64c99980e28745e645cb983a2f845ff8c990b95348e5318d1f87d20f9c657c337195d33ae68686b50c2d32be35c86d70d821ab264cc9e502522f8262bc1f507912b2e57089a315d5010e6b4804294f313a4638457d89d231c429b857c936713dc29084170b1926b657a8aff162613a429b8c71209e13da4c9c56703ce0fd4774462980ae10122f5ca791825010e15b8a630032010c4c982dd04a618a44d98a6307b6008436b848909ae17aa314c2dd14c6006415b8253135a18a253cc567180126ce23589b28c53022c15a8a63004218a24d9c6810d0a17ec0c949ad89ae041414886849327298c010804305d6022c15a809b0c5303841da86289077079c8344629856e0ad465045eb8dca31ec6b545df86da0dbc532458986de2d922bed04b1f8911b63148b64872316c430c87fd0227166c642404394c600ac0c681cd03aa0e441c9817307960adc36b82cd02260bac236857d0d6e1614531802b0032052c14e843104a6177c0218ce70b1212d468f85eb17ce302c4e787b109d214e4347c129106517ae29a8cae8087177c13986b70b0a298c015801902960f6c1f483e7053a10c42c4846b00861a3c38f8d290bd618a66738b608bd714d42f589ad135e159c1fa8f948bd71adc0948ce710762db2021c6ad0a8a17ac6758c7f1ac632646aa8d410086067417986288bbf17fc387846b0d0915f623682eb14c600ac0c681cd03aa05cc1e582b70dae1614531802b0032052c1ed843104a6162425a846b0e1e177c2be8bc3137e2f345f181e70ace20f429d8593209a1f6a2bec5df1a5a14d42be8c568bbf26cc5bd8b8116ca2dc409485cb8ace0fd473345898b961a12236c58514c60e4c0b983db07961b5c14e843108da177c235870f1a621624565871f14f226544cb89990ace3e541fa8992959734c42a28a79132e26644c9853507ea358a53ccce715e22bec53c8b0a8bbf0bac15b85df0d0929e60f38a788bbf00ac0c681cd03aa00640a582530b970a440b4458995962b22236c58514c60f6c1f483e708622ba457a899d15a62bfc3d880b90fba11b22c2c4d30f4d11b60f3846d0dc211ac34085df0d0911b624484b52011044e531802b031a07340ea80c90032052c1ed83cb0dae10c423684730b12169c69185a7053a1a0434286e503261ae408985e30b9615142c28d289a47006434086850dca064c35c81130bc6172c2a285851a462f32565cacb159e1ec4447c5b1111e1f4a2c4c29d0d021a142d386e50d5e1ae40c985450226178c2e585850b110f2e15a86d7011635a4531802100560f9c1f483db079635b46b786e108d61a0434283c7071a177e35685df032535be36b86e509121a5c26b8747065935b66b486d70116026c23980e10dca0eb46b5c69706590f2e1c8818d039a0f2a6b4c4cf1acf12b43404201860a08045094a5797060db452c49eb86da295a1c4cae915a61ad44f583889acb007c06b82ca8deb1bd41e14d339a6634126b0cd3f17b1357e29990889abb102c2ea4d5b8c7a2aba69cc3a11691185e6738d390c2d35662b485290742354e0f3885a9aa30fd481a4d4fa04617da665c5290252079c66589189a9b149c82c473186521cc26a5c6b50826330c28584b520f613da6a4cce7192e30826a3cce7192e2f5a6a1c5b1223534fe1b78b609a7b1adc0948b1e9a7714b47e24d398c7a2c2269bc497109a1baa68ecd1d16c934d61b78c209a6717443fe4d318d621ad45764d2f8c861baa203cce70822101c6044d2d982634ae1b78b7a9a5334946058d2786de2dda692c6b719cd348e4e98c0702520fd42958e649a43079c6614d1f86de2f6268ec36f17c5335620a84110ad6125c66a47cb8f963f1268cca3b06e22f62657c57d195d28a61b88a289a2f339c64b8b829a2b0fd450c4d138f721c2c27b86870c31067e0f3819e8afb04a40f385950afa067a111c22306060b2a688cbdb0986416a676cafb1a162bfa2c4cafb19ce2bfa2c2c5890b0a162c6764d0f8d6e1fc45964d0d95ca2ba4685c6b319cf16c44484caf86de277262bc36f13cd172e6578d1519ce34f42e58c5699ab186434485b107162b021c4c3891585162667585891b1d325e859884299233f142d887cb0c3131ce2ac8c9093c31b5c64b476f81ce1dba314c0e90c511ce6073873891d70fcc63940f781ee278201ec2f100790616077818490e712d4439473d8c5e3352085c10b0e79238e47188ea934718f44d1472581d61c923ccc03b0f31154e27585528c4703cc3114d0983b206324a4c03b129121a62af8868806f017c01b443981ca10e2090c1d902411b3602286cc84b7076412d434f86060d3a683c04f04a934162db86189a0701fc04087e29a0316dc4484cff897e163267ec53f0b4533ee10485a485b308e416c4cf987f20da61b4846499ef080c6404cf5866e0d8a679c5af18f931562fe8c5499e316c463e4cef8d5217ca672c6ab06cd098e198832c842b08541314c3380a6052a58cc4e71632))) (q (ReplayFast.packedGroup 6 0x21a42d183ed0a4e13dc20287b700aa41340d98d3b82e61ec249ac55f0dae1c3c05184311a7626f449a84691a5934ee274855f0dae1c3c2188c131a67159c63887d101721eec3ee85290b1e13e40f1812512b933562af86d70e1e26b448e8d82934f128426a89a6935b0ad414e8431135a335457b8d190e162d144078ae510aa2baa68cc6190b62210c5844af795e22bdc689c8431a1f2154227880c968b13a4051855f011610c43fe88010f76143c3d881730366049427e83ed10d2128453180211689215631e88550ce20fb425a886899ab1b5c051855f08622bd4574870f1626202c5928ca182e61ec43e888291a752e362af808b0406082c0d88c81030e432a5a2c1b102062d0e0f880e0935b0adc15a829d086226b45a18ae515c216c430c87fd1002125c2cd850f109a2d1457184d310d20fb46414b458ace20f43768173073e32825a1c55f0dae1c3c2188b4309a621a42d183ed0a4e344c4138fc507222c2a5a1c55f0dae1c3c0518431168613a444789bd15f616c430c88010a1e20aa447cb0b111e2c0a5a1c55f0dae1c3c2188af115f22bbc521c5b10a6e2e3250dc26b0be1277e36b80a30abe022c2568a6300420f6c43484d701c21b940c386970362074419649ad95ea26b457449bf81b2298a405caf510162ba240ac55f104e20bc3dc8511102926f6274855f14f21f4405c87bb0fba20524d6c6d70abe10c4387880b1353134c0fe85a690172c4c2af8aff135a14dc53c883307da02e409287dd101511a6051855f01161a046b4846909ae35bc4d3c18701c11e5657a8ce715e1154e2ab870e8083010414e843119aa154c3ca89a70d6e339c64b8bd713b6362c5a349a78d6e0a7421889a199ce325c5fa47958082335421889a70f2a26fc27486b719211e5614e84310f2a1adc59689a116891e560bb87e30f2a143c3d88d0e934f010466a829d166e1adc6bd90728aa71adc6a48223205a0a74218855319ce26a44d38b2b137a05dc3f18793092e34145e985f10bf617e468c49a78aa610c414e86b719ce26a46a48223205a13a44ef89a70652286c4eb85f10bf617e44be837113b9286e2db8d3293bf10c414e86b719ce04a46c584e91a9210c44ef8b49106620dc59e49df853a10c45a585f9168616dc3248d6d1a0926a66b28bc1138e04a44d48bf713b30dbc6bf8b6c93532ccc194829d08622d2c2ff85f914862fc42db86491a0a1ff43be85c90692175e13b85d68aa70a742188d5513522cb44df81770fc61e542878552935335546a4829d086226a44ec89e70d02134c2be89d293b310c40948d8b168a1a046b484d308d2298c59f802b0032159c1fa814b1ccd26a627486b7053a10c45a585ff0bf2286c4bf89d91352277c11b83f5065216bc402843e943713a40948a1b1b1705dc3d890510fc5286e50d8b449697352433f4a1b8bfe17e450d8b4b046e16bc1fa843f09fa362628587ec9aab3594111829d166e272c5e18bf3025235546c1cc011b030dbc5b88d7f878e0f341028d6918f535561948d550ef235ee64a8727073e0e841e38b709aab0d241178237148e17fc14a4d49895a0c1c6334cd580820a742188cd51a1933ae361836299ab1ad4839904d19d6339c66a8ac115e205dc4cc4ceb95862bd44ce81770f61319e165802d14c51bd65708c6715d11abe1b78b708d1f190c84443a386ca04760ea811d0319010e08184e0808301040218431053a0e8c2ab86d70dca1abc37a8ceb0d1e1abc64b468f853a35246a3829d0d1e04a4673852d17ea13a442b4ceb8aae0a746758be30fd6149c1b785a5041211b2675cced19d5349629684f899d730042748c91a0e64134415c56d0a951bd630b8b1319da2ba21d1c6f50d6e33ac6a386b7080e0e8c4158d250a6e268c64889c69a4b268c4e6482b8d6e04a46a48891063614dc343882a87471a3c35b81291a92339c29b83a317e933ae35b8ceb179a2f8c29887ea99d71adc6758c1319db14b43f54ceb8d6e24244c9c5370fd524266ba8c00906729e4274853710651bd637a8d2512122bec581852d1921242648489930a6e32444d18af0971b1f2c30c499393462be2484caf71612223e4478a788deb2c4c57a8aff0afa2ba2347c6b719ce276a323c1730659172e0f381a488df16bc5fd40419a4612b4250848b01ba033435c80430dae10c422b86e50aae11cc23785cb0081132629a83a3906a29e2020c29d008233ac35b8d470d1e33aa020c20d053a0b3467686b713262f845e68bc3137e2d94484856703ce3bd47808ee91c1a1324323866f007e01041d186f493270a7467686b7041a264c60389d317d626861fa812909d2268427e49938d6e264c6aa8d7516e2079c29a89e58986330a4c9c9e5171a30744c98bfe99db33b46868af51af31ad46bacfe914f1172e69184ad0942010c2e54d71864e0cb26b6c7fd0f76172427e84f908321752647cc8f14f135ae4078670831f2bfc5888ae915ea2c342b38a79031e2b2e32186e88b971b5c35c86e50aae0a742188acb0b9534965708c6795d6268c5714acb95961adc6a3868f8d6e101c35b8c971a4a2fd44ed8a7909d214d43474acb95962bec1c88ae295972b2c63389a307222bc2633c391161109d648d867304ea175a2e5ccab08621b5c35c86e50aae11cc63385cb0d7e17f46b58c0714a208dc64c4d6b8d6e0f3482c81e30a4e) (q (ReplayFast.packedGroup 6 0x32a25c6c6b519f12e1e208849716892dee2ff82aa96e31ad45b5c23918d52d2e1b78a88968b16dc3248612967f16c45fd4b378bf20aaa599c3f90b622cb635a8bfa964b1ad457bc11306352b0619b83a90659291e3618cf486d31ad453a8b0715ba0fe404783689453013c0534a258d6a33b45894a2186e228923f8c36f0fe128063248ad093bf17144decfe11f8926b632490ba9353347457449a786de28a24d0c29b0f020baa4abc36d146924761b88a20922b0dcc500490b8942359a475c59b18f9215625d88ea90870ea41e34823a0a62c3240dc36f16b120562fc8d28901714a4602480189ce2c7a254c6d7066e27e21f0c3e109520e0a3f8c36d14a51d360c6874c8faf1fac5b4454f82e6153a3e9c63921751ea61da82828f2b0004170473188da2daa37ac36d13010b8636b82e505ce35a423982e114c61a5c01586e787360a0c0eb818c8d9f028417346af8a663f1230bc5330fd5177e25084e089c7079c77c446d8ada2262203c5df171d0dae2c782b389c63f12020c3db0081063e2ad83fd103501062a082fe801b1ac43598b0a80030a7421880410abe028c367800d06d60acc53e81b103f607f4000818f102a10c437a418f853a10c45748b2d16ca2f345e18fcb0fae15ac1d087268003028c2af836b056629f40d881fd03f6063c00080a30abe0dac1598a7d0366049414e84310d6a325c35a8ce71a2e101c5a383a10ff10ace014802b0596037c531400186d6028c000846d056610c442186ae88db0dac051846d040631ca236c29d086200c435a80a30abe21542368b3e86d7036c06e8c6680631ad44c98bea8003352430b86b5053a00045a98731171d000611180a30abe1c3c34c86a5000200c41b58305029f075c1db4001836606c40b08a6903ba0004373814e8e630e8439846178146157c30b8203036231cc0eb8c568c2f3524111902d053a10c435a80a30c2e1ad43ca87a90f8f242460947a98d7e40fc2fb479589d21ad43d4879512111ea659f8c07181a0ca42d78a7e8f2b157c387869909d2028c6a6891d03c6352a30bc55f166e11b63f8817318910e265c8836d14cd063e14e8431031e0e2457b8d19014611b21c4c0a30abe2bd430b8d3f0711185e2af82030b4a149c48e446d968a036c159c1fd18e5063e35a8d49044640b414e84310c2e2bd44058aff160e063c53c86bf0fa217dc2cd8956801b1b3c020829d08621ea4006879508da1adc14e8431056634cc5f14795853a10c4686417b86e6280a006c0410d9e20043d4800d02f61e5435a80a3053a10c448a89bd19ce35523cac431053a200400686b502f6157c3d4879519ce0acc4ef8c0a8567028c2af82b28f2b0a74218879519ce352414e8431126a2ccc38783a1169633a42fc864917e11e5614e8ce716d905ee0518801001a0a74218817b0f2a26f41c88afa8f2b1ad414e84310f2905ee400800d0d6a1ea414e843110461f1c1c888010abe2b045858afb07421c3c2b38d57060a05ea3e3c29d159a29e43e98acf092e1f1a411c29d0f2920062af89a8801b00343d480a308622004411884386de26f45bd4823937e3602400c7a90abe208c40080a30f52208c2af829d0862210c159c70f169617fc0bd80df0566298c625801904a505ee051817a90872d4c60983a114f2414439348019a92088c8168b8f16f61c3c2b38b4b1b2e20042fc8b86904730045b88b4b0bfe0db4523400d8f52028c2af843115862b4c1d088231016161459280df01ba0032414c02914f9208e57a8d490446157c816870f169633a42fc8b0d0ada20066b985d31a351ea605187a916691b3e020829d086226b448586cf1002205635b8d469003200440a86cf135a0ad414e843113422d14421843106de269a400c8150d9e0ad405189bf053a10c45c68823053a20a440089a31086343c5e44801853a2f5c5e787c71002290e2878fca90532f146898bc09047028c4df8b8d014610c44118b450f8e210c41448558a6e07ec48e4829937a3022411ca4310861ff43858829101e21544118be694872fd45218bec902b1b3c4d686b7053a10c440a8d46934f1f1c5c149a18d6e268249ac6b71269205636782b5053a205248ec4e90146157c4ae81b1024a05cc27c904f0f61205636b855f0e1e10c440a8b450c3216c44218c20902b1b5c2af870f08622fdc6898c028d9f26b464886cf0b1226b464886cf056a028c2af89bf011610c440a89bd1a5607f40d889a71901205664889ad0d5e1b3e15a80a3137e2e3440a8be117861b3c5e64815923a20524dfc021137d2476051855f086207ec65081b0902b028c48e8bf3171a2fac29b8fc5104e20543f386870b8e08bc1754c91935a1b5c2af8cd519221c3c5f14d3f82e62c92648c4e90d6e10c46484cd58abe1c3c60049d989fe13dc1a384f4921701044d682b5053a10c4485846913b233546b28d3f0d6e0a746734d6588d2028c2188b45137a1f1c6aac36f0abe26a45bb4cd58abe1b5c38786b708623354699cce717b1335636b8431168a1f1c2af870f0862277c4d48c0a93bf13a469949d9853a335448ac6b7053a10c4673891513b111a64ef84691ad200845314cd58abe1b5c38786b7086224d66738bf69217010415a89df0abe1b5c38789ad053a10c466a893517c6242c234846d8d6e0dbc236493593be028c2af843109d224d42c284d3088a) (ReplayFast.packedGroup 6 0x10c4572889919ce104c1cf829d066e143c2a782a485a718cc22c423b968a1fec544411389ce0fd44c940eb8ab206341cd4031822618cc318845106fe037c01682c509421b8c01885a701ba00ac0fe874c8063044c319863108a20dfc1f484ad205a10c4018881501d6193411d82d307f20ba4555885515690ba611c901c85a71ad45d68d75174508ee35a8bf31aea301a075c1130c620dfc1f48451095a40b401888150c66037c01682c507b600ac25080dd08620ba411d837d0e9a065416980eb07221ad46ba8baa85a71ad443680eb85a603aa11dc4650afa13a41c88c0507e214d458e4031886200c408986330c6211441bf802d01be0b1436f896307ce12a429b41138226174436b85528227044c2e886b9047610c43ca84c919511e5635a89d31aea272a326cb0715fe2b7442a8b0c8ba308ec08985d1106633a43d889e68ba3044c2188031806233a46bc8c12806300c460042f787f22c72100c5351881044e100823b0dae044c2a986b90dae32a426482f708d61c3a17bc4310ba216c432686850b621ad42ff897513a2171c3f2890905ed19364cb8995191e266a2e8c6b5139e35d44e344c98dae3fb21c8c4e90d6a16dc3248b450c9a1ff442485d109921baa089c2010d7208ec35a902d08623234314845106fe0374256802b07d2205408985590e9a0a741c88d0113ad18a62af8794822740b4218845106fe128425683e907b620543148b330d6a21b40898a79135a2eaa089c1130fa121b64d68ba08c531ad4232857d0c522e1c602462989d21ad459c457d97ce291c5f84465973e2ea45d885670c9a212454442e985d211943f28c8488cb4134227846485d32bec56d8af1160a159c25d86491f75082e4198cf7041508062be883304760ba431482009067128443646299952155c2d386b50c5207f44c78b6b13b918a635a836f03fa082c4c28b6b135d0bde4c38b6b138d0806174857d0c52155c26985a7121607ce4df808b14c61e9c00c80fb13c20bdc052869707360cb40f982008c530ba42be823b0862114425086290f6307f464046299322260a174c57d1952134c000c0010f2a21a405183db0c520ba229bc4310d6a14dc3d88d79170e303a3d8cb8717f914de21885370d6a20cc2088497168a0dbc5bc464d8b6e13a435a80b90e16446c3d8864d1a0920ce35a8d7908220dbc24b88328a6f1ad45518a0114f2159c29b850f161e213c5444a01970e2bf229bc53714f2159c28780b9109e1f7437486ed0b1e0ef45004aa3970e2bca544c6490dd1291e32483f109763e3a419cb4516dd1be62748b1c8afb1ad421888330df215f46748d33148e1ad45b58aa491870fe44614a47a0e641343d88a2582e62b024f5c3a9111f09ac523457d886215f457c888f053a258a2becb2508622bc42be8afa932731cc3de84f68df320cc218899313d61be45128d7916e22a22543c34514fd289635a8d7516ed1be627486b506de1be469949eb93d62a1c5b88b6c93d710c435a836f154a2dac6994993932613a435a8d7915f61be62d8889120e629fc14e904d064e1be24c9c6b515de264c57c483392161164228446998de0ad4234480b96ea0db452544c9873e0c9c14144598f2a00046374369811a0a74174423b95ee11642648d2906d204a40ca84310476082c228837f01be00b43e3c2c512c508ee35a880b0f8e1ad411d88329017202c60f4369832a1ad42188af506d2082c8398aff1213413453c486d89a61142264c19508b22bdc36b8a2510da242c531802d0056006412a814b1216298c1ed86c5025240b421885531212132435a823906363944727877d0f760d24345841909f113260948aa309922aaa484c9eb1701154e485855308a121b609486b5086233a455e8c1f18022e34274831b12122eec3dd8c1309f2155c4364833954620cc5554a258d6a10c457a836920e6413453c8aff0aa6289257bc1950f2a32a2405cbf31066301a326c29d0c99082e6b4820a88b333a4654845902521ad436b880b0aae134c2d185270aa62bdc35a8b2117ed202e09486b515ee1ad481684311a66242c53183e9063641cc3dd844f168a34ec31c86130d0e13e42938211101534ee40a8bf109923012699c6b5181635d45fb4d2b81f60292676c3370dcd32a648584508b0b0dbc513420b94c600642ab858504160292415c55719d91be669d839a8c9b05cc193839a88b31ad457b86b5086241cc826845888cb2d145798a7915f9116657884e9105508ee11c821388220c6c229877d06921a242e340eb87f21ad485d841119ce193422984591952119422f823b042603ac37c4d29866e258c1d486c1074e0d8a1f0c5690dd10e0e361863107c217b41f4838309421a0a68ec5b70c92357268dc53b179126ce288850d0a1626ca68cc569113126ce27385691365345e19b8d158d860d9a4cdcb450c26266c31c85f90cf92c7635a8b1c93a316c42fc85c713a21f942278b449a271ad420884531a29343e1cf889893d7307c5bd89ea9a1b134c2d34cf984723452436c4d310d92dee3608b7a99db134c2d14ce98d6a33b266ac4d30cf932861d38cf49923149c3f54b8d811e2e32639c4531905319e35b8b6a98af16c411c85c698970dbc4b18b649893013c05648eb91d60c6a5e0c527042126661b789ae932326444cc82d387f21ad4209831b19ce14242cd846505a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27245b9400196ae2ccc2bb8bab20c615a45d08b210d6e2c1c21b886d1afa00045844ba197422b6a5d5c56920c62bc45d0c6b716d52e7e1f687c8971b16c42348183a0e641343818849187631a40c1839f02e635c25c3c3f516392e0614682aa96e3159c35a864496df0e7c3774a63811a0fb42188a6296af1b5c2af8041166615dc831856916ae1adc5904b6b9a1e1e525abcacf14e22c2458383150c7a1ba44248d450e052cfe3598b3e968b18f45514b398d661c0a599c6b316431e5457bc39f1a312bce09f854106552a8e2d88614951b2dcc2a387ee94f331b433b4a63896a1202523c02d09e1290e0b98c68946f0fe44cc4a2587ca01e250dc6b318d5280629384f888bf12f422f4817902e16324f9c33102791146250845093db10c41f6847e93c341a41de889893bf41342a6483f8a6a20fc81a49d38ad22b2a40bc511102d268e4d18051036527461f88b1c93970f942f949c7862a19ca4dfc36d146d26c6226880c935f20347e986e8935b18f432249a9877a41a24d2ca8d0c9216dc4d249a3835e06cc07d80a889d313a44f6499b89860c4c42042d786260b5a3e5c0cf0f9526662738b1c932b14bc4ca4997867e0a0a4cac52b0a662f424c9d0230be1264604380250b1111662ae813f0a8211641954987866205260a482ae930b10dc23441d183a206ba4c1c32d0542022419f4975810e02241504935867e00bc0c48588921331a4552433f867a0cfc0174891810e02140d9488189863f32436c43713450df62ae837c90ab017c88e483d8b6e19244d286ea9067131464d4815827e22023c6c6c30f191ff61d48cf48ff7129c27047d7886e325c839829d1fa60a0c1cf84628fa70ea459a47d18be617bc258c4b120451f2e06d81df208511a6839904d0822125c2b3883d18e205cc343861911320a74234479b8ad214c4557455182e61542232c33708c90df62a0837c8ed30c543b4879b1f8e0b6c14e808d050606d41cf81e307851f1e2fe839c8f2b0cdc36084648dc31f246368fcc8dbf3c3428f8e888d17102c26545158a2a3f1229bc3a90791116634e908087d314842d087d08797069c0c6437f809a0292170c3cb05c20fa21bec13f063d0106318870e805718cc646400180020eb4228802b0dc6242a015c00100560eb41bf83e7008108ee11c823713e900ae000802b0aaa20cc67e402b87960dfc1f3837d00021aec218802b15f22c0c2b3823b09522c3a015c00107d200ac31986bb0aba3232015c3cb08a21adc1bf802b01ba0df4218874d053a342c49a8bb5181614dc2b3845887d30f2c1f4446599420a0a1c8c6c30b7a1ab21bec3cb08a200041be83cb06fe0f6c1f38001072215f42d8837f0056114406e86b1086214da1c8c391086211921f4c37f07b60f9c015802d08a2037c00082c50afa0fa2326c1732085153e353869d0a9d18a619b85d199da045c1cd458987360cb418282c488cb1ac4839904d15e23f2c57d439180020e441d6837f07b60f9c2be83ad08a20dfc01580dd031a2b021c8c3cb06fe0f6c1f38465000210c42c4857d0d760dbc1c884a9136116261e5837f07b60f9c2328001133215f62ae813f05f1154e11c89f2854b1a2c152454f84da17da232c6b10862065423285b1079611441bf80dd005614de3a6829d112111a61cf82a088cb00041e5845106fe11941bec55506f911960ca80dd00561d3414e86b10862349c1b78b6d16b2159c44884598d0e3faa1f4c0dd0e990f2e00083ad8d7618c42ad8c8c854b1df42cd8349054a10fa1c8c6b113590e0e3588c9086fb128467e42a587da049417c420b866e0ecc14141f38d863372018c58915d100060f986310002242c6914001806200040f9863115d21adc5e18431054a0df41058bcd0826143c512883c86fb00c400089a8854b00c40008be30062000457481f3054a16220f9c03100020dfc1f483e703e6000401882e115d20dfc016845101be0b1462542e188a212b4250817a83e732bc5f1400186fa07cc000803120a60b820f9c1f30c62000435c862919190df601881f30c62000457286b3205a10c44858a6307d20df43e9881486fb00c45728ae70d6610c44d642e188621adc5c386b717a62dac54c42d38c9234dc5a241f38002347c1bf4001800207cc31882a505a612b4531802d00561f1c06d83ab060e0a0c150869709920632169c631054a26fc04582d30942135c2358a63191a00b434b82e107560f1a170c0e1058a0eb414142d38c621a02152c631054a0f2c17042a58c6211a20f9c00108a20dfc06f84a1095a00b43e3817b8c661a02000c2d3106600c40bd82a5000207cc2ab85a30a4e1adc3eb41f396ae16c435b88ea80030a941698833006205ec1be81f30d6e00c4208800108a6315c54d41f38d6e10c422884ad217619245ef81f3070619f21bec36f02f50006318800085a700c40bd8431054a16c41698b5d16d22d7c2b3823b16c631e431c8031205a0dc451185fb14350b4e35b843106de2f1c5e88a4308250a960188d6102f507ce35b841108a617ec6358c83046e28ba0bdc03115ca00c457682a5106610c41be86310aae169c2d1852707222b9c0bd82d303e505ee3188031159212b433e85fb02f50e463e58b4486fb16c401882a510662bb4698843106fe2b5c1f389ad15ce12a437085a30a4e0fcc4ef42a580622b8c57085671a62) (ReplayFast.packedGroup 6 0x3d6a09bc4eb09ce2f1a091c96b026e0624091815d035d264634289910cfd2a7636189870d592a565b483a1165d288606580c9076d0cd6192865905810cce1998335005d261e19c8986840701a406b82028d2301443484991894e13724c3c33b005d0c2e18582708fe315a43f847a796a619245a747478f4e1d1a4c2c4eb0ada41b24b5c55d0c8200bc09b832a92cf06d40d981f114f924d63eb8b68917f1aac1b1489f87760ef476e480387420e123f8c56d177d1f5e520836d15d9046608c811b0d591f2e0fc8b428ee3157c3b847a78fe228845be47479606281c1b98acc8b2f0e846974465897a2102101c06701aa0edc1b041878c5e22fa0a4cad5162a0c64508404187561d1a018c041006200042ac8527040616943e589668063010429380010ab200c42698baa8063010429980410a4e11940188001066e15640a4906b030d1196020853308c900c602083370d66417c2cb87a7100614b401845978082417c23285970a5a1f5a2cbc52d0b2e227c5b58a94913f16c45648b0116cd165e56c8b5c88cb010419b86b31a2211942cb47a79a220102222d00f0f4e111480a4041930a2a74020476984ca328a020c00100822d2c0fe80010ab216942d587cb00e713442c0404180e6010431b86bb0ed1225634e82fe8ed31b5c000854f8ab21b92039c33712d6261c5a58041000215640398187957a2c4c6148b8f047204fc18f876907da166c3e4407380820cdc4c8896b169600042ac8597027e07f446a831f035e06d444f869d09da0fb41fe8479030e026449a85a90b022254259854f0c0201cc0058265052a08bc5e18a1892d72d2c835489f92e225ac5b5889e880f101c5894bc5847208dc4ff4bc398961f925e0c6090bd92eae0fe85aa970f1a7c82c4b4b800214fc0204ae187b2095a50ac4d109b22852309c5b10c25261e4c3804095b30dbc5704041953a010254ac36f15d527864f9902a80830cdc02047d38c76357234acabf04722c52167c7e71ad50106020869513c21f4c16749e18d6611945e34695930a1a524dfc58109a216aa4c2c80700011a5683189850d2a05cc2b684eb0d66277a4c2c0010ab21b5c38786370f2a2d745708b7b137d1a560008589073608ac34a8cae808301044c247cb830e1f2a4c2c6b310061f4c4c249df93be41ca4c2c113178d200e2328c008b2f00042ac8b75154a300c18a863d20be2be411c85970dd60e7c141829d10062a8a4b3c581099a16aa020c0410fa71acc232404180821e562738b86808300042ac86d700822f145e18b6b15290b3e51b8ba6854b18ec167418389aa13340704001866e0a940c18be70002302c3588464830700041528183183e1ac42b4833717822fca0c1c7d3066e060c15285310d62417c3ca836f16da15a45e047958d622b3c1d6c56913c1060e15280010f2a2c2c35b818317ee159c4c28703176a21241d6896718411e561988baa854b0cdc152444f889e3f12232c56d17810a963e98ad9054a0004696846515b20a945a5846515b208e43ca4c418d4e13b43e847958a661e5260bc5bb19b5119600082a517de2b64556856d047221b43768a89073e11946074bc189d6104c236850f073e191c2a64b01847215b42e389c912cd2b661528c1715b2052457f4ad9978214cc60b82a518822f0457786b309d615b46ad8b01075a3fac56c4391872200ba625d0451fa613ac2b685230dda05348894c418292305e09e82a515c633a45e04bf187f60be25e0c2a500022eac5814bad805a0942540ca810a452eae0a48182854b0a9429d8baa971b04945c64bab953a0a925b8c14d06c12a7635987ea9213318441242a5953a060c2ae8001027a1acc5b8831b20e641342b38bab02e624242a6823909ca1a1c1524bab8d660cb41cf846c971b0fb418f4b718d662e345894a9d800204f457c8aa5180208e42b4886d18021bb4544839f08ca2ff24f9c241049200ba234c4310a95060e4f9800118162f6435a8c1f17ee11a45b8860d030527ce0008bab155a27cc58182391826344c54e44658d8611925d5c0010d662eac55e8b8d15492eae19b80010d662a74839904d0e0621245d68c0109d205cc5d54bad80022a744f986b320e61044229904d175a05cc2748cf915f12eb6359870310922eae1968ba1873e30ea5b5c63d059d2a760008a9b13e62bb46338be2951b349c57d4a6386de2b92461ca8d1f8d113e4618826859f1acc381907318d6203c2278673059e2a8a1a8c24906a11f5e535836f15091e567e28fe116e51cc631884c88ceb114c50c40019a52000433a8c0716ee1e545d4833717ce1cc45e4814915f61adc3eb8c0916f626961b68a4c8e6319d4000879517522f9c19b8b77180e1ad43989073089e26941f88c0517821be23cac0010cea2ddc36b855f008230243ca8be6935f313c40647958cea0004603863d154e0c542b689af0ce51cc600086751812301c31e8aa7062a1ad460b4675800219d43598b6b17d519d66948674853f13ac2b6829f0dd919d600090630cea1e541cf86b30822114c2368aef153a08e45ab8a188ceb00048318795073e157c36b80410d661cc42368aef153a2fb45d08239062a18f42cbc5b1109221343f385970e161c1c50c82db0c26298c33a4b6b8ada2daa5d0c46317d92d5e1f98b9c9667027c66740019a5200022a9c2370aa52c862b1889890db)) (q (ReplayFast.packedGroup 6 0x16e43cb81e50bed15ce1b0815b0789147610283cc8a37242c32b82b089c707d41d883c48857123442643d788563f121e8c8b31a5d0c0e2d88453092e2a8c2e342a7839a021c08190ca8457022404282e310c90706044830301c1069e16382c104560ac2078c9490f3a00da06cc6310e9d031e06c80f1018d04be2dc87f481e3149c3f140d9806a007c034806701b204943ec80f111760d841b3839f066e30ec3fc88d1109224443c7813f016221740bb892281b3031c293801f00d2019c032816903c615a42c787db1fa60f5c61d40c780ce01940b680d901aa15fc00f801d0022031c0a58569196a03c467b80671d6a01a4796806502de09fc0d381ad1da638ec0728033054d031e3ec80f101b203542bf8035003e031c034806700ca007409781c1124604fc0b7885d031a083428e83d10a323b4c0bb87fd11a10f46033852f1d69070600f853100d23cb40338eb5196a035400e813f031a3b4c0e0803d1ed504be078801f117614c4097813f10b104be454801f01aa00740ca818d1da605dc4508ac12006138c45140358d82146c01a852700ce0194097900302dd04be01a869d0a4e1fdc67b40358a361f8c3ec80f10ae615142e9851b0fc61f6406c80d50afe03c400f806b00ce019401a8eef111a17d201ac4f300d21f6403580d901aa15fc2e980671d5a01946f3851b0fc615cc07880c7041a058c0ca8e6d006a042409783610e520e7c49190d507a20a7a2e9c7e30fb203c436f457381b203542bf80f1003e145434e806b00d2174c7d18f2d122215cc427851119d21fdc42e4515803e145447947e38fb21f8a455c4310561146e45587d90fc6146a455c01f0a76146a446c13f02d121be0bb8c68821f043c08484f890a7139c29047e380d2019c1eb88628a37007c28d85151175174e03580691e5a3e8c3f185738dd2174c2b947e380ce0194424884f0f7232f23ecc569003d146e06c80d50afe007c28d851d0dbf102c2b9c6c312c114762b483b900d601a403380651d5a379c792827f06c20de41cf83a90f0630ec46890d5215221241e883d30f1e1f8a28dc01f0a2b15a4078440d825213fa1ebc39f06c1007e00f892f081a24ec035806900ce1b0c1b081ef073e17dc31c8d5e83df01a403380b38d521a6c1b3401f881a24ec034806706c202cc455836f003e23741d488c88167103449d8759045e24a42d785c708a620b4357401f80d2019c1b0839f003e103449d86b1065224a429985af1f8a218c413851d2235016e19483d6803f103449d806900ce016c05988ab06de23741b083a9073e2324194801f0a4e1b7c206893b0d6201ac0348fc510c64224412851b0c72174c1eb892f0b5a33e2059c01f016603b60b18ab08167007c206806700ca05a40a2854480b701ac03380651b5a1b7c42980d901aa016c0768e450afe3a5c75680ef05e202cc2b98575111903b6033801f081a24ec035812502c63a0c076836f1156051458c88fa81db01ac03380651b5a03b436f885301b2035402d857f1d5a06fc2b981ef0e9215c41788e96803f103449d806b00ce007c2998eaa803f103449d806700ca05b4092801f19a223ea00fc06700ca05b4092816f028a04fc4559003081a24ec00f886f00d2019c032836107520e7c4648293065208bc1a487790a923f4c41885150dd91b7e033806b00d23a2c0328da9003e21bc06c80c7083e102c7478e8d125e17ec270440d81e2007c437806900ce1b7c65c86c116f632ac4558367126e17f435b8327125e24a42d7840b0a3a103424684ca8dbf32ac00f886f01b2031c035806700ca008400885ff0dbe13847548dad084a10a47518eab0a82101236fc01f10de17f4205892e803f1f6449d80f104e601ac03380210022007c65c906b1156094c49482370a8223ec20283f50dbd1f661b888ab065e1f6415788fb024a334666884e710ad2a8e551822f053a0b92680c6330cfd33ee05382ea994f1b0c65342758b5e2124425884d0fce172438382748feb18bc3fa4cf98d8617da67bccd1122214a449d4bf39562094a07bc2f501ed2bce3158bf28ee3028c3b847998aba2bca073c0e70f31003635b800c89071b0462840b78daa35dc05b902d000d1206359906884bb120c371848080070174001825c880301542004cf5848a40aa1c3c3871315235629f88d499db14fc67d4ce983ce163a431c8631f89339e1a9834f0bed33764718df4829f053c1b24cdb82a20d9a07cc6c304d61f42054c0f90151333e0b381b4913f227c7a883c11dc132a61d08898994301dc4c84c978d521a6c1b24c9184ca08b2647c3631903054c1db4c79807606f40484c7382ca0a62635c76102d1137625084dc82470cfc0914a7d89de29f2630c55d027e2242091c55d0c82048c0174c57844617bc32a865d0595312e2b6856917dd2b1e06380d909b9260e01781891305255e2b4906e923b255c56f4437923a2b1a169c32f13f105d621b82d2816b071405a81748a9f1b5c2a74bf38caa0d4a0c0c34f03012d0e14e8b429787021c044839a905320a41604683993a1a0a2f8c1df065906060f285f0816b42bc05a82d103011c9601f8724975708741644b7d83ae29f25b5c3050595221636a870511092d365a6800696971aac1574b438c720d4a580c6b71a612b661848270959b0c3433541859be63d147b581851e5925ae6e68f570836) (q (ReplayFast.packedGroup 6 0x132c58342758c8609d456548238d6a2c7a409c13f02e11fde29f87f68f7f05dc4ef46af8776204a33dc3a108d90b5616a908715a50b56036867b09062c4c35788251fa60b542b68af485ab0dcc3768a0d162225041cf83a105a919ee0368b110cf612d42d185270a8614fc5898b010fd519f631a8c8c8cf7155c25e8adc8ca7075c868464d894e2972036c06d0beb232c589406d8a8601b456e86d308a317e45868b0708871acc2d788ea8707110c329406d80da0e0c589406d80da150c415438380da0e0c415444f8d7e416216acac3111e2c32108c55519d903ce2ab8d0c80db01b42698add01e62ba410884831626113c58340f38d7601b426980f305aa077c22880070f7d0b56039806d842203cc16a867d09062c4c7e288270fce17d42fd8b07161a16bc63e8add0b8a0fb41fa876315d212ac03645f589062c4c7e288251fa6158c376839f042e101a233c6c319a10b5631c84831626158c5578211890614cc589406d8a7e155403685aa83db16bc2ea40f38ac61b8c3188633160e2b7453a864d01e62c4c1f981ed0b56084426c867b161a1cb42058f851ebe2a5c38c8e2d0ffa0b5478941ed87e6149c29e8ae9125e102c41140f38c622b7458380f30a4e113c29f8ae881e72c1c359863314ea18c456e86e30b0619b42d584b50cf60fcc29984670bea218c7b68efb046a03cc0f6464d83a62c1c35986330ac622d457a858109d6037c1048ad308da104c1cf83a10a1e2b0c326854c9aef35dc7cd4dfd94a20dcc60944df8876137c2d149a787fe1014028900e880f101c4d38a0d06e62b4a614cdfd184e19246144dfd8c7a190c6124df390b21f8a0dfc1bf037a218a65ac08f1969132e2d78acb0856132a167c63d059e320a192c32505620c1c3344de7935e19c23cec6430f391bf62ad82fe8103020437e4de1857e08b26efc329069137461b28367061208925c3cb8720552036321880c9b9b18b42644dc595621d640a0806e9b6f14d41fa89d8988b16b462283529b6b2b4c561872b874230ea311c1110e5507b60f6862297330fd41f98b98901b19cc4068fd30ddd2b36297856520dd28be5668a2f146136ce1f29022945f0fc45174c2380aa1cca566c3f5145d272607d80aa8c2b2724641420d818a033c1064391840a41f21c2c61518460e120c9c193159a0a0a0c6c32f05a60e42053c1170319013607d804d014d29b61f282568acf159c536854c974b130c25d8ba4858300b416082c9060e25da6d7c47b0e3d36b6014801504a136a625f86709b4b18c47ed4da38c66091c1754d9789da03e20d1c6d5034535060a983371a81365632a812e9b2718cc34247438cb21d0a6c8c3fd1999216642c87589b1f18d41754d8b8aaa16aa6c1cabf155a12fc5494d819f7219bc7b84be98ad22fa26bfc56917d935f619b89fc9af71a7435583649af3102c2ed4d779a8e10946f2479d8b5e1e726b2c0691ac90e2e194823907160a8c16c819b069118ee31d867090c31b5c43083b69aeb18bc15d83249ae700bc32083fb11b935c63168635000120a607e80a487970734414889b022e0f2a374cc4b0dd11246354869b06c5072e24881cb0ae129761868a5c8eaf03d43ab4d6f8cc619a425683249adb111c6b5c62d0f2d359e2388a969acb086c4414215a1e20852112c22504e135862f086009abf0cb41654d5d84520b2a6abc0dd019213826aac1e3029a05a26a6c1df0b01220e32588829a97086c14582709a930a2c03741ed877e06f40f64097812e06d26a3cd471bba107c7c44d47882e106c6f64d399a722e12595cb6107422caa6a2cb69136a04a456a490992123f1269fc6bd0436094a69dcce1183516162c28a088097012c0054d3787b610122f7c6550bdd34ce0fb85a4823f047c0c54d318c56196433f4d29883e105c6f04d278a8615da692c08b01121caa296c52d0a6223f2691c4e71a49347e2cf86848e8b18bc3a24d1b8c6a3fb2688c3a114f5342e1358298833306647244d059c123afc0cd8e4a99f332dc3424cf789d61532677c69f19dd1f5636981650faa0aaa5e1c3371785311e06980d1011602246234cd184d617cc3548362918b022404388c4997b18cc38749bd937a320a65dc1fb027e2572548c1ff1136014c5484cb59fba0b6a643c54502e131b6256870c8873321c21c4c358bee1802537c15d06c9281e5038afb046a29ba11dc23b154e08cc5264b198576258a402c8050b8911e623c87ae937f26fc2d245398a72346a579c129161d2a8e134829887170ca4151838a90db21b42314a9185760afc128476b8d761daa540c5f706aa1ab2461c2a3118529e608c802e8e33005c38c40ad809a02b24a4c285050e17c653c85cc83b307642f841f3930e07ca49dca810dd902a637182e6808b0114054493780aa0bfa497ccbb09ce4122494c4eb186923ee2dc8af291bb157417c476389a61d8a468c6550f2d0bf617e8260917f1a7445f48c9860e0b2a3bac55b063d10ee2d181030b4907b60f6843b0ee922ce11482c091470b44177831c914314fc0b8488d86b60f122ccc1bb0b322a42432c24f00de21661978053055d215e31982e4808301041e347fd80ae09523f1c333005e04cc15747db89ce14b442b42d38d7a0b4a3ecc6d50c5a1c3a3cec67118da17123a7c5fb0e5309ac14a46df875e0f1a2fac9bd0b9917be2dc85ee8ba7) (ReplayFast.packedGroup 6 0x3d2470c8ed702ca1e7c72c4b959ede388c76f81650f3e39825a8cb1316a12d5e28c8b13166e2d4674a82ef1d392cde145804904362c7e0ab8bf296270c0417d82f51d220d6c79a4b1196223d8417d8f3696230bbc17a8f409503431c5808a8090ab38a47cc845b1f0101fe03f8854961b2c1c20e8f9308ba38fa583cf8708ba38ba580cfd7014d126624c8f8095ff15ec1ba4af582ee0a7a574c0cf118a0eda3c5cf5d0a3e3daa2ccc3c10b31126602f8f5b1c523e6477582f5093206ec3c54add9f3619bc7ae4ad386220c6455f4ac38d661ad45ec4a978c820be205bc0b7083a363253cc6c314eb0cbc1b24a0d89d62d724fec1951a1126f604582d31be526de024825285a70f9c16946db8db6322417349b58f3e397248ec91d16b51766361821b0bda094c2dd8df288ab10747b043bf88aa14641df8f5a88ab3a7c28c8f78885b299c4ff83151459074e2d581d30b4509e62d787bd08a61154246843f085a09e42ec496d8d824202256cd75095a1fd2082c077040e04124b4c4d90d0124a67e78c150a522f9248ac56918110ae631785c105720d4a382c2bb0d190e3e1a7870506c5047e0eb838f023d24365ca83f51761231e1e383cd040a2972459c5af046e10fa423c5bf0b8229a240fc065008e29e21e8c23907a1206e5598abf07a22ae208dc6ad055e046c4414735865e2ac435685030e65015e02b821b04a601a4044832f1562220c09c8732833f207c0cf4485890a334c23f46f58dea26d2326c2b90b823242308cdb30bed183629784eb0aca103a0bcc33b02f1148625f867689e703fc39a4395895a0e52258c08505c512be18683b6891708fc123802e81d303a418e40e581ca30ba21bc81b15b50fa652d8b8506da2c2a1ebc43706de24521c9cc0f1512304a19fc4d30d090b0e618834883872e0c69a8b0881630e84058410b8d3e1a5c35286ab1ab903d627580f481570ce40f2902301be12c4354869f0d4a1aac35d8add015503d62b68520815702ac29f854100d6408c0698a6901ea149c08540d98d760362085c40909d615b416140f584ae173c811848b0a4e1024085896d12d2304c27585650a421f1428685a10172213c3ef8c6918760f84463858d0602070c07a84c3187d042e2938327081213ac0858c4b0a421f1460586b31a85042e81180d3095e037c25885270812159408586ab00d60cfc359800d176a3644199433f8aca13ac19386ab081201ac08583930a420b2c3e2833f223636442d88bb4872713ac2b285210f8a02e488d8fcb0c1a18447a542c38a421434423410b89d60fa449440ab80d6408c0698a6903ca095c25885410a7e149c20480ab17de042c23c8d6b17da2b0c56983d682171aac5f58be7137a0fb46668ac2815715040f283990962095c81180d3095e01ac534864d0a4e0b0c23c8393155e079481184af00d6149c2a083990962034c534864d04ae0b0c23c839301ba033406f86ab0156364453a40ab88f229a429386ab09e60cdc16588b313fa24344c380ab141a042c0e18862815702ac04e903706d612ec0cb89b681572a5c2be80aa916739d472b88b31ce528367188e351166385a486cec31d9a3b44459c60f09762e8a1c9c0df0d5630041c98a751b222e9c25d8faf0c1e3d0c19b82ca8727034c3558fbb097628345d342c383ca408c25780cd01be095c258839905860e4c6008c03098618f47dd43938d5610241c98ccd07da22cc5ff89bd17e922ce26183d687272e9481b42c38d521a7c35286ab0d7613cc158862f1ad60b0c3718ba511660be473a838d07262a5c7be8ed11c6a070c085464d80d6408c06981e5019a037c25883990a8214fc3268ae90a4e15a4561890c95d31aa434f86a50d561aec56ec2b10c5e0b0c19b88b295a7130c25e8b9c95872d5c5f34a7581a6261a534c135028600ba326c6ab0c9a28366c88986921b2f9c62589bd17d507ce0a881f28c9b156c2828143027e0974486847e8207040c32640019b9a00024d9c52b1365228e07488a291430824450451b8c56146a4efc0491a9123462ad8bf0816b29a405a47638c621d8a0e0c069038106b631982ea809b06b402644798c5623420eac1d5216903f607e8478866b18ac19a48858dae22122bcc6311ad105fe0f28cd9090903ee07d87ae821705fc2bc810a835303ec0d4499d80a6419245ac5570b55071e02f81c716a10f6e02883db08e2100a3f0c3070c3e1f822fac69d19c910a62148d470842107420c8dda885317d421484270846378a214cf81085237622facd771f05114629d82b318a501b603685f485ab15a431f406d916a0b5456e806d15d20fc44cc406d88a201b416a84db15fe2b7458884bf116a15046c28acd15e91146360854105aa2b7422882a88ed718cc3b542d580da2c1c35986b9133a0004381884900da2bfc16a8db480031324000499d960e1acc4ef8b1105aa2b4c0368aff133a22d42618d2093bf26743608b37161a102c45a806d15fe0b54569856919d21f7c2d0852109d62bd2264c635099123ae2b482268d9f18d41c986cf067d13a60bb84e88903102c2b4892e85ab01b457f856909020e7c0368aff05aa30ea240c3c9116a078c0368aff09022c1a45ac06d0a5e2bfa16ac2d510911afe136822c8997130c4a0406d80da232c6288b1285ab2ce4583406d91962c4c16a856300da2c4435f8b0d0816)))) (q (q (ReplayFast.packedGroup 6 0x345c0fe896102961ed406b86ed1a5e158c4b8882b0805035e1f6806900ca21243f3877b052608bc1a4846112a100f63db87c11fa615bc37683c30aea00f201ac06700d203541b0839f0212149c1018d17066e0d9c01a811b06de258429f840b1222035c0c587b7208a03d4491418b89ce280208dc5271176218c2b688a881af019c0328125025205a40fe885c81ab035c06a806900ce0d842fa81ef195e0eda08cc27b1b75043622786048213042403480670a660d841cf88630ada2362084c8f30d8223cc6288514820f1acc23741018fca1fbc64a85470a920e2a07fc0c900ca228406340f1851a30d2073c305021503260a28ab0818303044398d291bd103066f88f8d08363e7a05dc3ed189902de2ae831e809703fc0b3804b063d025611d8a0680fb01f40cc40938ada271203ecd05033a065c70240578ad215b4577403f8aaa13c201dc04904360a2c69f800b0196352c01d86c3018a01944db8ab1065e055c53c8df3113a0f9201dc21b00920a2c00580cb1a961b0c08080cd018a34fc032803b0bc617a421a803f00ae0cbc59b809300fa226c08d816500c5024e145807f89e60f3203ec0490016288453c40639f223e9420b8fb480bf103409482c280af012410d828b04a500fe145804900160404066803b086a032c6a585e90bc6086c2798d3f04a6149c3618101018a019419786ad073a02ea01dc0490516002c0658d4b0d86040406286cd00ca17642ee80c100ae2cdc01d841d0a321064752403b80920a2c00580570202033406484f3007e3bac01d85830b0e15fc7ce403b851601240058101007e3e8406680c90076127c2c08f9c80770194024828b0016032c6a580c50bb2015c59b8101007e3aa42798eeb03761b34714807d00be00ec2ee86c301c634fc2b88a9f00fe1d2408381091d9207ac4528e69032a2a041df403f80ca0124145800b0196352c06285d900ae1b3436185dd018200fc2118e24807f0194024828b0016032c6a580c50bb2015c59b86cd0d861774060803f08463a8a01fc05700920a2c366800b0196352c3618065018a17642ee80c109e600fc2118ee2807f017c03e80570a4e012414586cd0016032c6a586c300ca03142ec85dd018200ec08080e31a7e06ec2c580f100c62c3422a8f87016e39c401f811907821664452810d0e961d2476587550eae024c4fe8faa80c70a2c024800b01c600ec02b858b0376017c03e84930ae21c5c3a488a500920a2c366800b0196352c3618065018a17642ee80c113be0b3404a83c11ea9015e01d828b0092002c08080e309e61b3402b805f00c6062c0de81651c563d747768fa700fa06ec1e08add0926039c38041bd80920a2c10d8bf281e306ec03e810901e22a7c2498b068317018c02b828b0092002c08084f30d9a38a47cd8eeb02ca39a4073879e80c70a2c024800b0196352c03280c50436176469f86cd09e6038c08086c30bba00ec060805700c62fcc02f81651ec6361c7db8ef31c66046424e83c1037601f42b8807f0e923b3c28f81e913fa3eca060cd3f043601bc12986db0e69018e20b848f00ae053401d828b0092002c0658d4b00ca031410d85d90bba1b0c07184f31a7e094c5f9905f14f204cc0b28a811dce3b1c0dd807e80af0124145821b166e062c03280490516002c0658d4b018a086c2ec803b00ae030459b80630516012400580cb1a96177410d86c30202038c06284f30d9a34fc6598e011d723ac4742807d093a19bc0b5881f078206f41aa864b082e3a9a0deca791d4209340de82cd0e01015e02b8e9702be3d7202bc05701cf0b344ef405780760a2c024800b0202038c27986cd00ae3aac7578e831bfe3aa40b2866f1c8a039c1e083210e39015e14584f30d9a0d6c0ab815f113e39ac7158f7b1dda067463c403b851613cc366803b13be0b3402b82ef05060d6c0af8f7b05e63d72177c2ef05ea38bc7d38ef10f3e059473842ef9eba3b6c70e81651369015e01d828b0092002c0658d4b00ca277c08084f30d9a0bbc10d8d3f16220b3464486c304a6015c4de82fb1f42108c7c342fb85ea12642118f5485df00ec024828b04362fcc0ab82839d5e0bd474b40bb8c822654048c0710b5100ee4ef806500920a2c00580cb1a9603142ec810109e61b3416680bb191200ec048828305e6146414586cd09e60124005810104360b3417780cb1a96177436180c51a7e01945f9816502323dfc1aa8883082e3e4a177cfb71dee38e40b2879f1cf10a0e7b4841d17290246024828b0016032c6a580bb19121b0c0808d3f05ea024420e841900ae3d5a048c2f500760124145800b019a032404885810f15024614580490436030201dc09106020bd401d828306b6057c7a842838516012410d818b9d3603060b28bf28077024417a80490516002c16681010076107474c403b85ea0c0405e828b0092002c08084f30d9a0d6c0ab87a31e9e3b6472d858b007606743b7409180920a2c10d8091163e3a72048c0490516086c16680bd09e61b341798091163e030414580490016040420e8eb28123057c0b28e871c06391c01d819d07820242060ceb906b63dfa05dc2cd018202f405d828b0092002c06484f30d9a02a45ab82ef16262d441ad815702be0d640a882831cfa025c77e8f6f1e92062c4ad90da85df0bbc17d82f51daa384479c879f02ca3952177cb9505de) (ReplayFast.packedGroup 6 0xa44156cb8702ca0ab24a8c0ed20d51e9607b87a501ca0174471c0391c4d03b607683cc81ef37b46e780f71bed205e2618816916f238c45b493b8ada2fda49bc63d1bcd248e35483ea889b11343db491185462a6a387c4bb177911de23b84750e1d240e02183cc91ff15b46bf4817902e19da13acbcd147a2f6c5ea856904e9208e064882317c523ce295852f1799236660887f917c123462618c988e1717143438b1c8c271f9c3858c8313da184a0dac13f0369231e4fc843506a923061dd8672917712fc7e648b18b8a1a1c27e455989ce28320dac1fd0ab206d404e895d0fee14fc64580b6915b2f6c6798b968c77130c31d48a989862ea2358c1e9056e328a034c33100d1016e35b805a832314fc0c8406589a601921c6c6b11585039e1c680e6914b13b4468418d8d7a0632020c8c500810cce4ba83328507207414148a18c6a026c175409f813e01621a8c6bd18460d4439942838506032483c86c5113b421c4ca4283865e1b0c135836705060ab4443c15705250a0e361826b065e0d8c14183e381a22ba2141cab104820cbc361826b06c60d9c0ed88610c82188c82f864b050610d458083e30b1212bc2fb4883828a2d2c46a48739e8e1bcc79742ef85de220a133c26710e5214e09f855d035d1026204885291070c84014806680d301a444d4873856e08b2409c81303d121760b8811502dd204e15b88128ccf129c33347718ad21dc2428c09d1b45211e00b823f19f51a46319869110ad20c64bf89fb011e28ca40fc56d17d1047e08f81d70f5a0aba409c2671945200634882e48ff718d43b647f585ca0b9c34b88ad14511f8e1f88bb28fb301140da42f585ea06d22d3c6a91ba1168e2d381630b451f4e0ab85f48f9727bc3fd47c1893223523d1c555096633f23cfc4d909a21d4a3c9c3b10e851a4651482e6820734046c98103078d135e26b84cf01c104862aa86bb027e07f429f8121016e16ac01586910369062e36b818a8f23139c2b4893b0ff2216c0928d548f170ef42c7477b805a006412847718ada2f9a3b7c15506c1069e57d8371149905ae0d382ec808f05ac0b780471fe91d5e29f82091b151d56197875910ca0d8a3a6c1e90d59154e2a98a048e972304424474982ba0d9a3a1c15306c11cde1d983b501c11cd62ad872f06560bfc1fd84988e5f156c27681e909320ff418f471d8b7a1a9c2dd849906550b2617282c905cd1c063188cd483ef07dc0b746db926e0caa0c7c13f031d06460fe8812822f045c0c843a3866e0ea41d18ac08d9f21845a646cd840e0e2a327c4eb0ada1efa325c6c304d6190435e8623031905362b684eb06c60d9c1cf814d1275190619d8cda8c4b08bc0928dde8587139c09482c309f1188e1248a5e8c330cbc55881eb205518465bf836f160917a631e8da88bbb195433f433f8c620cfa2ecc4d3116915fe2b180f280a30144051857e8b330a7462243038c7a0c0a0cbc55f032d07562ac81fd035e07540b5459587fe0faa2c5c5571925161e32f866101c10b260278252845308a4164445b8d662fea16cc5b10f221e4c2cd80bf092e10fc16c845b0c3115fe2ae832b09de259a028c55d06560c7c27784ed00a115c609f855d03fa14fc0da85ab0d2202da0c7c18f06b10146201805112cd15463538d968a871a9c355861083a3075c0e841218aba1fdc09f853f03fa169409081ae8023004454b4515802226f2278c011118d127e0088846893b00444ce448b8022122a24cc01114d107ce00881f282070044081448f802237ca230c0110d9d11560088622886b004460b418d80220632206c0110e850efe00890e0873b0044441438b802229721acc0111ae50d560088a9c866700444cb42a780220a9a020c01100810c8600887e285f700444c142f580221f2a091c01102450bbe0088332830700440c142b380222852145c011130d0a0e00889f2849b004463d423b8022284a101c0110e6d07be008872e83d7004431240e180220382017c011005d07a60088640837b01ac3fa419d99860f0442041998d7a0cbc6d9419781461dc40d984310aa1062e35e8da4823716e467341118abe1f62084c029148d03fe35d81a2818f1ab4035c011022101a6099806780222782032c631200900f61fd86fc8023004401e80c71972004200fc5b70fa50046008908700ca007c8678cad0eda2b1a00fc01f0022019425a806712a2244429a83cd18ea078c6644067803e004425a83cd03c614ec159859480cb0194034806700ca03fc008406780ca0514063406580d6019408d8011198e019403381090a8a05b208dccbf08510426008806700ca08240b440d788363baa06ac3f50b5e2cb201ec543007901a629f803d8022019c032820902dd00860518d8e803b1d341db401181aa004400e82030042226c092852720ba244401ac6b51001008644d812503fe329c293905d00421f6c48140219f8a209c3f387b9045e246c69188fe803b004406a81090406226c092806700d20d841cf8ca700d601940b7905d03c6232c4b089110816139c2958de51e463aac01e84f8802300d4008806500ce035445d816f03c60424428806906c20e7c03585330406345c4588cb11f8a3794755908910c620c4328864f0aea15bc88583c28023019401a806701aa04241b7816f02da04941b6888700d20d841cf85f5004200740088203018e)) (q (ReplayFast.packedGroup 6 0x32ac0b18a4908ea0432081c3cd078e09141208623051a2ac4099834b02aa18ac1d48367074a1a6c0298d250a3613c207bc07f0206421c6558545132a03da086c99519b9040e03f828d020618041e68ab10696055468a410380fe0a3408640bd88821eaa03fc07f0eb202f40818ab102660504019862b079a08140fa805d01de10340128250820700cc05e81030d7a068c1e682050412181c020c62b0caa010423c410389061af40d1862b079a08140fa8ab102c6416434d8c5f081a03c6158804180821a02077ccdf00a502f605e875881cf35bc1a940bd879a25fc65580bc80a70d4c176808b00d500ce019804398c62ac2019c75900662ac409980530696010c67a9087078e0f34120834d02c60a6405a86d3132a0d744ba835119b9010e1e3804300660f340b186d30412014c1a0805d205e26541dc806f145621ca02ecc2b0205010623584dc806700cc3688c6480672ac43ac83c700660ea408f4033808600cc1e681550696188c28e8245014a0f1c817828d0bfe421c2a2899503ea17ec139866d07720d04020805d1492044c62181850de63a4c28f8f3e80bb09cc1dc86810c620ffc13e8275063901060e783b90d7a1c7c02e847507fd00ce3ac8ab101ce421c2a28995039e010c1e383cd040a0ee435e834100a609fc12680ef069a40bc3d280f1023e01041d580330852079412e8a2f1bba09d479040338cda19e415384a3099e085c019860f1062367a078c0530086039c8438545132a073c35e83c7079a081413f80ef0f4a40bc1a68155069609341dc805d0852079412e8a2f1d8e3cf475386d91e41017612681cf0cda1af41a0805d0e7e25c41cc405d842e0c74019c78705e2017401988e281df0d2c0998053079a08140fa83c7210e1af461582430c6603bc0f5860701be196c48585bb0bca05ec07885f684ff086c1848ad907520b2c2f1825102f618cc1738daf0d2109f66e18f21084a3c9a13ac27f0de60dd421e871301ca384c2128e1481cf1d64073906a849b093413d827f1b9d09366e182871e35085e1418dc28227370c791841f1e4d03c634d869d09ae1c842ca40ef8c6630ac126838b05ce20046d7817a81cf010c2fc86c901ce1c5202ec0ef04fa0c8c3af805c81cf010c61583cd0486092c31983c7040a058c19082af0d561a9435480e7197a1a4423e82e708f611cc0bd80ed94920faa021c0ed18ca010c07680f102261bc41c68c1f0f662f8a03fc07f18c9044e076811305223192089c0ed18ca01fc07640f1855a256c3ea40ed81da120c10b820906ae049402184ff01e103b602180ed071a23cc83c841317c626cc60940f7848a188c13983b906822ac41ba843d0e260f74052834d09420e42076ccab0eb2044c11780430ece09d4076827307720d04021811306f610f4389857b0ee6421c4798245049208bc23b9059089e14741e3869f0cc602941cf82af01ee049407288d911a238ca13ac0ed210e0a342a2810d92060f32076d08701da1d62078d07917c6139c41140ed808604340768ab1024a09d4021897f01da23cc3e586c3065e21641dc834100de1d541b380f11be90436076810c8f971d643e580ed021a010c30480bd02e204940e482750b160ffc27984ff8a6614ac5f142758cc618244798fbf18523f1441387b909e60fb427f827517c11f2e076810d0496090c0768609017a05c41a5885d03921af436189751846227466e410d821a1b4a3d2cbad08091d9e5f18a1d183d1c56558832f10ca05641b344f39f2237d466e84250e7e3ed2141cf2108363c8a021c043050613cc3ac86f18d8a00ec84389950a8a3cbc7b6827b00fe091401d83b906822ac44398157205e0d82368c29100fd0a0e141875889e7044c021431d86ea1bcc3c18dab0da236c2078d02f06b603c2141c0430d8a0ee41a081130506081410489950a8a02f41398249048a02941ee86f10e2502f61048545132a37d47b68287017a0ee41a0885910ca337c43940bd9eda0b3405e400381de0bc418e8773214643c400140bd81de0a1c1dc834115620dd40aa857b08823adc3b98715017a0c72141c04302261d9c14184f28ecf421c141817100a6010c08986c507720d044ca8df50ece337c03780f19e8e03c479747678086044c36289951bea05bc1dc834104860f147b68287111a0ea41d782cb10e50a0e02186c5210e1512089c6c50c020a0c30440438eb2421c1dc8341022609cc1bd843d0e2615ec3b98951048a092402189950a8a0f3410280a50ece058444d8bab0bc11d9e2a2899504e60f722f0ce3d1e8e228c7b644f382de1286446829887bb37d40728e3c8227010c4a883cd09e608244ca85451bea3db41438a410226296a078c27f0de5010e3ac895112fe18041228291049209cc1dc8341210e0dec4ca85450af610f40e787730e26010c1e68205014a03c4202802707ba192a078c7a50bc210a2021c95112fe421c2a28291132a073c30082490d7a136c3e583cd0086034c25184a105de16ec078869d07d611d43b3497f92a218222f2c5e507ca407c6d94975865e1af40cc83e5203d25c62f283e4855b01fc1564961850e0a1413f8f0486af0abc1ab816888fb0ffc649847d0151240e835832f0d821d22307cdc71bee183c6f544179b92105c6e5447798aa1cfc241862301da136c481905901a6128434e86990d360bbc23b83ea92b7) (q (ReplayFast.packedGroup 6 0x1f1c2fb838d0c72197c038907308223f4c38380ad18961bba056c5a9096a060c338838b0721029e02080330d7a0cbc361826b1a2a33ac0a983e310c20edc32580df061a150a034c86f16e9014e02983c101ad018e29e906a808301045588cab09ea018c020405392d6044c20b40418206014c35e80a70e62040c40e875904822ac419882c5014e014c08188c500d225dc32b83cf0eb20924020818b064626543058457119609cc1a08577189615141188fb11f46125412f80bd06ed029e0818331027a040c3ac82411562207419882c50206232c40e8759049208bc5588331118a014c019862d00d201042df8977064a110425380dd014a029c12e832d07da0e7c056417585761742081d05f0192070440e88cb00a6078455881250eb209241c68263132a0c6c83987bb209a040c0ff817484c718c421341ff806a045a0f0c0c90382207402982830eb107063ac822f119607846148663006620743008d9918520a9418d859b1a2207020f0c0530c5a20745588133028209f462382c105dd07065a7891b169105d64e1891913a904e648c8bee822f2f1c4378bd082072cbc48c8b4080a7417c02940b5897a22a2029c0530662226c05a86c103fe090467a82c5118a01a45bd82490206120c36b86bd07ca100483584db02ca05641b3828d0181040e462813903d201ac65740b580a607fc120833119ea226c16285d1057a0a74092822f118a232c01986bd022e1b8c05a83ff0ac2040c034817503820ed415986810cae1b341ba41c18662226c2e881ff04c60474165803b06c105d62df86e30b3a0564340865714921f841f584750bea35040e0828d0695045e02983311136174414e81ff048233d41628125045e232c01986bd016a068c081c38d071613742f0841107222acc05f8fc6816b417402940ad903640741c88b85183624ec18a880c80f3102c23d405380a641ac3ac824100a62dec55880c90906136c099862307fe207419786c1015a1af40b2815906ce0d9414680b508fa0302029c0331196014c3ac822f020601e435987030fe60fcc5dc8d1d1775040e03c86b3073101e669c817480a72ac43ac80530d822e04031c6c1065e0d9c0ac906a80a72ac43ac8249048208bc064881d0daa00cc46586bd071a106c214862b0266123c21183e70dca014c2b0803b051a199468f810302dd014e35e86d50066232c40e80c90eb208bc20d8241071a10a4558862b00f2123c21182490266112c1ff81170dca1584153831d00a618e432c807100c6167c26c83bf02a6107c0f0431d845e106c315807907fe29141d28d3105220c72153c8cb071a0494293838b054d10a646988f50cf6249218ec38b063a407469c441b871a1c0c20884291092114c69d891b083517962b686448bc3104c208850b08a610fc34385af09fa2f7a151c2a3183d177e5ef8529181d13761c684dc8733406c1cc42a597222e141528b8a8bab2af459f8ab289bb2e1426e8b6889eb0a343ac44278aae175427a84268bab13d4052459586ce055c14b43218ca60d82141c249048200cc1418ab1026601042c9832107c61242156c40d06a50a0e82f8249048200cc1398341051a0d3c19f8ab1026601042c98321010a0f8c156820d192e056444f82828b2701ac160802e80e301c42c081ef0e85162644383668a5b20a423f451f896a184a191c62d064505d660f8bb5183605d45fb44f5993a25a20cfcb8f13ce067c60942c58b120b1405340d791da21e421280d689e315543da86db0d950b1606d82c50f510a965c782a5151d13765c58b5b07f211ba267c64f16e912b62de826686570cac34e8c40884f134c8028d37090901e60418079005a108a20ccd37201d09f62e0827c863b109c20c831c884f3dd46e984211eed106621384191ba90a8e5a482a315650d761ae82f88947177c243427d80d609f40448052894301d4149447d87ca407c512447b8b5e175447c85c688ef2f8c4888b2e88eb1a7434d83ea88e71aac491446b88221d9458e845309e9113e2df82c1858209d2220c0cb019a19a213ec66300d6187430d80d104f910a6381901d1092106a022c045199d108e2df832080c710a41488062883f0e7c1c68a7a883b14ac5ec406380c6107c7c6841d1f09107e21184191f3d0e4680e8c2087170e2c1c88bd888372d246108b850b2e306a1eec6b307970c6c50d901d0b360fd445643ab871640721ccc91b143230921c8c3f107ea2ed21c5c3f307ea2e6a1bdc29119410dd62c085a886bb1a9c62381e886af3494206805286a318ac029434d8ad2303a1a5c1030d05030e36a80c2866b16bc0b5c6b30df501e603c875b0106037c0b541818bf623ec23c865503010c8e36a876c864318ac19a82b0863b375c20d8f7a86130e9c14c42cb879604740b742ad8a5a244c294893c84ff09fc14c42a78eca270c5e3864f165d0a0e2f08aff0ee509fe146876f078909f62df8053203e19a213ac4490ea109366258fc0848b0b8c175862f1ab9085e31680e683d7130c2c941c98fc62f5a0c2c3f307ea2e4a08fc6090391046e18687528227109420f8f54821b12b438641038daa18ac67c4033a1d600ca07bc3f5107d01fe32a811a80670324019405d80ba0f32021c55b090d00ce02180328083022c22482ee80671d6403f80330d7a03dc31581a3079a421c28e804102062ac433f89910d0a) (ReplayFast.packedGroup 6 0x8bc26e8c4b02d640742d783ed0afa136427a44dd80820f5c1be44d98d561256687878c808b04fc2ae804111961acc0228527063e0fb424a8b7b09b9125646584590aee01046258b39092a203c58a8b0315aa22ec56f40458082232c35984d916f6312c59c8849008a2c0c56a9069077a30ea022c6b316f6104422982e90472246c02284f587e62ee226ec46f05d2011458744d988b201042bb8c4b16721f7424a8b15160633fc56f449585d208e41f68f19092a180226ac23905d22e3410944b184d63452257c2e900d9090610485a504821b1a252c757042214fc2aa8241894a082412044ab8472084a1b3cab513a62aaa1acc16302ba22941b08d7b04d209946c88179203e0382109c6b304250c161808832857f01046e242918fce1ee44ec41ff918e10d40ff41d580da18b42e94171987615a41cf8b711211056e318855b0d7614fc269803d0bb220ac0e98207090a12ac3678da4814314fc39a8265067200f42ad86c308f6028438e8d1502de054c08e818302b6087414881d502e2081c1828621076d075629f81551169056e13283391a2a0a4c0ad88b480ff11e40f2807e831f04fc45286c304d617ec2a880f90c8216f40c74191827e14fc0fe87f703221cd405b86a700ee07543c48d6700620afc3a843058b0e283a0d5c13f114a1aec361849504d60ff43208359086a0a2c114878d06ce42bc0a98305006206aa182c229060a0a9c1db421b849e0cac2aa853f07ae1ed418f86ab09da126410d821d117e17d42e8815302aa055c4df87b509da1a9c34e84ad0c020a62256c16f076d0cae2aa81fd027e1f640c840458aba04fc2fd826b052e0114195449584d604fc2be80b71fb2057c14944898aae061a1bac6d506e911d601e855b0d8611d223ec3f5147d096612c8b7088f7155c361853f007a11d638e87d104da1cd2082c4d502091186123805888bf099411f829488af1bf43e9831e88971a9434b8d1a80b301d402c44498daa18bc169879686170c2c34044418dbe038221cc6d505a611e2216d08f06cd10a61e682050d21094e012801304a508c63618d1506c617dc0a984ae80d70a3403541cf885210b4051845704e60b342a281cf1a3631fc1188c5a885b0a4401044298c6a157c35d813f18c2257445281f1085221440108c6f047e0a34245812302a220841b044298c02108c372442784d607442118c610d761b0c3208075084e0cdc40988c6884f074409f805102be059c68a8d7d10a5108e35288610f1907462ae813f02a607441b0441f8f3e16aa085c0db02a6042c1b3435f8c5e1d142c385d2867730cc64340998c6a174c2c388a10132122a198c28d0446215a133c6a50d461f0c3a481550e4501ae27188430c660f1c615851d10020ebc0708b6b0a361a6c320806a83b318d42e986610cbe060c0708105813604120c4c53f007a156c13586c30c821aec38e848b014205bc0c486d7066e099c39786ac83130edc3b08153029d05be06f830d1a9d053e1358d1502de01d414540a184d61e3445f83390f810166050814307fa0162063c1e9018e1a6c1af80ed005e12640bc8169039a4342076c3fb12ee112407640c783d2031c19d8151026a053c0bc40c783d21aec01780c707f625dc2248a4908e502662ad827507f6112416e848680ab1ec40fe8121187218b42af854f031204ec02a86970d260cc404c81d90819106e2c38d6c80ab18b42af900f091201543c4441784aa087437f44018c7a118c49b851f109106260c48131035d0fae44281c487cf1a64404433192ee283c15f802e827704ec599405580aa112420242fb86620bea1ccc39918b10cce13d890485431acc11c8fde80b716bc02d40fb857609d43f480fb0541036636a80d886630afc19942ed881a0bb2077c89b01de0cc42e8410182022dca1ebc7190ff90f3e2fd805c877f15a481b43b58fb628ea1d3c6390c890e661a1816a87231c742fd85f30aa213c21bbc6870f7d0dd62dc835486830e842cc429b853a200a0d6c5af0b3617242eb891a82db0d0414d8295078e1e0417183a9044501360d68781079a0f1c149804d06b605b21a5c62b0bf617721a0c62f13410cf62d682c18c5e0b0213ec3f31219011e10487570a7e011c0a9827c864b18e42e9431d89d61efa17ac5af0d150bbe11f84ac85b317046f042678b7a099a114c5bd045109d62df8274807b13b401e42cb8d662012163c89105e9044e08986f684cf0cf413342c584720b6207ec3d71239012e0b0804a81f7021c230409181f61ebc07e80908583317422f82b38c7222aa153c2651bc10a96145802f057e1b9a0a3c6a70d42169a00ac55d002a051c4b342838aba2052114c3390d7d06ae36183a7058e06ac11480df0a8509f610890f70ead01160b2804484c70ea45b5425f8ae60a4a124c96315822adc08e8360848316946a683c4846310e407241ff84da1afc68a88bf03c3054c41041c189a6168a03fc62b00fd031e36a80c6815b02b4216413d86ce05645584115811212c2089c0410d7a1c42056cad317222b4c0564103888e0382077c0411521035e0998141005d02f65a08529165d02b61898a8e814f13ac62c407183d22352033cdad01dd010635e88cb0082029c36b88c506622074361826b1a2a2ac43ac888f022a076c117824104920e7c1d98067086a055482e905f0a2a05641f282c508f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6a43c08168854f091c39e80ff8d660054839904d088603fa0f0c6330d8609ac2fd8641052a342c2458077114a2642091c0191196048c452810b03c20a942a087750e461cd41fe81ab847e099435881aa854b198c3008c291b3a1fea126c5770499078600c8123114a042c02c83fd03c20a2c2a0873503e708fc3264059914a156c66686ab09de122c02c864d06b90786465801902462294085860100820fb42bb8c4b1cfe057e359901d08de0d1c587410b8ab61aec361826b0c82122c33e8059036610d4017837506aa08a408584228247048c02088cb12da136c35986010aee312c00a8fb91cfe16bc7e1816b068e2c52091c0190002010435986c304d604b4320841108a6057c15281f303c2232c625831705f21b8c09141f384d607ca091c6b308261444208852702460c0c4f48b9110763052152c0010d8609ac32080190d760fb438c85cd045e0a4c03a8781080610d40f484a907b217dc46482e283c313b40f0848b0d6107ce12384a082bf09ac36180190c5e174c31c88cb025a1acc625864482472eec2f5806d18a634b205dc22f1436084c03640ab82861aec1fd8503051607cc258401d845e02aa00cc0190002010446580bb02be2dec3188577024604940a182a7054a0b8400e80438ab614b402142a58d6641cc7e9831b0efa312c152809f1bbe1e9c32241239196057c5bd8019000202ec62585770c62156c02086b3054e41cc2098fd30a220e4c09182e1055a1dd423f852710310ab65bd80410039048e35990731fa614f40918c67013d040e31882ad081a0af408182b0854f057c06c8018854b1acc83981231fa608e404f422382a20c840bc415f8032232c00080bb0082057c092896d03e31acc0559073045e3f4c2658aad157e274c55c415f9196000400c80bb008207c42a087750e461cd41f68b3f203a099435580410d6608bc0d582d91126057a0f8c5770d66312c30081af082239fc1f684530eea149c0e8891b13c6303c41d8b8a83a308bc1a384cb14ed057e036823906ce2aea05dc6c304d6190409680410d7602ec092814302be1b5c19b8d17118e04740ab81e9043e0a4a0afc6b320e63f4c09184ab013d02ee0968c4b0176229402086b320e63f4c208845303c2048c04f8b9f199904b62a087c681ff2ebc59389b910de2e9a05bcb3f095e175200cc96d003102ae359841108a6246c1098b0e8033232c02080ab003202dc059c1af016613d205bc135028601042fd843501f200b412a8728803302ac465800100820064359801501671acc2088453035e246c0af83f31525005600a8c0e803b0fb40d7401980821aec361826b0bf619042a885ef18961ca41eb81bb0dc61b741bd811315460c2400c80f9016612440a9801c8157000446580410156049405b8601035e1acc209851108221c1c22984db0aee312c0968fb902be3f0c1098b14816f04d40a180410d66312c05b82550672125205bc0410d7602dc36b8337118e13b428086e5054a18da055c4db0002232c02086b301fe08bc1eb8c490aee312c2088453015618042e68fb91c82246c22e8bb881571acc8398fd30822114c62586c304d602ac19b888f1a2e0e7c08e81bb0dc618842e986390ddd06ee35984d905f102ae13586c3045e1aec0d982f9062e1b7408980190b8e1aec2d686ad0dd202ac38441b389da078207fc8cb00821acc07f841108261c1c2888c4b099604b20d7c6b309ba11bc55c40ff9196000407f415f8472170c63e8ade825b148454740ff8082312c05b80bb80a2223a05bc6b320e641347e98c4b0aee136c091809f04723c547e189e9182a2d544378c02813f2c0c56a872b158901463598d0e800343ac0004045827e15043cc873500a208fc15b8768802304fc2ae86bb12ba07c405181b30c6a1b941f3844b10c204b2000c001008a08fc123813f045e157458d8010808b1164000855d0d76232c2bb8c4b008a02dc04f401b9e323dc473f8eff1d760f040dd801a816f18cc172855d0d7603fc015813f00a2088c0e882931042057a04fc601030e30a43318fc0808b09ac2138292800343ac000401597fa2ee425d8acc8003011409f804111961acc00080bb035e00c46b8809f016e0df42938a8f002a2ab20d7c22f0d66048c58d837c82472a3c552867b150502ee46586b3054e147a00ac569154a26a42364001808a1aec0008014813f04fc452855d07fa0bec20b83b3088e11c416340159196011404f812309de1aac34e8041027e157405d80b7002a099445f874916fa06ba0f0c6ab0d4e1a741358fd90f1a063e0b78c80802b341c00a81e8823718b427786ab0d4e1a8c34e86bb07fa1ff46b28417043a22fc2fa8447141e288408d4123845e04fc58d8ccc813f04fc452809f0516063c018812304ca0b620c7c09f031e06ac0f4409f827e01d41fe809e8357099465188bf03c217d20c7c1ab031e0a9c020813f199a0fb426e41ab854e01040d584ca854f15043cc87350d4e1aac1328ca303a222fc41082a70061132e2bb8c4b0c023c6411c8b151606132c587453d971e1cac5a9415f82be0d82290caad1526360c55f85910782148226ec6b305d211bc5874045827e157446586b309ba011428f854106fa1e643e383ed09ca268c0b986b320e611bc8268aa1103e153228fca8f154a2ab42369073073e0e848268a8318d20cdc32344dd8d66) (ReplayFast.packedGroup 6 0x7414a40199196000400c80398906014200cc01509060494020853f003202ec0ab8fd9018e1ed200cc53f04d600540a18135086a1b0c2aa86bb0daa006401c807702ae3f6427885f70cbe07bc26f403989060104135821b0525006613586c306c222fc0ab81130525005629f8555063e235400184830082005439a80a10c02099414a88bf045e08741cf881b053244cc00c86631852390c7a682d11ee50066353811b0766085a00ac4830a7e155418f83ed008206bc46a84ed0a7e155418f826b0082100c1eb84a08007064419540019196000400a896d0032050c00180390c660f3402e851d02c60584625857703ba1fec423806b009900e6271806100b2156c01c80d9075e09a412f857304fd00e6318806109c6050c421813512da127c2c9851b04ca00e403b857304760d5a01cc8430b26099400dc1250165000e00c801512da232c13983b906f210f438987832152006c00180a9013e198c614860108be1cd40b2850502c637ec7cb8f0300722622054c4e3026a0494361826b013202ec0b2816102ae00f40a7400392da000c054810c81570adc4b140a992da09cc2e7826b09b6042c054400389c625b41dc8c4b0aee000c021c4db021618047dc4003859a09cc2e786c304d60d7c26d810b00ee37bc79480031ec9006e00c88cb0086006c071812512da02aa071c96d04d6156c09280e30176059422b40bb84d6010405d829281c70104063c3ed016d010e00c80150002232c00d896d024a1acc02180ab808207c2021c62d0daa050c4b686bb13d602ac2278043189641cc145837508623f4c826878d09ca152c1cf8c3b17dd02ce020801d0525014602080b28033232c00a800100a2006442180c70ab618c407183cd00ba1fec1f3833104cd038e2ad84e31086018486880d9075e09a407140d98c62135c06c8c9d0d01038e27188bf078a1c8c102835881b318c426b80e10af21212063c0590c660f1c214851d108e098a02cc05900c30104361803784d61d3c2fd8641053201d412a8435005a03e200cc051002a25b4465827307720de421e87130f0642a486a87850866006406388a508c2018430086631852117c7408f730e6a00bc66b81511bf63af40b380371e05018623088a5059a09cc2e786c304d61904245802f0aee312c10780611ca608f478340c792da09cc26d810b021a173c13580a98aee312c7948f6505e2098200cc8cb002a25b40288019015218043318c29049902a64b6855b0d6627ac625841108a602a411785cd07da06ea054c6c304d6190445280a900ea0a2c017838f045102a613582928033014400a88cb12da042c26d80190219014600a88cb000201441a580d900b3210c0544051802a000402c88a500a22c6423084e3051607cc01781e9013743440bc4051802a25b446580590c5a229413983b906f210f4389878321520104028860104ae15dc6258e7f03a23c6404d8df900ea00ec2b984171ee23cc463682f1127e098204dccd71ee10146316896d0d8609ac3c985d31896161c10280510789016600a800100360b344b688cb04e60ee41bc843d0e2615ec3b984db021601643008e7702da3d9c66b8df100761e047958e3705e203a202cc4e312da09cc1dc8379087a1c4c361826b18960d7c2bb8e7501c601dc39d8dee803700544b684db1196042c00c8601189615dc7dc401984e60ee41bc87832152173c13589eb189615dc79482fd07a601847be8f43041e0e9200ac019018e2dec00d8059002a027c2ad80010d760104465867d013503b60a18499051609942ca40c78032006c02c8015013e04d40a188cb054a1504360803d0e6a122c14582650b11027e24f809f09da03b200ac0590036006400088cb018e03fc4658b7b0d6641cc7e98c4b002a2a240b440ff96f6048c07f40c79196000400c801b00b2031c4b6810d8cc6136c3008c291f7a042e7e1870f1829031e09a8143093e02a419b87e9021a06f2054c96d01fd027e09a81430932122c145864c80b3006c135809f00b217ec639847480b304b44658001003604d404f8019028610d407d80410d660c8c8398fd304d6042c02c803d02b204741b0863d073e30ec60a409f8032006c0a18135086a03ec13586c30002027c2fd85ef08be06cc07c8c570be631cc14c83d90f0202a417f409f8002232c00c801b028604d421a80fb013e031a07dc6c30d761b5c19b82ef0e99031e09688cb0d660104208845300b233c4063409f8d6603ec04f8123866e05d204fc12d008218bc13590731fa60c6c3be86c30ba61b5409a8143024a1aec0d9809f06ea231c1938349045e0b9430f84731ac20a5208ecc4b02b22dbc1b040fb8d76141c0c340c7975e26e45938ba70aca0c7200dc019023a156c35d867d1196048c5bd801b00320784000804101371acc62581a900b241cc7e98a8880b301b469689e7171e300407d8b52803704744528019024607845bd800104e6232c02c83fd0516026c2bb8c4b03e600bc0f481d702a205e411190d104d2031c0e6803b0035075e452802f03d2088c134828f018d06a64f18c0f17162d3c5fe80fb83ce14bc27581770acd026e31980fb057621ec38281d701360f6c176411d8032048c0f08b7b0002232c359811d082241cc24b8fd3002a03fc19b883d02d3110c5dd411d8032048c0f08b7b0002232c15380ff066e0aec1cd8705023a)) (q (ReplayFast.packedGroup 6 0x19d2007c009111e0e7c361826b006e120c00080411196016c040800e80eb139c27e400f8906010458a800f14ed016e5b48be515da2a6c11c807510da18e45f185d30c5a03e2004c8cb000200dc004805b023a05fc24186330d662da45ef8b2f0742110c5cd8b89106d047602d811d119600dc0bfc483008205861fa815f8d6611bc0358b0e82572b5409a8b0e823b00dc2418001119602de5b48bdf026a2f9202dc009006e09ac02d86330bf60d2c07f867f023a117c32d865d119201dc07081531a2a1f0c3fa405b9196000401b800901d2016a040c3f500d71acc80e831b068e166c3dd88b080b7120c13586c30d662da45f28b2f152a016c1c586350aae10040af8a7a80b7016c5f1861508c5016e0208aed0652243c166860b0c5e174c31c8de70dd612f426384b9109221345cd87e70f1e1c1c0ec85c5100619cc0db85b5061e0202004c009006e120c0008041119602dc02d806b15d9016e4658001006e002405b812b09060fd427382e91aa22ae4541805b0f6d04ae2418bdf00e72a6c2d78072816f120c02080ff071602dc576852b133103fe2fd833e816f06042fd80ff07ea060402080b681ff2da454d8b2f08ee2f8c1d083290b620e143938639058a1c045cd40f987162e6c25e86e0801300dc24180010082232c0048ad5162a2bb453b8ac50742003c587864300e9003e020848315aa1b0c13584e70a5601d417b86390c7a075456f4009919600dc2418001008200240358b6917be2f9454d8b2f07420f42004c8cb000200dc07c84830d8609ac07f800907ea14ac37c8b3a80130ca446580370906139c2c1804104e60fd429582cb05ee1be42d985b50012139c11c87c90fca1fb43f78fd3192a142c2b785471a0613ec0958127001e0e8418a86ed07860b6c2ba8738801f0de4478800e81f3120c361826b01fe010435980f90d2a14ac23540ff96d22f9454d8b2f152a08e418a88c317c601d431c85d30c5a0e2c5cd84bd0be101d64d789c680e30cdc1d48a6f0a6d01ae1fa81ae80c301041e7874f023a01d412a403791960104000806b16f60184421803701fe1acc5ef8b2f15da2f442d783290c1a2f1a01bc0410d860f3c01b406b91960004038806b20d6149c3ca816082f3139c69e416d87ea01620b0c00100c2232c038806b079a078c1e3839f20d6149c359816120e605a47e98d2f179505a635989e482cb130c16a416191162f3a035c9950f2a01aa0afc32517c505461fa80ba81ff26543ca40c78986255a035c545132a18045f28bdf00d603fa038c00111961acc62a87b30d6601c45f240198d6600641fa846f1196006c62a83f5008202ec06340199196006c62a804100320544573844315ad0546465801b18aa1acc23782e91531006e26d83ff0035053e3a583e0823b17ec685406180c20fd408e41438abe028c0e780911f4901860008061023a2dec02088cb132a1acc02c841313662c0a08ec00100c22dec4658b6911962f444ca80b38d660eb2039c23902d501860398061000204741fa80b28237139c08d40b381662d7c5e5813585ea12342e4884d10220072059c6b30166130c083411d80c20fd408e41238fba212406c411d8002047200fc01f0c7504763598b6701522f3a08dc5af0731044e2738a870069043632184110d5e29ea083c643185903fe4ca854517a22f7c20584c309e63e941cb8fb480e731540308001119603e41fa807280e32f44261807081f7122c14a40f987ea2f92030c06101d314ac3ca40e38a6a120206cc5690f1630ea063cafd155208e450e40bb8d660c6c3dd841108a617143438200812307940bf848680c30004030809101762d7c5e58cc50fca1f9c7e9880f003b190c00e40bb8d66130c3ce80b396c602a629783ac8123041c5ee406198aa018400088cb00e60004359841108a62654385407397a2130c5e886b300e32b345e3406b88162b847d24061919630540008be50a6a010458a80598d661d941a3846a80a31acc209816b108214441a183c10b2229fc2898cc2803f26c400f404d897620fa01cc53509ce24c200ec8c11a5d006e1c5810b0a8a26547c44019973209f40c284c3002b15a44a04003a03a0cd413e40018002155429f8241000214fc0018121002a1cd42ec801704ca056c11f81ab0526058446a40158002000c465853f0aaa0064319801b002a09a40268d3300a2158c147867f0c721acc3224015802a117c14c8075003a01c200dc4d10f461a0200ac01b003a23542778014803717ec2418293047e091c00d80708033232c0008003003209ac01c405182a607da026c5810876038200cc0190071007629f855502c2055c2d285ab06c2077c03940198a7e155436183908007000446580030032118429f803d05161cd40f98265047e120c0c486631852180412b8fad1f7e0a5c0d588d502ae146475e4019919600040018019090614fc2aa86b30c0200740a1804d093207a43da83ed07be104c381846f167e14244078bb9184e0b04612404d805a08fc38c889501d9007629f85550082235418f84ed07da2b84201815f1cde01d473d84211b4d006629f85550d761b0c135871d0c8206d400a814301f606cc3da84f107da02442fb82310d4a407411782e3060e091200ac53f0aaa235418f84ed0916128420140038002232c00c80030142120c29f873504ca005409280410c02) (q (ReplayFast.packedGroup 6 0x120c360800100122ac43ac80b3014e416455880c90d82149c0ac8a75073e1e54359846d177d02ce360905320b2056403840a78d8241640048ab1024a1b040ac8a75073e149c01980c920be000405380b30ad201e46a989c08167054435987f1107625e418c8816814f05943fc8b6680f701c40ac8605055101e63fc83bd119901c6197842d14e9017e1fc806a80131b04000896d00e2414c82c85270012017c03c807b07ea029c57e8d51081609e2053c3f506da2de44598d891aa101ee06a8a4e80f304ac51c405f8d82416482986b9078e0f3427183af040a057407081470a3602ec02f83f51aa21ef42298c85181a22cc036405f95c62f2c5e6823700f1002600480f3014e01c436090590a4e414c02f8d510f6e1ee4822803902462b4202fc6c120b2149c82983f5052221243ee836d046e35443de8453116610fc03d88e90d1215a40a780f71876017c2c784930609002607980a700e225b400486c120b2149c08e80b3159104762b486c120b2149c82986b9000208dc1b68b630816047436b833714da349c5ae8a1b1e2205345b2908f0fd104762d786c120b2149c3598b170652156420740f38d82416429383c7079a0e7c0f1888a81c708dc50d40a792da01c482986c120b2149c09780a700020fd40b680e31415029e00080b3144501c64b68001014e016403880f301d204aa079c0e9147101c62e78071023a14d407983f509ce354459289b301ee053c2b487b70f72213c26284b7208a048c61d852311de0c041c181c681e714d4079411d80e2047429786b3018d01c60a880010d6602a4511405992da1b04000906b0a4e01c4097813d02c2016483541618d662b8c5948237143640740b58bcd030a1a1c08887f1177e1efc4dd413d8f2a28e2097d06b0a4e1acc078412b95c60db45af411d95d60db45b341198c8606b4408867305020cca080cb1d0d0e116a079c3f518ee130c3d08949085d03c62b48d6312b22262004c0090d82416419786c1057e04f2066cc4502d5002600480f112da024c82986c120b2149c00080cd020202cc50e833516c5033607980b30199024e00086c120b2024c079810182020db450e8ae2820328745af40f3943a28e2049c527012602cc0798a1d16cd03ce079831301f31acc48f40f3943a2a12049c0931672203c80e847d11020fd451140f18d8225b401b905881271acc04989f081cb0e7c12c40cd8f2a288a02bc4a309b500268758008806f149c00080368013002429b906b0d82420429380570f2a1acc4dd8b290c9e2efa049c3f508d5015e59c884917420f2201bc037046a08dc3ca8a6a806f04043ca8118801300048358033049e1b0484086b903ea08140ae81670012414c0a38093006e0f1c1d7805701c202dc1388017005a101469583dd09ae15e412e4037812a08d411b8a73006e29aa049c0010d8241ac0ae86b90012414c0a3820503ea078c840852700ae024c05dca39164a2942049c6b31ac5015e0d1840d0c5603c2004d06b02ce058c10281f503c60004019824f0d8242042938cab0772232c30283c707520ebc0708009019a03cc2bb805701f100260f1824f06f210f438980bb0126106c004409387fe27245178e0f01ca36f202bc05711fe05a404981290fe1002605d8101203a11f40b48a1712f627d40048a50823308e44f841018f2a280a07ccf09050e36fa079ce4d050e3682066c6b31ac6025205dc6b3012a225c2a940b7816e258408c8db8816f0a0413b82851b81029e65580010c0901e6324807880eb18bc03a8ddf045e0bac172808d053a06943a0872680eb1de43bf8c9509361c9c0d2829d011a1a32039c2e705d608741314061867207ca028c62d019a111c2668484803b203c424801c806f0fd407140198a5e41c2000c051210e000406980c501160214013801301121acc01b807516f61b0484084e1080a097400c868d022a08bc1e540378002014401288cb18aa018401b405180a2000446584831786234c3598b31124a193c42f405180022f0c00080c501a601d45bd84e1119601cc0458085004e004c02080a7016e101412e80bb00a2035447e405182a216bc45388d70986014205dc907126609f405d40b792da01d2053c6b3117224e44af88cf0b5e0ca4306892080eb0004465807312ca010445e8bc311a60ca4053892480e7315401b85fb127a09ac36180d3004e408c2978cef029a249201bc973127a1acc2618acd1249000601b9087000101662938794801f0e2c626400984720402000c8cb000200dc004800f00b201cc03a8633066e120c05b8557020a20dc02d83e70c72064c48584b3026e1d8c079882b07da0574293836509ee0e7c62787b6816f0e2c020806b161e110c56f40758c66120c5ef844308162e6c2ab84d3020a20dc02d863917c607b430987f280e700dc241800f0002010446580b7010204ac58a405b8c6a155c19b82bb0fd21ea413a83b30e6e060c22389a7015d016600780370906000402088cb00ab05845ef807315d900c626980550061003e004803704d6223c68b83b3001e016431985fb0f3e1a1202cc009001e223c1cf80370906000446586b30f661acc5f28a7b0c7218f40978be2801f00dc24180010082232c007834b01fe0e2c02d805915be14ac51b40598d66104418d805908a61eec27f8a19068e01d202dc6b315da2a6c5f184110472) (ReplayFast.packedGroup 6 0x12c56a831101aa0484018404b900e008200bc8cb001200040148a1114ee08d412780210d66267c0258ad5062232d456f80d5002e00c2025c8cb001200a40008a1114ee08d40108047006328745764029804200a4000800900b2012c0908031006e03f446580010012017c49a40378c6604840fe80a309a604ec20c80648063232c000800900b200a4010804b024224d4018805f01f900c601080590052012c09080311196000400480cd18ce015401b84068097232c000800900b200a4010806b036a01a2014c8cb0002002402c80690052012c31980211196000400480590dea1acc35d8555191a202c327813c809700a44658001001201641c48609009601a604089348097008400480011196012c11b836d02322e2c23d8bb701f9012e010800900021acc02580fd097a0fcc2098411059e116c2848707067a101a025c0090002232c516847b026a2982014c8cb0002002402c80cd0dea01a446580010012016406680210aaa14fc26a40178a7e155435d863109a6176439a882b03a6081c0258685002e00a419c817d0c0e029421a81ff02061112035cbc5049e03ca034c0ab12690166843802180b2000400488cb004201a419b87470d6615a48398899209a0e7c1968a4315f101a6465800900b200043a3802115aa2b141d0806a8043000400480590e8e008403480750d6641ca03ac337001200044658fd3209a30ec1cf832d02e631a440540699196002400087470d6615a4034836d1952287a034c0010012232c20380e31459008602c80090002029c4658021066e21ec3f48173073e0a7c405402180b2000400487470042232c359806906da287c08e832910921e3c401829d11f629842d7911b09d6292a034c059001200044658069145a08dc0048059119601d450e8b6880eb1b54053876b004101a602c80010012008405386330e8e232c35986f500d201d42038a1b082a08bc11b83470a2e28b42e5808d05d501d619b87e9073e01ae3598d1880d3000400480590e8e232c37a8021014e18cc3598069080e286c20a822f046e0d1c1a185170ad628b450f85cb06d2200a034c8cb000200240108059014e01d437a86330e8e1acc38184150826084c0b588490ad6143c1a2806b06da01a459140758e8e1bd411b8347145a287c0f383a100e9029e00080090042232c07c80a682171acc0b58fdf0c8a16b45a140f9919600040048059019a2f140108a1b080e18ac3a38b391092286c20386b3082605ac28785ad0d0e1ba431c82b106a610c414e8c710542292c1888b74819b27fc1b68a8e80b3002446586b300b22c0c05dcaf7078d029e5088a77046a2c0c3598a1b082605ac036850f0d0e16bc5878479086231c457c4059a1d6008400480011196029c1e6820509c6110402e8059078e0e7c42180bb046e286c5a989e715ea300205dc6b31302287c3278a4a815704a425540a7817602765e2824f1436312c2bb8f190c0e1b0c049c07f16a6279c60086b306ee05aa010c0091196008458180930002052407c8b14812743ac465800900422c540008a1102322c3c36183a311960084004899f158a1acc3278af88043024c04e8021066e002400080a7046e2ce450d8849080e18bc3f482bb073e0332053c0a70012000446580811481029e004800111960e24359814c8043002404e8001014e024c46580ab0d661c0c20a8413109215ac28780211436084c0b5901d080e04941a2868707da18bc035836d16d20fe407e819716e901ae5168a1f0682200a010c22f046e2904035802107f203f2055c09d0126029c00480010aba1aec46583890e8e1acc2b48187135a101a04ec0a703f614dc04980a7013a232c000800903f602ac11b901d042604944ae838a81571acc5208a1f082a01ac2a483f9146a0084312895c813b07ec14188531976027408581e901560452085c13f0012000446588dd0c121c6408584db17e639dc1a38f16822b3f5c53e40a7814e04bc00080090e8e232c359811508220c6c11b84530f76046a097c0010012029c3a388cb0712024c359812f029b1b5c3a387fb0e0603f44078da90bd218e420382b90c5e0aec164412f91960004004812f0de904f650f836d164504be00488cb0d661c0c424812f06da133c591412f80120004465811d945a1cac50f411b9b6e2902053c09300120004465811b0d66286c59c816b082621242d686870a1e04ac05d8c4b023a029a095c9d513ce2734374862f05663f2a08ecc4b0246047448f412396821efc5f7411d8dd22264337839f0f9e20e208dc0090002232c359823714ce260420884970236287c4b18b19053a2d14532411b8d66104c287823714a621bc5254115842635143eb836d0252260207bc80f0eba0c4c16b867705b61c94212871b042a0a22049c009119600041278093162a284453b8313046a0352079c0ad01ab182478540bb8752092436183a28127232c0048001049e024a053cb5513d21efc6014093978a18242bb8c4b1e310166319890b08f2181a01bc6c300fd00263609059006e002401986c1156205641f18a74806f002406880c5002600940008253017600dc829800b014d00de3609059000201640048253022a25b42418037012502ee004800112da21ac43380bb20a6046c43e40bb80b225b4000800904a6120c08a822b187a024a053c271016d016624180588013)))) (q (q (ReplayFast.packedGroup 6 0x1540048029009225b4034405f8a6a017a034c6c10002016482990590a4e000c033c3ad00c900e65728b051366012c01c4065959e23844728b7f16c2017e2b489b30072329442787c50b42131425b83e118761ee43ef86511232163c0948c9a80b3295c584402980920024000802900ab2bec4d28b768053000400480490a5e00a44b68003075a266c5134051875a2d8200ec64300a21ad4083864514f6104438184c70e0e007433988db11be0de417981cb0f0501465718b5f0d6e0432027c58d0ffe2b2a024c00100122dec4b6800300922bec5bb8c09124e24ac5538bc9006b14ac2738d3d062a2c742088113006a0fdc1f780bf024e0d1c7e382db04320f5438b8725108101265bd80010a5e31540248c19170624545eb89b31982012e42785a10fbe0362024c0010a5e000c0634029951629c435b83ac80130004004906b0d8242040018c5520a6173c2938017032a2cd41cf80291792302404a8a4d154e139c3818415163a151c07b40298006346200bd06b0d82000484080030a4e02ec007cbc915f605e44e740098012003c5bd824e801f002412786c1210232ac000828d00060f3483585270002078c0ae8361073e005a004d0eb079a1b04840802916f641ac35c800102ce0f1c1cf83af0012012400780b680930fac0be4029800241ac36090810043000c29383c7079a0e7c0f18017a0e63f4c00b906913ca245200bcc091a5e3012007c27102120892004ca0912fa29346718a3a80071ad435b8ae48003232c0008009002e000c01280130eb208bc12880210e8a003a010c0010006009400488cb12ca005c009875904a2222408c8c2b12e5003e50d896e8007002400b80210006232c0148ab1028a003c3ac4029956205143ac86bd091208bc50d8be309fe1e52001c0030d86008400b832f00120004465803300be1dec6d6802915620afc2478d1506c6088410e815502a60564018879f076e03ac2d540318d8605ba014cdad0ef608bc82f80330d860cbc35e80ad11062ac415f848f1a2a055c0e2849d075634540ac815302aa08843618363095a087410f820b04b6060c2d44003802e0084000803100be08bc0148ab1028a0124001863304860cbc2ab858b0316134c1f3830b06c6012c18688448093002446580170002008402f802900a22ac40a286631852180c117804900aa00ec6fd8287009d01563318c291e6609ec02740519562051411786bd0912000a014c05f045e00c400b905f00420cbc00486bd0002232c3bd80690282051406b822100a200a402a80cb06fe016400184d3038218c4222405580aa19ac25984a70b4601662ab800280ab00a400188451b49014666f8dad0ef608bc36a80510c56369422a839500cd014630180ad00aa155c3168051141e1744386816b00b216bc5a74055a03a05ac2d78ce080970cbc6478070809329946898a408053180c056804e8043005c0108759045e2ac40928029001200c446580550c32051421c8a1b17c62e3c03c8c128043000402f877b045e002401888cb002e417c01486b314360084024889b091e049410e821f11f605cc0cf40498d86002446580011672212403f806a8043002400b905f11960004018802900be012c11780490042226a024ca1b0092019459c816b203a21242d78ce100d62e2c1a686310622042a032ca8f131e2ab454d8d591505012e117905f20ba012c3618c4b1436024a025cb3902d621242d78b8b181e1cac5a74049866a2982014c01720be002400b8031065e1af400088cb00922ac40928759045e092c12180550d8604cc30c8145086a00a436b80ef0ba214541ce83e505be0b7415a887f0ac209743338bc0805304dc62586b30096286c59c90730636212482687bb025600a409c84e90245015600b8759045e2ac400488cb028a00860928020809f198c02a40498012005c018832f0d7a000446580ad00be1dec6d680650d8601240a282bf1a2a055c0e290110939012601880090002017c032877b002e0cbc44d804f00da01240378d1503b60edc06f830d0c12264a037c26f06b631aa036c6c31b5a1dec0378435031e3452027c017065e226c018800911960004056805f00ca1b0c53c83630eee01bc1a7804f0c12388472f8f3b1ea63b141c0819b135501ae29e8dfd171d01a6558801680cb017c117803111960024359841102d61c1c2d78b8b181e309c4408ab880bf1d6400b40599ea63cec1c08ec50f5a1ddc06d80dd192e039c334805598523dca025cb41017a0eb459140318066005a014c9c3022e2cba010c6b302d60c6c34385af0f762f7c2ef84f8802f002400088cb002e021c0098023010a222445e8253046e0db447a8ac111a6008461b820910be01f4092814b1bbe08443bc89250ac641340bb8cf68043232c0008009002e22f4444836d11ea094c45e8889046e008404380d301a2033c042802903f60a0c4ca820312260e2c0804029985622f40438ac10139008649e80d3018a25cc30484e109863c5a00bc0171196002401480210d66421c56a803100962bb41fa8b3f00da105422d815f0ad61a246ca88fb05362b12025c0170062002446580210052421c56a86b30d7615540158ac5074211b457c40318012232c00080210052421c50886b30c122c540a48119161e119456f847b01d22bb200bc8cb001200040148a110042093c53b8235002e) (q (ReplayFast.packedGroup 6 0x44000801f09ce00d400d8fc5070e10da00dc9d11769005600780110002120c84381c30a7e003400a8533176a006c25e810700ed0056000800d002a1fac00dc001001a024c2368bf6802b070c30080770816190c7d28a491f7d003e0088001002a003c00d8c0912962ecc610892917ae3f1427389150f36218c413903706d6242418084930f7213040df810f153d006e00780150022006a00fc06b17b1007629c852917b1006e000899500363f1441387b9003a2ea44c58bc8803b02d41df400f8022000400a801d0002004400a8003001e2ea45e4898d0635003e00790eb002a004400f85fd0f8e149c010401f801e43ac00a804e801f00540088001001e00766048bb3039201345eb400f802a004400f86c5000209cc00e85fd0f8e149c000800f004300042b480b505aa16341cf87df111e119c2d084091655007e0008021002b0044000896d002a007c6048bb3038614bc25d8b35122a0e7c31f401f8022005426d896d000243ac03180b500da00ba00ac001002225b400f81c3002a018a017c60100ee102c7cf872d1f72159403a4015800201b42b482270029007e000801112da007c6048bb318422454228401f80120004008896d001a007c361826b13d61dc403e862f074e174a00fc0010086007c0174043800215dc30084db0ee236042bb8771155e010a01ec52f0095007e3b8801e805f14bc602401f8c862b2c42687070a5e31745d44011803e002400881fd12ba04c409286350aae028c048813b0002120c84381b5006a0414139802f0d8609ac21a85f70c7200f43ed806a807b0004241800d0bca2fda00fc0010022120c00f803520f22c2c4ee817917b100d6299841c805f00040e180770c86102c3008557001218d401786d700b6198c7df8d9b1f5a32dc0418ae1015d00be000802f00d6139c023402f96162e145ec8b4909ce019a00fc0090022421c0c48009002214fc39a823f04ca0ce401e84610002421c24181c3001a180414b81ab11aa03b40ab869b06c208b41cf82b700921844299868e80230024000801f00c20044604894b128e2c240e1804518aa00d45eb40118002002400f80610c6a157c0518091005e018c29781cf0022151404386c304d617cc32085bb01f5021e00080630a5e18d40a1840b00ef184460d40118022002203ac08717ed01862af80a303f62cd44ae81b1075204c45be402f8012007c017804518aa1ae4139800100c22bec5e48c0516ee14ac273806709922cf2033c40b0c86165c1d0884910961e3c2d085c901621c9c29286d91af10186004801f005e011462a804f8002000c2978066805f028c31a8b35022201ca00fc001003e013c03181c3098601842a2802f00db130c297856905aa089c049402f8a5e18040178fb508161cfc7d240618ab61aec000801f009e018c00680090ad219f419180610091018e5468c0a809f000400f827312da31540278c0917ae2c244ed852f02f1013e00086c5003900be5e9802f16fd0076027801d1809013e2b484c30a5e013c0328bd3005f275c6658b04803f00240008063001a007c4ca806d005e27ac03e8bf518122f5c58489db00ea2d1a036c06309c6000401786c304d619041af88a1040a01dc19d402f805e30245eb894b128e2c2401ac05f183100be4ca9079132a302c5ec89dd183615a401a89d2803f0024031800d000200bc00f89eb009201f40368c0880fb0004024877100c3089c2998d5b180d01264ee8b490c9e2fda00fc0010c02117c39a801f122a306403e8c1c803f007c2938fc5104a3f4c02487711595012660285690091007e6058c1b003e307a017c4e3163200bc361826b0c820262017c06108c207a404f88a5013600ba031c0010d824204010d06b18aa008200acbb5183612fc00a40478a663f144129045105a1234205868f0c86149407285da8013232c004403589ce212442587b90b4213e46608af28013002401a8063000202745858ab314b608cc4038001041214dc5a48329008e27745ec852b0585018e000848307d100d600080950012018c0478003013a2c2c0008bd909ce14ac01a80a5183603fc1c58b1c814b07f45ec852b09ce41cc58e9045071615fc66040a189ce15b407a892f0f8a0fb41c580b908d21d8a01ac001156630840008b85129e254c01a40938002024a047c0090ae2018e000806316f62c2c4ee808f17b214ac0bc408f80022dec04a8b0b13ba2acc0068b850012155429f815b176a023c20a8517014206941a38cb517ee0eec23640a183c60ef459085a480c7000404a8063000602745c28b0b12a6253c5598c21006a2f6204ec4830011018e00080950012018c5c2800d1566308418a809d0142029204ec0090002018c04a853f18422acc5c28315001a306c300840b013a02962328bb4813b00f412b8f5e812b00242418001161612945ec852b09ce34f440389dc81270e7c4478d388013232c004408796da0dbc57840818b0a0dcc1b88ace80ff29641b88b0880db09ac29d8fc5104a3f4c000817109d62fd2004c009000201b4605407d951210ac68e4075825220d4274406d80120004585852f00d901c61518c1f0b6e19245fc406f9366104a036c0090d6e03c4036404b930a1434025406d80020eb45c2406b94c62d82034c4c30339012629d8fc5105e1444431895903d500a6572836d16c1002602480090002) (ReplayFast.packedGroup 5 0x139458082df05ba357c1cf90590a4e32342b0825d096a005c27c87b71fa61dc4376401785aa2f22002c7590d8641642f385e3007609bc0008483028a417c36186bd0a4e05640b18a79073e0edc6ab80050c4e014c5b0879116ed00560008009008200840a28125002a0064008832f0c120afc00b8d14802b002401080110d860cbc00e80151a29007615f80088023002482f8010802f055c515401582b24162008c009065e0104000800f0022007400a8017156204940148019003f007c015c38d13ba04dc5fb856d0056062c0ba8bb51fd6307a015cd3915ea2d2200bc015001200440078041000200840928019003e00040048041002200540108125003200740078029002e0e3435e89dd18362e14188802b045e32d45da818b0aae030c038402b8eb20022014c0010052007c5c28bd900f2302a014ca27149a01e451d40219562002200ec0090022003c0208001156204940a28019003a007e1b987db16c100760048ab1028a0e340008c1b170a0434610401b9eda0a1c6fa4019876a296a00bca8b13ee0dcc559401581920022008c0090022010455880b30eb1004600486c100822ac403d8758801f00cc004c0010012120c007801101020fa2008d08700130064008800f0012000400b808100aa0fa4829896d002a007400d83f100990076273805500b2130c29786350146157c2b4883f0b1a0fb43ee88690f72015c27c81f9024a025a00dcb5914620db456d4019801e000400b808100aa0fa4297896d002a019401c836d10ea21c402f8a54802f43ac008c00f0002004400c808107d21b04829896d20b2149c00a805500ca00e41b680168033000400c83c7073e0f340f1800f003e1dc400d801d10b5007e00c8001002200241e383a907620ebc1cf83cd03c618cc00786b90d82414c835852702ba08140a380e10a3601cc046801f139e2f2459e8be702ee1dc427381a0803f1dc442d4019802200241e383b100020ebc1e681e300ba003c4b6800d040a1dc400c801b834e302a00cc0e10c0e196c0bd84b51071004600780010022069c475807e802300440008c0b0ad230840068018802f289c4be812900f10046000800f002e0154297896d0006004200ac029147500460378050801f232c0078b7b00022c2c00a8009002200ac60f8021003e00d4273801b09ce2dec000803701fe277460d81291a3a113427c402196f60004010402b8002003c5bd8015001200441a58c1b0816008400f803501422fda010c6bb0aaa048401589dd1a722d2457a8bf6802b421c008c00f16f600345bd8001181600440548b8480230f341e381e3073e15a4297885a801f003c8438483002a))) (q (ReplayFast.packedGroup 4 0x140048c550002003430b89548013421c00480050002250c4aa8005000224b42988fc5104a3f4c011801301120f8432489d30c7225141a8894c8013001406980c50116021401380230026009400086c118a225b45bd892d1286327c202894d09c2130c205825d10aa23da002c0090082003c008800520a60cbc00a86d70d421b741578125028a00a400b8d15046205640aa81b90b49005e00080090082003c008800520a6417c19782af028a049401482bf119600aa00ac00500220024020800f20a61b0c1978021024a05040998145005210d40c68015005a09b401f8d1506c605640aa8031083d005600080090082003c008800520a6051482f8125003200a419780d70eb2007c3bd4005801200840998011028210d4361832f00821af400a8619000a005c68a81570c12047c4e540178012010482f8021028a003c09280050002006409981410022005430c8759086a1b0c19786bd0076005c304811f00360f9431388b6802f1d6401d826f0082417c0a2812500521b0c19786bd0c12047c1f286270bda030465b862f0ccd0016004802100221b0c19780410d7a001468a81591ffe0aa2002c011001200840998141002a186421a800f0d860aac3ac826f0002120c82f8145005a0494361832f0d7a178c22480050dae32bc314862705a6) (q (ReplayFast.packedGroup 3 0x14001905f041a0cbc02086bd01a6031400980010192414c270800b0332004c473873300a5003e00280d3019e000c00483e3065e010406880c500021f341b186c10082003643b88e706e62552004c0330007002400280010006120c0074003801200140008003001a00140008b7b001d000e00480050002000c006c8af10ee0db44734003800a003400088e7125a253448080030a5201a2006c00500020034096800f915e239c1b78954801b001400088e7125a245c01e89428013002400280d301a2033c0628013000222bc43b82530d6e0dc44aa86c118a241ac49685270016003482980c7129900363e680b68013) (ReplayFast.packedGroup 1 0x1404580cf01a2000436b800700120eda000c00500060104004800b09060004006400b8006000400280410012003400786c30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37137 : (runProg 6 (evenMask 217) (s37137,get4 s37137 0) p37137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h46 h52 h54 h63 h64 h76 h88 h91 h94 h100 h107 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37137 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,Z5077,Z799,Z799⟩,⟨(R Z1760 u100 100),(R Z5833 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6913,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4175,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),Z5231,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7172 u52 52),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4568 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2169,Z6380,Z2169,Z2169⟩,⟨Z3326,Z7487,Z3326,Z3326⟩⟩,⟨⟨Z623,Z4919,Z623,Z623⟩,⟨Z1461,(R Z5639 u114 114),Z1461,Z1461⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6668 u52 52),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3570,Z7798,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5116,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),(R Z5860 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2766,(R (R Z6990 u52 52) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z292,Z4258,Z292,Z292⟩,⟨Z1027,(R Z5287 u109 109),Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z6180,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z7261,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4640 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1206,Z5518,Z1206,Z1206⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z6452 u88 88),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3384,Z7608,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4966,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u63 Z1557 63),(R Z5727 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2498,Z6734,Z2498,Z2498⟩,⟨Z3653,Z7826,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z892,Z5155,Z892,Z892⟩,⟨Z1895,Z5960,Z1895,Z1895⟩,⟨Z2829,(R Z7034 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z316 7),Z4377,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1070,(R Z5334 u114 114),Z1070,Z1070⟩,⟨Z2045,Z6248,Z2045,Z2045⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7303,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4675 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,Z5570,Z1288,Z1288⟩,⟨(R u76 Z2284 76),(R Z6518 u88 88),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3451,Z7672,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1623 28),(R (R Z5762 u109 109) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2551 121),(R Z6807 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3715,(R Z7852 u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u27 27),Z5185,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1946 u46 46),(R Z6024 u52 52),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2864,(R Z7127 u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),(R Z4445 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R Z5374 u109 109),Z1121,Z1121⟩,⟨(R Z2081 u100 100),Z6320,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3205 126),Z7457,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4702,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5611 u114 114),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R Z2396 u109 109),Z6612,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3519,(R Z7717 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z754,Z5048,Z754,Z754⟩,⟨(R u65 Z1698 65),Z5783,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z6861 u52 52),Z2645,Z2645⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R Z5082 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1765,(R Z5840 u114 114),Z1765,Z1765⟩,⟨(R (R Z2718 u100 100) u114 114),Z6932,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4184,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z993 u52 52),Z5240,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1976,Z6108,Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z7207,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4573,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5405 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z6404,Z2183,Z2183⟩,⟨Z3337,(R Z7519 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z631,(R Z4931 u114 114),Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),Z5644,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,Z6680,Z2463,Z2463⟩,⟨Z3585,Z7808,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5123,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1836 36),Z5869,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2771,Z7017,Z2771,Z2771⟩⟩,⟨⟨Z296,(R Z4282 u109 109),Z296,Z296⟩,⟨Z1041,Z5293,Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z6200,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R Z4650 u114 114),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5544,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2243 43),Z6472,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3412,Z7624,Z3412,Z3412⟩⟩,⟨⟨Z680,Z4975,Z680,Z680⟩,⟨(R u91 Z1580 91),(R Z5732 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2505 u128 128),Z6751,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3666,(R Z7830 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,(R Z5169 u109 109),Z904,Z904⟩,⟨Z1903,Z5976,Z1903,Z1903⟩,⟨(R u63 Z2836 63),Z7054,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4394,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1074,Z5342,Z1074,Z1074⟩,⟨Z2050,Z6268,Z2050,Z2050⟩,⟨Z3105,Z7378,Z3105,Z3105⟩⟩,⟨⟨Z485,(R Z4682 u114 114),Z485,Z485⟩,⟨(R Z1313 u30 30),(R Z5575 u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2313,(R (R Z6528 u52 52) u88 88),Z2313,Z2313⟩,⟨Z3469,Z7684,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R Z5031 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5768 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z6831 u88 88),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4150,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z948 91),Z5194,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨(R Z2876 u127 127),Z7153,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4449,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z5378,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z6332,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7465,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4713,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R u91 Z1392 91) u92 92),Z5615,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6624 u52 52),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3530,(R Z7726 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u12 12),Z5054,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5818 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6867 u52 52),Z2652,Z2652⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5086,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5847,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2738,(R Z6971 u88 88),Z2738,Z2738⟩⟩,⟨⟨Z268,(R Z4222 u109 109),Z268,Z268⟩,⟨Z1012,Z5264,Z1012,Z1012⟩,⟨(R u7 Z1986 7),(R Z6128 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z7227 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4582,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1193,Z5412,Z1193,Z1193⟩,⟨Z2188,Z6424,Z2188,Z2188⟩,⟨Z3353,Z7549,Z3353,Z3353⟩⟩,⟨⟨(R Z650 u109 109),Z4941,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1487,Z5650,Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),Z6692,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3593,(R Z7813 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z873,(R Z5142 u114 114),Z873,Z873⟩,⟨Z1871,Z5902,Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z7024,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4294,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1049,(R Z5300 u114 114),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6216,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7283,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4655,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1268 121),(R Z5559 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2248 43),(R Z6488 u52 52),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3424,(R Z7630 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z702 u94 94),Z4986,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u91 Z1585 91),(R Z5738 u114 114),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2512 57),Z6767,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7837,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z913 u114 114),Z5174,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1921 u109 109),Z5996,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u63 Z2843 63),Z7088,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4414,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z5347,Z1079,Z1079⟩,⟨Z2064,Z6284,Z2064,Z2064⟩,⟨(R Z3121 u92 92),Z7389,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4686 u114 114),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1339 u94 94),Z5581,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6580,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,(R Z7701 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z739 71),Z5037,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R (R Z6837 u52 52) u88 88),Z2626,Z2626⟩,Z3737⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4165 u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z966,(R Z5202 u114 114),Z966,Z966⟩,⟨Z1957,Z6056,Z1957,Z1957⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7157,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4461,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5391 u109 109) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6344 u52 52),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3317,Z7473,Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4722,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1409 28),(R Z5628 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2417 63),Z6640,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3546,(R (R Z7730 u52 52) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z785 76),Z5063,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1723 36),(R (R Z5823 u109 109) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2662,(R Z6876 u52 52),Z2662,Z2662⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),Z5110,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1820 36),(R Z5854 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6981,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4236,Z288,Z288⟩,⟨(R (R Z1021 u88 88) u92 92),Z5272,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u7 Z1993 7),Z6154,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z7243 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4631 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1200,(R Z5513 u109 109),Z1200,Z1200⟩,⟨(R u43 Z2198 43),Z6436,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3373,(R Z7564 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z654,(R Z4946 u114 114),Z654,Z654⟩,⟨(R Z1497 u94 94),Z5714,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2487,(R Z6709 u52 52),Z2487,Z2487⟩,⟨Z3610,Z7818,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,Z5150,Z882,Z882⟩,⟨Z1885,Z5926,Z1885,Z1885⟩,⟨Z2825,Z7030,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z311 7),Z4304,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1056,Z5305,Z1056,Z1056⟩,⟨(R u36 Z2036 36),Z6232,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7289,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,Z4664,Z476,Z476⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5563 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u36 Z2256 36),(R Z6508 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3441,(R Z7639 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z5010,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z6793,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3708,(R Z7846 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z87,Z4058,Z87,Z87⟩,⟨Z917,(R Z5180 u114 114),Z917,Z917⟩,⟨Z1928,Z6012,Z1928,Z1928⟩,⟨Z2855,Z7117,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R Z4438 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5366,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2076,Z6300,Z2076,Z2076⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7435 u88 88),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4695,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1381 91),(R Z5602 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2390 126),(R Z6596 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z7708 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z5043 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5777 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6856,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4170,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z973,Z5222,Z973,Z973⟩,⟨Z1963,Z6076,Z1963,Z1963⟩,⟨Z2910,Z7166,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z361 71),Z4535,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5395 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),(R Z6360 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3321,Z7483,Z3321,Z3321⟩⟩,⟨⟨Z615,Z4911,Z615,Z615⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5633,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6656,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3563,Z7777,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z795 76),Z5068,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1729,(R Z5828 u109 109),Z1729,Z1729⟩,⟨Z2697,(R Z6881 u52 52),Z2697,Z2697⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,Z5078,Z800,Z800⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5835 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2714 u114 114),Z6916,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4176,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5233,Z982,Z982⟩,⟨Z1973,(R Z6096 u52 52),Z1973,Z1973⟩,⟨(R (R Z2929 u88 88) u128 128),Z7195,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4570,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z5401,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z6384,Z2171,Z2171⟩,⟨Z3331,(R Z7488 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z624,Z4921,Z624,Z624⟩,⟨Z1464,(R Z5640 u114 114),Z1464,Z1464⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨Z3581,Z7799,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5117,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1829 36),Z5863,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2767,(R Z6991 u88 88),Z2767,Z2767⟩⟩,⟨⟨Z293,Z4262,Z293,Z293⟩,⟨Z1032,(R Z5288 u109 109),Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z6184,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),Z7265,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R Z4642 u109 109),Z436,Z436⟩,⟨Z1207,Z5519,Z1207,Z1207⟩,⟨(R (R u43 Z2212 43) u59 59),Z6460,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4968,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1563 63),(R Z5728 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2501 u128 128),Z6740,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3656,Z7827,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,(R (R Z5166 u109 109) u114 114),Z895,Z895⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨(R u63 Z2830 63),(R Z7036 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4389 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1071,Z5336,Z1071,Z1071⟩,⟨(R u36 Z2047 36),(R Z6252 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7340,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4676 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1290 28),(R Z5572 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2287 76),(R Z6520 u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3452,Z7679,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5764 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2570,Z6814,Z2570,Z2570⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z943 u27 27),Z5187,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6028,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2872 u127 127),Z7145,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z334,(R Z4446 u114 114),Z334,Z334⟩,⟨(R (R Z1123 u88 88) u94 94),Z5375,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2082 u100 100),Z6324,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z3207 126),Z7461,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4703,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5612,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2401,Z6614,Z2401,Z2401⟩,⟨Z3524,(R Z7723 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z758,Z5049,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5784,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6864,Z2646,Z2646⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,Z5083,Z804,Z804⟩,⟨(R u43 (R u36 Z1773 36) 43),(R Z5841 u114 114),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨Z2719,Z6942,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4200,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z999,(R Z5241 u114 114),Z999,Z999⟩,⟨Z1977,Z6112,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7220,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4574,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5406 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z6408 u88 88),Z2185,Z2185⟩,⟨Z3341,(R (R Z7520 u52 52) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z646,Z4932,Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),Z5645,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,(R Z6684 u52 52),Z2472,Z2472⟩,⟨Z3586,Z7809,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5124,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5878,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u126 Z2800 126),Z7018,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z297,Z4286,Z297,Z297⟩,⟨Z1044,Z5294,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6208,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,(R Z4651 u114 114),Z460,Z460⟩,⟨(R u57 Z1253 57),(R Z5545 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6476,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3413,(R Z7625 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z683,Z4977,Z683,Z683⟩,⟨Z1581,Z5733,Z1581,Z1581⟩,⟨(R Z2506 u128 128),Z6752,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3668,Z7831,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z5170 u109 109),Z907,Z907⟩,⟨Z1909,Z5980,Z1909,Z1909⟩,⟨(R u63 Z2839 63),Z7068,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4405,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1075,(R Z5344 u109 109),Z1075,Z1075⟩,⟨Z2054,Z6272,Z2054,Z2054⟩,⟨(R Z3118 u128 128),Z7382,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z491,(R Z4683 u114 114),Z491,Z491⟩,⟨Z1322,Z5577,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6532 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,Z7686,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R Z5032 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5769,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R Z2585 u54 54),(R Z6832 u88 88),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z952 91),Z5198,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1952,Z6044,Z1952,Z1952⟩,⟨(R Z2877 u127 127),Z7154,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4450,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5379,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6334,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7469,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4714,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u91 Z1393 91),(R Z5625 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u63 Z2411 63),Z6628,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3531,(R Z7727 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z780 u12 12),Z5057,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R Z5819 u109 109),Z1706,Z1706⟩,⟨Z2658,Z6870,Z2658,Z2658⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z5102,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5848,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6974,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4224 u109 109),Z269,Z269⟩,⟨(R (R Z1017 u88 88) u92 92),Z5266,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7234,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4584,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1195,Z5413,Z1195,Z1195⟩,⟨(R u43 Z2190 43),Z6428,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨Z3355,(R Z7550 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u109 109),Z4942,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1490,Z5710,Z1490,Z1490⟩,⟨(R Z2479 u64 64),Z6700,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3594,Z7814,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,Z5144,Z875,Z875⟩,⟨Z1874,Z5906,Z1874,Z1874⟩,⟨(R u126 Z2813 126),Z7027,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4295,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,(R Z5301 u114 114),Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z6220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7286,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z469 76),Z4656,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),(R (R Z5560 u109 109) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6492,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3425,(R Z7632 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z703 u94 94),Z4987,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u91 Z1590 91),(R Z5740 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2515 57),Z6785,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3679,Z7843,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z914 u114 114),Z5176,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1922 u109 109),Z6004,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2848,Z7104,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4416,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5348,Z1082,Z1082⟩,⟨Z2070,(R Z6288 u52 52),Z2070,Z2070⟩,⟨(R (R Z3123 u92 92) u128 128),Z7392,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4687 u114 114),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5582,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),Z6584,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3498,(R (R Z7703 u52 52) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),Z5038,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5774 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6848,Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4166 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z970,Z5203,Z970,Z970⟩,⟨Z1959,(R Z6060 u88 88),Z1959,Z1959⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7160,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5392 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6348,Z2136,Z2136⟩,⟨Z3318,Z7479,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4724,Z599,Z599⟩,⟨(R u28 Z1412 28),(R Z5629 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6644,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3547,(R (R Z7732 u52 52) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z788,(R Z5065 u109 109),Z788,Z788⟩,⟨(R u36 Z1724 36),(R (R Z5824 u109 109) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2663,Z6878,Z2663,Z2663⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z5111,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),(R Z5855 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2746,(R Z6983 u88 88),Z2746,Z2746⟩⟩,⟨⟨Z289,Z4240,Z289,Z289⟩,⟨(R (R Z1022 u88 88) u92 92),Z5275,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u7 Z1995 7),Z6168,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7244 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4633 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,Z5514,Z1202,Z1202⟩,⟨(R u43 Z2200 43),Z6440,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3375,(R Z7584 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨(R Z1498 u94 94),Z5715,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2489,(R Z6710 u52 52),Z2489,Z2489⟩,⟨Z3616,Z7823,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z5151 u114 114),Z884,Z884⟩,⟨Z1888,Z5930,Z1888,Z1888⟩,⟨Z2826,Z7031,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z312 7),Z4306,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1058,Z5307,Z1058,Z1058⟩,⟨(R u36 Z2041 36),Z6236,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7290 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4666,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5564 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u36 Z2259 36),(R Z6512 u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3443,(R (R Z7641 u52 52) u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1611 28),Z5748,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),(R Z6795 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7847,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4103,Z88,Z88⟩,⟨(R Z938 u27 27),(R Z5181 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1931,Z6014,Z1931,Z1931⟩,⟨Z2857,(R Z7119 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),Z4441,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5367 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z6304,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3197 126),(R Z7437 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4698,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1384 91),Z5606,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2391 126),Z6600,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z7713 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z5044 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5779,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2638 u52 52) u59 59),Z6858,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,Z3758⟩⟩,⟨⟨⟨Z194,Z4171,Z194,Z194⟩,⟨(R u28 Z975 28),(R Z5227 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1965,Z6080,Z1965,Z1965⟩,⟨Z2916,(R Z7168 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z362 71),Z4562,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5397 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z6368,Z2160,Z2160⟩,⟨Z3322,(R Z7484 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z618,Z4914,Z618,Z618⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5634,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6660,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3564,Z7778,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z796 76),Z5069,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1743,(R Z5829 u109 109),Z1743,Z1743⟩,⟨Z2699,(R Z6883 u52 52),Z2699,Z2699⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z801 76),(R Z5080 u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5838 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6918,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4178,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),Z5237,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1974,Z6100,Z1974,Z1974⟩,⟨(R (R Z2930 u88 88) u128 128),Z7198,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R Z386 u88 88),Z4571,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1169 71),(R Z5403 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6392,Z2177,Z2177⟩,⟨Z3333,(R Z7490 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z625,Z4924,Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5641 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2459,Z6673,Z2459,Z2459⟩,⟨Z3582,(R Z7801 u52 52),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5120,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1831 36),Z5864,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2769,Z7009,Z2769,Z2769⟩⟩,⟨⟨Z294,Z4274,Z294,Z294⟩,⟨Z1034,(R Z5290 u109 109),Z1034,Z1034⟩,⟨(R u71 Z2012 71),Z6188,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),Z7267,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,(R Z4644 u109 109),Z440,Z440⟩,⟨Z1208,(R Z5534 u109 109),Z1208,Z1208⟩,⟨(R (R u43 Z2213 43) u59 59),Z6464,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3386,Z7615,Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4971 u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u63 Z1569 63),(R Z5729 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2503 u128 128),Z6741,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3658,(R Z7828 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z901,(R Z5167 u109 109),Z901,Z901⟩,⟨Z1898,Z5968,Z1898,Z1898⟩,⟨(R u63 Z2833 63),Z7046,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4390 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,Z5338,Z1072,Z1072⟩,⟨(R u36 Z2048 36),Z6260,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3071,(R (R Z7351 u52 52) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z482 76),(R Z4680 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1291 28),(R Z5573 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6521 u88 88),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),(R Z5029 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5765 u109 109),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6816 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4124,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z945 91),Z5188,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6032,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2873 u127 127),Z7148,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4447 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5376 u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7463,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4704,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5613,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R u43 Z2402 43),Z6616,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3527,(R Z7724 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z762,Z5051,Z762,Z762⟩,⟨(R u65 Z1701 65),Z5786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z6865,Z2647,Z2647⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,Z5084,Z808,Z808⟩,⟨(R (R Z1813 u100 100) u107 107),Z5843,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2731,Z6943,Z2731,Z2731⟩⟩,⟨⟨Z247,Z4201,Z247,Z247⟩,⟨Z1000,Z5243,Z1000,Z1000⟩,⟨(R u7 Z1981 7),Z6116,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7222,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5408,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6416,Z2186,Z2186⟩,⟨Z3351,Z7539,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u109 109),Z4933,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1484,Z5647,Z1484,Z1484⟩,⟨(R (R Z2475 u46 46) u64 64),Z6688,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3589,(R Z7810 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5125,Z859,Z859⟩,⟨(R (R u36 Z1842 36) u52 52),Z5890,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 Z2806 126),(R Z7020 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z298,(R Z4290 u114 114),Z298,Z298⟩,⟨Z1046,Z5296,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z7275,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4652 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1254 57),Z5547,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2245 43),Z6480,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3415,Z7627,Z3415,Z3415⟩⟩,⟨⟨Z689,(R Z4983 u109 109),Z689,Z689⟩,⟨Z1582,Z5734,Z1582,Z1582⟩,⟨Z2507,Z6757,Z2507,Z2507⟩,⟨Z3671,(R Z7832 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,(R Z5172 u114 114),Z911,Z911⟩,⟨(R Z1919 u109 109),Z5984,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 Z2840 63),(R Z7084 u88 88),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4408,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5345,Z1076,Z1076⟩,⟨Z2058,Z6276,Z2058,Z2058⟩,⟨(R (R Z3119 u92 92) u128 128),Z7385,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z493,(R Z4684 u114 114),Z493,Z493⟩,⟨(R (R Z1336 u92 92) u94 94),Z5578,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6572,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,(R Z7687 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R Z5034 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5770,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6834 u88 88),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R Z4160 u109 109),Z141,Z141⟩,⟨(R u91 Z958 91),(R Z5200 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,Z6048,Z1954,Z1954⟩,⟨Z2878,Z7155,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),Z4458,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5380,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6338,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7470,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4715,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1405 28),(R (R Z5626 u109 109) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6632,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3534,(R (R Z7728 u52 52) u88 88),Z3534,Z3534⟩⟩,⟨⟨Z782,Z5059,Z782,Z782⟩,⟨Z1712,(R Z5820 u109 109),Z1712,Z1712⟩,⟨Z2660,Z6874,Z2660,Z2660⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5107 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z5850,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6977,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4232 u114 114),Z270,Z270⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5269 u109 109),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u7 Z1990 7),Z6148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7237,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4626 u109 109) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5415,Z1197,Z1197⟩,⟨(R u43 Z2194 43),Z6430,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3357,Z7558,Z3357,Z3357⟩⟩,⟨⟨Z652,(R Z4944 u109 109),Z652,Z652⟩,⟨(R Z1495 u94 94),Z5712,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6704 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3595,(R Z7815 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,Z5146,Z877,Z877⟩,⟨Z1876,(R Z5910 u88 88),Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z7028,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4300,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,Z5303,Z1051,Z1051⟩,⟨Z2030,Z6224,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7287,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4658,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),(R Z5561 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2253 36),(R Z6500 u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3427,(R Z7634 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z704 u94 94),Z4989,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u91 Z1591 91),(R Z5741 u114 114),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2516 57),Z6786,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3689,(R Z7844 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u114 114),(R Z5178 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1923 u109 109),Z6008,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2852,(R Z7107 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5350,Z1088,Z1088⟩,⟨Z2071,Z6292,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7423 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4688 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1378 91),Z5584,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2386 126),Z6586,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R Z7705 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),Z5040,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),(R Z5775 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6849,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4167 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z971,Z5204,Z971,Z971⟩,⟨Z1961,Z6068,Z1961,Z1961⟩,⟨(R (R Z2902 u54 54) u64 64),Z7164,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4464,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5393 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z6352,Z2145,Z2145⟩,⟨Z3319,Z7480,Z3319,Z3319⟩⟩,⟨⟨Z602,Z4904,Z602,Z602⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5630 u109 109),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u63 (R u43 Z2420 43) 63),(R Z6648 u52 52),(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3548,Z7769,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z790 76),Z5066,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1726 36),(R (R Z5825 u109 109) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2664,(R Z6879 u52 52),Z2664,Z2664⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5112,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1823 36),(R Z5857 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2758,(R Z6985 u88 88),Z2758,Z2758⟩⟩,⟨⟨Z290,Z4244,Z290,Z290⟩,⟨Z1023,(R Z5285 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6172,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z7247 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4634 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,Z5516,Z1203,Z1203⟩,⟨(R u43 Z2202 43),(R Z6444 u52 52),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3378,(R (R Z7586 u52 52) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z663,Z4948,Z663,Z663⟩,⟨Z1499,(R Z5725 u109 109),Z1499,Z1499⟩,⟨Z2491,(R Z6712 u52 52),Z2491,Z2491⟩,⟨Z3619,Z7824,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,Z5153,Z885,Z885⟩,⟨Z1893,Z5942,Z1893,Z1893⟩,⟨(R u63 Z2827 63),(R Z7032 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4308,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1064,Z5308,Z1064,Z1064⟩,⟨(R u36 Z2042 36),Z6240,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7292 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4668,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),(R Z5566 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R Z6514 u88 88),Z2280,Z2280⟩,⟨Z3445,Z7663,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R Z5015 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1612 28),Z5750,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2548 121),Z6798,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7848 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z5183,Z940,Z940⟩,⟨Z1937,Z6016,Z1937,Z1937⟩,⟨Z2858,(R Z7121 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),Z4442,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,Z5369,Z1108,Z1108⟩,⟨(R Z2078 u100 100),(R Z6308 u88 88),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3198 126),(R Z7440 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4699,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1385 91),(R Z5609 u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u126 Z2393 126),Z6604,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,(R Z7714 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z5045 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5780,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z6859,Z2643,Z2643⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4172,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R Z5229 u114 114),Z976,Z976⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R Z2925 u128 128),Z7169,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4564,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5398,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z6372,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3324,Z7485,Z3324,Z3324⟩⟩,⟨⟨Z620,(R Z4915 u114 114),Z620,Z620⟩,⟨Z1447,Z5636,Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u127 127),Z6661,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3566,Z7788,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z797 76),Z5070,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1756,(R Z5830 u109 109),Z1756,Z1756⟩,⟨Z2701,Z6887,Z2701,Z2701⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z802 76),Z5081,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5839 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6928,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4182,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),(R Z5239 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1975,Z6104,Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z7201,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4572,Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z5404 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6400,Z2180,Z2180⟩,⟨Z3335,Z7498,Z3335,Z3335⟩⟩,⟨⟨Z628,(R Z4929 u109 109),Z628,Z628⟩,⟨(R (R Z1470 u30 30) u61 61),Z5643,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,Z6676,Z2461,Z2461⟩,⟨Z3583,Z7802,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z5121 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1833 36),Z5866,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2770,Z7012,Z2770,Z2770⟩⟩,⟨⟨Z295,Z4276,Z295,Z295⟩,⟨Z1038,(R Z5292 u114 114),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z6192 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z450,(R Z4649 u114 114),Z450,Z450⟩,⟨Z1235,Z5540,Z1235,Z1235⟩,⟨Z2242,Z6468,Z2242,Z2242⟩,⟨Z3388,Z7623,Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4973 u114 114),Z679,Z679⟩,⟨(R Z1574 u27 27),(R Z5730 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2504 u128 128),(R Z6746 u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3663,Z7829,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z902,(R Z5168 u109 109),Z902,Z902⟩,⟨Z1900,Z5972,Z1900,Z1900⟩,⟨(R u63 Z2834 63),Z7052,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1073,Z5341,Z1073,Z1073⟩,⟨(R u36 Z2049 36),Z6264,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z7373,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z484,(R Z4681 u114 114),Z484,Z484⟩,⟨(R u28 Z1302 28),(R Z5574 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,(R Z6524 u88 88),Z2310,Z2310⟩,⟨Z3458,(R Z7683 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5030 u109 109) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5766 u109 109),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6825,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4128,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z5190,Z947,Z947⟩,⟨(R (R Z1950 u46 46) u54 54),Z6036,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),Z7149,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4448 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5377,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6330,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u63 Z3231 63),Z7464,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z590 76),Z4709,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5614,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R u63 Z2404 63),Z6620,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,(R (R Z7725 u52 52) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z774,Z5052,Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5817 u109 109) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6866,Z2649,Z2649⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5085,Z811,Z811⟩,⟨(R Z1814 u100 100),Z5845,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z6951,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4221 u109 109),Z267,Z267⟩,⟨Z1006,Z5245,Z1006,Z1006⟩,⟨(R u7 Z1984 7),Z6124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z7225 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4581,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1191,Z5410,Z1191,Z1191⟩,⟨Z2187,Z6420,Z2187,Z2187⟩,⟨Z3352,Z7543,Z3352,Z3352⟩⟩,⟨⟨(R Z649 u109 109),Z4935,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1485,Z5648,Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),Z6690,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3591,Z7811,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z5138,Z864,Z864⟩,⟨(R (R u36 Z1844 36) u52 52),Z5898,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2807 126),Z7021,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4292 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1047,(R Z5298 u114 114),Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6214,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2965,Z7277,Z2965,Z2965⟩⟩,⟨⟨(R Z462 u12 12),Z4654,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5549,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6484,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨Z3422,(R Z7628 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z701 u94 94),(R Z4985 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u91 Z1584 91),Z5736,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7834,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z912 u114 114),Z5173,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1920,(R Z5988 u88 88),Z1920,Z1920⟩,⟨(R u63 Z2842 63),Z7087,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4412,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R Z5346 u114 114),Z1077,Z1077⟩,⟨Z2059,Z6280,Z2059,Z2059⟩,⟨(R (R Z3120 u92 92) u128 128),Z7388,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4685 u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5579,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6576,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R Z7700 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),(R Z5036 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5771,Z1659,Z1659⟩,⟨Z2613,(R Z6835 u88 88),Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4162,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u91 Z961 91),Z5201,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1955,Z6052,Z1955,Z1955⟩,⟨Z2888,(R Z7156 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),Z4459,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5390 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6340,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7471,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4716,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1407 28),(R Z5627 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2415 63),Z6636,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3545,(R Z7729 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z783 u12 12),Z5060,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1714 36),(R Z5821 u109 109),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2661,Z6875,Z2661,Z2661⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),Z5108,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1819 36),(R Z5853 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6979,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4235,Z287,Z287⟩,⟨(R Z1020 u92 92),(R Z5271 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),Z6152,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z7241 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4628 u109 109) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,Z5511,Z1198,Z1198⟩,⟨(R u43 Z2196 43),Z6432,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3372,(R Z7559 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z653,Z4945,Z653,Z653⟩,⟨(R Z1496 u94 94),Z5713,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2485,Z6708,Z2485,Z2485⟩,⟨Z3596,(R Z7817 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R Z5149 u109 109),Z879,Z879⟩,⟨Z1879,Z5918,Z1879,Z1879⟩,⟨(R Z2821 u114 114),(R Z7029 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z308 7),Z4302,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,Z5304,Z1054,Z1054⟩,⟨(R u36 Z2035 36),(R Z6228 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7288 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z473,Z4662,Z473,Z473⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5562 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2254,(R Z6504 u88 88),Z2254,Z2254⟩,⟨Z3428,(R Z7636 u88 88),Z3428,Z3428⟩⟩,⟨⟨Z705,(R Z5004 u109 109),Z705,Z705⟩,⟨(R Z1603 u127 127),Z5743,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),Z6788,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z7845,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z916 u114 114),(R Z5179 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨Z2854,Z7115,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),Z4432,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5363,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2072,Z6296,Z2072,Z2072⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7433,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4693,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1379 91),Z5598,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2388 126),Z6592,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z7707 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z5042 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R Z5776 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6852,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4168 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z972 28),Z5206,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7165 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4532 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z5394 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z6356,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3320,Z7482,Z3320,Z3320⟩⟩,⟨⟨Z609,Z4905,Z609,Z609⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5632 u114 114),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6652,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3550,Z7772,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z791 76),(R Z5067 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1727 36),(R (R Z5826 u109 109) u114 114),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2665,Z6880,Z2665,Z2665⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5113,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),(R Z5858 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2761,(R Z6987 u88 88),Z2761,Z2761⟩⟩,⟨⟨Z291,Z4246,Z291,Z291⟩,⟨Z1025,(R (R Z5286 u109 109) u114 114),Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z6176,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7260,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4636 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1205,Z5517,Z1205,Z1205⟩,⟨(R u43 Z2207 43),Z6448,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3382,Z7605,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4950,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5726 u109 109) u114 114),Z1553,Z1553⟩,⟨Z2495,Z6727,Z2495,Z2495⟩,⟨Z3620,(R Z7825 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z891,Z5154,Z891,Z891⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨Z2828,Z7033,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z4369,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,Z5310,Z1067,Z1067⟩,⟨Z2044,Z6244,Z2044,Z2044⟩,⟨(R u121 Z3046 121),Z7293,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4674 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5568,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2281 76),(R Z6516 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,Z7669,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z5017,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5761 u109 109),Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6803,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3713,(R Z7851 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u27 27),Z5184,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6020,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2863,(R (R Z7126 u52 52) u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),Z4443,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,Z5371,Z1109,Z1109⟩,⟨(R Z2079 u100 100),Z6316,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3204 126),(R Z7443 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4700,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1387 91),Z5610,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u126 Z2394 126),Z6608,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R (R Z7716 u52 52) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),Z5047,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,Z6860,Z2644,Z2644⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4174,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),Z5230,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1971,Z6086,Z1971,Z1971⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z7170 u52 52),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4566 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5399,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z6376,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3325,(R Z7486 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z621,Z4917,Z621,Z621⟩,⟨Z1459,(R Z5638 u114 114),Z1459,Z1459⟩,⟨(R (R Z2452 u107 107) u127 127),Z6664,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3569,Z7793,Z3569,Z3569⟩⟩,⟨⟨Z798,Z5071,Z798,Z798⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5832 u109 109),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2710,Z6910,Z2710,Z2710⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37137 ok37137)
