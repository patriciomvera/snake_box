import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s30046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144000075715018763) (lf 90117) (lf 90117)) (node (lf 11544076450) (lf 8634031095177303195712) (lf 11544076450) (lf 11544076450)) (node (lf 7315529803) (lf 8191264172823892541452) (lf 7315529803) (lf 7315529803)) (lf 1007699)) (node (node (lf 80999653353768227677749252) (lf 116557292945492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1144040757645852758) (lf 7449468971) (lf 7449468971)) (node (lf 972894631594852500) (lf 828750302432985110) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907)) (node (node (lf 5704425491) (lf 100066027552796) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 936830091722391560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843357) (lf 7674728328156437577760) (lf 1843357) (lf 1843357)) (lf 3309873)) (node (node (lf 10537361549) (lf 1144037459110920232) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 972885277557686280) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 909828291207708714) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 1335431) (lf 128652189450280) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 6051252713483388846100) (lf 7449731147) (lf 7449731147)) (lf 8121147479)) (node (node (lf 1187979) (lf 704523) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401685) (lf 855785094336987158) (lf 5973401685) (lf 5973401685)) (lf 3293453)) (node (node (lf 5838725143) (lf 9371900838335818137628) (lf 5838725143) (lf 5838725143)) (node (lf 12752142490) (lf 101165404733448) (lf 12752142490) (lf 12752142490)) (node (lf 140202833862815) (lf 828759099465662500) (lf 140202833862815) (lf 140202833862815)) (lf 3350935)) (node (node (lf 10805829787) (lf 1035922479141011500) (lf 10805829787) (lf 10805829787)) (node (lf 116561655931012) (lf 6272559594774731063308) (lf 116561655931012) (lf 116561655931012)) (node (lf 58830516477995) (lf 936856486981271620) (lf 58830516477995) (lf 58830516477995)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 981884783385329718) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 139651399532616) (lf 15772000427) (lf 15772000427)) (node (lf 6510223433) (lf 7969732111551181389844) (lf 6510223433) (lf 6510223433)) (lf 206716307161176)) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 450611) (lf 972862190162477082) (lf 450611) (lf 450611)) (node (lf 8120901705) (lf 7969930271034297679894) (lf 8120901705) (lf 8120901705)) (lf 3162395)) (node (node (lf 5972860937) (lf 94563771711528) (lf 5972860937) (lf 5972860937)) (node (lf 140200686117039) (lf 882795691481792520) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738332016672) (lf 7969876235535350530084) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162443)) (node (node (lf 6510092321) (lf 8486403093894271664182) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 7969669056758351577100) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 7674737355146901635140) (lf 7315742765) (lf 7315742765)) (lf 3416479))) (node (node (node (lf 2751537157) (lf 12886007872) (lf 2751537157) (lf 2751537157)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 999900282278887444) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529118)) (node (node (lf 1543675923) (lf 1144050653854679160) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 882782497342062600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844702937114) (lf 7010501426313609642016) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227943)) (node (node (lf 8043492070650799079562) (lf 116554004594728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 972874282441244680) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 882806693175001126) (lf 6913024035) (lf 6913024035)) (lf 3408215)) (node (node (lf 2885984291) (lf 8486484158687564480566) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013061) (lf 8191102043237306908684) (lf 119311039013061) (lf 119311039013061)) (lf 17114718415) (lf 139647037456395)))) (node (node (node (node (lf 286731) (lf 100059182333963) (lf 286731) (lf 286731)) (node (lf 11544076420) (lf 119859653066816) (lf 11544076420) (lf 11544076420)) (node (lf 7315529741) (lf 5903633724897170210836) (lf 7315529741) (lf 7315529741)) (lf 679987)) (node (node (lf 702640716170477700) (lf 1008922873824018516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 6125057705276382412822) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 696341) (lf 8043645193033766928412) (lf 696341) (lf 696341)) (node (lf 136902151184567) (lf 720658405899026440) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 7969885240535582031904) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 720662262378037388) (lf 17046683688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 972886377069330440) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7969885246033140170794) (lf 131407143526599) (lf 131407143526599)) (lf 3391851))) (node (node (node (lf 1597579) (lf 954857684640038923) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1008916274136924232) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 7305631310497920057364) (lf 14027448523) (lf 14027448523)) (lf 8523800631)) (node (node (lf 1695889) (lf 136347495612427) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 139654620758136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 972878684648833046) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 86871553228934) (lf 1116978477548617756) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 747685501624123400) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 882806693040783396) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473729)) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 7231790286609372577804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 936857586492899398) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 14227783764) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 828753600833699860) (lf 15101206735) (lf 15101206735)) (lf 16712130777)) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 891820486613844036) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930377) (lf 7453223280784909303834) (lf 136904298930377) (lf 136904298930377)) (lf 3293467)) (node (node (lf 1261056276323008520) (lf 1116987273641295912) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 17114325175) (lf 999889283538255880) (lf 17114325175) (lf 17114325175)) (node (lf 15101321377) (lf 7969930278730879074340) (lf 15101321377) (lf 15101321377)) (lf 3490125)) (node (node (lf 123708011454623) (lf 8043735279319965663286) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 7969687071156861091852) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 7969930296323065118788) (lf 69826438291535) (lf 69826438291535)) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 1116998269764829248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634470564) (lf 1008926169741606998) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531272257522516036) (lf 7453367392674450538516) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140204310388959)) (node (node (lf 5570224147) (lf 954848888546983964) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 972854491231649800) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070923) (lf 6494001599448057430048) (lf 14967070923) (lf 14967070923)) (lf 3375401)) (node (node (lf 15944730714125) (lf 1144030862041055272) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 111063023042568) (lf 106115624272048) (lf 106115624272048)) (node (lf 1053968771877191842) (lf 972878685722574886) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3391835)) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 7674611223571009454092) (lf 972891882211819716) (lf 972891882211819716)) (lf 140203773485231) (lf 954848891969896476)))) (node (node (node (node (lf 548899) (lf 116553870016523) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 9150593972437638709312) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254454881517580) (lf 7231799298206673846292) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 2023603)) (node (node (lf 139275) (lf 1117009263874179083) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 9150639022727563657306) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 7969732112650693017622) (lf 65426780905495) (lf 65426780905495)) (lf 3383707)) (node (node (lf 954848892909928580) (lf 109961632350236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 101165136265224) (lf 16644513974) (lf 16644513974)) (node (lf 53332690001951) (lf 8781623044573571514400) (lf 53332690001951) (lf 53332690001951)) (lf 3408183)) (node (node (lf 4228128799) (lf 9150404810258172526636) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 999913472794427400) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 7969849220534656024624) (lf 1892553) (lf 1892553)) (lf 3162479))) (node (node (node (lf 7158066364012550996100) (lf 864791193073483830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 119860189937736) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893198023) (lf 6125057704176870785044) (lf 13893198023) (lf 13893198023)) (lf 17114800375)) (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 82471626653704) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 7453367393773962166294) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 2214780949) (lf 8486511165991677591580) (lf 2214780949) (lf 2214780949)) (node (lf 69823350956063) (lf 936836688792256520) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144036915530023070) (lf 972878685588357156) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162439)) (node (node (lf 14966579351) (lf 139649520484396) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 7969660049559096819724) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411765419) (lf 936859785516154954) (lf 131407411765419) (lf 131407411765419)) (lf 3449251))) (node (node (node (lf 73735) (lf 1144014369970962486) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 119860995244116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 828759098391920660) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905708208312)) (node (node (lf 10805715085) (lf 15435874315) (lf 10805715085) (lf 10805715085)) (node (lf 20669939732) (lf 999917872787210328) (lf 20669939732) (lf 20669939732)) (node (lf 136354006204616) (lf 882806692369694746) (lf 136354006204616) (lf 136354006204616)) (lf 3440925)) (node (node (lf 10404368998033136959498) (lf 12214255656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833759) (lf 891803990382395400) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272273) (lf 8781623046772594769956) (lf 15101272273) (lf 15101272273)) (lf 3342673)) (node (node (lf 864779649745649808) (lf 9371900852629469298742) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852041) (lf 6125057699778824273932) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538181550126) (lf 7969903275824812474438) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441023))) (node (node (node (lf 352267) (lf 981894675969933323) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 1144034160575987798) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311307530437) (lf 7674737328758622568468) (lf 119311307530437) (lf 119311307530437)) (lf 140204243271902)) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 738671705165299720) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 828755800662294560) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 1279039888305635340) (lf 126450683002920) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115221553312) (lf 130854232637448) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 7305793449980110340134) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 11476983971) (lf 8043681241621995257920) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 7453277316283856453644) (lf 129206509461699) (lf 129206509461699)) (lf 1958065) (lf 981870489734168604)))) (node (node (node (node (lf 1204357) (lf 327687) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 139650862661696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 8191029990041315360788) (lf 6376005711) (lf 6376005711)) (lf 135255098540210)) (node (node (lf 385031) (lf 119852807929867) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 7305658333195195957270) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 116558702747780) (lf 116558702215196) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819259547) (lf 999881586956746760) (lf 12819259547) (lf 12819259547)) (node (lf 105785658228184424664121374) (lf 7969741127546529169444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244351)) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 954873085387358340) (lf 5682263784414951669772) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 8191327243009885143088) (lf 1925227) (lf 1925227)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 9150593976835685220424) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 7231862348601457147924) (lf 16040714439) (lf 16040714439)) (lf 17114783927)) (node (node (lf 1695903) (lf 1117012563415990362) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 101165002874900) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 7674737329858134196246) (lf 8120901717) (lf 8120901717)) (lf 3375385)) (node (node (lf 5972959255) (lf 139648446742556) (lf 5972959255) (lf 5972959255)) (node (lf 11732696719070564040734) (lf 765702099425329160) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332689952801) (lf 7969849213937586257956) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 4362346525) (lf 8486367065097252634678) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177416278150) (lf 828744804203675660) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857655943338) (lf 1071978769453793374) (lf 130857655943338) (lf 130857655943338)) (lf 3187075))) (node (node (node (lf 1237127) (lf 105558888153099) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 9150593983432754987092) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 882806691967041556) (lf 6107619411) (lf 6107619411)) (lf 1007725)) (node (node (lf 14027071633) (lf 16644137080) (lf 14027071633) (lf 14027071633)) (node (lf 30239992635415) (lf 738667307118723080) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 972878684917268506) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 14698127515) (lf 12885426216) (lf 14698127515) (lf 14698127515)) (node (lf 175926223028272) (lf 792726996127137800) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 7305703377987562766374) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473749)) (node (node (lf 1008911880453079184) (lf 1035927976699150390) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512069) (lf 7453223273088327909388) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 8781650087062056714310) (lf 16040943823) (lf 16040943823)) (lf 100064618266635))) (node (node (node (lf 1400971) (lf 1035937874518523976) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 15435874390) (lf 4228259887) (lf 4228259887)) (node (lf 14564368581) (lf 7969930269934786052116) (lf 14564368581) (lf 14564368581)) (lf 1148553160883421374)) (node (node (lf 12013756563) (lf 7822239228152575868956) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 855765297221763080) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843419) (lf 936849888300892192) (lf 1843419) (lf 1843419)) (lf 3178801)) (node (node (lf 88521223397517) (lf 1035947767908483112) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 999903577189629960) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 7969885243834116915238) (lf 15504007367) (lf 15504007367)) (lf 3375457)) (node (node (lf 1351717) (lf 8043735284817523802176) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 7453340366678639755276) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1007735) (lf 1053928081825431563))))) (node (node (node (node (node (lf 286725) (lf 94567060045864) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 9150539929242110165056) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436432397) (lf 8781559983183671934988) (lf 5436432397) (lf 5436432397)) (lf 1007667)) (node (node (lf 95118293082253) (lf 116554004594699) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1144050653250650198) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 7305631311597431685142) (lf 48934106587207) (lf 48934106587207)) (lf 3252619)) (node (node (lf 237589) (lf 8633895967397272535068) (lf 237589) (lf 237589)) (node (lf 9076626847213796245654) (lf 972858889278226440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745053) (lf 7969876233336327274528) (lf 1745053) (lf 1745053)) (lf 3375413)) (node (node (lf 88521223348365) (lf 15435874344) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 999906875724562440) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 936849888971980842) (lf 16577781959) (lf 16577781959)) (lf 3539297))) (node (node (node (lf 1597575) (lf 136348502523944) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 8486457146985404858440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 6125039689778361270292) (lf 6375989319) (lf 6375989319)) (lf 8121147447)) (node (node (lf 1187975) (lf 126452897726550) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 139653412798566) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348809) (lf 882806692101259286) (lf 53332287348809) (lf 53332287348809)) (lf 3162383)) (node (node (lf 5838921751) (lf 981870486714236956) (lf 5838921751) (lf 5838921751)) (node (lf 12752076954) (lf 891797393312530440) (lf 12752076954) (lf 12752076954)) (node (lf 140202699612367) (lf 7305703376888051138596) (lf 140202699612367) (lf 140202699612367)) (lf 3375425)) (node (node (lf 10805829783) (lf 1116987273641639980) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 6493920523659648335884) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 972885284000301124) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 981884780365135883) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 9150639012831959007304) (lf 15772016811) (lf 15772016811)) (node (lf 6510223377) (lf 8191093040436098662420) (lf 6510223377) (lf 6510223377)) (lf 25233924214)) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 417827) (lf 101165808181280) (lf 417827) (lf 417827)) (node (lf 123709622493385) (lf 8191327228716233981974) (lf 123709622493385) (lf 123709622493385)) (lf 3195163)) (node (node (lf 5972959241) (lf 1008900880973791272) (lf 5972959241) (lf 5972959241)) (node (lf 140200686117023) (lf 891802890870751240) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401054597152) (lf 7674737337554715590692) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195211)) (node (node (lf 53330676293649) (lf 8633977046484216512566) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 6051225687487578062860) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 7969885260326791331908) (lf 892973) (lf 892973)) (lf 3441021))) (node (node (node (lf 4899020805) (lf 12885426187) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 1071957876316946452) (lf 981901281160872082) (lf 981901281160872082)) (lf 14093884496544902529086)) (node (node (lf 1812111379) (lf 819740897712603164) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 891789696731021320) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 7969732118148251156512) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260711)) (node (node (lf 1286173) (lf 981901273039798312) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 104465953177608) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 891813892429758502) (lf 15772475619) (lf 15772475619)) (lf 3424599)) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 828755799320117260) (lf 14027399365) (lf 14027399365)) (lf 17114718383) (lf 819740903148535836)))) (node (node (node (node (lf 548875) (lf 105562176487464) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8634058116775067467840) (lf 1368103) (lf 1368103)) (node (lf 7315431437) (lf 6051207677487115059220) (lf 7315431437) (lf 7315431437)) (lf 13651140118577370775602)) (node (node (lf 774698310208405636) (lf 14227767307) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 6493992586751244533782) (lf 52232641470535) (lf 52232641470535)) (lf 3449251)) (node (node (lf 5704491029) (lf 8265006121918684200988) (lf 5704491029) (lf 5704491029)) (node (lf 12886417590) (lf 738672804676943880) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701915) (lf 8191246169420499304480) (lf 69825498701915) (lf 69825498701915)) (lf 3506485)) (node (node (lf 1302559) (lf 1144050653250650152) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 999907975236206600) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 855785096081817648) (lf 135805726941383) (lf 135805726941383)) (lf 3441003))) (node (node (node (lf 1335443) (lf 981879282806915083) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 13422477384) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 7674566191972782178324) (lf 14027448519) (lf 14027448519)) (lf 7986798679)) (node (node (lf 1302667) (lf 139647037456470) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 9372063008604333998182) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401673) (lf 999900282413105174) (lf 5973401673) (lf 5973401673)) (lf 3293455)) (node (node (lf 100065692762246) (lf 8265123215508996046876) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356211743) (lf 792721498568917000) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621479582) (lf 891813892295540772) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3506497)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 7305577262904345001996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 972886383511928902) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1053958868151484500) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206729) (lf 7305658332095684329492) (lf 15101206729) (lf 15101206729)) (lf 16712130745)) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 972885279906660420) (lf 1466531) (lf 1466531)) (node (lf 1117015867454554312) (lf 828753601236353050) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326235)) (node (node (lf 1269787) (lf 1144008871808172072) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 792724797103849480) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 8191291207615796346916) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 106113677893777) (lf 8265096208204882935862) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852101) (lf 6272613637970259607564) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 8191291225207982391364) (lf 69826438291503) (lf 69826438291503)) (lf 3359103))) (node (node (node (lf 1138699) (lf 1144019867529101376) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 14630469718) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 7674728321559367811092) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 140204310388927)) (node (node (lf 10134659219) (lf 1008892084880736284) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 675621309442588680) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070875) (lf 828753601639006240) (lf 14967070875) (lf 14967070875)) (lf 3457321)) (node (node (lf 18143888187405) (lf 119852807929896) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 114361557975048) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 999900283486847014) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7969759128750899150860) (lf 1663051) (lf 1663051)) (lf 140203773452495) (lf 954848888546885643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 126456722931776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 7305586274501646270484) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 253969) (lf 1144030862645379156) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 9371999951612480929882) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 8191093041535610290198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 116558702747794) (lf 954848888681562140) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 882787994900283400) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 828753601907441700) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 6375612447) (lf 105564659515436) (lf 6375612447) (lf 6375612447)) (node (lf 5704851525) (lf 999917870841004040) (lf 5704851525) (lf 5704851525)) (node (lf 16711999689) (lf 7305793455477668479024) (lf 16711999689) (lf 16711999689)) (lf 3244399))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8634058121173113978952) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 6493992585651732906004) (lf 14966972619) (lf 14966972619)) (lf 16712130791)) (node (node (lf 1433735) (lf 14630871130) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 666609718919331852) (lf 12953460911) (lf 12953460911)) (node (lf 6510288981) (lf 7674728322658879438870) (lf 6510288981) (lf 6510288981)) (lf 3277079)) (node (node (lf 1543675913) (lf 126454307012636) (lf 1543675913) (lf 1543675913)) (node (lf 11732417495893667069982) (lf 972865486348091400) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 999900283352629284) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 14966841503) (lf 7822284278442500816950) (lf 14966841503) (lf 14966841503)) (node (lf 927851487757353094) (lf 8191020978444014092300) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 972891881070067792) (lf 129207851638955) (lf 129207851638955)) (lf 3473785))) (node (node (node (lf 188423) (lf 900825487650652224) (lf 188423) (lf 188423)) (node (lf 59926672416805) (lf 9150566961834990714964) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 7305703368091958116372) (lf 1728595) (lf 1728595)) (lf 1040507)) (node (node (lf 11879456909) (lf 15704342539) (lf 11879456909) (lf 11879456909)) (node (lf 169328146415636) (lf 1071975466825269336) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354476007624) (lf 891813891624452122) (lf 136354476007624) (lf 136354476007624)) (lf 3490077)) (node (node (lf 10671595675) (lf 1035927976698888232) (lf 10671595675) (lf 10671595675)) (node (lf 9371810785588483047582) (lf 936839987327189000) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101272225) (lf 8781650068370359042084) (lf 15101272225) (lf 15101272225)) (lf 3375445)) (node (node (lf 1008894837821505680) (lf 981884780365398070) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12101460473106039095364) (lf 6272631652368769122316) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110621361574202983892762670) (lf 7969930297422576746566) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506559))) (node (node (node (lf 614411) (lf 1008916276754251848) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 15033172054) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 7969885233938512265236) (lf 14295916741) (lf 14295916741)) (lf 140204243271870)) (node (node (lf 10403111059) (lf 1144000075715117084) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 747678904554258440) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 7969786161343779700768) (lf 122610245066907) (lf 122610245066907)) (lf 3326251)) (node (node (lf 1279038238836817932) (lf 136347495612456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 891817184522125320) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 7674728331454972461094) (lf 65427854647335) (lf 65427854647335)) (lf 3277151)) (node (node (lf 12013854883) (lf 8265042170506912530496) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 7969786150348663422988) (lf 129207314800843) (lf 129207314800843)) (lf 16040730801) (lf 981870486713761803)))) (node (node (node (node (lf 1335429) (lf 1105960) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 9371981922920320254016) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 6125012668180596998164) (lf 7449747535) (lf 7449747535)) (lf 2023543)) (node (node (lf 647199) (lf 123154362794070) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 7969741119849947774998) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 1237015) (lf 8486457122796149047324) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 738675003700232200) (lf 12819194011) (lf 12819194011)) (node (lf 105785658223678075989245982) (lf 8191102056431446442020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277119)) (node (node (lf 4228112407) (lf 9150539918246993887276) (lf 4228112407) (lf 4228112407)) (node (lf 109964384813188) (lf 5903624713299868942348) (lf 109964384813188) (lf 109964384813188)) (node (lf 59930565173323) (lf 972881985465417790) (lf 59930565173323) (lf 59930565173323)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 954863182198259723) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 126457259802696) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 7305649324896429572116) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 1695919) (lf 1117012562409111563) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 972858891627593748) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 7969885235038023893014) (lf 66526963769417) (lf 66526963769417)) (lf 3408153)) (node (node (lf 5972877321) (lf 9150638988642703196188) (lf 5972877321) (lf 5972877321)) (node (lf 12953575607) (lf 792723697592205320) (lf 12953575607) (lf 12953575607)) (node (lf 53332287299617) (lf 8191210142822503530532) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 6509830173) (lf 8633941017687197483062) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 7231799293808627335180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207784521898) (lf 7674737351848366751806) (lf 129207784521898) (lf 129207784521898)) (lf 3219847))) (node (node (node (lf 1368199) (lf 981890280943468608) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 9371954912317672259668) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 891813891221798932) (lf 14698586323) (lf 14698586323)) (lf 25502367852)) (node (node (lf 14027202705) (lf 17046683659) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 747674506507681800) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7453340374375221149722) (lf 50033349713947) (lf 50033349713947)) (lf 3309861)) (node (node (lf 10671579283) (lf 954873077803057192) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028256) (lf 101166881308680) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 7674638259462424887334) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 1008911880453062800) (lf 1144014369366655030) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311039013063) (lf 7969732107153134878732) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943791) (lf 8191327260602071187536) (lf 16040943791) (lf 16040943791)) (lf 116557292929035))) (node (node (node (lf 1663115) (lf 1053952273296474184) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 15704342614) (lf 7449485359) (lf 7449485359)) (node (lf 14564368533) (lf 8191327227616722354196) (lf 14564368533) (lf 14564368533)) (lf 3162371)) (node (node (lf 14161240211) (lf 819740899860201500) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 882786895388639240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794261) (lf 972878685319921696) (lf 1794261) (lf 1794261)) (lf 3211569)) (node (node (lf 10805813403) (lf 15033172008) (lf 10805813403) (lf 10805813403)) (node (lf 5570617411) (lf 891820483057057800) (lf 5570617411) (lf 5570617411)) (node (lf 15504007335) (lf 7969930279830390702118) (lf 15504007335) (lf 15504007335)) (lf 3408225)) (node (node (lf 3020234789) (lf 8265096213702441074752) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173196812426) (lf 7305793435686459179020) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 974947) (lf 1116978478555529244))))) (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 548869) (lf 548869)) (node (lf 11074289796) (lf 12885606464) (lf 11074289796) (lf 11074289796)) (node (lf 5033730061) (lf 8191327223218675843084) (lf 5033730061) (lf 5033730061)) (lf 811091)) (node (node (lf 95118293049477) (lf 981901276059746388) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 7969714098252183502870) (lf 52232775721031) (lf 52232775721031)) (lf 3293443)) (node (node (lf 5704491029) (lf 7822284264148849655836) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 999880487445102600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159933780124) (lf 8191237162221244547104) (lf 123159933780124) (lf 123159933780124)) (lf 3391797)) (node (node (lf 10805813397) (lf 15704342568) (lf 10805813397) (lf 10805813397)) (node (lf 15235326147) (lf 909835981346619400) (lf 15235326147) (lf 15235326147)) (node (lf 16577781927) (lf 999900283755282474) (lf 16577781927) (lf 16577781927)) (lf 3424615))) (node (node (node (lf 1204363) (lf 139647037456424) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8634031099575349706824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 828750302298767380) (lf 7449731143) (lf 7449731143)) (lf 8523800679)) (node (node (lf 1302673) (lf 128649974693899) (lf 1302673) (lf 1302673)) (node (lf 35737416572945) (lf 136355146301546) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 891813891356016662) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 1008892084881113116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11946770586) (lf 909811792090447880) (lf 11946770586) (lf 11946770586)) (node (lf 140202699612319) (lf 7969786163542802956324) (lf 140202699612319) (lf 140202699612319)) (lf 3408193)) (node (node (lf 12819112095) (lf 119858310889516) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 828743704692031500) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 999906881764573252) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 981901273039814740) (lf 15771984035) (lf 15771984035)) (node (lf 12396644407632502259728) (lf 8781388850795878055956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307161176)) (node (node (lf 2214731785) (lf 1035951068658057312) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 972868787232243750) (lf 1499315) (lf 1499315)) (node (lf 136904298930389) (lf 7453205266386399789082) (lf 136904298930389) (lf 136904298930389)) (lf 3244315)) (node (node (lf 1261056276323024916) (lf 11543085096) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12819292335) (lf 936838887815544840) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 7969885242734605287460) (lf 15101321433) (lf 15101321433)) (lf 3342667)) (node (node (lf 87046201075363972919820304) (lf 9371846809433940754486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852103) (lf 6272586616372495335436) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 8191246189211708604484) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 4899086345) (lf 1035933476472012864) (lf 4899086345) (lf 4899086345)) (node (lf 95119232770189) (lf 9371981933915436531796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7969849205141493235732) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014)) (node (node (lf 1812127763) (lf 864776894657396764) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 909804095508938760) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 8191093047033168429088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309863)) (node (node (lf 18143888236565) (lf 14227767336) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 107764488110088) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 909828290939273254) (lf 15772442819) (lf 15772442819)) (lf 3490135)) (node (node (lf 3422871587) (lf 8486511180285328752694) (lf 3422871587) (lf 3422871587)) (node (lf 14564270277) (lf 7010528436916257636364) (lf 14564270277) (lf 14564270277)) (lf 140203773485287) (lf 819740897712504843)))) (node (node (node (node (lf 286739) (lf 109960223064104) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 123158187999296) (lf 56627600613411) (lf 56627600613411)) (node (lf 1495254455284219972) (lf 6124994653782087483412) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 2023651)) (node (node (lf 774704907479523466) (lf 1035944471588290644) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 828752501456273430) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 747680004065902600) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 7969930276531855818784) (lf 53332690001999) (lf 53332690001999)) (lf 3522869)) (node (node (lf 2214846491) (lf 7379517379178834346028) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 936859778536783880) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 936849889374634032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387))) (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1053952271081717832) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 7969714097152671875092) (lf 14966989007) (lf 14966989007)) (lf 7986798647)) (node (node (lf 1433739) (lf 139646433148939) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 9372063010803357253738) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120901719) (lf 1071957876451164182) (lf 8120901719) (lf 8120901719)) (lf 3326223)) (node (node (lf 100066162565254) (lf 119857237147676) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956087) (lf 101165807435784) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 909828290805055524) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522881)) (node (node (lf 14966579355) (lf 128654404042796) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 7453151215494289850380) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 999907981276201030) (lf 131407411962059) (lf 131407411962059)) (lf 3408249))) (node (node (node (lf 882795696851353733) (lf 1035927978913873974) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055131661) (lf 1117009263874195540) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 7674593213570546450452) (lf 14027399313) (lf 14027399313)) (lf 136905775325369)) (node (node (lf 5436088337) (lf 1144037459715145824) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 972886379418288198) (lf 1466515) (lf 1466515)) (node (lf 123159866671304) (lf 7453250302382673575962) (lf 123159866671304) (lf 123159866671304)) (lf 3375389)) (node (node (lf 10404098780955983101962) (lf 954863182198259752) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325151) (lf 101166210138120) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179297) (lf 8781587017975575740452) (lf 123710025179297) (lf 123710025179297)) (lf 3244369)) (node (node (lf 123708011454621) (lf 116560447045686) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 7453205258689818394636) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 8781587035567761784900) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707))) (node (node (node (lf 106507) (lf 1144019866924613643) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 1035947767908483158) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531270608053633044) (lf 7969876226739257507860) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 140204310257855)) (node (node (lf 10403094675) (lf 10469310492) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 693635708220506120) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569931) (lf 7969741125347505913888) (lf 14698569931) (lf 14698569931)) (lf 3162411)) (node (node (lf 10477894764999764770828) (lf 123151745466408) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624206496) (lf 118759604551688) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365607) (lf 1071957877524906022) (lf 61029808365607) (lf 61029808365607)) (lf 3473755)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (node (lf 7181393995) (lf 8191120057635816423436) (lf 7181393995) (lf 7181393995)) (lf 9372022478413690945710) (lf 85770967367708)))) (node (node (node (node (lf 1106053) (lf 119855827861544) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 128655746220096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 7674521155976508391444) (lf 5436465227) (lf 5436465227)) (lf 1859763)) (node (node (lf 253963) (lf 1144030862041055243) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 9372063002007264231514) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 6494001593950499291158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 116558232961156) (lf 8043735265026314502172) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644571321) (lf 891795194289242120) (lf 16644571321) (lf 16644571321)) (node (lf 69825364418591) (lf 7305658340891777351716) (lf 69825364418591) (lf 69825364418591)) (lf 3522871)) (node (node (lf 2080595991) (lf 900814489246040108) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1071975465952673800) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 7969876242132420296752) (lf 2040009) (lf 2040009)) (lf 3260783))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 123158724870216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 828752501322055700) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 720657312494387220) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 7969876227838769135638) (lf 66526426865737) (lf 66526426865737)) (lf 3293463)) (node (node (lf 5972877333) (lf 128653330300956) (lf 5972877333) (lf 5972877333)) (node (lf 11732696719620923834398) (lf 999887084514967560) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690018385) (lf 1071957877390688292) (lf 53332690018385) (lf 53332690018385)) (lf 3227975)) (node (node (lf 1318945) (lf 8043645207327418089526) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 8781316788803793485836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 999913478834339920) (lf 130857656139978) (lf 130857656139978)) (lf 3506553))) (node (node (node (lf 319495) (lf 954868679756480523) (lf 319495) (lf 319495)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 7969786154746709934100) (lf 5839167571) (lf 5839167571)) (lf 1007723)) (node (node (lf 14026940557) (lf 16644104312) (lf 14026940557) (lf 14026940557)) (node (lf 20669825044) (lf 666609712007053320) (lf 20669825044) (lf 20669825044)) (node (lf 1117015867454554312) (lf 909828290133966874) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522845)) (node (node (lf 10537361555) (lf 1053942375476805672) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 972868784883023880) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 828755801064947750) (lf 15101206689) (lf 15101206689)) (lf 3391829)) (node (node (lf 1008911880453079196) (lf 1008906378532274230) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12101460473106039078920) (lf 828752500785184780) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040943847) (lf 8191291226307494019142) (lf 16040943847) (lf 16040943847)) (lf 3539327))) (node (node (node (lf 1155211) (lf 13422878792) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1053965465221333078) (lf 3288719403) (lf 3288719403)) (node (lf 14295916693) (lf 8191246162823429537812) (lf 14295916693) (lf 14295916693)) (lf 140204243140798)) (node (node (lf 12013723795) (lf 7379472334386467536924) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 792714901499052040) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 882806692772347936) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 1279039888305586188) (lf 1008926169741606952) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 936853181466918920) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 7969876236634862157862) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)) (node (node (lf 15235080355) (lf 109964048269376) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 891813890684928012) (lf 981897982089117834) (lf 981897982089117834)) (lf 1712305) (lf 1008892084880637963)))) (node (node (node (node (lf 1597573) (lf 327691) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 954873077937373256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 7453178241490100633620) (lf 5302214727) (lf 5302214727)) (lf 8523817079)) (node (node (lf 647215) (lf 123151745466379) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 8191102048734865047574) (lf 48934106603593) (lf 48934106603593)) (lf 3244301)) (node (node (lf 5838659603) (lf 8634031075386093895708) (lf 5838659603) (lf 5838659603)) (node (lf 12013887643) (lf 747682203089190920) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862875) (lf 7305676355290286866468) (lf 140202833862875) (lf 140202833862875)) (lf 3309887)) (node (node (lf 6375596055) (lf 981879282807259180) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 6051198665889813790732) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076801099) (lf 891820490707484740) (lf 61030076801099) (lf 61030076801099)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 100064618528822) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 128656283091016) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 7453223277486374420500) (lf 1712209) (lf 1712209)) (lf 1144050661371723958)) (node (node (lf 7600842271574581133446) (lf 1144034161180262490) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 101165137092630) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288969) (lf 8191246163922941165590) (lf 6510288969) (lf 6510288969)) (lf 3424537)) (node (node (lf 2214764553) (lf 819749693805658152) (lf 2214764553) (lf 2214764553)) (node (lf 17114341567) (lf 101166075904008) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 7305793448880598712356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408201)) (node (node (lf 53330676293661) (lf 9371810780636921724982) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 7453160222693544607756) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 7969885257028256448574) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3375485))) (node (node (node (lf 1630343) (lf 981890277923356683) (lf 1630343) (lf 1630343)) (node (lf 11068532857727317475340) (lf 126458065109076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 936849887495585812) (lf 14295916739) (lf 14295916739)) (lf 2089087)) (node (node (lf 936845490254913676) (lf 1117019160485757030) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65424633159703) (lf 765688905285599240) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002698) (lf 6125057710773940551712) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162407)) (node (node (lf 14698143899) (lf 13422362664) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 882802288551657480) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 7969786164642314584102) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 1335331) (lf 8265123229802647207990) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 8781388846397831544844) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 8781623070961850581072) (lf 17114718439) (lf 17114718439)) (lf 9060401163))) (node (node (node (lf 1155085) (lf 1117002667811340360) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 16643981398) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 7453178242589612261398) (lf 119311307415701) (lf 119311307415701)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 8043600157037493141532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 891794094777597960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794205) (lf 999900283084193824) (lf 1794205) (lf 1794205)) (lf 3244337)) (node (node (lf 86322065875085) (lf 1035951066443415592) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 909834881834975240) (lf 6644359235) (lf 6644359235)) (node (lf 16577847527) (lf 8191327237512327004198) (lf 16577847527) (lf 16577847527)) (lf 3440993)) (node (node (lf 10773096719422698307588) (lf 116561118134336) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478159274122) (lf 8191246158425383026700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974931) (lf 1116978477548142603))))) (node (node (node (node (node (lf 155659) (lf 100064618266664) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 8265123235300205346880) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436383245) (lf 8781650055176219508748) (lf 5436383245) (lf 5436383245)) (lf 811059)) (node (node (lf 6346382602072256233604) (lf 981901273039798283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 9150593986731289870426) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 8191075027137100775446) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 172037) (lf 864776896133988380) (lf 172037) (lf 172037)) (node (lf 9076653868811560468630) (lf 1071938082556772360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7674737335355692335136) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 10805813389) (lf 16643981352) (lf 10805813389) (lf 10805813389)) (node (lf 13624729795) (lf 936857579513495560) (lf 13624729795) (lf 13624729795)) (node (lf 15503777959) (lf 7969849217236121141290) (lf 15503777959) (lf 15503777959)) (lf 3359083))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 9150539933640156676168) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 7231844334202947633172) (lf 7449862223) (lf 7449862223)) (lf 8523800663)) (node (node (lf 1433745) (lf 136348502523990) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681343016) (lf 139653681234026) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510288983) (lf 936849887629803542) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 10469687324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465551409306) (lf 738678302235164680) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144037465621479630) (lf 855785095276511268) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3440961)) (node (node (lf 14966595743) (lf 8486484153190006341676) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 7010429357724455305228) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261412394) (lf 909835988728627270) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539315))) (node (node (node (lf 11074183301) (lf 1008906378532012043) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1008922871206690900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448521) (lf 6494001592850987663380) (lf 14027448521) (lf 14027448521)) (lf 25233924184)) (node (node (lf 3288473609) (lf 1053965465221333003) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 122058139721822) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026697) (lf 7969714100451206758426) (lf 136903762026697) (lf 136903762026697)) (lf 3277083)) (node (node (lf 1261056275651919880) (lf 1053936877918584872) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292319) (lf 972867685371379720) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 8191246171619522560036) (lf 15101321425) (lf 15101321425)) (lf 3457357)) (node (node (lf 106113677910173) (lf 954863182332723254) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453641) (lf 7453178237092054122508) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 8781541999571487998020) (lf 69826438324327) (lf 69826438324327)) (lf 3506557))) (node (node (node (lf 4899282953) (lf 1053947873035026443) (lf 4899282953) (lf 4899282953)) (node (lf 97318390243469) (lf 9150639019429028773972) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 7305793440084505690132) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544365527102)) (node (node (lf 3422740499) (lf 900805692213231644) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 936825693675814920) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070931) (lf 8781388857392947822624) (lf 14967070931) (lf 14967070931)) (lf 3326247)) (node (node (lf 18143888236557) (lf 1035944469373550632) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 108863999754248) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 936849888703545382) (lf 15772442787) (lf 15772442787)) (lf 3359067)) (node (node (lf 6644097059) (lf 126456051843126) (lf 6644097059) (lf 6644097059)) (node (lf 14564335817) (lf 7453250294686092181516) (lf 14564335817) (lf 14564335817)) (lf 140203773485263) (lf 864776894657298443)))) (node (node (node (node (lf 548883) (lf 116557292929064) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 8486511185782886891584) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254455284219916) (lf 828744804740546580) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 2023635)) (node (node (lf 774704907278172292) (lf 1117009264881107028) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 7010501420816051503126) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 85771907383428) (lf 8486367050803601473564) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 792716001010696200) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 8191327234213792120864) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 2214846487) (lf 100067101294636) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 972891874627551240) (lf 15235375299) (lf 15235375299)) (node (lf 2040039) (lf 972878686393663536) (lf 2040039) (lf 2040039)) (lf 3506539))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 1117002666804428872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 8191075026037589147668) (lf 16040730831) (lf 16040730831)) (lf 7986667575)) (node (node (lf 1695883) (lf 1008926169741606923) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 81372115009544) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 7305793441184017317910) (lf 53332287332425) (lf 53332287332425)) (lf 3211543)) (node (node (lf 819742003734659206) (lf 123155772080156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 891800691847462920) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621381278) (lf 936849888569327652) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3547567)) (node (node (lf 12819095703) (lf 136350985551916) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 7674512144379207122956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 1071965575314260038) (lf 131407411962027) (lf 131407411962027)) (lf 3424633))) (node (node (node (lf 1105927) (lf 1116992772206690358) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 8265123246295321624660) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 7969741118750436147220) (lf 15101206673) (lf 15101206673)) (lf 16711884985)) (node (node (lf 5436219409) (lf 1144037459110920203) (lf 5436219409) (lf 5436219409)) (node (lf 20669939748) (lf 972888578441543754) (lf 20669939748) (lf 20669939748)) (node (lf 136354476007636) (lf 7453277323980437848090) (lf 136354476007636) (lf 136354476007636)) (lf 3391773)) (node (node (lf 85232590831888008332066826) (lf 100061329932328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 882796790993436680) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025113761) (lf 8191327236412815376420) (lf 123710025113761) (lf 123710025113761)) (lf 3293521)) (node (node (lf 123708011454609) (lf 8634031089679745056822) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166948361) (lf 7969714092754625363980) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584176538449985582) (lf 8191327254005001420868) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408255))) (node (node (node (lf 221195) (lf 109960223178824) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 1117012562409111638) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522401300) (lf 8191237155624174780436) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 140203773386943)) (node (node (lf 12013707411) (lf 1035913683047612444) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 720657306387382280) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698504347) (lf 8191102054232423186464) (lf 14698504347) (lf 14698504347)) (lf 3195179)) (node (node (lf 1279039888305635348) (lf 704552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194036617376) (lf 122058139484168) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 56631493189671) (lf 7969849215037097885734) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)) (node (node (lf 15235063971) (lf 900825484362317888) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 8781415867995595816972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1958097) (lf 85767678558219)))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 136352327729216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 7969669061156398088212) (lf 5436465223) (lf 5436465223)) (lf 1728691)) (node (node (lf 385035) (lf 119855827861590) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 828753600967917590) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449)) (node (node (lf 954848892909928580) (lf 8265096193911231774748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259563) (lf 972859988789870600) (lf 12819259563) (lf 12819259563)) (node (lf 105784551419033653416149022) (lf 7674593222366639472676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162431)) (node (node (lf 4228112411) (lf 109962706092076) (lf 4228112411) (lf 4228112411)) (node (lf 116561655931074) (lf 5534689831825006821388) (lf 116561655931074) (lf 116561655931074)) (node (lf 16644882632) (lf 7969885249331675054128) (lf 16644882632) (lf 16644882632)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 900819985864507403) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8634085142770878251080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 7010501419716539875348) (lf 14966972615) (lf 14966972615)) (lf 17114783975)) (node (node (lf 1433759) (lf 1053962166686400523) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 738671711003901972) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 8191237156723686408214) (lf 5973385289) (lf 5973385289)) (lf 3326231)) (node (node (lf 2214780937) (lf 136349911810076) (lf 2214780937) (lf 2214780937)) (node (lf 96114251527134608588390430) (lf 747687700647411720) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018337) (lf 7674701308757696561188) (lf 53332690018337) (lf 53332690018337)) (lf 3260743)) (node (node (lf 6509830175) (lf 105565330604086) (lf 6509830175) (lf 6509830175)) (node (lf 1035937878814244998) (lf 6272568601973985820684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857656139946) (lf 999917876880851032) (lf 130857656139946) (lf 130857656139946)) (lf 3539321))) (node (node (node (lf 581639) (lf 105562176667712) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 8634085149367948017748) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 855785094202769428) (lf 6107603027) (lf 6107603027)) (lf 1007707)) (node (node (lf 11879587985) (lf 16643981323) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 720652908340805640) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 936849887898239002) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 120407060603027) (lf 1008911876090232872) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 999890383049900040) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 828759099599880230) (lf 123709622460577) (lf 123709622460577)) (lf 3424597)) (node (node (lf 8265006124671624773776) (lf 12214517814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502125765) (lf 7305649320498383061004) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718443) (lf 8191327255104513048646) (lf 17114718443) (lf 17114718443)) (lf 9060024331))) (node (node (node (lf 1269899) (lf 13422911560) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1117015860944044118) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 7674755343157132083220) (lf 117112149942421) (lf 117112149942421)) (lf 140203706269886)) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 101165002031112) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 891813892027105312) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 88521223397525) (lf 14630469672) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 972881979022753800) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 7674737338654227218470) (lf 16040911075) (lf 16040911075)) (lf 3342687)) (node (node (lf 15235113123) (lf 954868679890862144) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576127045770) (lf 972878683977744396) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 15973613744) (lf 10469212171)))) (node (node (node (node (lf 1204359) (lf 126453166161960) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 8265096218100487585864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 7969687075554907602964) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 81605370723245044590002182) (lf 1106006) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 9372063005305799114848) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882133) (lf 7969786155846221561878) (lf 66526426882133) (lf 66526426882133)) (lf 3260685)) (node (node (lf 3691241495) (lf 9150539909450900865052) (lf 3691241495) (lf 3691241495)) (node (lf 12752142506) (lf 792718200033984520) (lf 12752142506) (lf 12752142506)) (node (lf 140202833862863) (lf 7969759141945038684196) (lf 140202833862863) (lf 140202833862863)) (lf 3326271)) (node (node (lf 6375858207) (lf 11543429164) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 6124985642184786214924) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 909834889216999492) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 100061329932299) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510223439) (lf 7674584206371291693076) (lf 6510223439) (lf 6510223439)) (lf 2039929)) (node (node (lf 1187857) (lf 1144034160575987723) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 972859991139221526) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 7674755344256643710998) (lf 8120967257) (lf 8120967257)) (lf 3490073)) (node (node (lf 5972959253) (lf 900814488306286632) (lf 5972959253) (lf 5972959253)) (node (lf 140200686117047) (lf 855774093314916360) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315872) (lf 7674728330355460833316) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457353)) (node (node (lf 6509830161) (lf 109963377180726) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453701) (lf 7674521151578461880332) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 7969930293024530235454) (lf 893035) (lf 893035)) (lf 3391869))) (node (node (node (lf 22541129293829) (lf 1008911876090232843) (lf 22541129293829) (lf 22541129293829)) (node (lf 11068532859376786243596) (lf 128657088397396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 972878684514615316) (lf 14295916691) (lf 14295916691)) (lf 69826438225983)) (node (node (lf 1204243) (lf 1144040758250029158) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 792710503452475400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002650) (lf 6493992592248802672672) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211559)) (node (node (lf 14698111123) (lf 1053952271081603112) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 891809487940616200) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 855785095410728998) (lf 6913024067) (lf 6913024067)) (lf 3359063)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 828753600296828940) (lf 14564270279) (lf 14564270279)) (lf 16040911023) (lf 136348502523915))) (node (node (node (lf 3020136461) (lf 1144024265575612488) (lf 3020136461) (lf 3020136461)) (node (lf 4228243499) (lf 17046683734) (lf 4228243499) (lf 4228243499)) (node (lf 14295802005) (lf 6051252714582900473878) (lf 14295802005) (lf 14295802005)) (lf 3195139)) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 909808493555515400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 7305793446681575456800) (lf 1843413) (lf 1843413)) (lf 3260721)) (node (node (lf 10537361557) (lf 1117015860944044072) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 936856480001851400) (lf 13356277955) (lf 13356277955)) (node (lf 16040911047) (lf 7969786166841337839658) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 94569074278532) (lf 8486457142587358347328) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436432453) (lf 7674755338759085572108) (lf 5436432453) (lf 5436432453)) (lf 974899) (lf 1144000076319801372))))))
set_option maxRecDepth 524288 in
private def p30046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b42fb409f8d52027a7aec0db085602f27adc4591bf53d6606d8f57885a02f27aac24905513d4e2c0821e9ea30d540ec4f4f80e23aba7a6c7310d251a1e02880730d0e3cba7a5c6c30e6538960288e2487f301ec1fc4f2980b60f747944f4986f23c92372c6e5013d3a6613e8e989e8f036c7a14f458e661d0e3dd87429e8701e414480bc8d47014404f86a30f721a4c03480031e3d3d0615c80bc9e7f035c0e94f3d80960e6a1fec07b07f9381e70384449e77016c14580bc9e73065c03780e51e6f0b6c7574f358b3a37d21fcc42907f13cb679683fc8d57027c3558f338eea1e642e84e2584563892797c41500a20de47974f3180a23cbe1e383aa9c4b389474c46a78d4e027a796c02301793cae03d843507f11a9e353869500d13ca62c383b88d5b1ab404f4f278cbe0ce2792c59f07dd3c8e05280ab0111381629c8e048d0701443414f218d46027a78fc2090429389671282ac9e3b193c18747a18f821e843054f1b856e0db237ec6950df93c661ab82ac9e2f14e422246e58dca085a78ac65f066d1c6e3cb871a9e27092415e4f118d621b12378c7750de13c3e0758f0c825701640954f0d80b206c40944f03832e01bc7814f0580b203ac7824f0b83d609b2784c0eb1d353c1e02c8f05834604a239dc7210e7538a60c18e289e070ccc0a6871d0eea1b22780c04304cb099477fc1eb03fd1a96352809e9c0b027c2228e050d453bf6775835e9df7034c15e4ef983d23aa277bc059035e049a77ac63f06291a7634a869c9de7116428484de9de3142454e4e9580b63a5211ac07104693bbe151835e9ddb193c18a4eeb8f5e1c9a774c7ad1dad3b9e081810912393b96145821c9dc7190c770c65b0f5a1f043df4edf8e121bae3ce86ea9dbb0164075812a9db7115c25c8e869d2b0a2c74a4ed99c7614fa76bc61d0c853b563e787698f821da2769c6230c851df63be853e8f5f1ec43d74ed18d56027a3aac7c10ea91996313850f0cc9021e06880868f971f343e58e829d9f10bc05e4e9b80b206bc74d46ed8f721bb2766c1e30ae20862370c7a90dc13b2e0d78ec985da04b234ac7a90d2904b602c812c9d8f0d541564eaf80a6027c75781249d8b03642ab81d89d8701ec1fc4eb5859e39fe73f8642811701d404546ef8dde3ad41544e979d2e0aa26fac60b0cb637d43cf4eb98d221992756c6df1d571eec37746e59d5a1b8236ec0551d711a26061825105511a1e39d809f0d121ab233ec6dd0dca19f434386930e723aaa39ac6a7013d1a0e04f86a30d4e19f434186930e6a3aae75580689d830dd475fc09f07561a9c75ec7a90e693aee37287750e713ae60f182149d6f0de424783ae9d6b1eec37d4eb380f63ac621480bc8d631ea43584eaf8d623ab63d486a68e031a1c3804eab800a0eaa043c0750306021a754c29700b60bac10e46c78f2e1b1a753c07501113a8675086dc9d4b1ee436e46c38f761b0a751c4330a611cc63dc87308dc703ac09346b38d661e5c3714ea18f721a4a74fc6870dc93a763e787898f821e2274dc2ed024d0826372809f0d0e1aaa100c2010036082274cc1e304253a5e04f86f90f721a8a043c041010d3a560f4821c9d2711f408a4e918c3a198c6f6cded0c813a3e02e837f076d3a3633186918f961a443dec7bd0cb537be30e8dee8e2b1774339468f8d1e1c52745c1f303ea1862744c20f19353a1e235868d8eb6191434687b49d0b06ec29f4e838c3a399a740c2d11cff1eb4382c7c10e091df63be868b8d161ebc3204e7d8f5e1a2c39383589cf70a741ac4e798b1e26aa73bc62b074a124a73ac63506121942739c6290cc939c63918e6f83820d6a387c7cd0e1d39b629e8e6b8eaa1f043bd4e69837a0d6a733c6530cc91c1e383835b0d161c9a732c7cb0f9a1c0a731c2d11c33196c70c87069cc3110429e4e5f82460b823d1c7a30c15397636887578f621d5a3b3c7670f9a1b3272dc6310ce51afe34686be9cb31d4c72bc7cd0ecd3956345871305c1394e3a9875f8f9a1d7a728c32106460b2c1234e4f9c8a1862726c6d11c971ec43834e4986da391e15d82b301793916015802d0ad107de0fb8295048d390e31784a71c83048c24a4e3f8522091a71ec6410a7a38ee3d787b10ef938e6314832d05bd38de24e8e3588aa11a2719c019005a0e62718c049074107b60f681eb064938be190832500f207ac14982469c5b0cf41904e03870e380a715c07b08620e1c1fe4e2981d6043a713c10f00560812712c6dd0f721be2711c0a5015214a238bc27905560cd437c87b90e2d388605480b903a50ece02e83b29c3f1cdc70ec7970d65386e1da85838af2160c30c4e198f621f0a70bc1ed03de186270ac05d08620eca709c6310a4d384621d80bc9c1f10b47054e0d98f630642448c749c17069c29441db814602c40eb41d583b602940ea4e098c621942703c7311c0b1ee43a54e0380f610c41fa4e01834e15240e9452b80f60e0470045278a5602e42934e0188520fd26ffc65b06b21efc3e087249bfb188c25f86449bf7195c1f685bf1bf313746fbc65b0ece37d63e687bc9be7195c2df83ed0b4d096e12d8df18cb61bd43ce87c49bdf190c3318ded8f5637ae3e687ca9bd3188425686449bcf03ec0b04de58976191a22fc6230c89117622e845f0061378e2ff82ce9bc307c414882249bbf195c284845909b9) (ReplayFast.packedGroup 6 0x41660258204a0af012c01841e184ea07841258236a0ab06a4079812ea07f10c481f5053865208cc18f50518bf61982827ce4b0e4d41360c2836aa0970cec162831ea09337ac3305047841e357a822c455093611aa821c45520851f4e29f877f0fa5410e24d866508d61d5c3e8411382320064089504185260d4a81fc38707690e8636a8172872f0e5c00e83a0a07b012c1d0503b8eb61f0a81cc50b0a7d139628984e4a06f07e416745a78f7a1e1c2d350358a1e129429f503389621912818c2c1065a0b82817c7a70f1a16a2816c76b20571ebc32150298c120b42813c24106493a1e24f8e86a04b07341b550238da61f0a810c2bf05a1407e28584e0a03b01bc0398feb08ae406e3b590198eae11aa80bc61d0c893d061588f40a02b178c05e50138c8a4046775835aa01f042c0b9500d893e3fe2805c78d0f4d4026194835aa00f09042db50058cb617e4322500384820c7a800c33d1ff53ffe15b85f69ffb0ca47fdc5d70ce53fe677086449fef06d41b64ff580de01b47f9c1bd02e13fc67798fef8d161daa7f6c42d089e02f27f5c45709c53fa602a87391d7a3a7c39a800904293f9e03984210f013f9603a80d1017907fe00c81fe9fc70dfc1eb83b29fc301147534fdf808e08127a6c3ab1e9a01a27abc1a701b23d5a70fc053091e1eec70f81249fbb158c2da4d9584f20d5c768871d0665364e6ca8d97079e364a6cac3c3079236526f3c4f902c2006475344f389e6379a7edc4fb073d3f6634980689faf068c1b281d89ef7159c7bd4fd589ae14a22c5c42d0a5d16262c4858b0c313f4e32e85308ad315a430c4f8381ae3e0a1c4c38b07121862750cea104293e0e0208f829fa310ac1da4fcf8bc219c27e6cea104253f2e02c81af01793f262a781d89f8f00ac0874fc585ae04b27e1c5e70ce13f062eb85b89ec701647b14fbf816e07427dec0bb08a13eee0208ea684cf034c02182669f73065c0a64fb7834a07427dac3531f670b141924fb1851a06cc7ac426784ce022a708c1b31c213ebe2ec80bc9f5b04a401683b29f5710dc1dd4e11853638427d4c43707713e9e21b83b29f4b37dc6ef4fa387ba0eca7d0c42b07653e7e1ec83b29f3b15fc1dd4ec9834a3b227cdc37f07653e66017839a9f2f1e0435686930e7601a47cac00507513e4e24781249f23058c08b4f8f86fe0eea7c6c02103fd3e2e0218ea69f131a143814f8786ea0eaa7c2c36306153e0e0c18ea69f031cb432d4f5d8056081a7a4c3bd08a11d963b2879e9e7306bc0964f3181aa3a9a792c041011d3c8606c81d29e3f196c396835a87070e141c186189e3306643c0408980860222377c2750496078437782369e2f03642284ecd8e921f0a75cc0eb02513ade1ef83b89d230ef47b843058082060c04442fd85fa18441824e739d760eaa713c0551e3d1b9602a86e49c4b194c75c4e1b80ba386a343c41d0d0d37be13b8e248cfb015c33e47cd88323c5a3e4c2791e311f1e0398f248f8b01cc7a447c185063ce23dfc0571d991eee20f8eb68f73194c6f747b1808e389a3d4c05d1eb91e8e20b8f308f3b011c0ff479b8ca63a423ccc6531ce501a602880688b5719542d545a78caa169a2d4c6550b51169632a85a48b4719542d144e58cae1392270c65709c1137632b84dc829b01bc0a6421380aa084a11bc071046d053e037814e82a301bc0a843ab80ae0eaa040c06d01010ea602b83a8875f015c1d743ad80ae0eb210cc0550431085602a8214842f015410b412580a6049211cc07104710fbe03983ee8cc3194c33044e38cae138a26fc65709bd198e32986628ccf194c33347978f621e8a3c2c7b10f091d8e3d887628e271ec438946bd8f621af23c8c7c10f7d1b3e3e086ce8d031ea434047818f723c8233dc7b90cf51d063dc87908e5f1ee43a0472d8e5e1cb2386c72f0e191bde39786f68dab1cbc36a477f8f021dfa3b7c7810edd1d963c087648eb71e043ad47498f021d22369c7810da51e363ce878c8e8f1e743a3473f8f3a1cfa342c7cd0d091e1e3e687868e431c843cd47778e421dda3a8c7210ea11dd63ba87988db71dd436d47738f2e1dca33fc7bb0cfd1b663dd86d88cb71f2432d47c38f8e196a3dfc7bf0cb51e9e3e2865a8f4b1f0c32d460b8f4e182a3cfc7a50c151a163cf860a80271a1400946818d02004a33fc67f002519ee33d80129eff065c13f83329d33015474c4f7d831a3df2794c42b1e513b9602d8ee49de7195c77946658ca619920fbc07903ed38fe03c8e3e87eb01ec1fa408f80ea023a10ec05b04390fde03d83f687f701ec1fd422580b60892110c05b0441087e02d821e8447016c111424780f2091a1dac05d076904be02c812e811b01d4046412980b204a26f3c0771bcd058603b8160876f01741db43b980ba0ee270ac3871c29378602d8de08dc701643714f7d80de038c0b2814c9ef7159401846f58f3a1bd27bcc1a30259049e02c81a3024d383e2a78e0e811301d406880889eef155c0ea4f75834e15340e94f738a9a07521ddc05d07753dc632784d29edf15340d3852e9edb175c33b471d8eea1c724cec50f13391d1639087448d831a6c3dc86c09ed7082410c403d80da030c128803d01013da603b81ad1eb13d9e02d81a305de049a7b2c2991ea7016c7a94f63834602f27b0c0a5015214c27afc2950bd9136e26d8df48d53)) (q (ReplayFast.packedGroup 6 0x89c2fa8b608f07016c02c8229102e202c8ad8541190a1dec3c181330e0a1cb4168835b057e464e1948306a32301648c7cc91168e04dc671518d95e204d4585518b845605046195189961e04d457a51878b2a45e28bfd17f230b016c02c8b552307326c09b8cec908b45dc6c6805b00b200540108309108a45fc5aa8c9b040a346409b8ced06ce35741169142a303016c02c9181161a0504606518180b604ec09a8af2993b016c02c8c9ca2ff227c8bdc4a71181327659b813b191121168bb8309193a45e42c9884522e545e68bc889b097a21ba8bcc4a7095621ca8b7c88d041e20e26edc0b5016245ba64ed1770612363402c80150042327458b8b8f228617d45b08227040a2d1a64ed1771b1a327402c8cc1061200540109143045208146a44c9da2ee0c245bc8d8d016a02c402c8c9d0a5217d464f822b1026205c4038e5309f6203a64ec0150042081418491430bea08ac1148d2496f345dc6c6805b00b22de458c8c9d1bb6330c6be917b061245e48a1517b9b1a327402c8cc316f22c6405880a303b204dc6875179845617d46cc4c9d9b1a2de48bc8c9d1632016405880a303b2050c6434c9d80b601648bc8c9d16f245dc184858f108b129c42288c5041e205a8bccb791b1a04ec58cc05d00b22e4c58c848917152de66c69177113645e48bd8b9316f2215c05880a30382076459a4b7980b22c64184883d02722de41b18b34a2f736348bb917922f60c248bec813107a083c2c788a2a2f7226c42b917b0162028c02c81c103b2321a8bdcd8d10ae226c05880a303b2070409d8d0ea2f3016402d8d7d16ae04ec64e51779b1a45c45b78d8d22e2016402e8db71b5a32ac1e4848922eb16544375173914620f41078812a2e302d40589170a2db02d4058805922da45cc09d9171195545ce05a80b11b6e45c6328916f8c6214ba8b6c0b501621944318852f16dd45665b681391621363605a80b11b1a14bc8ac5169a2ce45a457b805922d704c4588516980b22cb48b3d167026e04f46075167984a04cc640516584321acc0925163803e005408a51618266329a8acc64f22b202d405184511b69457e09b8cfca2bb016458c915d166945666c680b5016214bc8ac515d82622c125bcc05916320b6c5bc515b902e070440551598c9e0f9c6da5049a0921de28abc05d1b594556196879922a70d648a8c72d0fa9453e38282d0a29b21cc0e08852982b04dc09e8c14a297226c0e088569b1b193c6c6514984c20af28a3c33d06d920b60fd882ca28b016c02c834922830b141834d8d8b2a02d405184511b1944f602e8059194a2d9c09b8cf69b1b02c40518d8d03b245026c6cb6b00b6359c02c8ca7002a008489e9143045608a46c68d2f056e080a8a1c8130246201a690c22b045234828a0c059194e2dac09b8cf8a27f005401082048ecb18ac3b28e76a27b016c02c833f05f944ee05a80a308a1394e22a91391ca6390a89cc109208944de27783f48cfb19f410a5135858a0c82899c1a9025144c60ef912f850a0852896c01d004600a4017845d090144ae21c83b4a253161c8485127817202a40ec51258152029c33785eca2470e041fa51218c7219ca88fc4d902a13c9e0cf82871e4d44760ca80e50249446e029819d1da144661c78618a22f09f410c5115842a444688886e6a22708dc37991118e421732862d0c50b99443e8088646a21b1864885c4350b5a0e3c1fb476d8f1a1db2884c129060d441e08181091231441608181090fd1440e0fd881aa203016c10f8027017943fe26f87678ece05c287ec07f21dd43ee2ee90f98c6e19c287bc5fd0bfe42ea87ac639067e19d2879c1a520c143c628584dca1df05d472e846ca1db0cb41ad50eb808a023a750cea100d143a61ff8d60a1cf01ec03c860d0b75439608290bc977f18b42ae8df48e2b18dc38a4bbba1ca2efc1ff8bbaa1cb100c2028cb2a1c7048c65550e1804e087286fd0650a7d437681d9044a1b711041c98dcaa1b31654266500d8c42403286bc79f0eb611a286ac5c50cc5434e16890d18e1a1edc32250cf80ea005c03c80272169433603a8079216609aa865c07500f20adc13650c98582040c16850c785820b42862c7751da10e861d0865aa1870fb426e50c1896642fe22b846a9cbf18bc72f50bd88aa128423550bb88d642e616890b78e1a1d722bbc5770c3142d6102826ea167005c0138204a017402c2d250aba156190a858c07b00f23f02857c4570a1637ea856c6232159395672a87d0a15b0b8432290ab8d1e1eda854c50b09bd429e22b90a5a0321e92851d03b08d142862eb85f6979f05a45e7509f852207c410f509d8516424212bc7050f22095c16a509b9bbe129484cc509212f1da484ac77b0a7d424e03882751da142460f4821ea11f10741bc83af1e8a0fba33dc05503be19ea846c42106f215c41d74ad78ae20eb2061c0c301962b5a845c5370a762e42844c04101a6098c04550878c4a198a842c0d7034a02f2841c0d7034e02f2840cc5d079a316283fc439077141f614485b5048d1f2e3e587aaa0f7100c83cc3ff175141de770845ea0eb2ec409d8b96a0e73b5426f507187ea16f2837c30b0ca141b606c80d1175d41ae1e883cd196941a60238114a0cf0654072814ca0cb1dfc3e150638b3e173a830c079052602f282fc2970439417607080e51731416e2a4818703ad) (ReplayFast.packedGroup 6 0x30561de913a972301745c88c1518e60f446384c1587920f1c63c4b9180ba305457e4aaf878e36ca462c3d11b51205e02c8b33171e2c5c29c848f113515ce283805d00b22cbc5c4908b162a121c44d40e7877a039c2b98817155e2e441e383c3079223146e785471b91304e0f18e269723205c557805d00b22e4460983d1027632e2609c05d077a374c1e691431b851b7613e86dc97232abc2b980e7102e151c1de805d1bae0f3c4628dc4955f205c1de805d155e2e445c48b870796450c5bd4b91877a2e445c783bf22862e025c8c3bd078a0f048a18b7e971b1f2c76b4aaf8ae6039c40b8547155d1b6636c86fa97070f045af42158dc20852582ce7f218d2abe1de805d17262e2c1e08b83118b008c00a847f0731205e2b98551102e039c5578b0517220efc4628b82960b15142b94ae795ce2e3257fc15922692b9e2028ae695f3213c576c63922892abe40b805d0ae615145c548178ae6017402c8817079a0f0c5578dd51972153409b8d06955f017402c854b0aae32f409b8d0a902f039c40b8572918b11f48b14817803e0054749805d00b2205c1e38dc5195e153467f4817902e372c659854d026e340240bc54b0aae32dc09b8d048ae72314460437b8bfe0b4216ec7ad03cf1c1486341e59fbe079c0f242d980ba016c6bc8d5b1aed07966a283d11a85039e073805d03ca31c48be914a83cb01740738afd18ea016460981e50a9604ec63941e5918a039c02e8afd00b6312c2fa82dd18a5039e07388c5077a079489d82d885bb08ac40b42d9878e467402d8c4d03cf08a440b41e5877a039c1e183c9078e01640f281e718f2153461541e780b2152c2a78c17026e30b20f2d14318dd039e58283bd01ce0e748bc84d31605039e02d8af300b22bac57b80b5009e466c577818f02722c0c2a58b012296105c066864f01ce0e94246849103ce0b640f2807300de2bfc57684f522450b6602d8af3050a09dc58385f115e907960c78ed11d3e07920f3cb0315ee193c557805b15e603a43d5864111a90796091821881d3079c0f2868481cf2abc02d8af300b22bac02787dd114e0b6416e828305b61cd47578ebd001e039c07483af0ae615bc8d142dd95f22c1a16cc571050a1cd475e83af001e0df41bd8eaf05ba0b648d1c6410d0a1eaa8cdc54d0a9e305658183c516012be657c87b90cde22aa462c3bd016a028c2998441118a30542288b00982b14cc60a5187841e208a35ec6bd029130561de80b5014623142288c148ff71fec0de8868982b11041ce8c15230e2e3a60ac3bd073a11ec26a48c5918a11041de919b0792305432387b50efe468c2a051a783f20b528d1c0b5014611448d151a58e861b7a8d1c059026e330260ad19b07923054220839d00b600847ef882323434684114822d1af617d46ae51a19a32352411585f51a49466e1ce918708820e7402e805b1ba635e42fa8d970456208c02e8059233632ea8cfc70505a9305622083bd016a028c02e8c1508a231c260ac441077a0f2489d8c15233b44fc61f519b8c8e1ed43bf81370a81305602d8c4d045201641ce88230c8e1ed43bf8c150a8130ae60a8c2aa33302c405181d8a32f328c09b8cf4a32b36a46d0c3c31b4133fe09b8cfe9853017402c8c83026630a28c8c61d0cc1461e25d84a3114d45fe1b181d888e311c4265517d877a450a8a6c7ad0e0a0b3a8a1c023002a0e6a462c3bd073a134a405c0b101461e0e0ec8d58873b02c40518783101623143279143073a07648a683c7077e2d9423e8d58a29b193c89e439d877a01740118015229a0e745b3514d877a008c00a83c7077e45328bbc86516cd450e40586490c9e016c02c914322e30b14181516f8eaa42528b6c01100063d328b4c2b706e1456e1e68cae873b0f1c1e6839d1b3945361ce8b64a29701748a583c7079a319a8a5c05d15fa0efc57d4d5980b245a2462c0591016193c02d88c506760bf2462c80b0c9e1e0c4628d5922860f1c1e6805d00b232946ce813308fa316a8a1c80b118a131c32780b50162016441a886f024632ac6edc4fb0a513566405864f00b62d3440588c5098e376c41a8d5910dd376e405864f00ba45f46ac858f109a0e945b34d598246202c32780591621231686c880a901f45bc4074865878e0f346ce480b90162314432918700b60054010916d040a35648c28d1906ce08b46ae4d59845208ac8c883671a49202e4058d589b1b042423748c590ca202c8c38d590162028c0ec80150042461411482052321219640591870162028c5c9917110ca076459985952299219602c8b171cea450c73a805b16aa016458b8015004208145a3822716c20d845bb82db1091202e8c3878300b6016400a80211bb645c440588651cea231458b8b55228608145a3822716c20d842f88e5a918b39d402e805b00b20f1c6c68cbb1af20d8c6de8067100f0b6c40348658162028c0ec8d8d0162028c0ec8b3300ba2e248a583a510ca163c46248658382163c4324ddb80ba2e4c1e38dd69b1b017402c83c7197604dc6844d598b2a2032644c4891911345668a822d1ab1356e02e805b078a0f445a84b7980b62d4c68b822d1ab521ce5bc8873093a226a5bcc49b095e21ba422c22704522d8237ec6fd0551202e05a80b10a5d1e0e4229177061602c405181d916f2376c6c68015004208148bf918723221e0c5c78b3322b6))) (q (q (ReplayFast.packedGroup 6 0x190a8eac32923a7052c19051d1837a05d28e7d02302e9473608582d4a397193c5964dd98a2637628e4c2270ae9471e30c83210c6a0d4a6ecc3a51bb147168408af6948b142c2878a44a387157481751c1a33e1eb28dfc45721e140b622b90f10c3a40b28aac51322a946f63188fcea377142c5c651b9821626dc16e8a16a36f282450b909b140946d61af8eeb0c85280622a8a00a36706f484d51b1803a0812743c4350bed38ee15a827098533e041ae4a679c76191a3e5c7cb0c8916ae2ae85c70b55295e08590449497126c08581bd18524112500c10b0c423a1a345ca57123a28045338a4b1cd21884252868b0e4d46be085919a996f24dc65b8a7c85bb0b7422f51ad8eba1c3486351aba022117a8d4c65b205e1c3430382d0a33b068405e519b8f4a392c8634ee98f223ba2817c655205d4666085846f232b42dc16a517d821645e472e846ea2f306f40b7516d9492128c51051618c6219d28adc4af0962126c517514b8342075a8a2d02908d50e8608583a0a287194c30e8ff8a2773b8432351338c423fe22d3c6550b4d44be2528ff89fb7012c7ed4e1f833a387a19cc27f06711a1e06486869bdf031c6f74fd781ae3f5a571c05515c5447e0cc911e95af109456b505b834e416a842c28d2109379e2808de689cb1164272423584fe08d23e6c0cd0f991f2606587c88f8f10843e347c5883a1f123dfc2810f7d1eee02b87ba9aef07cc6bb4cb3809632ca639c1ad18e52e160d68b84a22f03cc89940c3818e030a845c32d0f31314e2bd8c5289e706b427941f78b5e07da7c6cf8d0116419600d801d2087091c05d83f69fdf15c433e4fd58c0a138a7c6c0a70152091c01783f69ee308b440e4f4988763a4e14a80bc9d2310dc7f14e819c9a0b4271fc611063d38be0f4821c9beb0b1417f4ded821242f26eacfef1bbd373e19f91209b970a2c1114dc5805600641024d7785ce08826adc1e90441345630b83029a0b0d9c17d4d0181aa023233ed16d0cf9331e0f19116979f011c08b416b82d62f3c6634aab8c5618843138aaa99ff0c941308e2e997b288465cc10b122132de08590429967098477f4c278c3a309a657c57f225531d60f88e3e960334541158b0098e710cc27a852c942323b40fd88f685f7035c0e8850103b10bd603d805905f60bd47458619071e00c24fdcc7313f6127c5084c73893612945014c71848209a2629c60d0c263a2c589c28b043d226e25084a7095a2962444c89b11121294440489b8962127c44d42d9858237d2073c571225d038616c80e701c20ef458983c900b20f0c8a18cb4962701641de8b170782450c58940e781ce0b6616c8e910c9e0ef4626c4ff09a1312e22b846898531d543bd8542984f37b43304c159cfa191a5e4d0650a852e462a58fd4970b13d40b04b238ba20d84625416b82d605945e44b078456208a073c0e70266039c09a80e101ce0ef40988b3322fa2e041df8b8f0aaa44ea16cc0e705b22c1c099813516d92c1e16c80e100b22c441e48ca885b3039c07f8d5901c20ef402c8b0716220f1c16c9160960f039c099917d01ce03fc6ac80e1077a2d941df82d916d51b6e36d81fc81c30ef48a18b0701c2039c591813317092e2e16b8f1c970b017402c915b19712c8e2aa8c14962b028c00a808a960f039c58380ff18520382583c0e7027a0382580c2291a452bee00a8f8c81c30174073805916ce2c5457d80e1160d2b8e03881e30cfd038602e8b011712016458a80e1077a02d40518c2715c611445c34ae3a3320d5402e8059162a0d8c5b9819b00b62d441b38b5f04ee0b6c09286b50e3a0cdc32e8b91019e2e1475787c100da2c8c0bc8ae2970b017405a80b1083210545c58b8509d214b2625c65d06a5309e02e8b011712016458a864f01c22e440e683149723016c02e8b5100b22c5405880a31eea07440e98b8b06ce0d8c2ab819d16be2dcc5c38277019e0b6c20c87dd1d5d2c0602e8059026a2c5257dc05d077a2bec5808b8717222e241e58b7b004600541ccc4ff07312e4602e8afb01ce016458a81310aa62cba580c0e700ba016458a8afb16022c1e0988b2e9603017402c8b150a9e155c5c5848717112bee02e8b6700ba0ef48bc8f711711039e1de80b501462c042288afb22fa01740738b6716ca0efc5b540e781ce3a44580cafb22fa039c00f80150aa213fc280811122962c0257dc0e715f6154405a8afb01463d2257dcb07079a2bec073805d18e2016402e8cb9026e341c2a98c4c960f2bec8be80e7077a01746ce864f1722319a57dc3bd01ce45f41e183c715f62c1c3278b9188f61342583c3c7078645f407383bd016a028c02e8059232a328c22881370aae33d257dc05918d6304489d8557026e309a439caf30ae22c1a40bc1df04250b662ab913a83cb2bdc62d83c718b9039e1de8023003e0054073850109fe0e6416c811703c915ce310864485b3007c00a811700ba0b6457e83cf18cd0b661e483c115f5039e60a80e683cb01745818c73078631b2073c0e700ba00845c88c4b189a205c2b982d910e6374c684853903c921ce1de805d00b221cc1e783d11b8232e423f84871101205e6258c4d077a205c43983c9078a12141e0888108fe2dfa40bc05b00b2008440b83c71af633047ef848f1a9208a44094c4d8162028c0c281d29897007c00a850109fe0442615ce810c85) (ReplayFast.packedGroup 6 0x26b44f4807f218e1bdc38683f70cb600b400e808f022e2aca208c4ed04ba43741f591a90b7e195432d87c30e1a1d2408591af00fe10441c990c713d616544df51afa18e263a8d4c5bf0caa042c32d870d218e43dc24f89d69f1b15743d386310f1a19c42e285a284bb097452f825d1f1945e621e85c50bed3e367c68a6307d616fc32a87a70f1a103c530858f14b93e368328a6284bb13f412e893509fa09748bc86550b7e1e9c3c683eb127224dc2078f8ca2f313f48bc517d85820b3a8bcc6550b7e470c89d425d89da097465b904307d626b403f8aa7154a194c3e1874908220e4c2ca8a3ca2330e3488c4cb78c7e058c65b50218f4e1e34207425d84ba16fc08586550cb61c342779021064939e632a85bf0f4e1e341f589b1135e103c73c50658caa296e2df8ee88def02ec0548a5a881f15742e385a284bb103c12e84fd1231097620784ed14be08cc32a89990b7e01fc32d86f704ba27ee0fd8964881f08cc1f5840f09fa27ec49a84fd126e45bc7c6c58f126527ee27e840f126a13e427e85bf0caa24e48d7892e881f13b44fd90651f1a058c08b91790216103a8bcc23307d6195408585bf2351103e1f5840ea16b0b1419d8320881f410c4d68aa70ca601fc32d87c317661b543a48175081e13e429c8a98a087170c4d64a5b857a3a1a4fdc02b005a410a4e5c7c30e921042492c4b1122f042c87b468b81c220d2276c07b09fa13b434584ef06460c9416582c5122e24948de83f7004600747a0820504d124968be917906a5245e05280b907ee007475390b48d17249427e84ed14b643ec71f90dd221a0ca427c868b0caa245c48f8a0314b216fc910865a922f19544fd89cb1236245c2df861f1ff2129448949fb8caa27fc2df861f13f63fe24e5c6550b7e196c6ff870d24420a744e58269206f0b0481b4ed3837a3c7a52dc92514be13f4492865514b6248448f85bf0c3a3fe448984a509f2245a52dc92509da45e45308a5b13f927ee4fd89f694b713e432a8a5b0b7e196c3c887ad24423b4c4e552218e1a1cb40de835d06be0afc14e9221059d296e32a82c50b7e196c3c8835d0f5a3b5c52d51e3896243da492c4f9124943de87b91e2924b13b48bc8924a2fb029c05d82b107ee09b400e8ea6a2f30adc743826904da0fdc021802f04091c1e196870686bb1b5439681bd064a0c7c0a583291fe60d7403e829d04d9249627684fd22f22a6454d85bf0caa45f4492913aa2fb16fc32a865b02161c3416a82d103f20afc137832500fa052c1d0517989da13f48bc8aa5126a2854258917ca2f313b427e9227126e285c2df8655037a196c085872d0daa45e40ba814b00fa0c8c13683292445489e32a84b1244b16fc89d517da2fa0a7491091f2a4470a741ae522183f209a28e3c23b058a44d41a391c6a43b187c32150d1a1a2431a901c61f160945f608584b121ee45f28f9c10b21ee48328d7c61d23c945f625881bd1df93a1e2148e8689db13b427e917d14be24d408591af13d213e454c90c70e161d6c8228a7aa2fb13b411e823322f9470e24f8926a35f0cec2779134a2fb16fc32a82b707d61f0c2d387490b8a3ffc21e8429081e0fdc03e9202a21b0cf433a84ef1497184471644ed846613f41f58a4b21ba13b487d910d196e297a886d10d22de2972886c65522de16fc49991af13cd13b631891610ce20c5c276910ca1bb0d2484ac6390ce9406632a9018949708cc1f58a4b14c6297c524916f0ca6189c2df8a5d0b1e29847fc84a509f22952525c23309fa0fac52584f909de42542c790dd22de29ec24d8a98a2df16fc8e150dd952e126c53c5095a1ba285453d8aa7153224d422a81bd0a1e487484a50dd8caa45bc502890d141a16fc08590dca2df08cc8b7892f2432249c49c850f0f9e189c733908b065244d4480516f8caa042c80cc5bf203140ee287916f2089292e27e83eb09f2292a819ccb70caa40cc0858937124e16fc89950338caa45f453e85bf08aa4292525ccb7149647e48f98a9a996f2a9453d8a011269292e11986552066042c5258a05141a41142df903a949708cc819810b1496052c8be8cb715520ca4196913513d545f632a9220949719549118a9b14fa16fc525917d080e0e82819c92f0b7e40ca911c6550216488687b85bf1ff1437e28790dea43f0e1c21883f6996f32dc53051f9896247e265bcaa9196e2a6a90ec75508d6042c90dc9352433195490bc5bf0f2148560b08fb49c7f38fc33a4925893e2492909c2c5068e0c7a908c61d0c4a2a82907ced7229b0b048a64e5d9cba4112906d1c10c8937662e38dd8a36746cc49a520b83762432904c4bf098228d2903c50f14d5426e53f909b151d46ce50a91b314f54816070887e90fb038443e51ab865a46aa43ac0e110e9480e8d88270a403188489751ff805a007408a51f7821212e48fb51fd82120b4277ecefd0c8947ee2528a48a3f3127c5394edb82123b6a8fbd0f71db547d63108a7ea3e7126c53e51f18c520cb433151ef9e8217da7eac7bd205e395c7ea51ed9bee3faa8f5c6370b193e261608f89218d47a618091e7835203cc0b051e589623fe28f1c6450f5a478638287552289477e304846aa3bb42dc23551db9bbe396482247078e0e431a8ecc6531dd1406681787a50c0a4062819c6550f2240bc49b87ad0bf640ca8ebc7910f4a1eb4725837b86f6)) (q (ReplayFast.packedGroup 6 0x352e289850b14ed32de033814892130c941908293048d241e4ff8207120e3b0c21484351ffe32dc2818908921741dc4f649099d8610a421a8fff07f600bc05d8247071e00b405c8e2b02c242d4192861108ce16fc32a87a50f5e3b5c7958642920f27fc1038de31d863ed427f8fcf086a19dc194861b0a060fac73c890b1212352c4834fb593fe081c28183fb005a3b0c05c80bb0caa0fac90a82330b7e40bc2fd8ee294e318743108a709e57187c3108a809cfb0ca41914de382c627fc10383eb1d860fec05c8435005a058427f8e7d21f63f3c33b8e870c22186c194829d064a08cc6f1916f142539f61f590651cf93a760de91b49cfb39f450c4e818c2a0c7a73eca9d037a426a52dc2c102063a040b94a0380920e6a4ffc4fb040d27e60fd897a93ef0b141a2831e9367142c3b587d1203e09768ea8e82840f081c12e8a5e8d1f0a8c6ff425d8d1e081c12e8ec30b1e16fc8de83eb0caa298c8108a5c8f3f0b1431a86188d1f1a3c103825d1d860fec05d8429086a00bc7ff824714c2412c4e686230b7e1954771468f840e296c73e8a03040e43744d982c121f627fc2ae865504ba188c4fc83eb1d8610d433b832913ee11643cf860b0d0a1dbc34787ab09ba0b8424386409cfb296c103825d1d8610d47e786770c360ca45308e799d0e0a746f1ce7d0c8537562df83f894b7081c32a8a6314b629826e6c2c5064d352e2528dd4881f116452643f9881e3a749184207840e09746e683f9040e09747618fcf0c362a2c76d8aa487f3081c6a583f904ba3732614c4570f17115453743f9840e097476184350cee0ca486e90fb07f63f3c308878b005a02e41fc83eb1d0e140414e8161064a08cc6148fb5142e281424f91b89853195481985bf093248d46144dcda37a3b0a6a5c25d067a3cac33b4cb7867a19dc71f84350bc648b41fe478b84ba081c76184350cee0fec017801d07d61e2c743493b830209ba3c5cfcf067a18448de80a901760af414e86550a0a081449d85bf0f1524ee0c0826306491e2e194878b036a09bc18d818901fe37fc5068a0523b628223c5cc29236e2832233c21d0b19081e2338207196e140449a446784ba081c2338ec307f610a41c08595154e2a2c54c8a3d0a16436a37bc10908d5119e12e8cb7040e119c37b8a8b0f16140449d478b8c3a3b6a37bca9323ee2ab22d3c70d1bc5119e12e820707d62a2c5538aa5205a2a62103c5a7196e09741f58e79040e140476183fb0b7e02ec017858f048e24e4496878b1265081e1f58ec307f602ec21484350dee00bc00e83810b1e48841038247043e16542df90af1b9a1e2c23389ab14762a5c0fd84410a16352a3c5c4570caa15742e38625081e489c3c587cf0f2e48bc33150af953a29044c48aa313da0e4c220820f1ae539e62d38cb704ba0fac76183fb017602e42148435005a3ffc2c78e790a0248541198fb5a2de24ca73cc3eb1d860fec05d80b9085210d41c08fff0b1e165473c86550b7e37348579021152d37365428a311b9a2a2273cd22b151d169e12e8e7907f232dc2d38ec307f602ec05c8e87005e00b41238fb5246e140449b52378b7e48dc280816106460d942ac8499228548de28092149f6b140449c45a784ba48dc1f58ec3017602e421484351d0e0a747ff9065151a16fc32a87c31f6a169a91bce7904ba3b0c21484351d0e3ffc14e8aa90b7e19543c887250f5a2864323835f093248d60da8558a45716fc32a922b0f863ed6119876f1fd6052c7da8322a46717043e152278aba115c32a87690f121e847f592270b5548c62e386250cc137362e38393088237328d1c2c1234548a62898a729cf309749148e78a45f0ca415f831ea453419454d90af151939e612e8e791539471e08490f69cf32a3c22b8dfb0a1229fa65bccb71cf2097491491c6a45b00bc123522982162a9c3298ec307f6410c05d802f0f4a091c725904b218e27a28e3c25d196e1bdc7614cb784ba058c1fd802d1d8602ec05c8429086a3ffc90a8e7902c20e3c1c68aa7196e3a1c14e8aa5238e45565458a1514f645544f44cb79cf232da913c233244d40660a583229cf3042c32a816304ba01ec76183fb017602e42148435005e00b40b09019048e16fc3d28e4b0f5e1d5c37b85f71ca20c941b282bf05a614142ac849908d617f422b86411cf207ec4bb501984ba0fec0168ec3086a10a405c80bb0216058c1f58fff242a08cc9148e87053a169c2c7859522de406453c849d147548ae8b78aa28b4f19542df8aa9142e2a342d384571bf6197c6ff522987d6058c7618429086a3ffc1fd802d017202ec90a82330216195452d90f722de12d455185911481489e0a582bf064948560b092150645488e3d68103233d11be85c846ea4430b14825833b0c6a0c2463a82fea3bb143c33051c3858218b434251af865239ea5e4c1c1179146a6162863b0605453622a91dd218d1af635e8726a21b127c25a8a289f1b3e343e14ff7a29a117a7c6c75b1bd91d2685c8dec89db391c7fb44678b1e260a208c6310ce1097612e841114be437423385bf0caa43ec1f58a5d1f1a2982233d0fb0b7e195452e89cd0c5a3b8a208c25d09fa104449a83eb21ba13f487d84670b7e43ec32a89331f1a24da233c5bf0caa24cc480855d0c5a0b043d282d91ff2392c23382d08823097488690dd09da1044085904302c6) (ReplayFast.packedGroup 6 0x19544cf926b2019169633c878709fa49dc2d285fd247e27a22fec4b124d641da2d2d277096217043d383490c7246dc8da814b046640347fc85fb0bfa169453547a78b8212c483b85ff03f625423c3c99914be170432a92330ede1e1c52887a7139a46dc0a58ef314911e9e52f8655133217043d28e4b13f645f23c3c159236e29243d389cc8cf31d8454d89af14c22a9432a85c10cf239440a58159151a37dc7798a7c8cf31d844d78aa50b82195454d87c30ede13f45468679236e49c453e4679935e2a9427e8a8d08ae19e432a85c113d60b045df8715154119e650b85c10caa0ca46ff82a3130d169691987bd0ede1e1c26f85a50a0e171433c51a38c46468a936c5c50b4948fe8db8159247d4886339815322b539f63178e7ca3fb0d6c7758de89cfb048c73e4fa58bc6391c8a980bc9cfb3e9426f47618ec22a644d486550b8239f491091fd13c539f63b08a991352170432a8a0d24da25ec1518e7d1bfd49b63b089e30ec226a454c85c10caa47f63d28e4b13f245f2817c2d1205e12528aac09f0ee6145a796c62708b2144c8398e669c4b45849178528952701ec79649b5858247f23b0ce25244226d427e8a9322aa3cac9368a8b14f627a422c90430ec149b6712922109fa26d48aa8a930a0616fc8fb8a6b134a29442e08f8ca2ab2a4c53f8a8f154e26c44f684590a1217043b0c7910ec2390a3e9c7d31ccd414682885a49c4b13f493589b5152649f471291551e561e448fb87cf14f6422c93c8664a2ab2a9c9368a7e9c4b2a3c5358f2b0c4e3894194832d22aa277a93eca15143247dc50444db8f7a395c3c887cf0c4e199477984db0652477e0a582bf0641425e25390971bbd199e28587910cce1f3c82850198f4a398c3ab91de8ccf142c3c887bd0f9e395c3c38667215216941949018a4f704cc64f5279865245544f45049a09214fa4cec50b13393996732917ca183126c5154e599cb2430293bc6570caa2a2a93ac2951cb549ce38286ba8aeb083c2ba522f9cb610ec8b04fa59f4a125285cc4330a5126d691789b52172494e2818a5ea38307ec4c250b98b2a494c32a90b924d649cc22091c0a4e7195493587c30ede49cc27e8a08a4e70fb46ef8a04a17349ac4cb90b9137d49c60a58ef2a48b141c8049160936b165492989b4a1731e947258bc9a2fa282e0fd895c936b49ac27e8a0b136a28c454584410caa4702505d26b0cae282c85c8441179142e685c89be941727d49228a14936b282c4da926f8212466a936c45923b549ae2df9042a1730b0485c4a29896e128451452338caa48ca934c6211fe1499e05c8450a4cb03dc0954bc989662f22931cfa51bbd49862198ec2a4bf395c26f44af872611042578e6d18954976283832922c1496e22c85091c8542e608490b92181496663a925785d60c7a820c32520820c8292ac02b005e118a917ce5102b248ba3a4c1090e91494e1a491549ca30cf47284aad8ca61954556525188660fda927c3931c6d493608490c0a49712e48e352498a0e19d2923c1c106bd491622b83ed0e8f12bc1c9844108d210343a38758a487188c771468d896a0e4c3468c4aa47f46dc0a9834921ba44848adc5e10a51428e7fc85fd21452a4e32a8a928bff401438685ff059d42a622b90a8a1e30a8c1ac40ab815643c2886c2cb063d296652c915b097e226c5264a5994b2443491f52418a1e394a52cca4714b212a450f523f9472127453b523d82520bf2917c631067a48ac72d843b0a5202ac917523b9d8648e62198435082148de190832300f20b2a91ac07700f20c8a165c2cb059a00c2728c323064201e43088e509497292c9155231867a0daa548c6570caa2a42505c6570caa282a802c7b7200917fe30185ff1ff148be0d690f09ca30cf47288323245b0a5433941f7863e07dc30c522b867a19d2913c38107ed481e73282d0a3ef0fb42d451db8a1237ea8e0c4bd179140a681484dea03308cc80c515383960db2897d1530cc5442619d82c5221143c605b81b31ca139f619491548f4f188c89745a98caa1ef472b87a70f1a142c80f90f1029618142fe85a91c4a08cc73e51bd81fe434a8dcc50f094a309a75ac1f91d69455631a82c522a92a4e3298657152546de1628349064146d61628349063d46ce0fd917ca33f1c941af516f837a37640ba503b893640ea8aac321063e054c0aa8c752211436e2878e84a15f094416a502f8e0a1d827d2c7630ed527fe0a590b48ecb17e430190d2840f081c27f89ff07f60e3c1c68ec3086a10a43b28fa51ffe40bc55291bd0f3e3a1c14e9155154d40be4ff8ec3086a10a47d28fff0eca081c1f58a990a0640ba84dc6571dc540ce8e086469f4b27fc3b283eb20862a6454586571f4a29ea817d1b315153ed60818e2b837605ba6ecc6d10daa392c32d860305a1375625284bb1459241e8cf87ce8ecb081c27f890713fe38ac76183fb071a0e3c2c7879f086a16548de83eb0eca37647958dd51f691d9653f8a41153a128c3b24fb595123d6c53c4dd9946a29cc54b8dd915091d9632a8a8f14fe2a8c52089ed153a142422c855d05821d92795c50b240d39e619686648e0f040c0dc8706920f081c27f89ff1d8639e47e7861121f6241c103850307f63b0c01680b907d6058419282330b7e40bc2ae8aa09cf327fc4838a8d15522a6c2858dfb08b229f26f1c50b2115)))) (q (q (q (ReplayFast.packedGroup 6 0xcd401b87190d2a01a409e80c90a85295e31c8848902b18e4407c4fd0fc613ec52b88388917230428486390c6e017402d805908aa122c64c881509f6203a40ac05d00b2016c64c86391082083c40a449388aa124a744c571184d198602c82db1955126e8c58e890cc218e442788a70936223c02c801f002a045426781230212305a948c8c1251202d4058852f114e126c447801f002a0454267810918f51986460918b1d12238494480b5016214bc44788a70936017402d8059252235f46618dd70cc21f3c3aa8dec8cc3186c733866105b615c4427863b11b94a468c584cf1d13230405880a3003e00541ce86311d12193446681151ab213f40e948cd91822334287850b112d40ee070928c9d1318c431a8f350c66016c00f80151d1222048b98115096604246274e8980b60164287928f2076237c412ce891049462e460805d00b6016407088d5073a18c431a86331e6a4a3426392910a1e4a3c46f8825041e462c64d52919156142c27d8896a51f017402d850f091e121c46f8825041e35e2946c86f0a1e21fa646c20519194a2e08781d30376040c604528991c2143c4534f35907a143c4284e39a3e23cd471c519f80b6016430a860d06053f665a6857116cd19ee01c867b1fb1462e2428c989193401c1208e8089372224447849b11910ce60cb8338a0b7034482d4d9583223652857c22923153aee2b8908d1d76085a739c5711ce6039a15ac50109b5095e15a82558cb2095412b919e856b1e443d287251c9642bc1af42af856a0abc05e5287809238cc08852858c6219c414d91609d9f0364767459b8ce60a542cd832301f20582808d0110c854a0e08190d2a02b178480a52818a3e3f3a93fc36924fb0a3c8415279839e0db2938c1bd0a7d317e62f8b6d026632a2934c50b0f31499e825833b04c20db271dc0831c75497e307861101f947ee22b846c9aa334e492f8d50a2d706940c44aab8062055491b4a8195562a028b3d167165a45ac57b4ecd8baa16da6bfc5c30f491d1e03b8079064910362208747081a18047664d4f80f647ea68fc52d18e62fce0d9832097b72f6c6bf8bf3049e34925edcbdb049609445f54bdb97b6093468f4c059a9e30141288d98a4bf197c6a740ad814202b415e522181764882919c0a524cd48b619487b8a44302a415e5051814e02ec82841ff805607fa8fdc381006147d68fa8c2d160604dc60b51f98b9e1c8438f51f7856e09c28fad1c1162e04f464251c1826204cc59951938b3e08da6a5c38d07e929be6a58a6f0a1e2a1a818c297043d294e14d85ec8f1718a4818440f881e1e2c529513381c22d6c4064907920e198a690c63b058e1862333c1fb0ccd2d6e5ad8b3d1a42344a117c1fb045d41de181907381ee1862163c2c720e5410e05380a90bd92d6e8218b5aa0e70b240184451885a1142527c0e1101929165228a4ea0a311442fb5043845a089c5a643d588820f52466c8cd117a1424455503b9126126c4554a4f948e144c527502d896645b27fcc50f0a1625aa5adcd571a422d6a7f8c04902293cd638987d09ccb18d473240f181de03c430c4e7d821240ea732c2c905fd390673291f09bfb083c71c4df7862a48f2540c61f150117f619685fc9bc70054011805d073e0fa2513ca27096e1284517476188ae1d82513ca4d0956289a5dfc0a7014a0d4a4f4c6271bed1ef628987bc935b0a341a9499d86921c52485c34922411ef622c8e408d831b0483347a18fa247c2055c15301551d8692f87bc8b83116473e45a58c4e144c22c90730cc116861a585e30ce5167628f8676881f115c207459b869648b418f44df895a29ca26dc50309be136c3b08a9b23f2295226fc4db153219544d485c10ec22a6c8998a7289b71d8426d8aa509be129453d44df89b629ec3b084db154a188426f84fb24ee410c7fc44df8ec2136c55285a5154e187452f8a7b08aa143c2cd82c509fa137c545459b8ec2136c55289ad13d247047fb44db8b3626742df82c50c220afc26d84fd1e6a12fc32a8bbf1216378c30e8f2b0c8a116432a87ad0f561da43c487a11bd6377c2d0859d20a1378e83b89d6977f19544d285c120ee277a485c65513621704485459b89b637f44ce84fd058a140c32a8ff1177e17044cc898f1362267c4d28455205a166c8d14bbf8f22464c3e784b1139a298c4fe8de314a126766fe84db23ea13ec8fb85c11362267c4d2899d0c3a12945df51f7a3ea13ec6fe84db0caa480453591f714fd47d66fe84db0caa3fc427e91f50b8226644d8899f134a115430e899d09bd47d67fc914323e9464e83b914313d93fc68fc91fa9bfb48fc2df84db0caa1e443d692011bfa275a26dc50309b51db672383708b47168c3b684e09e6b0cf47289221245537de3af8deb08b2144c24a8e670237046c8c9425d8a2609725dfc45909bf191412ec7ad0f561da46f5825d09bd2ab63108e2d02963fc23e5c61d0f951e9e2878b8c8f2f07040918c808ccf019c59e45a9894a49a226dc5a50ec22ab45548a9b135e298455285c109b60afc16289eb0c5213f454684570b523cd433344db8ec216945568aa91536298455289af0b821e443e78797151a16a4333859d09b629f23cbc15906420ca43c3c66514f919e616086290f2d17f628590a91daa1e622d2c6790b4a29544d48a990b8219548068a728b4b19e43c385a5135a) (ReplayFast.packedGroup 6 0xdc4608059023a06fc0f38211094e317a108c651114d079e02c84bf18bd06fe08e80b5016214bc460805d00b2079c29b82110a6e047405a80b10a5e028c02c85a9119a47d40e98163037d16a602c87fe8a6f1fa44608537094e16a229bc1e7023a02d4058852f0a6e16a6453854181c245d229bc8c100ba0164108c50f1632330c0998e0c83cf047445588c10162028c02c84a723ea06d40ec81e711c215cc3d687b50eaa1dfc89c889309f6233429f41e781c221fc45588c1073a0c2479a85930b51047608e88ab22c6038443f917b03ce165447041e7915602d4058852f118201642b987b509f61dfc4668b19198604dc29f41c3890e121429b8c82823b02d4058852f006e230408e88cd073a070c4538211107a15040f3463d8cc235aa0f3c0ff1d06079c3e74541842220f425f88888423016c02c821106524502108c4bf0f95070e08e88cd016a02c429781c3016a02c42978b19073a2304051805b00b2076c2538d7d198604dc68781d906ce2c1c6cc41db80ba01646558db7091236b20e1c8c1094a01646618b19026e230425286270ef9047600f801509fa043a01bc037073a18c41084037806e1fa401b917b114d00de01b811d0386076c1ce863d0c9a18e442788c10162028c02c85408c9b00dc08e81db016a02c4297839d0386230405181d903820c5467e463d823a076c1ce88a683b700dc08e81c3118202cc05881db114e18c431a83531e6a22ac19680e1251a18f43258d9a8c7b00dc05880a3003e0054263864d022a1e0a2a0c1d9061e1e5a0edc541023a23049448639006e18dc46e830d109e230428488b900ba18f427e87fb03b633da31ec05b00b2123c8c38c968a8300dc08e8541038516a628788df00b6016494788248a8318d4460850f0c62214405880a300b207640e081231902193464241c3918221a41ce863110d6143c42b411d806e070c42b803703860474460863f0c36143c435863910620c3c24bc2c1237a202a0e1c11d0386125c30d88c10c8a1edc396863f006e02c4051805b00b2070473781d906be0c3c5968ceb190208ac40344978c7223320e1c63f006e016400f801509f613f408b81db099e47d20dfc4fd0fd906de3db872d0f6a1dfc0e18541019e0d7a08ec037023a197405180b103b218fc05a80590a5e06dc18781be836f047405880370c7e016c00f87cb065237da08ec63f006e04740db830f101604740db861b01fe434441e41b78c7222aa08ec037014602c40ec88c10c3602d402e805b00b206dc31d863911be21ac29787e1038203846438cef1a162cd477e811d074e04cc11580c70cf640ca0dbc1b7006e028c05881d90c7e230405a830f092e21ac29781c119f9125e01b80a30162076431f830f0c22007c00a8d59021e125c336849b82b20c820dbc037014602c40ec88c10c7e186c05a8529036e18e4187849780b206fe655915f16dd06de435864503823b6201bc8c1093600dc24b8813036e22ac45e84591bd216a43d5814b0ebe390c85a8850836f200c4468813016a02c424b852f006e230424d863f06aa186c02787f10fba225c26986450f96309c3da82870efe14fc29e81b7037e106c04f86ad0e361cec31e82d7066518f61de863d0ad60eb418891568fe318fc1aa861b1bd21f2c61387ab050e1d7c3f8863b10821ef445a484180b2212442047f19bd21ed43bf8e850f96309c143863f06aa186c31e82d7116a140c3f848b59bd21ed43bf8e850f561d7c22c85a9092a04747814803911a200a44bc05d00b635f46eb8e89114618ec41e88890f9522363f4849a9027230424d84bf1025222602d80591afa0b6c66148498622438a40ac5b107ed204e27d8803816a02c424b852f006e126c31f8059003e005408a84cf0fff330c5c9813318f5125e01b849b11821fa424b86690c3618e432287b50efe14f421e88491fee3ffc881882d10051fa625f88c0892f00dc24d861b0c222304058801f14960cf433b849702c21fa42818889110a2ab444047e9867a12c432287b50efe14fc0da87378be20db224bca4b0c7200dc460849b0c3613f427d84ef111219143d687b50e0a1d543bf853d092e1cdc41e850d0fd91cde00a80a31d4e38d420383ff1801125e74287e8806f230424d8037092e0842286c10b218d125e25f86390c3619143d68755092e143439b812310291cde41e87ed0e330b04245450d8c2202c400f81611c59125e31c84fd092e20f42848840892f186c27e8123112e3b6c19ac5031101084610888cd0936186c27e8334891712fc94143358fda230405880a300b6007c00a8813021e074c25f810303762bbc90682291845084624d88c1094a15cc3d687550a1e233427e87ff0206411427d8892806f230424d8037119a08442878215894a15cc3da86bf066a040c10a4335828a06ec10ac4fd0ffd084601b88cd09fa230405880a300b2007c00a928b0fd900de24d861b0c6e18e401b883d058245cc85582e2806f18e431b865d1182126c30d84a50a2214242868037109a22d41608573215a1eb43d587050e1e0b8c108845509f62232108c35504220a0c3af80e1092e1a141be83ab0e6e1c6c19a42118506016455882cf066a08a40ef82150e3100de46085110936129432e83550c36016424586450f561ed4387875f0efe125c1d28a5705820b8c856856f041e08448d18ab121a6)) (q (ReplayFast.packedGroup 6 0x15de2be85769b330f6465746a9817a40543548fce9a9f353c5c083c71b91353e1df83c3171d33c629c8cf09a1f12e425f8a54990333ec596813b1901342e22f89ec981304ec0a08143181131de8cb8b6498d741ec635440599de31dc2028bae99df101c661c3ff175914ee20b853b078a111264cc4270f01045e0208116991b012c1cf4c8785ae1efa641c439077531ee84f909d04dd315e1409062801f003c1d44957864a06ac18f491b8212246a2d7c6150b5e0c92475c45720361372472c8eb038206ec47248eb92ae06e44754c2f89d2201a1bdc10b06f505ae0858e6282cf05ac0b34c2780ea01e4137485390a6422a59cc13318ad2b7e0dc810318412b6603c80771f65093e03a80791672093c56c824b15bd093e126824f1675308e27c852e983701e403b83491b99306603d80790b75005e014801707352fce1968b6296b31eec7a5911e96732b7459c825116b12e161208c7104de2cd60698ea69633427c62985b6960f13d47054ac78c4639fc8be49f993f226a2558cee124392ab6120904a9227040c4894a5783d6193231ec109123d18b6196863c8b4716fc1f685a28aeb18b42ba422f9dbe08ba4f4c1a70342292a498c33d245e45844988e5a83ef0c7427981f6926349fc918490f871a13c41fe48ff85fe0c0c0d790770251238619e836891bf2d141e48d4291bb006c7cc48cd887649f2460c43b08663f7245ec1ad17e50b0e16182d0838b14e40e248b9805e009c010801b221922d62859190912f13e42808160911b0124087488984820c8c18f861501f22e142dd48858ac63b3243dc5d51fb921ae2128fee90d30304034485b83220334356485788560ee2429d15121d9059e5d88c1f02ce30b2427cc1b02ce308a426c1fb131d21262cf887a9083438405e4831a2b2050c09b8ca8904b20940a18137193d20964188b0e816b20940a180b4906304e45b04825968e04e458548138446087c1788e8a901f03c4087414f81ca053a403c433224520160f88f529007135c0b047ff8852489a3fdc02d00320e6a3f8c1b102591fb6038806f17891fa649881c1121d1f8e47f88eb041e24c23f0c1f105220872246c48d044603dc05b812e8fbb10c41c383ba8fb3002c0088e268f330e049284797884e174a3c1c29904451cf6084914e8dfb031c37e80688d4f10cc1fa467b9d0e17642da46618b8a3ffa326c04b1a9d18f63148e550f3116a6121823b09b515060d0807701b23ac2267c17d02c1125e02886a6891b3a2c110439d80f201d41358804866b161c7c742dd80f20a4405e4215883a0de41d441c3833a3e4a0dfc5d70b6d06de3aa873c806f047401b81b7114e230425f81bf0206042419a87ec837f2bb416e883c836f00dc2a040b5826e324201bc11d006e230402e8059036e02d410a839d1c12141c33a8671091a070c246839d118206fc29c812300b217bc660448d8162028c8bf42159182129c10a8123036d0b866b482db1b35085605a81b705ae01641888ca8816b06dc08e80b5024600dc1ce85070cea0ca446085090c5e038416082e10e221c4c38287550e4e44e410a922b1cde214a10ac4c7110a431c27e910483cf0ca492441db818e01a205ac1b702460b5c05a81db00b601641888823162208a464b41db82460b5c02c801500420c4464640b5836e0b0408e84cf0246126401b80b5016242b41948ddb0ce906de0db8507073a02c405a8529023a2304576884f1bd21eb43aa880e836f047401b922b023a23040db81c115da20c20dbc1b7014602c40ec811d03b6079c2478eed2279079e0db80a30162076408e81db00b23bb464041db806e48ac46084a70a1202c40518059003e00540ec91f5022a06fc0e084fb10b506fe02e8059190a123c68441b7823a00dc46080b10146016425381b703b62c6466181371a1e07641b18674836f0e7408e84cf15f2230425385730f6a1dfc7428aed0a061f8a08ec037023a079c44f81b70c7e02c402d801f062a442418841b7893223042b987ab1bd602d4058852f00b206dc2d481231956085446641b7893206dc46080b5016214bc02d801f037e442442841bf8ae61eac6f580e100ba016c02c850f0cca36b46b583291d120bf44268591106906de46085730f56188405a80b10a5e017402d8059009e06fc24b8f350fb221444188ac7184e1f2c6558dad1ad606dc14384250662123474480e91ed5125e31084968b53016c287863d0cc914de2b1900683cf047446081e7114e0e7429b903b003e005426381148a6f079c453839d023a230429b81090b52220229bc1e7114e047401b805b0c9a038443785371892164c8b9453783ce047432788a683cf079c08e88c100b2198409180e10a6e0e74287928d098e224c084864f181d14de3308123016a02c429788c100b24a2429b8caa8cc3079c08e80b5016214bc01b88c10146198494492910cf6140c0e9467b80b2457433d8c2f026e306233dc133027a321a330c8c1073a3cd4326c64d0c9e202a326c309037d079e08e88c1003e005408a81e7251216a6263903a83cf047400f8015022a03fc24c80b5016214bc01b88c1073a23840f38537109e02c402d8059003e13ec88482c5117221a418389e9065239c229bc2d7062108463138e550cc9079e02c81e721c6213a0f3c8e100b6016417e830306520afc9038664837f016c02c9170823b) (ReplayFast.packedGroup 6 0xa04038809f0f021ab470e86930e763b041d68571173e42746e58b9d05ae00e4034917b172e123c00781c2875b01c414084251d82015c94b8ed11d3e1ab439d83c7018a1a0c1d68b9722f62e7c643812c9d83015c94b86ad0e760f1c062856b0d060eb45cb8129025a41dc6e28b9c8f830efc76047738502464a28cc07104963a5a0d4ce9f198d031656a80c525262ebc3e08bab01720f441e6928d176103169498baf018a1f0485540c595aa4a645cd80c500de2e640d48f02818b1dcc5cf80c5176a45cc0628bb525262ebc94b85190ee62e7c0c586a30456457a7cfc37f1f3d4a669498baf252e14643b98b9f031606840d28ad517322e9c03782830d4608ac062903b17454a5e0648ad48a332b542b587c117564a4c5d780b90a320ed481f837f252b41ec5d645198a321f041ef8baa8f834a4c5d78773173e01540c587c1172e06bc0d481b103462e9c5cc8bb317360a0c03780cd15aa0f1c70247c1a22a4a4c5d784170ee62e7c0d081a7034a2b545cc8bb3174e032424787c0a5272b5406292918bde2ed2947c0c70f2d4a367f18ba8a5170f6c42b5187818e2b523b9c773016e461c5d2527f9d422e9a75bc587043d1dce3b98bb5018a2b523b9c7731d6e49f656a8f03826e2e5a75bcb9b034a06840f981f1064d1e5e2fa8ba28ee702dc7a940c5818a14665d890750286068c5cd40c5818a49f45cd40c5816e04dc5cb8ba5018a461c5cf40c581724a2c09b8b97174a193c93f8bab018a062c02881af174e0a1c0d48b9900de027c3b98ed10eea1cd475e81b11766197c75b87970b3214641de83e51e060eaa28ccbb31732062c05c84d30a6613e428c84d91d862eb293fc3df189b31342694eb78ad615c475b8baaa4fb4a2c02881a30342069c0d28b9717322ecc5d3927d173e49fc143865f00de062c05c86ad0f821c8424785d1175615ac75b528b884e4a245d981b120e9461e1779186a513109420d842117562ebc5d683db1c2949f609b8b9b00a649f493fc0c7019249445d143ad891e0eb293ec1a5174e0a1c0d38bb30cbe109c0d08b9900de062c05b809f0d5a1c6c39085d10ad6088c84f82d706722e82928c5f5175d49260058ba1075e15ac84f52278fc201c45d0520785ae08728dec0c9092d464609b8b9a921f13c4838890ea3173dbc86880dc8a7714ec5cd42f7882e0a2c1e382f7231600cc01c8b9d03d2081217bc6930e620eac2b5909f043e088c17b88b8a3170f1c064841700ae0a2c7709117173201bc8bd856b0b020eac5da8ebd230e0bdc5d38287032e1cd28c3c21d005604aa8bdc28b213a088c83b8b9ca2eb035c7b1517384ee457a8b8c41722cb17bc5d7515f8be22e8a849c56b20ba2ebc1488ba105162e8c14c8bb500a609cc84987750ba2457605d80b70cba197c5d9852f0a9e152c5cd8139176141761488ba100e20a2c5d18299176a014c13980bb016e033c20d86ad0d4a1c8436185cd0ba2167c32e865f175a2ecc29884d709ea2e6482e8150801b066c02982db000e1cd475786e1001a0862003c007001245928acc2971cfe2e7a8abc27305160a345cf8ba703c60b6c88ec2190d66447249fc26b049608b449f514f972e0bdc5d342a984ea092c154507381ea41ca8a0c0d7222b2e6c09b8ad4a22704dc7c95109891e3e4a702c4191c09308e0d9866f184614c2881c3c707922ebc2a58bb0a1c7064413c8780a1c301c413f87349e8f09dc13e8ba31e8e2e82868c42f0cde152c29750ada0da105c855c41508362eac5d68bb50afe1f7283bc229174a0bbc5cf50578706415a833c19b174a0bbc5cb506381e604a281dc5f1176940ce5cb901ba22e2e62402c27304ea09dc13d8ba1173e20145da4ae3833a06645718b969fdf2e8c11680cf04f6427c154824b1741144628884449fbb41b456a8c57045a00e47704f9986c22e927c9c12f172d3dae18d8ba09e6b069417d4f1186ce2e92781c37517513b8606480689dbf033c2224c57878e2b523c9ce7f173e07a406787410e961e4c75e8775084a015c1e384450a2215ac84f909117420a5c8498ba703362e5c11089cb85de2e92288c3c7084a1e8c79783ad13962eb42888ddb17651bce2cf827500e2078412586f31d561c8437d86a518ae0cc41554ecd8502444a758c289057a09041038433121d3a861758ba4982701c46094e8997423a1e18d8b989d0708ac56a4e7f95aa39ce0678285045639c61e3886a9cab16642e64e4384ee01547138ed11d2e07740f1877504922e842e6831b0b320c5c4844e35833e065c5d984f51731383600080091d41376e20b8e0d0f263af41d5837300220dd46ed8ba89c1b062c13d80cf082e17342e885990cba38341d58ebd0e9a1114299925118e600b45cc8197032a2e9c5cb82f7025d38361b992509bb709ec20b880724a213d42cc8b991fb6065c0ca8b9d174e2e5c6ed8b9f0ae2089c88a4ddb85ee37224e5c379175a0dd45d4800500160dcc13d80cf082e015c3568ed10e421bc44e585cd0b9e15ac2b88b9f1bb62ecc4038fdb173a078484f8ba09bb7033c13d865f174e0a5c56a9091092e08b45ce49cb86f20dd455985bf1395017e212857103c601c414280551ce60eac39987391d7a3a7c3df82d700be372439a4ae3a0aa2e6202fc0c500be2e6c57180df024d37260c5812c9b3715c41ba8425075d15f688e8f1120cd))) (q (q (ReplayFast.packedGroup 6 0x3f4c5d943b1876201545cb811f00aa2e5c1d88fa3173e2e9416d8ba715aa3b04359856b05ae014c04b802d0032007c01280c51f621a8c5d187a906c22ebc1a992970cba18dc16585790afe18645da80fb173201bc35546a395aa3b04359856b012e00b48c3822b1d0e10e41d983bd1c1a1a8a743c097230e3b04359856b15aa08ac6098ba100aa2e5c1d882db174e2ed4721806f1d0d3ec6146829317462e848c3822b18253e8e2c386b29d831acc7608baf1e8f106c2bf8bb49d8300b42098fa29c372e9c8308ba08d9301545cb801f004a03147d880db174e3cec16d8b9e8d67015401686b3076d0ec602a8b97012e037c01686c9082610dc218842b17662eb45d7819d00e64a5c757848717620ec41db83d720f10ec63648437176601545cb8413033a10ac5d7929701be025c2188bad00e63abc2438bb107622b5409b8ba51736193c2a984d28d9300b436483b28df71bec0344cff8456076c37dc00304251b2602a86b395aa0f7c83a45af8d66331a2d6d141017915de145802b240d0c9e757823585ae088204cc6c90e3a1bc436286e103c60b6c11a821305463dfa02ac02d064e2ed42bb90ab01320c9c5da8299173e015414a8ba1051e2e8c7418e9905ae33fa0c6c1d91735015604c8327176a0a645cf805501e62e6414a8ba103c60a3c5d19187031a02ec037809701be00b436f86e11d561b0c39a823902a210742cc85ae8aef0c9c5da80f701ea15da193c0990b5a2e8c079828d051203d419345af89ae0ff45d645ad8b5a2e7c5d282ef19fd16b6741802d0b5a106c2128baf1d822eaa2d6d18715aa06340798b9900de025c04c80bb005a03142d68bab0ae23f1437245ad87760ecc2b583bd0d45063604c80bb014e03cc5cc80f701ea025c016801f004a024c0cc818d032e2ecc5cd8ba71c22421414b8bb515aa2e8c5cf822b0b5a2eac4358e73077a440c2288bae813303dc07a802d223a02645d585ad8b060eea2c4cbad013b15ac3ee4099813a2ed470d8025003e031488e80bd017e3d1c5d38099173e03cc5cc80970ae210942c48b9b031a45ca2c4c0bf20da0be662b886b15a9027607980f701ea162404e85af0c3102762d6911d018a03cc07a8f47174e16248bd8bad1c36009400f80bd017e2e6404b80df05f20d4c1aa8e4717460ab437d86c3223e02728bdc5b1064916262d6911d1e8e2e9c07b80f5005a294c2b58589175645ec1fb8baca2f7386c012801f018a447405e80bf1e8e2e9c04c8b9f01e62e6404b841d22e606345cd906d18ae19f456a517380de1b9416b8f388b5b009400f80c5223a02f405f8f47174e02645cf805501e62e6403780f701ea025c06f802d0cd619bc30c8bb3033216b45d6841f22e5386e012801f223a3d1c5d38099173e03dc07a802d22f62eac70d83df15aa2ec41158ba3210a050c5cd517b804a007c062911d017a02fc7a38ba701322e7c02a80f3173201bc04b80df005a45ec5da85711d0610945d1908501b62b545cd8baf031a2e9404f8ed10d0e0bb41b086c70eea2eb45df81510cba135c2e9859907f945ee04c8b9f0be20eb22d6c5ad07ed45ce04f86c7223d457e2198baca23b44748aad297175e4a3c56a511d9e8e2e9c88e8ba505da372288ec41301322e7c02a80f3173201bc04b809f1da21b1c3ba911d176a45542188433175615c472a8206a2ab03cc5cc806f012e104c04c8b9f00aa027c363911d176a1cd475e80df175a447c5d98437085a2eac5d785711e5e2b5288ec0df087610d43408bb2a157320c5d54f53803e009406280bf252e02f42178bae9e8f03cc19489cb81ea0c8204cc9cb013133fe062812c8d9700ac10f40998056087204bc09704e600ac04c821c8d03447c5d64099812e02645da828724fd026604b827300563d4a04bc273003e009401580c5173e09dc13e8ba31742025c04c8f41048d02665cf8283174e025c1428bb5013202766118bb281332e7c13e8ba1050a2ed42d88bad0b320a0c5d3831b173209dc5d18025012e2b5400f908517363d1c5d7809d01be136488f86cb0e8a0fbc1bc907b17563f8c0a18bb0812f2e7c1428bb5086a2eb421c8bab06f210ec5d9801f04fa2e8413b8ba305062e9c04e8099012e037c0168019004a0b2c18d8b9909b2447c36286cb0e8a0fbc2cc8cff173a077c340803915a93d1e1428bb5018a10bc7a3509d8ce218342da5077833e37241768ba6a06706740cc903288c3017424c8419018a33bc83a807b070e10c470184d7077641dc096857900321184690507780a214d494b80c522aa121c80dc129172d3e6601787dd076e3e645d64fa1832638127ccc3d920f53c462cf8ba09d830f747d04e1d850a123c2b8911c9a0b106c1438734990f2e9c487c19b172e065c80d485b818a04a217ac5710755076e11581da809b01ec21985f1176a321c5cd8bab17520ef40628ad505ee15ac2b88b9f213a0a2c79d8c53009a427c6e5821f005600bc8a0890f05ea2e5a17bc375082e015c1d581370e762e945cb82f70fe2445c5cf82ed17320a145d3806f10b5321e21e80c501ae0fa42a68f1103b10a061408b9f0bea0eb67418ba285030dd421283c10ad60eac75e805709320a045d180c7045a2e7483a8ef905de2e9c3f08dc921c22e82140c14317360314682400f801e067c0c98ba717363e6406282fa801f0f1c94b842500ae) (ReplayFast.packedGroup 6 0x8d42448bb10a9a070c7058bad09ae1f1211ac0fb05162e8c8c38055172e0a5c5d3819b05222e84038809701be00ac19340fb809a2e6407d802d0032007c012802b043a087c2bd8d20844b10ec3378f6e838710cc58340e789ea0fd2005c01f004a031405f9297017a10b45d740078056001c5cf800b052e481c0038b9f00160a5c02a8b97033a0ec45d5848f009a2e6404b80df01ce3abc0388f6a81cf00ac0e1400b800e2e7c0158ba701ce002c8c38ba30516070e11a856b043d002e5d3833907622eac06f8055172e039c0e186b70e761ac40038b9f033a123c0268b9901f2014c04b802b1d5e43840058ba1075e0a442b5814d044a2ed418086390cbe22b219cc3b11756037c02a8b9701ce070c35b873b0d62001c5cf819d091e014c04b83391d5e43849244339809a2e6407d918717460a2c409856b0469039e0038b9f0aee2e8c8c382d700aa2e5c0ce802b0442424c10e400780aa2e5c00382db09a22e9a003c0e717460ec45d58339176a15c42488055172e0674247809701be08d40038eae89a3039c5d183b117560ce45da85710922141c06282d7174a0d841a98411062512461d88bab00aa2e5c06f8289051a2e845d382db0b5e070a19cc0e7174601545cb819d07622eac247804d1732025c06f80c5051e3d4c0a68eaf05960b6c5cd8ba706ca035c0aa81d0829b01345cc802d02990b2e02a927c81cf039c56a415f8ae23a0c04c40e7a30e01545cb819d07622eac247804d1732025c016822b013215c45da80e7029b01c40398ba1175a10d42d8815f07f9039e02a8b97012e06745d283b11756123c06f8eaf026e41d416b82db17362e9c1b18f1c81333fa43ec83ae809b0ec45d58055172e014c04b806f032a01345cf849117460b2c8c3856b01322ecc24784230d5a1cec1d780111d06389a04cc0e7176a0ec45d5917101ce2ed40a68ba70cde00942488ba30132007c0629187067202f402a8b97032a01bc029809701be1a94361815109ae3d820a6c491174601345cf8055172e0b6c0a6449181ce2ed402a8b97003e0094062828f1ea616b419cc0e7176a01545cb819500de0ec45d58053012e104c21a843b085e1ab45d68bb3175e1cec19c42cb81ce2ed402a8b97032a01bc1d88bab00a6025c5d1918709221ab439d82cb086a10ec2178bad17662ebc19cc379091e315c1d442cb829600b400c801f004a0b2c1d88bab00aa2e5c06280e7176a2e8c04c8339009a2e7c16d8ba718462ecc2478025003e02f48c38195012e01bc02984910d5a1ddc35286c301be00b4268865d0a36135c26c8bad0b620ff2268d0430b621a02248c055172e01345cf833905b62e9c5d1809901ce2ed40a583b1175600b400c801f004a03142098423083a02f45d98bad224a16c4165c2cb06490ce65d1809907622eac02a8b97003e00940628339174605345d3918701ce2ed402a8b97032a01bc1d88bab012e037c00f8025018a3abc247848917662ec421d8e110cde462a0a6c099230e05341d88bab00aa2e5c00f8025018a0ce62098417017a03a683691148133461c0738bb5009a2e7c02a8b97032a0ec45d5809701be00b406280bb05360a545d38ba105b6026435181510846107426b8bb3175a0ff42f4853081cf01345cf8055172e06541d88bab012e15c421280e701d22e8c8c3833915aa0b6c7d88ba681d3039c05d83b1175601345cf857100aa2e5c0ca80df018a0a241468ba1174e078c8ab82db1c3a12243df833917662ec436f92970d862ebc5c8815081cf0ec45d5804d173e15c402a8b9701be007c01280c501ce02fc94b80bd175e10b42148bb316b22eb2073c3b1175610940268b9f0ae201545cb819500de014c04b8ed10d5a3a7c39d833901d22e8c74180e70022048c1d740e980aa2e5c0268b9f06722e9416d8ba707622eac2128195012e01bc0298ed10eea03a42b880c516450ce61d88bab084a01545cb8195012e01bc02986ad0e763b4474f804d173e15c407ec6e5043200441d5806715a903a61d88bab084a01345cf857100aa052c5cb819500de014c04b80df15660b5c16480fd08a608d476886ad1d5e1b9474f873b09223a0c10c801103be03a41d586e900ce08c211ac3b1175601545cb80df003e009406280bf252e02f45d7842d08522ecc70f8bac809b00ac0268235230e2c4c5d14235809a0ce401584d105220a5c1458ba1174e2e8c11a86a289a30134365433987622eac02a8b97003e00940628425082e2ed45d782991d9e4452026c02b009a0a5c750821c809b45542b58ba70af616042e983b117562ed421280550296497c5cb819500de014c04b80df005a006400f80250056031476886ad1d5e1c7439d848f09122ecc5d883390d562e8c7ac8ee5175e0b24690830115aa11743278f2f09a22eb41f2804c8d5715ac5d38581176a15ec2e983b1175610940a6c3b1175601545cb806f032a037c04b8eaf09122ec42478bb300a63b4438e86a50d863654199814d17360d540b18f728d470ec45d58055172e01bc0ca80df012e3abc2448bb1091e2ecc0298ed10e3a1a943618fb91efe058c6ca83551ee62e6a19cc195052241745d08baf22ba0ce22e9c3b117562ed42128055172e06540378053012e037c016802b018a0b5c2bb8ba3230e08743f086a51da202ec5d086c30eea054426b907107fa2eb42cf911f0ba6)) (q (ReplayFast.packedGroup 6 0x105c56a929700a22e941b08ba7190e0b6c87086e1198d003e00580c500f63cec5cf8baf17562b542f88bb5050a0e9c1148b9d001e0adc57d8e46801f17c45da8baf15aa0a141d38229173a039c5d0800f17660f1c11280c5185e2ea41ba805f20ea151417b818c81cf0a248a4400b9756089456a841301ce0ce42f885f5176a2ebc1308b9f18a631ec19b85850b22075c5d684331766003c5d08eb1001618620ebcad5078e4a5c0628f2f1d7a1d3422283ff0a662ea41cb84790a062ec40eb853a84c309242098ad5050a0e9c1148b9d04c22e8400781e3064d0e9e56a92971ce10ce615b80e6866f1f8474a826e81cf08942f88bb515aa17d45d79221000e031419b8b9f174a0d9c5cd80e722250cde56a83c708260a145d2836706c22e6c5d381910d0e2eb42198bb30f9a197c799874e864f3b345d9859f22bd0be61e38ee0844b089492842cba2262e6a112c5f1176a08945cf8571175615ac165903f175a0ffc7478ba885970f741ec8ba90ad61f746778bae846b0f645d483df17622b548198460844b15ac062828b2202089463d9220844b372c84f904a84333a2c10f420d9e1a2eca104c417077e3e1a0f8cbab173e09dc02b92970826001c0628e7f176a10d421d8bad176601cc1bc8c5720663b443c087351d3e1a4c75e83a922120b5c10441c3976a10ec5d98057252e104c0f481f1173a2e8413a851903532b8c0abc19d033e453a0a6cf991d6d03f621b80fd0775049694b829705220a645d38ba1176a066c0388d0481fb0dfc1c3929481f7035c5cd80e9974a039e1778f0281bf09dc00380c50d2a1b8467f907505ae04ba04cc22b04ee461c028856b1c1a3d1c3c04097976209ec8c383c901262e7c741886a8127356c177907480c30f7481f8fd1071616d202ac2990b024402026c37f1b310036003885a80170b9c5d24007805a0ec45d5804d1732001c2098423083a037c5d9400780aa2e5c00f8025018a001c5d98093001a2ed421d80bd01d2002c1658b9a80170264049800d176a05340038bb30016018407d8b9f07622eac02a8b9700a6025c00f8025119a315c56a8ba31f2e039c39c873b1d3e1a6408f8cfe81cf0ec45d58c57001a2ed40038bb300c210ec0268b99005a085406fc0e7175902660068bb501f62e7c0038bb3003e00941658b9b119a0eb2006c055172e445406f8093000e2ecc00f804d173202645d18f69175e018402a8b9701f62e7c005809707622eac2b8800d174e0094841836518ae2b54219922115ae08a45d68739173a1dd41308f110b99037e04980071766007c0268b9901322e8c7b48baf07622eac07d8b9f0016025c17c409987622eac07d8b9f0ae2001c5d980930016018402a8b97012e007c0128e830132063c5cd8f5715aa39cc5d7409380c203ec5cf83b1175601545cb809701fa024c0ab8bb50ae200345d3828d05262e8c5d08e8322b21b745d786e70e7642346cd8bad0a562ea2049c0bb00c203ec5cf800717660ec45d58055172e037c0499297230e2ebc5d186c9051e0a240928bb517421ad42b881a882af018407d8b9f00aa2e5c04b80df05360a545d38ba103360b6c7a740fd80c203ec5cf8007176601345cc8055172e025c06f84f5175a01cc07e8157176a0a6c5d3819b1e6d055e07e804d1732001c5d984f5175a135c03080fb173e0ec45d58055172e025c2b8800d211e2e9c2cf8293174103f605d8061000e2ecc02a8b9701be024c94b9187175e2e8c364828f051204945da8ba10d5e1d0c11a406181f62e7c0038bb307622eac02a8b97018a12245d88061252e461c0058baf174602ec2a586c9051e0a242948bb5174215c466391a5046901861d88bab00aa2e5c2448bb101f62e7c0038bb3009a2e6400f802500c2063c0cd8b9b174e15341128ad5176a03f47ab8baf1ce62e8c8418365224d03f62a680a701763dbc705834102ae452a030c055172e048c0308ba707622eac02a8b9709122ec40038bb3003e009406281c3176a43441128e110be20372030c3b1175601545cb80fb173e014c04b82db03862ed40a687350d4a1a5437080fd074a0e9c03082098df62b52030c0fb173e01545cb805301be083433f806115a903f602a8b97012e014c39a86e11d7a03ec5cf83b101fa2eaa0e1c1c301f62e7c0038bb3009a2e641d88bab00aa2e5c0298097003e15c410487350dca3af43708e8304322e8c0088f690756315c5d7420987622eac07d8b9f0ae217140038bb3009a2e64016801f004a0314038807311a22e845d6843309ea0ff405e8f610b6647aa0e1c0fb173e001c5d9804d17320ec45d5802d018a02ec0e1807100e62e845d6829509ea0ff45da85310b6615c48f588d08387070c5d180fb173e01545cb8053012e1cd43708209176a0a545d08e831d3108261d88bab012e15c47418216838703ec5cf83b1175601545cb8053012e0a3c1448bb5174215c40388209198d03ee07d81c305162e8c8c38055172e0a5c5d3819b2125070e0038bb301f60a445d08299176a01c404b828b1746461c02a8b9700a60a5c5d3819b0d5a1d1411a8ed10e3a02ec06f802b018a070c5cd8357064e066c298865d02460cda11ac04d17320ec45d584d709ea1f145d641c381f60a445d08071012e0a2c5d1918700aa2e5c0298297174e066c356874505322ed405d8007176601345cc83b11756) (q (ReplayFast.packedGroup 6 0x78c038841715aa002c13b822b230e014400380c5121e1cd4370821300230b6c80d400f83360982002c00b230e2b54028800f04e60a641488297176a2e845d3807100222ebc20d802917560f1c0738b9d03d21e4c002856b0ba2173432f859f17662eb482c8ddb0f822ea2002cad50016461c0078291174200445d7802917560f1c0738b9d000a2e94049864f0b2d00a60028011175e003c05d83350b0e2ea481f8cc2800b003c14c8bb5001600445d78291174201c414b8ba704e6461c56a83bd01ce2e74014800500d22eaa002c3bd0836461c56a80050ad6356c02a81e900660812002c05f000900a6005800f04e60a445d08011175e01c40348bab029a00a2034c587046a03f45d9402997522b540058ba5230e003c14c8bb505222e8414b83bd01ce2e740088baf083602ec02883a306ea0fa40148d5b01d20bbc1788b9b172e049475e83a9091e2ecc3398f6e80532b540288007018a15ac3d181291d7a04945cb4011801e0a445d08299176a002c8c38ad500520ef40738b9d00222e941ee83e707c62eac5d88ba90502025a008c27305322ed41488ba1052e2e9c03480bb230e2b5400380c5031a004437c87c9055a2e945cd83551d8a3d9c83a401180e2461c56a8051018a1bb439787410f02438c2e7819f032e2e6c32e8bb31732153c296823918e6135c00887c71759063614c8bb5084a055e1ee8baa80d32b548c383bd00e2014400385990b3e2eb43ff8ba9007601a434986970e021f245d28b9b1ece2e5c0cd8781084a487c5d540e7807208b403486970e020aa2014c0291e522eaa014c00f05222e840388297174e0a645da82730016461c56a8051084a00a40738bad0ffe0e042958599073638d40258ed1173a1bc40f040e7801e0a445d08299176a00a42128297174e002c8c38ad500a2039c3798b9c829b2b541168b9d01cf07a482c402995aa2ea41e18029001e0a445d0800b053a039c6ad893f1739039e56a8ba9078600ec014800f05322ed42128291174201c414b8ba704e6002c0748b9b01ce08b45ce8ba5012e193c2ab84d281cf461c56a8055a0ce125a014c00f05322ed42128291174201c414b8ba704e6002c8c38ad50ad615ec10d8055175a039c5d4803b06ea0f0c0148f4c81cf22143ff4055976a2e84038829d15aa0fac2cf83790b7a00a44af83c3175241645ce826b0496251a014c56b084a461c56a8051000e03141168b9d20b22ea41e183ab1d7a04a439a819b172d003e02d800b230e2b5402880c5001e2ebc7598bad00e600a45d58055083a0de411685ef173a2e945da90911df238bc17782e705e209ec2b5857b174e2e5c30c819b0e6a3af41d587bb077a0f241e18bb317622ea4881864f08e100a60078baf00b6031421580bd0052161c1ee8fd080ab003c5d7805b018a0fac02a8bb3085a0b7405e8ba10bde2ed42cf85ef0b72208202ac00f175e002c56a8007018a039c1e485ef17622ed402a827b230e2b540288fe70df2001c062814d173603a4889414d84f63b1c76240e7883a01cc0078baf0016461c56a85ef176a09ec0d48683092e15ac01c9091173901560ab819d1f25003e0058ad5018a01545d58417001e15ac2c085850af62ed413d805f000a08b45ce8ba50f263be471782ef0ba217345d382e7172e166432f861903362ecc3438bad086613c45494005a30e2b5417c8033000a00e43d18b9d0e7207a43808f550405017e20b8ad5078e461c34986990e621d44288400f80aa2eac005829d15aa03148488b9d007208b417c86970e023fbc10f81c32201002e5d1800b0f2e2ebc0078b9f051601562c3814c801f1e5c5d78ba300160174062805f001e106c20a8bb5175a0a3c03d80bc801f2e8c81d8ba3044a003c5d0827d0f2e2ebc94b8ad500a2039c03887350dc2331c16b805f0016017400380c500aa2eb403d80bd051a06345d34055974608940078ba104fa1e5c5d7929715aa014402a80e780be003c5d081e3174a2e8c005805d044a031404d8c87051a0d8405e85f1057a01ec5da8249175a167c766405f801e2e8413e8ad5174a1e5c5d792971746002c1128051082610dc218843917662eb45da805520ee06745cb40558b3e01c4862400f95aa003c5d28229173a1e5c5d792971746002c02e8051018a3d0c0738cb3086e10c421c836706c22ea45d98bad176a2e6c5d383cd00e60a140c88e04801f1e5c5d792971746002c02e8225018a2e9402a8f43001e104c21b843108722e745d98bad176a077c0399131050a3a7c0eb8e2680ab2e943cb8baf252e2e8c005805d044a2b5402880c5174201c413e86dd0dc23a7c02f8055017a104c21b8ed11766075e83b911b172d01565d0807b103e01545d6405f974201c494b8ad500a20a3c1468bb5174e321c68240558af215fc2de8bb50b3e2082007c797175e2e8c005805d018a3d0c65984312529002e2fa800b17562b540628baf001e2eb402a8ba100f23cec5cf85f1176a41ec14283a7196608a45ce40559756089456a8baf001e2eb479787391d3e01540eb8b9f04fa331c02f868704c30b5c6e48b9683af0154119800b018a016c145904b10810156119800f175a2eac56a8baf078e002c06281d7173e314c145910100aa3cec2de859110922ed20ebc22515aa3cbc3998eab03c609f434385f1176a321c3b9828d1e25063616d8f9280bf) (ReplayFast.packedGroup 6 0x37425c84bf148d037e284909681bb226c53b889b0966293206dcca718ba04cc5b540c5835a42e204dcc5f0136303c0a08b10813704ec09a8af681330adc1b4409797262e5432f8b768127353c1e68b8880d318d4031d1170601017e4188c8080770b04941403388b20972018ce19236500a6045818880230b0439e87ad1bd1003e12085ba801b195c3b0400b8c2a183417f40098832067c3c040078226459a002c0ed099d000e0d5916a800300345cb8ad52322000400280d7100a2e8a000c005000242b40069115172d00060018b9f000200345cb8ad5026e2e945cd82eb1f09000e0018b9d03be002400386931d4a084c0008005017e2b5402880e7001e1e02003c003173a2b5401c8009001a2e5c00280a920ea04dc5cd906d00d20be40058ba8800700240068b97000a028c56a8007026e2e6c83680110d2601a45d480030dce1b8474f873b005201c40398ba114ae2eb2014cad5000a00345cb8137173641b40348ba920ea02fc02887352236024c5d98e9117560f1c7ca82f880070024002800d172e2b5409b8b9b20da004434980691752012c0018001174a0d8c83a8b8b0425000e56a80691752001405180a1000e0774001803105f20dfc5d5401180022b540068b970012001405f80511d4a003c3c080e7032a3a647444009801a2e5c0028ad504560022007c07100de3a22005cfe3175500060068b97000a2b5400080099746035c8c8400180022b54004822d045600ec5ce81e9173d002600280bf15aa01440068b97174e066c00487350dc21e043498001015200a45d4800f173e0b6c3728cff006615ac03182f90015003e000800d172e2e9c0cd8ad500a2001405f80090f021a4c0148ba9014e001c0629113173638bc0088b9c801300045d3800d172e001405380a3000e01c4039800917422eb40078b9d03d619345d4803b00521a4c752805f1c5e2e7a02fc2db042500ee00280a715aa08ac10e8b9e8053001456a8007018a01a483682ca801f00040068b97174e2b54116800f173e0b6c404400fa44e00065d38001001e2e7a008c005015200a2007c00f00de2e640398bad00e22e8400280a9213e2e942bd863b05ce186427b8d4a801f0b5c0068b970336001405f80a715aa01443c087350d263af4019800f00222e8c5d48069045a2e748949091175615ac1044033800a02fc56a8051175e41b406d8b9b1b2a2e8a008c00d172e066c56a8051000a02fc3c086930152028c0508007087a003c5d180dd174a0b9c1788011173a00a67ee8335175500460f49056801f001407d8ad480173e3c5d5400185ae00345cb8ba70336001405f80a915aa41d409b8b9b20da035c5d1822b00162ea47f18bab078e00cc00080091f9a076a005c03b00d20f3424b869300123a941094005801e2eac0088005086e40cc5d940058022003c5d5805d000a2e7c0058ad5018a00345cb819b033a063c5d38bb3173641845d080e720ea37bc2a68f508023017c5d78029001e2eac0058005173e09dc56a822b230e00445d4803b079a125c70680730b110046014800f1756002c0028b9f04ee2b54115918700a20dfc008873500e62eb404b856b1c1a0ef470a4097801e2eac0398bad08623e3a008c00f1756025c1d980970052003c5d58ad5001600145cf822b230e10e42188bb5175a01cc1db856b0022390c5d3409795aa002c0028b9f0456017c5d7869500d22ea40078bab077a0f5c06f406980760f34770405f8bde01a40078bab0132017c5d68bb5001e2eac21580c500ba01a404d809720c22e842cf8005173e00a4005827715aa08ac88886dc8137017c5d68073001e2eac215802900ba002c0028b9f04ee2b541159187018a026c60980111c35026e0078bab00d202662b58856802300a40058005173e09dc56a822b230e001c06280110dc9025e5d3842b018a067c0c88bb317363ea42a787150a5d01a6007815680bf003c5d583dd1c2900a656a800d20ea003c5d5805d018a4a245da80291766106420f8baf175a0f6c75985df207d00a69448bb5001e2eac7488ba900522ebc1ed80558afe41fa014cad50076026c0078bab001600145cf822b082a0f347708bad0d2602643ee400f800e0314007809b00a9003e00380c5012e0b5c7c98069012e003c5d38ad5001600145cf822b04ee00a45d7805f230e19f4062819d031e2ecc5cd8ba5220645fa073c2d7000e031408f8f92812f01a40148baf15aa002c8c38005173e09dc115805f0bde2ed433e83c31752085c373872101263aec5d68e550ffd024e00380c50242406a034c007018a0156094805480bf15c4948405580522ebc94880550ad62b540058005173e2e5c0148baf04ee08ac8c380c510d610940af83c901c2304c2478bb117422ecc2a5842d0a5e418438a4055972e002c0028b9f04ee2b54115918700aa2ed42b8842502be234409186e480ab4594014c3a3001600145cf827715aa08ac8c380c51ce607c41e38417176a00a45d08079052a02f402c8b9700aa1f5c019c0510e6a125c7cb86e10006048c1094029800a2e7c56a800b045639cc5da83a303e2001c0148ba7053600cc02a8b971f9601dc5cc81990419015600380c5032a06740c78b9917662e6c0bd84eb02c100ce0028b9f03c601c420b8ad5078e002c13b822b230e014400380c50e6a3e5c37082130246406a014c005173e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3abc21184171692153c5a2441d823a02c402c918108be0bec20e82272319117e0a0813b0452302a20ec05923110a0e02c8021083a3f7c2cf8282883b0df408e805b00b206a60d48825028604e405a822716190df601b88750bea13fc6f1432b823a016c195813b1a4a08a46ae432b80b6016464582e184523252156c4d707e9086e02e805b16ae108c5a8411d823a086c411428380b23024584813515dd086e2ca8a4e83b30b043a4411d9dea02ca08ac05b045a089c5aa41078cae1e92070c4a5076102ce20e805d00b2007c00a80b308ca045404d91671016153407088a70212303c62d848f18c1038602c8015003e119408a809b0932471a059c0e1077a2184058805d00b6016400f8015023a02cc08a87db0136459c24c81b51d8a036c4408de90f5a1edc382872d06b60ca417e8839218e3fdc091832b020e32945888c97082e086a059c11d0166038443080b1014601640ec805f0136074407f818302ee058c141862316090a0e02c809b01fe20c457686df107a12b46548bf719b23bf490686c10079047605980e1083a223c08e81d9898600da08ec41d114e2be405880a300b2017c0e8809b02ee060c07f841d0fbe03841de886100ba016c011801500420b04863862f02461c0c55e8ca51622325c6548bb90e1e120c24280c1006a397c3428cab06520a0c195837d0ade14ec35a8ca7195a0c8c20b86870d2e081410d8d2c8167107446a80e110c2016415680b300be130c08e40b381c202cc05880a300b601640ec84c308be0b5c1a9849705c232a224bc0b30162117c16b835310c212b402c88ab17e60cb409d8ca088bf02c405181d100b203840ec84c3013605dc07f845f10a2187482082bf21a612b441e445f80b206d402d82fd065246a424b845f095a227a22fd01310c10ab602d8059003e005408a88930136459c30e8499036a19148d587b710721cb480482fc81c30ab420e887d1ab203fc070805b00b2017c17f913d093221bc31090d3058220d417e91a915da0ca443c887f0ae21e6a156c41d10fa038443081b50de620d4156845f0f6e1cb47fb835f03f20a7437d46f380b2016c17e832901c247f4437468b88fa3fc220ec05b00b21a2c20e919f0f3d1ba63748d2a8d17218405980b10b2a1bcc1a9868b0b1e1cbc19692048e5f038402d8879208e2032345c5950d151c7631986508df7016c89946f3806e382405880a3098a458c6ac850103a11bb65ae8b8316c11ba62b88d348dcf08b45aa46e5863a186217bc33d246a0bda36fc6210c4620f236ed09f1be91b2e2e28e408d930d247fd407780ee4672361c4f909fe118a35bc06d00e62f1a278c4f10866352a35ac057084a3afa13bcbbb04ee2ef42038cbe8d67106c22246b1801e10d4803427d8086081211bc44f0bed078e0f1827d046d1abe2b3823f0b6d1aae59c8b628d4709041364697886a2052349c0791e911a0e0378f188d0348a454e467f867a0c7a33ec995131a0cd447a46798ce6233433a463da412129c51c45fba41228bc25e8a768a53170c4d743d3918214a20dbc49d1c6e06dc1e9458d815202e40e8427384e616322f5c5d70ce1177e312850b1ccd174e38281e68ba312f465b45bd8cea1dfc283927083cf1dec39281c11cde079c29f45af80fa3fca2d6c43507e9167e604813f0b3704e4575458980ea09aa2c3c35b1dd63b5a2c2c109020624822bfc16f0da21b347258e57205115ee081863c84ff0a0c13f8d5485a742dc169457981ea3bda2bbca6f1529107e0cf841e81e70b2407945758c4e477229dc1a71f9114c632986788a5f0adc134452b806a21a224bc63f092d07c60bb81f08a3701b43f6434b8696166a28cc6571fa914462198d1e89a3189c3de44cf826a470224bc61d15010ce619c8a26892312cc51444718b6a16ec21c8e9288c303447f040c589ea0312215c04507020e6a20fc2871e2910763078d148127024c6a783c9078a0f045bf4093812610741e783cb170d10766e083d116f5024e0498dc2882b45dc6d443fd8c1a18540ef4297852e088a1f1c4bf14ce3a12165c2cb04e10b7e38982de87bb0ca472f43b19db215ca1d7c5231f9d0eb615b82cb23ed0eae0de8852874f0704259853e87474544733438f8c7246dc162834923d1024e0498dd286f301fc6f8825e8673130425684b914390cde8168a29143e12ac5234335824607a2193c04908fa38cc08a42ff99d6325c09b8b4c85ef0cf4144c28924550bc63c2857485bb156c2fd90d50b6d0b2e1008f0b04090af67bd85ba855b12b443742a98206042448242918c6e147c2f5867085130dac1b488cd0ce50a065bf840316f909de5dd8cb084e70e241d94261814e3efa12ec96507262572125c103123508e6068808c846b175c6e7422588520fd210dc283045246f210bcf5f14a60c7a109c5bf154d083607681608413010479841f181da06840b041e98206051493990c683bf0e241db41dd8a1641220edc5c31349075e21a9122838729bc54f41a98352070c595822919d1070e1168227165106a666f8b27045633720cbc52703661c520c7c24104dd06361c783fa82bf0cf491740f3a16a412c19d80f3213e0c1a0abc5d50a6d05362ed8fae824b06e488740fd94e203f4310862313a6186c08fc3490ce503f653886210c3e177453640fb805a007408740e98212040c48a40e79136) (ReplayFast.packedGroup 6 0x18c4712845b0f3e3914094830710260c0233fc2c5035a0c8233ec2c50a060c7c19084fb213e19e68f383068c9b0454318812720de131428189bf122228d419a8a2a89db18c42eb8ffb082206cc2eb90b11ff603941498176822b045451f411d8bae3fec7b686110c1a047419044d39e36175c7b68e0f1ffd0f4e5e489be822b045419e84d30e2a0f4c051924301462ac44e044d3867e19321e9c12709fe170c2df8997018a28f20cbd0fb032e0f4a248c50701c10a9625282a48763170c4cb4115947e12442768127022a27cc0dd84bf0cf1045624881b902c613b40ea811509a633ec18790dd0a0e28d41d88a2a8cf327cc4f782a509f627c22f2c76709c513b627f8126892324442818126866b06ec253833486fb054c15741c78396071c705801502b20c8a05ac0b506fa338c09d8c7e86fb02d4593401f803e2b9c1ff840715c909ce290867480b718bc02d41958c26185c139412794420df419e92350cf2396c8b084ed02be18c47fd80ab0bca0c242d08cb9024e080472881ad03ee10841b681b508ba12442668bdb0cf9049e19e92351cb6458427685e502be18c47fd80ab0226168418483550cba092415b8f1b1c02069c22e80bf23ee193c6e281270a0a13ac2488c6518aa307c60b81950e2d13b6290863d24f2148a055c33d246a13b40e38f1b015518f615d863c8cf319e41be459d85760acc0e485230b3a02f2079c4f90c7242d487a80f30a42058233cc33d0c9b1c542cb463d8842148c2ce4417867a105c915437d86fa28821f7c0d301190df64fa837d07de430451a43ef86fa0fbc318864d014628ac4ae8cbd08aa18f485286598b7e28f2326c37d07de18c451a8a2b12ba115431e8a3d09fa476c518463d814603147fd89970652170c3474015802a1a4a03bc01500ed0bde00a82f68bf7005433c4471802a11c22f2c01512610a2600a8288857b005415e459f802a39220a6c015029915f600a864c8adf00543544565802a4432157c015055d150600a8ece8a6f00542a04523802a405228ec01515550b1e00a82c689db00547d244e9802a1db2265c015246d125e00a90f2890700548414467802a4182232c0152109117e00a8f4088bb00547f24421802a391a05ec0150179107600a845c86cb175c1208364818b175c80382410c2a18347e08325018a19c220bd15b0ce50fbe1be8a59014628fc51a8a2b08aa48042e185bf132e28f412091b5037e26fc2ad91a286fb0df44fa43ad98ce31bc2478c1086fb140465e8501122206e451590bd0e921d7415f82c10daa26fc0b7837b8692474a1bbc7910f4a1eb4725837a86cb0394338432b8a3a4372189d1951bd90bee0dc835e85eb086c80342a58a120ec20c1c3eb10f505de00a92811fda47ba072cfc101ca06fa0a8c56310f6230470183f5005e119a088c60f1a9613c47e140a38146194c52040e384823a0400740b38cb239a4396900481470a9432a80a3144a180c3a48a2c8147028c31882a5022202cc2eb8183146a430451040b3814618c415281110166175c27e81830822141c51a8a21122227d4300810b02ed028e32a8a3d054a0bec52c80a301fe1d9451f40a385f60a9408886550cae0e5c05184eb09d2132c52c91b7159e2b2c1bb85d710f63f045698fa91bc210845668ac507de3d1417a40a385f60a9452c90dd01460a94088839705f6195c2eb8671213a132c306903f09de2aec5658ad115a606fc5668ac1084e37841ba80e303322b1417a8f4b02a10bee27c8110854b13ec08842a18c9e459a141ce6924e20a0619485071ed9086e00a8f7a8407179429b41838a3a19c20bbc46b1cd649c2088c657146103962b286a68167195432b833d0166039428e8a331ff6005405980e50a3a195c32a8a330a3e148419e92350c2219fc12180bd039e3922072c65701ca195451980b30222184430686691c5a047606285b48223195c0728655200228ca072c0b3067a48d429185250222039208ac63d0bf5044600a8e470bae0db478b85f681cb005405985250a46141c19e92350caa17e451b80e514863754276877c81cb005432a8a2d067a48d449884a70612195451689c3025a048c3278abe81670cf405984f921ba292c82a833d0cee458432a85d7146e28b45218dd51386134c0918abe8167195432b8f6d1465028e2f290f8809f195c6fc4037834205dc0e8402386ca3cd2010d0730251007e1408ae0802b206c43a8037003e013c05180150a023a9c1d6401f889613fc2808b15002a008c1cf80210406007c0889105105a30e461f8407000102c66238af5045230ca02dc123058240ba027c0b31dda44fc0274059a4f63152027c04f023a01645a3811506fa2d8202cc059023a08ac1be832a80b3013c08e80b100b6461468c82fb022a3572027c11d01620a0c89f82fb009e0cac115822d1939013e141811d016244fc17d805b00b2013c587805d961a089c585404f85060474058913f083a0bec05181d1030605dc0b1803710c2017402d804f01ca2d2c5a88b1d15b6327415282a100de065401e869b0f02105c10d854f16f10396141811d016244fc20e82fb014607440bb816310ea02cc02e80e5044e2d7c58f84890afa0b5c10783130b26228a072c283023a02c489f841d05f602cc05181d102ee00dc43a886100ba2d0c59d8b1b09120a94150806f032a03942ca831305ae)) (q (ReplayFast.packedGroup 6 0xcec85a8f1b1c421ea2224c4090a5e47dc31f823b08920c4419d90b51e3606840e78de6889345a404c81c908ba0ca422486610f710df620482b718e1038e12080e30646232421a837c91e322d48bc86c087cf17dc2c883e711e125062e288c887ab0e4c1ea4409881207144c489b103f6250420484ff0973298c25c91c692832a742ff84a514fd150e49c8a630972245a204c9411336140c27f89a91dae1ed43bf87ad0d9e194c3c888f70376040c25f84090a85268e31f85969337266476b87ad0eaa37b44cf4995933223dc286898e931b12ec730496d8cae2a3a4afd23506d607242104957805605824aace2300291b2631c86c892970ca414e8c14860f0b141834409881205d236ec63906921b748da4111822216d24a4c5d72241251e580866f16850bf682590b5213e479c17e4943867e18e414449418b86476249fc20f17a124c619e811c924307ec2ff491f9a622db41168d8e9237073c0a6490f970a01140c7490583f62b1a481c5f9205519e633c832091eb427c92b48f1a13e1b9a46ac5c3131d233625390da918b170c4a248c18bde024a455c23701791bee03a86e717b60e72061c8e501850d461a886fa83c73a6475681e2885b10bc21686769127224c4b984a712fd21fe478807f129119be5808b51044e2d7a336ca8d07da2a920bbc66d0cde05da1b2c24110fe0d92453c95702c117a670b85688bcf17a42f380bc914716fc5524293814e0ac41498738913f3ce409681a31e35134e26985d7088f0d041a184471ffd226e03f89a2912712fc256896c911f2a6c49b81bd142d2216256899e83eb08843f081f5037d013e22b804e90df21bc51f4881933601fc48f487f8c1a06fa17cc03905f12096412832090fb188430f8a788db306e40b741c58b8626c2061cb3319e634446768d091a06030c1e181c4848f02dc123895684ef0c7c4ab8352803f101400f813304ed1a2636c868890f312ac6d548758256026a314d1271edd0b7e314866305be1f42437c39314c121ae2e1899880f730640a6807a90d330a485248659de22a3a2bbc657214d070e53781c30aee142454146ab8d563282430c39314a920c61e18d42901720c4405485b88fa4a1a429d18f0452460a202c40518d631a2428caf1044e2bca424ccc120d62c5a422c503072d209688b82fc8fb71f6c412482390462d32420ce211e2d20f65c08ae9080e2e3a41ccd690276325a41acb5107822d3a418c83116a60f3c6b9483187a20f2c5a7482d9292250c4a091b9129520966d58aaf16d9208e6b183c71acd01ee2db85b900f6086a159c2b306c2091c18f48219dca417c1b646e78dce21145a3822b1a491b9e6ae86e71a31207e5a38d49078e351240dd1a104520f346a04059903608ac02c481b989e04cc64d4815872e024a406c5551e41202e5aa8d75079a35ea3ffc7ff16a920166c9822b0fff35d41e18d788fdb029c05b81d2877f2d0c5a283bf16811f7e24c83cf0792364c1168d3c8f8b29f454685131551105620a87c51b422daa3edc7db16d60f145b347db879223123ecc48f1b5d1f5e7d4907f08211f3603381468f8f253409189608f8b21941df8b64836f0e4c0db47bda3962cca27ac4f5035a3a8a398c5bf23c91ace359873109fe137c359c7bd0d6625544dd86470f6e1cb43da86bf0f5a1c143e387c512051f1e3de86b30a06492c4e746b38f8e1ef431186410f5a1c1435947c78c4619043d68705136a1ef492947c583720bec3e0c10305aa08b40a447bf9b961e0c2fb47bd8caa48921eac06707a911a62e1839308d10986130845c8f3704b482a8edd014a068c01446b3a19224d20adc79b0372482c5064025804a056a33fc3470cfd033e06786b2832703340c9453b81b214ea35bc115148115e603786b688f70bcc2bc4185830a11ec08941f7863607da3ddc655201501a61848068869702dc1a5440d8726103201dc6230075032e06590e2838b0a144354193832607122b2d2350ac91ea60d0845c8f3724340e0892e8f2f0e4c9278c4b14d5065630781948f2729ec0198a8a8efb42fc81c8f7d2151137e25f84de88df0b0423747758c42188c4eb471786ae1c5a22dcf2b08b51dce311861f13cd1db62df8a9882b700b400c8565099608ec0ad80bc8ecf115c86144b98972298a3b2c31106d11ce639c826888df042c237476181a209b2234c46921451d3e089800088d31804234474583f63fda3a1c6230582042425c90d2855f0abc93c434f869e178c89046918d2215d20b3d11702cd1cee0dc87e88e733e2c136428b8516204a399c639236a31d435342738c720d441394731895a12e4524472f8b7e0fb4810468194f22a5c8228a5c88b71a04542444d88b61862223c447089a02f237dc34f01791bce1a2834701791b7e653813716d5018e1628063064109f6134827d04d91b0630e850b1c791ad687a843b1b9d1aa6162833b23d242d21bcc5c306f10c1e183911722691a9e16291b70692445c183469386521e9a004c27900111a3e3298655154d059e0758166860703ac18142d388aa042c169846a8d0f06f428780e08d0b19544c2464d85823ad2180c5c5245908463f88ca882bf28d43d38a2a824f048c1084115824e045418084fb0c62057c27f833d1ff648ac20b8e0b035a3c6c7284301822a18c409385a10c9a0d2486e87151ff613fc33f82c50692) (ReplayFast.packedGroup 6 0xf941ea882509be224c1708a7c904b1b9c602882c883b0cec1628824821b043420e490989d6149a348c97f13161a444b94903930e07ec4d745a78cb6169c77148ff8a1e28aa470c1c11cf9237e107822fa3660a8c11741e7821212cc8f081e6857b0b1447a830683db0ca42c3404384820adc29786a304fa3714195804303de07b415e86b1226d003e195800e84b7414c12d481f903e237c1e883c51685229e12092148afb194c2c28ab881f3186470b80f90af90a6614c8581102522264ac81fb13251fa661b8131191d111e3f484470376283a432cd911ade08ac5bb448993f6266222dcb6916de136459043d58912116c53f40e3867a038c1ea466f91ba4162244c45b10c90b861708889114e089c33784891619229e5a1848916152226580822d045632223b0c1a5034e45822cdc141215e04ec60644cfa3ea30242cd84cf027e2c222cdcc090b362bba170c7610912322c1708b0e835306a437345658256499400c802d0ac922163ef876107822d72056cc2701591f06711845081871b9c061426b8fc2372c13547b3a2320fd2123c24702c224223c4c0a71f791dd6049864b03bd0a361468e5a8ec319bc6914303852e1e0c72d42c781f6043c16383028e7f3ea483f867085930b2472745af8c1e16ba39dcd63084635aa1bcc2a306f11ce622e82708e5f427c818831e8c7b18f41b5471981f644b236ec7610e711aa62858e6d217d1a4e80188a288e310c42384689843e495410c4687933a1b72330ce4d02e9193684c8ef285fb0bf431d86a88c7b3cfc1b446138ca6437a034c2c5067601a485a4605a2320fea2f6ce65247916be309861711fd162625b8d8c8acb0e6c240449d893a15922c3c2c52005159622a862b21ad148e69e8d3f078e0efa245c639091512e616283492005124611e88b8816f02dc05c85ec89170d246fa443780f21622197c437087219da071c0e30d450cae01791b085030a0428e430f840203ca0fec5c5053a07f2161c24104ed0a06122856483fb1abc13e41c58392246a092c6230c9a00e2059c0471eba043a01dc4d3040100e601c803b024a188477186030caa02cc54c848b126902ce05986c9007204943108ee30cae47642a184fb151d04960798039007602cc09285af23b229cc4938a7f1cd20ca40e28a7b0caa3b8c38a887c838b00e4079803b0166049449385af14e639a419491d9129229fa092ca05141a129490091430caa28643648a14816700ec07986b30cc204940e281fd0ca6195c542892d151e06f425280b3050203820fec77500723b8a0e2c12501e600ec01c863f038a0c3c0ea815b15850716806920102d713ec52a41258eea00ec53989270e32275a01dc03b0072049408184b8824b476449389390c423b8c32b832b125900ee092816b007200ec3ba84f92136277a0b5c03913ae0b0427c8a6b0cae05ac27f8a48824b240401c92430cae13e449641118c26044201cc63d0b8616fc0798039024a07f40e28a7b042624d43b68349037a124484a41c5858a07143d48c712006343c4a541fd942a264c0628a18824b03cc16281251dae1edc39681fd0bf224d42c3876c83fb148c4d48687133d04965028a15132628343499002807318f42df81250c0a00e40e2412594f624d450084ff14bd00e631e85bf0b861cbc30285231dae1ed435f87ad0e0a1b3c30e88850372040c0928efd02920b0c16a8175065e1f0401c868903f91cbe0798a150c0a264a342c4a5050518f631e80f30d66170c34287a9131e00ec4cf468581e61acc3d485228c7b03cc33087750d66170c342872f1a1e19143d587b50f6e37ac3bf872d0e76245c31e8a4914aa39e41418a628e7724bc48089271cf2031449c472f8b8603cc34281ab0d651a16291886b1402267a330c0f3121a281401d89b68b0f0b142c3463d939a24944f141ab89f206ac5c28615003a003a2d7c7250e4e240c3c84587837a187476b85871d3a1eb4194829d0d9e0c84138814b0b5d181616281ab970a409c80180190356225a0e2c6c9038917e680191af18e117862e189a88bab3f841f445238b8623da01dc4ad007512e68eb85f90c0630aa189c1090625112632a872e838f10ec0e341518baa0542157c0a1055d03360668fa0888f0d5439d43778c721a9a1a0c16301d103ce1bb80f3068202ae35a8dcf046a02ac87a434186ee03cc31f8449056e432c71d876506860d04291856f088e18dc2cb444981e6112426d844912620dda224c50101e50f9e25a891687ab09044448e3e81e70ddc079852f23ee0cf411d8f1b13d211742f0842d1ffd03ce1bb80f306fb43d46e78639209607dc85a40f381e60ddc19e811d0e2a49ac3b983d509f6343c1be868522750f563b992771dc50df668786410f5a1c14490899481e718fc1bb833d0e2a48d4079837d0c7a02e4188895e86fb0c44470437786ee140c1f343778cc20df41ea850106ed0f9e1ea84b886ef084c49c84ff0d1e0ddc53143d588921024280852f056e13f42818c71114e343c4cd8ed70f5637ac478897714a21ecc39f87ad0f121d5430e89a504660f5476d86f71462181493683e6934b2a2c9268a5e9337187452a8edb1509229e2df924b14bd1ea61208b850032007427d800f0c2a229c813400f801e1ac41fa444988921986204863f0a5e47dc3d48311047619823d4d1690132388406884968cc3))) (q (q (ReplayFast.packedGroup 6 0x101c02b8d611ada0e0413d80cd0dfa2d6c0f0c3e51e7903366b384071ac2355c1248251049a344c6aa804b1dfd014e19c8d670a7233ac05280a701521174211404d8672359c6b5804d1ac6014c5ef821719d61074066805781ae355c03680570672359c20c80bf0152029420382651ac235541c0912304ea0fdc2cc81e11d561bc4352911b0332325c8318cca83c30e040f08fdb1a25085e10b8b4c84cb101c34b83811ac1085e0da82e0819b35b406680cf9aae109c5a640cd80da015c19c8d6708320eb405f827b019e1d2c3c08683033a0a6a029c04d1ac635ac0298d650672359c6b583ff1ac2359403980d119d6034c6ab80570672359c1d68217019a355210bc04501a60ce46b3821704ca2d345ad82f91a25085e34c8751042d014e19c8d6708320eb405f80530889085e1d683391ace106405f844480a7034402b83391ace106405f874d0e963af420f80d31aae2d3419c8d67015209e413d82751abe35b46aa85b107ee0dcc88c87a30cd615ac10b404d80a62d340268d65070e355c213c0d719d60b86170813d18910e1e1c3827b04ea35b434b8d5485c30294170404d8672359c0268d5701a6108e2018bde85c33ae417f404d8672359c13d8d6d009a43a2029c3391ace35ac20c805317be034c0688d5705c22d3402883391ace106405f874b083f1a0c21182fe85c30eb419c8edf1acd014e19c8d671ad6106405f80a900da0b8464b8053033a1ab43bb8407080635846b28e0309ae145c2438fe31ad10b8619c8d671ad6106405f80a9014e02841708ceb22ea2d346ab8051083e10963418423a22e332a210c1411891107e1d683391ace1d2c06784071ada01346b0441d88063592170c3391ace02a42038d611fc60b846b443ad8672359c05483bd075a35a41e583c51ac23e6c6b143ad875a02a420e8fe31ac1107619c8d67079a2d32209c40717bd0fce1ff8d64875b0ce4411433b85fe04f47878c488673036417ec0a5169a33ac15dc2ff027a0aea170c14316990aee75c8c488537332c88b8c96852b33ac5a682ff027a1b8c624426f8c9e365a0d8c1b10b15090e188863c8477040c474423988ae042c7c442358c2a047418b81be804b009405e816104760c8a10ac103219206ec33040cd84ea03320e5c4a70c9907266dc87d91959031e40a8114816f14042ac80b7007202240e481cb042a08d400080c718da101c63c42358a0213fc08940c7816e18fc06384ff0671085606381d189fe0e5a0e5c4ff0a02031c65e40b7818e140427f81cb197a031c05b855909fe14040e841cb872e072a0e8c5f1072e371419582010dba2f3c78086970809072e02a88c0816f031c27c850109fe15640da85c5016e21bc49b8a8d14c2115c08590ef08da43f403e8759135e09bc3c682331be606ac55240b7818e072451580c70be2156402a81c90b1e13e427f80b7053607444ae81d71d922d6a05bc0c70be2156402a81c90b1e13fc1cb84f90a02072c08980b70bb607440eb825d11ce256c08583ac83a31efc31a8688816f045405b904312ba074473a878303af0b8437341cb8346479c0948019005a132a0e4c0c700aa13fc40a40c78ab213fc28081cb018e085408981d7184e17c413886dd0b2a034414a845d1ec6072418a809a83af13e42ac84ff0a02072c06383e91c0608e408980390b2a075a10ac113007202a421c84350b2a17540ebc57b0809031e27c81d70ab2140423084ff0226072c01c83bd0a6617c41388595009a15ec4818c3b186630fc6208c4315e230f421180c7090a381c10a41cb89fe0cac2c88c8d19060fa20e2c4ab1ced070e1de8e8f076e215c016812b1091066e3278cba82bb006c7e3414d829a057459883c5166505761e383c91a1905366838b2f07a2342204ec4d70a4d01de26d800b955a080407981c52096090c85a833b001616c40a682c50e8e10840ae8235033601dc5568201048a01a41aa8903039602746a982bb09fe070a15dc1130af631120e5cd2709de479c1b38ce107ea03ec3f4414d8bee14dc1b6409d8b320b5c0a6809c83371d1c45e8c73084222aa0a6c287084e3c9c32f91f8813b0a1c2cc82d709de479c649819b06661c7c390809d084a380c6a3409d850e0b142e6809d0299071603b904b001616c42d98aad040208d412290b506760b14034859906aa0b5c209867b086210cc1f980f305fa479c4818367104a070c6a981c51a7501de825800b0b622ab41008243048a0b143a390b5067601a42cc835505ae054c03b8413086210cc21480f30a02240c0bd82bb038a354c6a681cb19cd0aee6708d3b1a6e072e29c8a9a838b0a1c0a687950e360ccc20f819119c9053614385cf0b9a197c2b58d470e5e15c468d40778b3e072c05e400b858a1d1c85a833b0016054c03b85d9029a10848a94077a0960914162887b0e5e0cec20e85b50c1a0af2005d04b048a0b1443d872f067601dc30682bd001501de8258245058a21ec3978aad040208d43a390b5067601a42da85c50bb201dc0ae84fb08420db40e2811301e6240c294857b156e30c45788c3304561a4203bd04b048a0b1443d872f155a08d41218747216a0cec03482bb067617648258243216a01dc39b4825840213fc08980f30af6240c6058c21026e2bc215dd1e70bb2171443d80a505763d840b0820d06da00b406c81c508ba0eec00f85970402) (ReplayFast.packedGroup 6 0x39ea119c24118e209f40fc86cb0d5d07f611981fd13e908ce005806905f107f616286b705f628ec31282fd03fa28f42e3855d064e0ca418f82330f750c9e35b80a31d1907f617e86b705f628ec31282c50146090480183291bfe07f474642fd85f628ec16282fd146a140427c865903560c16120902724260bfe6e2816085fb0b1432c82412006409c19482fd0faa1cb41ae835912220a740c086a285fb1adc84385df0b8a28c427785b885f7055c2c782f9947e28f483286b685eb163c51d42f391fe1ada170c3e714a90b1e6ad8de10a5d0aee1b1829716522d5409f813915e63c2458642ab88f20e5a14fc30912850a6e3798586852b0c3407b427fa4b20c1a13dc1f9007109d63a486031f19099e44d892884c305e413042658bce0bd210bd26324b506be7bc8f3906d9068e2f88676833f0ba4095419da17a36341c98a2a83330b0424e4195872646620c9c2c50cf1062e312912e82d315542a480b70bed03362f780cc82cb21344a8414f931207ec4d841198af61d3a08bc1bd221e191c19485bd0f6903e602080ed02fa043a07bc20f0011034e2898a08819f021413640cd9fb22dc2065cf8105f503062c7830281433ae409480f7090102061ec8e8e80af140401c4053986a31441168af6807b153c22840378f92032c37c4035887602f2010c26704f900260108ceb169a014c01e8bdf169a0304028806d006e359c0108ceb0012155c01a81d31eea062c0d281a31ad6357c64b8057077a0f6c1f08d630e763584247837507523af439a828704f235b42f98d5680af00846758009006e359c2ab80352466074a01ac163007a2f7c5a680350182014403680371ace008467585ef0bea35b46ab827b00ae020434d86a10e020aac1aa8ec50a76062c64c8d6a80af092412882011a2500f60108ceb030e00dc6b3802119d600245a6803d03a6155c6b4883902820284624403d969a008467581a3192e04cc02b4037969a033401b802119d6002401e81d30aa635a47dd8420807b033401b802119d606940d1803d192e075409983691f06312201ec03d1ac6008467581a3192e069c6b5848f019a10f45a68823107204cc6248113098628aa066c0370042061c67540a1808238a201ec037004233ac01e8057860a312201ecb4d028235a401e8d6107be38541f9403d806e00846758305189204cc0a08c971ad2068c0c983d7025a16bc2c18e8e806f104c6b08057006e02e45a688391fc6104c6b08057169a20e464b802119d600dc0d38d6b087a358c411848f07ca28aa01bc057006e20e45a640378826358401e8057192e2f7c0108ceb00122d340998c490092008c0508037080635941c084ca8143008467584131ac200f402b8c97169a04cc624802308fa012405090250231028601e802119d6015c64b8009169a04cc6248023209a074a02bc03d082635840108ceb1e0a31245a6814100ae35a462681a3025200b400c812d0bda0e647eb4057804233ac7828c49082635840a083e51ad100f60108ceb169a014c2098d61087a00846758057192e068c01e83bd10460dfc0c983b7025a16bc2c1403d8142058c5ef8b4d006a355c0668d1316b600f434e8ee0819b104c6b084231aca0e040f04057882635845a6813300ad02fe075868a8143104c6b08b4d01420f9405f40a1882635845a680a1017f35a441c8141189203ac44640a18012104c6b08b4d004233ac42d8c490266325c0d1855303a5014e6b4883902823c14624404d8d760522010cb4d004206d417f804d00a606bc1904053836a0aea026c1b5222e0bfa010c1b5027a312417f82c51db9002605080a5009a184405f8ceb00122f7c5a6802102c604f414a8c4900820b1a010c00900a62f7a004c3391ace101c6b080090672359c0548403004102fe05280a7015211745ef80090672359c20384031ac200868918d6480130ce46b384d70012008466580bf17be05a462480cf00920332067c04d09ae00240108ccb017e2f7c0b48c4901de13ec7c840bf809a135c01084fb199600240b180d119d6059462480ef022d008602680a5058a00845ef80d105290086067804d063a355403883191abe09fc0108d6b033e0a745a683391ace00846b58419009a18543088617075a00d48de840316b6359420380f91ac1002619c8d67004235ac20c804d075a02fc0298bdf00da085c67580d7169a355c028803501a6064c64b819d029e332c0ca81990102357c004869a833b00d4028806d0d8a1b1c34a869f013e14ac14f808083330c64026419381ea3c1a069c0211ad601340cc819d033e332c64b8d5f05e64152029c3391ace00846b58419009a02fc06980d1169a355c675805100a611ec6af835704f2064c21286d680a7034417f402185fa013430a8611014a2d340298d610042325c41c81330a9a312423e83e50999014e05480a7014a11740294195809a18543088617049a1b946aa404d969a01346b48839028231240528eb8819b101c6b0405397be0ce42038d66809b01340668bdf0672359c2018d65080e35843cc80a10152029c0298ceb090642847b74053836a014a066c04d01a2014a02bcc4907ca0c9a029cceb06762d32026c3391ace02a46b5804d0a6a35a40298d6307be01541dc81950b05014e05280a701520ce46b38d6b0a7233ac22e8bdf169a00d406b8d570a6a35a41d680531aca)) (q (ReplayFast.packedGroup 6 0x48c0818c1682cf49940958f7902ce43ac2404087928a39d4029808b00fa05d476e83a902ba1e741eb81231922021c64281bb09fe27e2043c367010e2f041288c9e87af39d44a841e989f601f20bac3a911d901f673a805301160ea41eb81e905fa044c6f687530e1e01f447181230582397c60b832907a501f60458e7507520f5c0f48ded0eba1c3436a82fd0226431c16a81f9035e01f4000807f23ee24f203ec07d02ea06d426741af9cea04ac7bc81af02cd07a617e811311d21f1c4a681e9182e06d4095812d02ce006479143d787ae022a1d4c08b07520f5e25582f887a7415407a832087530ea428181b287530ea473a83b1196a140c2ca825c876304ac44f80190f350ea60458e75024625421ccc201182e310409181648117022c4b7438780fe08521c0c65723350aee1c985888117163c045405d899e0d9c02e408b8b2a022a0d7c12b035e006459a4211800208041088c3f080e30e2108ca11109a083c427413f8206042447c41359bc235dc1d4408b945629e40458e7500ce08441c3820f00a639d415d838116aa04fc09a8b291ef22c321c3c10311f50846515806714f2022c0298e75070e0e6407d83b702ba08841d8820f11f6275425e81bb04222ccc35d83670e0a469c37343b194560bec11d439980ce2c0c25e864b13aa083c5798223091a1fb426743879456019c53c808b00a639d427f8113160612dc4e3820f05762bcc1c0cde11aee0c7a108c1bb0ba1022e045858f14f1017602e86e681171654045420b995e3f447ff408b8ad608441c08211003a39d42b5802f044228ac1dc907f1d1e215c28080a90a063ffc405833701160804105883c870328ac73a802f0442140c2808337072e0dce04985f506561b9a108c4fd00a615ac51583b70a06140473a88450126192c3c486890476083c4eb41d380a60d8c1b086e71b8a41a474d84ce838703dc4b740538b2a014c38e8e750146074c4a8896f074a12ac09181c283a7165405181d300a6084438e83810a0213fc0b4811306e6215c8e243818b2a028c029871d1c1239d41c089d713da278c1d2850f095636ac7d48db68703014c38e8e750761074e2ca80a30e3a3a3c704805306e605a404c9169219e069442281d3101a010c8218ffe86e708041b9896f0cce267a1b9c3a510f10dbe6e98ddd0ae235ea11dc7ff106a0f3c1e48d7080a71c7473a89e700a60844328871d1c122a5c53c8aa30a1e08ec6db8e1309f646b4340423b94f22a5c25182f8836716541cb405389fe014c0b4d16901370adc0b440538a02044c1008595042239d41cb809b0476014c0d9808d0bea156427c92610809026e7bc809a8367194487385950422183473a80530bea17c42ac85b506d606cc21984e880a70dbc0298f3906e508ee052812d00bd08461c382110e3a042452e421187021944308871d1cea04241088387047625821c3c5950ca203fc3078e750731084632880ff0c1e39d410884810b2a0e1a11dc20f07a60022108c21102c604241c086510c221c7473a83d30012083c11d43d39bc20ea614b831e84231c7473a83ad0752084408483810e3a382473a8009041e23a427f84fb0fc6149c7fc84a71b6d084608483810e3a39d4280850314aa143c1d68009041e1f1c2538210875304241c08e0907a614042818a5512d2129c1d443d387021c747048e7511e60ec61078009075b0a5c6e5836887531c7473a820f0012356c6e5891e842308446db43818b2a03fc328860f1cea0e041ccc481070f1fec43a43819cea04244e6437f82162402163ce750b1e0adc16386e686eb356c1db82b7100a2c5c5c9848f17110a3e23285fa819707ec4cf40b189be02c432a85bf0196015a115c639236e0d248da90dd035a255433940b1895a29ea02ec0b10b360a3c09a805c816302c4428822d045630c2147c59b23110a36147828c844f089c5a04373872e097463b433b80ce25d219cc0a7250a0ac42f185f70a8e165422843279b261bb2130c26102f216320b4c55302d10bf6084823a85f703ec50142f98b2a028a17ac8ef12a611bc4b342398cae08e2130c1a104c109ae6ad826a833f13e427640f581ea067a01ec0d90079082e105881a85e712d423442c380f21bea0bbc52102ed071e0e681c6855f0b9c47a4233814a0aba0fec25104a645ba0e1c1c31b55057e2f787c10ce1032e0fc85a68147057c05183b10f4a392c0af8997019628840848a0b05a9032e0fe89f502be265c4ae83b10196140c48840cb8546028c06541fd82be265c1d880a30cb61c341e986b7014601a47748a3e82bf21dc35b815f13ea08cc51f8043147a07f451084fb05e907f60af89f503fa26fc1618911021621dc02182c10146196473142c390ee010c51e84fd0a0614041618a31144228d43b5845721821d5c37b42c38a06288427e82c30ece28c2119c6b704663b5c3d6921914790b0e28082f3146908ce0ab89a282bf07f44df86b7065a08cc51f815f022a0d5435989bf0d6e015c0fc82c30c2a1b2c80342c38a020b0c149900284671adc0fe89bf065a028c17d82f91bfe0a7411942fb8d6e07f44df832d147a0bec48884fd0a0614045188a21146a0fb49348ed5237d0bee32c8a3d0d6e07f44df82fb146a13e417aca3108920bd217dc6b7065a028c76942f983fa26fc4ae86b7065a0b0432c8157147637f438982330e4e) (ReplayFast.packedGroup 6 0x13f40368071064a484c18f800f05da017400281f1176e2f2c09c864f17d50176162831f09fa003c176832500da01c40c08001176e04cc56e400f858a0c948da863500e601b40388d8117c6446428881791b0a08944618cf11b0500362c788d0800713f400680ef000618c491c923b0f66090400783190a35000e077805d09fa0034036807101fe037c00181050a362fb418c812d1d861ecc3518635135904b6006806d000201c4214912717d22f2c29c8503021f042452a4105863609040c491271d85037e00684fd01de03fc701806d00ba0004007818d07f63b0c281838d086a449c46d879f0312041418e86050c6623446f080df02122912082c06d00e22fbc5f6865f17c9003e0c788c92216003a07fc06f00da01c49308c7304822f12077c00d00da13f4039807117ce15e418d824102a62fe471280ef224e2f3446d80ff1212300207fc06f00e601b4038865f180610bc5ff8539115e03d446340ef801a01b4039857900e22f9c18d8bf902a613f4035852d1802117c46d817b17e22f341ab885d0a16217a02ec00d00ba02460bf857880bb13f4006809100ba0fec28191fe80bb063c1f8804700b90246761818f00a63f7a006c1810122003204ad02704820b34191834d04c90246318865d01060924048809500d601bc039807109fa0ce41b2923b030e33346628263199e15bc1a6871719b500360c0850309fa236c00685bf11a6230c4319027058a03ba006c06f118622c4445850b001903d62df851881df01bc425888b0bfa22c2076c4f92475037e5f08c070ae22ff2047c08f11ae007c262888b003e126406f80ed0eba1c344da850100d21f92076c01f09320424264819c81bf037c3688e4b0eae042c8a240df80de01b4807408f81da023c07788bb020a224406f81bb0a061ff206fc08f01da03bc45d807301be22a2077c0ff020a007c08780f5098e03ba07ac07300de043c27085071bbe407c00f806d099a22b428190f501ea1fba087c06f0ed61dc43b186d51f6a043c4688135025a01cc22c8509042e07140348836826b007c03984c7110601a40b5410f826a164c087416b842e20ea087c10f145504d61de810f025b220c28187ee821f007c0398217099a01a428187e4820b01cc0378feb0ed61d5c92640ff913203fc443806910860cd428187f281ff37b43ae870d00d226d442140ef80de01cc7f58ddf110503b604788cb115e227400f849900de01a407688470c6248ac28385c081db233c0348847113a007c24c806f0a261702047c08f11ae01a407684fd01de03fc40087ef24821f9207fc06f00da06ec082816d0da21d5c82280f5842a20fa077c06f00da211c52d87f481db05ac03484fb00da20ec10a84fd0fd5023e461808f115203b427e87fc81db01bc03684fb1122042c72e900e811f01ac27e808f053e13ec3f287eb0c6248ac2838e530fdd023e27d806f00da040c0b986d10eae392c00f849900d6431c168860908d60a7c41d408b838240e2043c053040901f63ed80a280f72a641f1893480a700bc2b3805280bb08140f78053847e014a02cc523077e0f3441840538b6e16b42dd40358922136a015c1a70069007e2c7801f0366007c13c807d011639d401580530b2a0cdc3c4923310ae088c02e807b1b8a08048599069056e133c0e98059007a15044328e5b012e2c5c5aa837505b6271203dce75011609e401580530b2a215c3c4822300fa17d40eb405d84f2007c19b807d06e6028a029c12d0b2a48ca015c01f00fa022c0298e750b2a017482a8edd01ea04ac7bc83b1113e1dd401580190496023c65e8221042101762ca805d04020cac10581e880bb014c325808b04f2007c19b807d1cea0b1c0518775012618546bb8fa9076e01543ee83b90e7e1b9c017802d003a47fc05480b906ce0d8483e807b056a06bc42689f9094e021a00fc50300ba007c044c04b065616541cd401f9cea09e402e85950e3213ec3d88565099e38840448f1707ea007a02ec0ed00a609e403e8e7501de1204932805d099e1fb415340ef81de022c73a8edd00fa02d407f81a904f20adc0ba40ff82ba39d441040ef80a6057407d808b1cea3b7413c807d06ce1fb471080ff043a164c1dd81d681db014c09a836105f60e541b6810f01de03b4190436d9cea014c09a839900fa0d841e9805c85f739d409a839905f60db403e805d00a50e666e58ee50b26237209ac3990b1e39d409a8052873309e403e808b1cea0e647bc8e211f3e075a1ccc07d1cea16540d4836d9dba1592199c9f9037628420b3c1671f4d09e627f8278854f163c11142798a02014c73a82791d963de43f885590bea0db213cc58f0b2a09e470a83b91d1e0edc42b80a9003a3a9c089801e8497044c12582a7144607644e042a780ce12ac581427984f2044c2aa84ce84f316541cb859503d3024c05141af988235442c241759422213419a89f882cf164c7d540ff80fa022c0298e7506ce1fb4710821d0766075a043c12310a62c5a03ec08b00fa021c25384ff12f5021e03e84ff02ea021c0f480ff011639d44a882c1066a431c4ba870308b21c3c3af805b1cbe1344283832922c22602043c175075206bc0ba808b07ae05d40458103182e0484267805302ea040c043824906aa0d8c1b38c6518aa09e4199871b0dfe0a9a043c17500fa0ea40458e75010e059c081839887af)))) (q (q (q (ReplayFast.packedGroup 6 0x3fea02cc36300b23fea0c0c6570f2105fe1b3802482fb0cf491a863f00b205f433983110016412c16286a704fe08f47b2417d80b20a220bcc5c30cb505d68d9904f1ddd05ce31781230e1e1d7c72f925d0929016e16090c700b61c0c283870f07ba19d20b8c3c9014505b610084fd007105ae287898c82d304e43d6879123b225b209cc1390c86188476b8a7e8273191c36480b0806f080401c4001800200da09ac0012235027e000809e825b000439a40138002004a08fc0011d2d034e0698a18821b0ca43b240ef8c6203bc17b41058ec20d0c78d40ff837606e450340f98c9e105207ac273061503ce077816881e317bc20840ef8c9e007a070c4cd01bf007c83740d78c9e2e22055c64f0011023e262801e80ef2a3c008811500771654546401180ee04544598011007200ec038c03903f22a2c93b8070802302ac4ef8a6b002202362818a5080ef01dc08a808d0d6618fc2c8830d03ea277c54480f712ed02361a486c90e2a49ac93b8ab1151101de03b863f062a1a1a03bc3650d6501ce17f90b4802b005403b837c80e316fc2d3406f82124782036c24d04a2347202cc6390c620c44012c0250c6e18e41d6800906d60da406b863100b213f404c808d040203cc5508903041e21fc5ea4059804a184424d80250c6e18e41d680090c6227ac27c86390c6e01644eb8901094a245c27d89cc804b0da41b592350b3a009202cca9700de25ea012c02506d2141c0d140258c6201b44c386370c7218c41d6800900da0dac0da8099004a0164107899103f608046998e0b0cd20cbc374406d86d606d431b8639013218c401280e106d606d431b8639075a0264318802500b201b4004806f841e278a036c36b0c6e18e404c81b50c620094070897a80b318c431c8637154201b402c897d054a25e2036c9e5054a278202cc6370c622a8454b82a5094a1d144d34025875a00945508971134224144ec40258386275a00ac2731b9e0cfc87a86b52096002c00a82330e65003e91a8024801b484c4fb85f91b8a229a001c65306f1000600080030f5a0032001c00309f60004001800f03f2140c01c400f8e0a1da4167860900de01cc27188b08007222c039806f0ed23fac367806d201e000c458400d801a1884450400d8c860002001c4fd0fed00060068001000620ba000c00f0372003c037806d02e21b44725805900022024864800e80b307ec151800f00da01c412c81b9000b1bd43948eee800300040fd881c8003235c2c780030402235c31a800100de01cc036807111a200145e98bd91786427c5e8805917ba15c45eb8595207d01662d881f7040d00160018201001e023c037807300b2001466480f904c22b7a002c0030002340400240598b2a235a002c42b207e01640514003800201cc001800501e203bc06f87f30fea1fbc2848ddf08b21dac725822b0fca45f46fd81f90f521fe206fc00501e2000c03680df115e08ac10a884281bf023c078806f00da037c42f88590a1211640dd90fe81bf001407888d700de01cc03680f501be227207ac06f00e63fd40de86cd0da6395c395924509c103c627f80ef80de01cc07886d10d9a392c72b80ef11ae0014318800300021fcc443810b218e210c1c791b721ba0ddc2798299023d03c6001800100de01b407a80f10fe6403c44340f58002023c037806d0fce403c42a40f1800201bc03680f1037205c2078c7eb0212407425087ee81df3fac27184591105001600280011002023c4368003117e01bc039806d115a037e22c81b90bc9001600188b1000a22840378f2d0b4a01ae1948940800b000c037807300e200143c7876f01be03d403540df80de01cc45b84e51149001646b807300e20014469406b9162000e001806b00de01b452d40038006037c047886d00d613e44678ff509f61b4444a87570216411445640df89f2037c048884681bf13ec035808f012220cc41d8ff502161b443ab9045107d01ae27d806a812346dc27590dc80d7023c00087e70006200427c87f511ae18c40f387ea8007000c006c08f10c5000e0068003001e3fd43668deb02ae234431280290c2a0b1480385c523e2212a014c241204e400c277832921aa16e2007c0010fed003627c88c2800b16ac00640038006234c32980050b7e0004037806d09f213ec3fa83a114a90016000865311ae01cc2df80050fde143c1fc800c800b408c7fa40038ca60004047806f00da1f9c43385bf09f60e8442a400191ae023c0398501000613f400088af1056170c2818887081a165443840018002000c03780730cae140c0078827000a20ea007c0030a06195c00788290b8600c4408400f8cae01bc0398feb0ede1f0c2e1882e800b170c8f6400189fa000c26d8635058a001428180290002446403540018122003c039806d01be0004077817b179903be039806d027a2b9206fc1810123003c162806f00e60c840488c1d19aa0bb463e81331649024601482c50c6a446428184fd0006136c002806b8b66118c3cf4029801e00142d482c50c6a13f400184db00d600640168281068e0554035806f00e600a43d980bd183a15e40688b25027a3312014c155003202a4893802880bb18d415e400f8006136c0028245001e1e742d4809100de01cc0be8efb199e2c947b88cc8801f000c26d8005048a0b1431a84fd00d644642d9879f01e204342314005858a) (ReplayFast.packedGroup 6 0x1de0398071098a044c074864f184a16347bb8af7077a42047cd81e480e324b4542807100ee01cc07f80e5020625dc16280ef0ba20be2077c6bb0d7e1b3c3958fb523aa0d6a03bc0e500e203bc32e863100ee24b454289df097a174c86440ef81ca2a3c077892b11fa0b041968127124503be547810713ba274c08184a701dd041e547870701cb01cc504407180e628240728a8700e601c407640e5951a01cc06c8a8f01da24b409c87b50efe06f481a8a6a80e7045c2cc807301ca041c54681390f5a1c1401c81f9059e0afc82581eb03fe091a08bc0e500162a2a039c0e5216a041c546803924ce0684039411580de1dea083c06901cb0394076c12513bd03965468a6b01ca07644ef40e5803e03b426280e50146126448a89c90682048c864870b022e258a076c0e50146007c24c8107022a03b208bc6bf0f9904564ef83351259041e07280a313a629a449190c90376040c38586bf0ba225aa077c50f0c4e06ec46687d30ef60ca436787051c56477c16840ed9256277408190c902461c2c35f833b028d039600f84c709921412038c0d902d200dc06c81390f5e0b1403880e501621db410989b308021b02072c03700720b14182407180720b14182807081b3036401c83490e2a0d3c848837681b300e43598025040213fc06240c98796028a060c4391f39025606c8496810b0cac1d94083810602142c382c50de6409c35881550435003616282410019016e04a8501012a00440128a6109f2294406089fd003e126408991071492116407984890402016c61a83091399030648c802514c2165408a89650182126488380670372052435d86cf0e0a1b64864814b236e2732060c095002200945308595022a13e4528858f14ba292439f83a50182067c0768a5f07da12ac6e840c1874a122410084ab1a89025652a8095077a45b452480c9139a25940128a61002203042c78a5d0e7e083c1d280ab815635e204ac025012a2982064c02514c20d2486e86c91cb61c542838a5f0b8a29742ae91b70122052c2d18a50812b165408a4025812a05fc09c87ad00b2486c01280950162245a012c17d012a00940088a5513fa02c408b4095812a0164012817d0022032452a89fd123229740de861f1ffa4042064c17d004a18fc02c80950d920c34064890112662434476820f045e03dc47b8297044207cc80140c9924a042c4f19203152d025602c8591022a02540bf81390f5a486c0be8025098200441708925022e27f204ac09502721edc39687b50efe164408a80c902fa0094260805914aa27f414189188193025402c8591022a130487b810b019212e447b40c982721eb43aa82f2812b01640128095139a278c1bf91e2812b01642c88115098209ec7fb406380ea020c042809502aa054c132405989fa018c0bf80c9002216840be802502fe00442eb86710a0e3fec19481510ee6016432187b50f5e1dfc07284b10a7a10f4850829d182a264c50486571afd03962f081071509032627e836480c7009491f40598c8601643d640258a02009202cc86b0f22195c52840138ac2157c36d8012804b00e41008025183600941a78011250209cc27c845f017a08dc2ee803921220d240c9402589f200440bf8ffb250242c42eb86710a4205dc07280a708cd008e4808a0113ad004601180ef002213e431c865d004a12d403b865700b2127c4cf89d70b86490a02cc05900c500960318059004618e401285ff1fee2352012c023004a0042011c0630c1a175c2da801109f2061c22590a101920f944038f6d00461562064c0630022061c27c865d077a01dc2eb86370c1a16d43ee83eb0c7206fc6f081890c622a8407780c906220424250800911d615c42838c631dba0722064c0630022061c22590a10bae0ef431b860d0b6a1f7431c81bf1bc218c42cc80ef01920c440848da918b642242038bf4819314cc32e8d711b82371c20d82850b9e1d043a5844501922dea0c3c6310c6e018c30685d70b6a1f7431c81bf1bc2062455080ef022a21bc1cb83a51ae22b246e3856d030d06263188a7c830f27ac0cc8a7c80c718c431c817f13d6004428086310c7205fc27c86371542018c548840f01de470c381850d126d05fe0be86b281df18c4530863900222734015cac7004b07e402b4011804a00ac0be80110c3619143d687050c7227348be81f914921da452a86b30c1a00e42eb85b507d6377c27e8a5080230094015863901de186c48b86450f5a1c143aa801109fa00e481b890080231e5c00840ef8c363b6a02cc60d0c22016206ec00f2461018e2ae8aa480b3400c3359006805718c40128a610c6229f422a863913d60b0431b8aa10c3601640628aa50caa1574305870d0a1a00aa02cc6310c7227ac160898714fa240c4d7852905a646cc49b8e4b09fa041c546402b8c6224dc53e8455153618e431b84fd151a1424546898713d6236455084af1bf6045455281f509a60a52012cd0f0c620372007c33d246a016427c81cd039e003c9158673069600aa007c059039a03bc0be84f9004a228c19e81cf13d21844716820d02c200640168ea707f613fc2bd811900c6003c216839f0809018e0be8a911102099c250886880b303bc19e805921ea05fc9154059867a016431c8dcf00c60c1c2c082ae80b303bc19e8059038e19cc0bfc17f0ec9016619e89e90485009602c833d004a)) (q (ReplayFast.packedGroup 6 0x25ea015c97b00562542010c4fb007500560d284650e7100461de8631074a128c39f80aa801b0e4c051400380060034294400380222aa400689af0006285c00a800b13d6194c018401594fa008401d845900220052010c01101cd003600880e7001a2a9401d8011010900360018a1711b2010a001c00d135e0044060803b009e0d54001888f0a5206040444003801a00440018aa8801b008400684ff14c1008602780630042090449b8011018200ec1aa8aa9153629bc44783ab0afe27ac0a58fb2801b00840088aa900ea09040278937018200ec1aa806d02ae1c943e7921105ba003411c89ea810b29f43e28f5a809f00440608aa914fa1f14313804f1cce1f5439685011cde2a6a027c0111552140405240218022030401d8a7d08b200563e28dfb1549004653e80850076008454d8011009e24dc0818015142e06e4162834901a209d427d8a60810b00440108a9b009e24dc00a8a170372072c162837a8043013c00889370206005450b81b909f2008401d865701c5013e0088937020627ac04684f900420e0401d40118022228c00884fd0076195c0b180b70cda2984027926f0a0e43744f5405380a6095c8b7401580f226bc32e833d002a1c54007808513d62a848a3893707de372c03f89871206080449f40e789fa13e454d80c1142e2aa4329893711b2039c29480431145039e081919b1bb227ac4ff8e2a81832aa427c80c081c73c7c6ec832902de052c89a40c186aa13f454d888f01820ca419689eb058a29f4071806301a1038e30984fb01cd034627e893700a61a4c4d740898e4a0222060c4fd06aa223c54d835b0e4637ac3c340b78a0624da029c25523a21b443698e4b0e560b540fe835e804313fc27c803b14c224dc08185291146014c12081ab03f20b54385875b23f6102c0108118809f013c53040859552140404240a59536194c194832d13d60b1457f83210076052c53e8ef30ede1f0c2948075114502267778986810b004426d4079867a003c78d40318062261a03ac329065a161c4f5406d82c61c1490c8aa5035613fc0fc91cd14c1000e4c389af12061404001893680c7040c49b401180e2018c00889ae80c7236410180630972038c550826b13d60c3407b89868023195c26b85c314fa1164036834913d618bc2eb85010a06044411a80110c32156c16c406d8a02047202acda51b3e13646684017802e1324051806d00ea03e400b84c500aa13247d391ff0a42147c7d6854d0541015600b84c9098a0e5c00b841100da1324051864f00aa105203ac017099213141cb406d814a005e2ca81d10b2a028c00b8e09003e18c41858273069e163c94087d7012623042fa844f1cb602f4193802700f201d475482c3020e0e7412783c9079e01b45fd4017840202142088547002d02162f78017810a005c195816701821042042c017010a022404940a790e62bf2049c09307d2028a042c085014b152c0784085802e132405287d705220212052c4c50992029c0514017814a0ae40528631016e007c70485f501ea163c2ca928108be005c39f81e8816f029431885450cea4a04613828d069a02f2052c0a504e1029e1cb80f8814b0294704801f04d210dc08b80f5014e049c28f80b6814f10dc13480a50b1e007c7048117014e0344094909f0c620c1c185412982ee1562093c0bd08ce49d208bc63101aa151c33a8411085e0d4418540a589fe14042a985510b1e132405186310e7e03e47f08e33014a04a43278006820f08ec3738947110a1f7c1e08226816f02dc20840ff95fe00ea07ec4b302121aa2046c9eb153629f419a893680ef03f403b808d0a06036207ec08d01fa140c09240fd811a028c4f689d709fe12a42b987b50efe05ac4f1406b8f5637ac03584ff13c501ae359866500d646e2077c9b121e22622046c077014613040778025011a1edc39687ab0e1e1eb438280fd13fa27343c590ed0262431a07ec025011a01bc3d640ef804a27b43a18a62811b405c6854077861e028c0468077007207e407784bb158e278a077c03903f205f40778ff713d903be01c81f9202e1eb438280ef23e645f44f189cd088213ec360803a81df00e40fc8ff7120101de0468077014605f454e8de50f6a1dfc3d6875501de263203bc08d0c7e0c449048503202e1eac6f5863f01460e5c26a8da300ee2182077c0a30576298c072c4fb07a90236280817d014613fc27c8057007607e4072861d011a1a3448c408d80ae07e427f80a3011a2b1c4e640e59272298c046c4b5032901de15b88f100e313f401dc07700e200ec072801f011a140c26640ed882a028a03bc077141103a625e80a281cb1654038407780ee0236280803a80ef01c401d8a8500ee29ac0468a8f0a06163c02d8a8908820e940db408d950a29ac01d88e1011901de17c807080e707ec151825b1bfd01c601d8071151e2a3402cc50300b101c6038803b151a01cc50489df065a140454287a714d501ce0399065151901ce0398a8d02721eb432981db0f2101ce01d850300e2282401d8501151a2a2c5288a8500a612c41208587129609f2038ca8d061e22cc546817d151e010c8328a8a807700ec01c81f901da24b49118138807701c401d80a280e301c4546892d020603f4260827b241901c6496807309fe01c2039c113020601cc4bb8067160612dc528407380e601dc49681b91411) (ReplayFast.packedGroup 6 0x7c024c4ff03aa017a022c00311ba192c337858f00ad01062408503003a010410485f50595010600180430902140c0208633012603ec1db40418086024c020858303bd0106240801d0a061854407401d80061654001801d008a1204020858f076d0116022804b04e217d4001858f0096006c02480578006007c328830b058a140c48780568093000c319864b1d1e01f2020c049008e010404985f504e1028e001839b0ff604ac31a80a305d21942062c0030b1e0312063c4732466024a062c0030c1e13fc00f81d501be194433e847505da133a061c003003e075406140c196da368c0418daa817b023405bc05500f6116a058cdad19a613646d340af994e36cc09d8b6a815703a44fc40a980da2d9a052c72d248d028e1c18718811b02346d8409f817202a40578470813701dc0ce409595ee020c62d40918a02441c0478002811b36d426c8cd68113143c16081230c59021e21482ac810b0f1405140838786028a03fc3c7014501ee1e680a280cb01940514079879e028a033c067014501de25b80a280eb0f04051406d87a2028a035c4ab0145018e1d280a280b7128c051403b82b200ea02cc4f9007500ce079800280472b6414d401180b6298a007c1130af9001600185950c62001400b800f0a060382007c00509fa005c11540058056005c0118033001e016402180a300060c0c002820114262224506890d136e264c220807f041e345c6808bd0800b010c0518059004600cc01580170606001400889ab152e24cc0de8174800b059448089e3131e06f403f85c30546001412f4011841e237c4d48011133d01660198023002e25444a288ed070e25ea029c02b1305003e011801712620cf472880dd001e451c2f886730cee13ac30881ad12ae0aca019c0430056165c86e82c50692242c2f7804300460d3c31c802b002e1f5c019864f09160c8427982188067028c2cb801f03aa0804019814c806f044c0ea815b220e30b2019c333103d008e01180170189008e01180318c62000a011c023002e00cc2828079006200dc33a852509d60c84166812f0616001a01bc017006614141d790cf00560d34001845f0b2a028c3eb8397006e0ebc867834d08be168405e802b0bde0354338826d04e2139c18b832b0bd100c600b80330a0a0ebc01585a1219e0a3c36e80310006005404a8595065632343eb80a301f2031a018c017006614141d790cf051e01e401586730cea17bc82d82710656323400183bb00620be2019c01709f6000c0198105082d00ce00b802309f6000c2ca815f014600ac3eb80530065015e23983830ad1014e155906e809f33dc3278d0880871654001403982260bf462c4037806217da019c0f9012500c607c88c08057163c0014017802e000a014c4410145009627c8501114e37140d5400b837a014a001c00b0005008e31c8349212a19fc38a82c5064213cc04882c902c1002e0118059001500663f08221052e22e2005c4090016008c018824100320ac415b82770c2a17c48034019848231c406784fd010d002e0118501004613f40188033004604e43d68769006e0064014909f058a002c31f83d5004a0ca419081531bed009609c87b70e5a009200cc1390f6e1cb4018800b00462b6400c802d05020f541948025971a0092014c1390f6e1cb43d687690062002c162802300560c9418f814b02b20ca401d80290b8a16e41f585031fd6266487889fc806f2b6416284fd0482020c813803b24261a8c0a5845f0bb216e428183eb1fd61384531850b14a900a609c87b70e5a1ee4012c0ef1431008e0128031004612e401b4025804a00c4011817d024a00cc4db89d71202279c4f1921d0f6a1edc3bf872d0d09009601184ff0049008e01880370046432c0214023804600a42a14023804604e43db8031006e09041628029127228641ae84ff153900a60188023006e161c19482c5048204e43db872d0f5637ac019887d0f722e342e286af04fa0a741ac8a050052034a011c125006e275c01189ed007201ac4e64039806648744f340338066164403b4033858a00cc01880390402015a01cc63b0ac6186443d84f10bd6114c09c816d009d00ce01980310ac618ec30c850110f600e488c8dc50d8500ce01881390ac618ec30c845300660094027887b09ee409a027c7ad0ed200ec1ea818309b900ce2b1863b0c32114c09c87ad0ed2113401d887b032e0fac1ea84dc806300c40198036806300c402780b114fe18840318640809f00cc832804f153229ec287807a809f419476b804f058a13e43c9404f80ee1acc225809b1ffe0c0478d40338a0200c434784db009e00cc3598503056e13f401d806d13da2a9c53186230e6101b6359863f021a46ea019c031009e04e4162806d006601c2036c13900c71eb43479217154d00ce3d7803313660fb453d404f80621db454e8ed70f5a1a3c3c84031804a140c031402b805625440368989009e00e40fc920e805700ac09c800b0f5a48644c2402b80da262430e804f11da00ac4ac8125037a25448ec9011118a16fc018406d809e018e0be80d8809f013c02c8988809f01c402790170f6a1dfc3d58deb0f5a1da43aa88190056142c36088b520721f2c21f844303220a1c04f86c70efa140c4b2404f897e00aa018c1ed130900ae01888ed12f600ac09c87ad0e0a00e40fc82d5021613fc4b240318a02))) (q (q (ReplayFast.packedGroup 6 0x2cb40468b6e8007000c82a8f39139604aa001c02b000e00d400d80d9002a00f4001806901a2394c01a8499017a18ac6f68753003237ac3af8009092615c42ba80468007001c00d8015007a00d406c84990006070429f877b0eaa00bc4a78ded129900be01a8499038214fc3bc8deb2116016a001c007003600f40178041000629e40448030808300d406c89cc805f001c00d8015007a00d424c8115074d000e003801b007a00bc0014015800e006c00a803d806a03640878a550932017a00ac015007a016c001c03500360364020806901a2000c023c005015d000e01a8499058218bc22a81231bda1cf43a9871100060b8c10780a28083006c0208031806a006c06c80470062079c0084047806a006c06c804714f207645324047803203da020c03501b2011c02084990089011e00289d0808b070489c831300921d7411680a48083276c4e3803103cd00f62858070805f083c19680450011006e00a801b006a140c1cb825d16ca00bc0c29196805f328c5b2813318b1006e00a8035005e0cac0f0804f003603b489585f6803701c401a81e121660014003878924663f4404380c5003614740239167007a05ec020404f806a07842fa805c805f00544228007002a00bc5ad85f500aa00d406e85f1015a0024076804f01d60edc03880351f5240fc1c480930452116c18e893a809f3ea481f83b5071601c42da82b508be054c05b402f8446088405d8789005e237403e4015805600d400a80070186036403a815d01f611f43d88221076e03b40278093001203c40888229019901d600380c322cd005602180070029011614b8dcb1ab6011202fc9e3229a29ca00ac4cd0069001e0158015006a02842808113002e001c35580e70219005601a80a10a02044c070801700ea2bdc00a8017006a028428080750226038402f80550aae459a03ac585027e0cb4081406d806a02840708396806b010c03d802b00da015442b8075006901ee015804300da015442b80c100eb00741cb406d80da01d404080a91b5501b603d80c900da2d9203dcda300f62db203ac08500fe2db201ac03516ce01e46ce403580ea05c45b24027806a009c036808516e500d65ba8dbb02e236fa013cb7700fe36f200dc02f004e006c01a40258a12144c54e400d801a0342007c00f0049000e0b980028223003c22340d781ae000a086c00f1f6d041e1378002820b066c00140ad801e02b2081c00f055103e6007815a81eb003c2c640f3801e2222078c00f11c903be007853a81d7003c91040e7801e2efa071c00f224d0386264800281bf192c00140dd8c92000a06dc63500050366263800281ab003c50a40d3801e2562068c00f13f9033e007890c818f003c50640c5801e0d4a061c00f03a902fe0078a12817b003c4dc40b9801e26da059c64f000502c60078992815f003c4de40ab801e2862051c00f143502862628002813301c448c4095805a2462048c02d11d1023e001859501d10236007862880770b14190814b215200ea01ac281006901a60078a0480b700144c4405580aa33e402d80db030a02ba02dc00f0006015467c8b6b1e0a31740a08db300b6131428181d480b7015467c80430aa6133202ac04316d6050c09e86df1b66317405f80eb01da3c3470a91171d72023405c802123fe0eca027c0030932193c02787bd010633d201cc2d50e121bac118804300cd00de007830a805b0044016800f0e0e27f2016c9cd12ca003c0168a55149227f40dc80370022144c02c4037801e000c2ca8a4913fa0b14008910700d6019c0a486270d761ae43678deb0db247547334033858a161c81381ab068e371444b402d801e2924299804300b6133401b401f81be000a007c003003e193c001802d003e003c04890d8801f000c2ca800300aa00cc0078069005a044c015801f09322bdc00a8c5b012a018c17a4033800601a4016811300650056040928b18b201ec62e400f800601a40168113001e00544b080338b2a023a00ac00f00d200b4489400f80061654001800f005a01a4089801f099a0244047400f80061654002801500d200b40078003003e126401682fd118a406200ac069005a044c17e9169056e0264866803315ee06941498e21101a005462e903d00f600e2049cd2907222cf4049807b251634ba049cd2b1a52020c59e408f80ce2bda03ec3b501d901a60018043005a007c28084cc80bf2bdc03f8c5a805b000c0168479003d00b600180210b1e007c3278503098e023c002809d00be03b470a83b9076e02e401688030179017e001808f003e131c28188410006007c32785f506e1015603480028083010402a405d876e03b202bc03b06410136190900300762a6400284491539012e0e08049821201bc026404596c6349c1168d8a8083116c04180b0803b000c2ca800300820074328860f090218d476e801f0a06012200ec0030082007c28184ff03aa1c6400e8057076602e4025401d8006140c0208719003a007c27f81d51e4a02cc23a815d0b1e0edc0228093246617d42f78eb9018602ac05a40578082000c2408503003e13fc0ea80c7009702842674041800611fc020864b0a0613fc2c780df00963b2c02e404b8006007c0ea84ce808b13fc409828b1eca4142020c0030ff6007c28184ff03aa194431a812b00bd007600e80410a06031200ec003008a11cc00e85030146) (ReplayFast.packedGroup 5 0x1714100801b00ce2d1c2b582c5002a007c06540018b8a005c007801b0ad60b1400a8001000615c40178b54802b005403083890bee03ac1da400180ca003c100801b006e171c2e485cb0c4a000401180210032009c2b88083193635d4099800b189d009e1008d451af200c40798817026e3a7c1ad81350745000602880170b8a003c100801b006e17242e5856b0cba0ca432f80011a8a375c0798331025a1b8440b8d79213e16e427a8dcc8003014400d856b0b8a15c403f802f1afa0dbc2fa80ef1aba00046764023803615ac0138dbd1a7217d42b88d911ade1bbc84f8d868017002c718400f8b8a005c02186af0492006c01b85c70ad6003c031806b007a007c03380230176087c6bc81e304823622011c5c50ad6172c2e48017001e010c031801b007a007c028806700ca092401a85f70572008a01ac04300d6006c32e85f5006a047c09085150062375c2a381b0807b0ee41fe809e801f005c021801b0cba25bc03480670b0e0d141a3800f003a0cdc539804b1491007e031806b1711005e021856b002e171c4c28067007a007c84f831e807b006c023857116aa007401e4047802e006c2b585c5008e025c7d48b88808f171c074806b007a13fc53a403d80ee171c19b8501005a247200bc01b0b8e171401080170032261400e803c80832cdc2b88b42807b010c00a801b01aa019c0208501007901062b581131dce029c267838901ea0ed201eca9914be238453d403785ae0022001c0d7000500d6083800280630414001402f855e000a012c2ef000500861758002803f0b9c001401b8166000a00cc2ed0005005e1728002802b036c004400b8006037c23b8a03070a1864162801e801300dc00140078012005c00391070492044c0218201001602444c480770ca623b40dc80150032094c12891ce8033000c0598c40802b06e41af806f0e49002e12482010086001c883811300ce2bc45088489037201dc35e8eee8013001c88381130186002c00a82490666002200ac249040207ec610400b849208040788ab51842284400589f88013030c124820101f23082003c0d3220e07ec16a870b0eb6034403490e5019d000e0028035000e038400180090aa203b2004c06d000d000e0018007006a038401580db058a077a003c02b0086001c00c8a7f01562a740e08035099a2624033801b002a002200dc035011a2cb200cc0070032034c03480c700ce018c2878b6f1f522d9a00cc035099a006404e8020803300d4266800701ca002200ac025004100260048cfd038225ec0338b6e8013038c5b783b900ce36b4031896e800f00d453c8a97017e2a8c47081c10a1e297406c898300ce)) (q (ReplayFast.packedGroup 4 0x34c005895101b60074084801311da06e4162802f00de1aec392814502360d6a009c0d300e201bc3bd8501011625ea005c81901a6000412491f11c821f3c382850d218e23b401f810100e2004c22b8018800f000c0058015000e251200ac0030016025400a88f70162005e021800f803a019c00740158006001c005c0030016016c00289b1002202ac0a78109054600e2005c017002a007408488c50015005600480170212005c00a82d50e161d6c021809a802b007c00b80230652005428089f880470004312818b0cc61f3c3e887050f0a042416882d50c0e472200fc0170002189400f832901e60424483401f81e6005c00f80b902120b54385875b003a42fc07f401f8002194c160820f1c7202c48d9870d02f1005e001800101a2008400b801e8043000c4b2401f803e000c435401f800603443298999139a0b14039401d808601da00cc0010a621e8200bc20f065a47c416f87d10c0e0bc200ac2c500ae396401d400f83720122005d0190c02180c85d400380360072000c0090b8a15ac00b800f008600040018201003601ac00a8019028201e40b88c3b001634f200cc00f002e0004021806b002a17142b580030402006c0208021004a2c6459f80b50bee197c0778b48802b032c4b7400180860002001c2c50029000600780170002) (q (ReplayFast.packedGroup 3 0x260c0338077009207042808a968007000c52e40078002001c0158932800f000c04a80050002003c0294005800200ac05f4001800600040688007000a02ac0388501018e03f40218028800f000c00080d1019e042c089801d0086000c0068397003631b2000c0030026002c0038009000a005400b800100222a74259804514fd000600186250002006452a81c1011e077404c4019803a0004037877b0f9e421c1948019011601c200cc2c50099005e0018015000a004c49780951272238449340158006002400980070a02441c04a801d0006025402c80330aee16fc49a40138006058c01680170017001c2b5802100b6) (ReplayFast.packedGroup 0 0x21802b0002000c00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30046 : (runProg 6 (evenMask 217) (s30046,get4 s30046 0) p30046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h68 h76 h84 h90 h93 h102 h107 h110 h114 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s30046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4119,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5613,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1927 38),Z7024,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u57 Z2943 57)⟩,⟨⟨Z268,(R Z4554 u107 107),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5810 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u122 122),(R Z7192 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3321⟩,⟨⟨(R u26 Z450 26),(R (R Z4960 u50 50) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1390,(R Z6743 u68 68),Z1390,Z1390⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7463,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3550⟩,⟨⟨(R u110 Z687 110),(R Z5177 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1692 65),(R Z6859 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),(R Z7646 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4176 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z5666 u50 50) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z7068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,(R (R Z5855 u50 50) u114 114),Z1187,Z1187⟩,⟨(R u12 Z2246 12),(R Z7248 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3378⟩,⟨⟨(R u12 Z500 12),Z5020,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z6769 u28 28) u68 68),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2437,(R Z7512 u28 28),Z2437,Z2437⟩,Z3613⟩,⟨⟨(R u71 Z733 71),(R Z5280 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6889,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2738,(R Z7743 u28 28),Z2738,Z2738⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4338,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1058 93),(R (R Z5697 u50 50) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u38 Z2041 38),Z7091,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4650 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6279,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u12 Z2262 12),Z7283,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3441⟩,⟨⟨(R u12 Z561 12),(R (R Z5064 u84 84) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1588,(R Z6798 u68 68),Z1588,Z1588⟩,⟨(R Z2479 u64 64),Z7542,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3661⟩,⟨⟨(R u12 Z777 12),Z5449,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1820,Z6913,Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z7798,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4446 u50 50) u114 114),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1103,(R (R Z5777 u50 50) u114 114),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z7134 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4730,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z6723 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u46 46),Z7402,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3501⟩,⟨⟨Z647,(R (R Z5148 u84 84) u107 107),Z647,Z647⟩,⟨Z1637,(R Z6835 u68 68),Z1637,Z1637⟩,⟨(R u57 Z2522 57),(R Z7589 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3718⟩,⟨⟨(R u1 Z817 1),Z5483,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1855,Z6968,Z1855,Z1855⟩,(R u120 Z2859 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4131 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5626 u50 50) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1940 38),Z7038,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z295 u102 102),Z4562,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5823 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z7202,Z2198,Z2198⟩,Z3328⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4983,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1427,(R Z6749 u68 68),Z1427,Z1427⟩,⟨Z2402,Z7470,Z2402,Z2402⟩,Z3568⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5182 u50 50) u84 84) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),(R Z6865 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z7669,Z2651,Z2651⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5673 u107 107),Z973,Z973⟩,⟨(R u71 Z2007 71),Z7075,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z322 71),(R Z4615 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R (R Z5862 u50 50) u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2250,(R Z7253 u28 28),Z2250,Z2250⟩,Z3386⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5027 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,(R Z6780 u68 68),Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R Z7523 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3617⟩,⟨⟨(R u71 Z742 71),(R (R Z5292 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z6893,Z1787,Z1787⟩,⟨Z2744,(R Z7749 u28 28),Z2744,Z2744⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4346 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5755 u50 50) u107 107) u114 114),Z1076,Z1076⟩,⟨(R u120 Z2064 120),(R Z7097 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z6603,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2285,Z7314,Z2285,Z2285⟩,Z3447⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5071 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u93 Z1592 93),(R Z6803 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u110 Z2484 110),Z7557,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3677⟩,⟨⟨Z794,Z5465,Z794,Z794⟩,⟨Z1827,Z6928,Z1827,Z1827⟩,⟨Z2842,Z7808,Z2842,Z2842⟩,Z3879⟩⟩,⟨⟨⟨Z164,Z4462,Z164,Z164⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5789 u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7146,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3254⟩,⟨⟨(R u1 Z402 1),(R Z4911 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1370,(R Z6727 u68 68),Z1370,Z1370⟩,⟨(R u110 Z2323 110),Z7412,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3508⟩,⟨⟨Z657,(R Z5156 u84 84),Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6842 u28 28) u68 68),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u114 114),(R Z7593 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3735⟩,⟨⟨(R u65 Z840 65),(R (R Z5495 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u68 68),Z6977,(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2866,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4151 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5636,Z935,Z935⟩,⟨(R (R u38 Z1949 38) u46 46),Z7045,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z302 7),Z4583,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5833,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,Z7211,Z2209,Z2209⟩,Z3341⟩,⟨⟨(R Z488 u76 76),(R (R Z4996 u50 50) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6754 u28 28) u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z7485,Z2408,Z2408⟩,Z3574⟩,⟨⟨(R u7 Z713 7),Z5220,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R Z6875 u68 68),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7701,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5681 u50 50) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z7082,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4627 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),(R Z5963 u68 68),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2254,Z7266,Z2254,Z2254⟩,Z3425⟩,⟨⟨(R u12 Z547 12),Z5037,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1563,(R Z6788 u68 68),Z1563,Z1563⟩,⟨(R Z2453 u107 107),(R Z7527 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3642⟩,⟨⟨(R u71 Z749 71),(R (R Z5302 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,Z6897,Z1797,Z1797⟩,⟨Z2761,(R Z7754 u28 28),Z2761,Z2761⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4366,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5762 u50 50) u114 114),Z1088,Z1088⟩,⟨(R Z2078 u102 102),(R Z7118 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z4675 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6691,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7354 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3454⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5096 u50 50) u84 84) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1598,(R Z6811 u68 68),Z1598,Z1598⟩,⟨(R u110 Z2491 110),Z7563,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3696⟩,⟨⟨(R Z805 u76 76),Z5472,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1836,Z6946,Z1836,Z1836⟩,⟨(R Z2850 u56 56),Z7819,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4483,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5795 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2164,Z7153,Z2164,Z2164⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4919 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R Z6734 u68 68),Z1376,Z1376⟩,⟨Z2332,(R Z7424 u28 28),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5160 u84 84) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z6847 u28 28) u68 68),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z7605,Z2632,Z2632⟩,Z3741⟩,⟨⟨(R u65 Z849 65),Z5590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,Z6986,Z1909,Z1909⟩,(R u120 (R u116 Z2911 116) 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4165 u50 50) u84 84) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5642 u50 50) u114 114),Z943,Z943⟩,⟨(R u7 Z1986 7),Z7050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z312 7),(R Z4591 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R (R Z5839 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z7220,Z2242,Z2242⟩,Z3359⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5015 u50 50) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z6761 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2425,Z7497,Z2425,Z2425⟩,Z3609⟩,⟨⟨(R u7 Z720 7),(R (R Z5271 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u102 102),Z6885,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2719,Z7727,Z2719,Z2719⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u29 29),Z5691,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),Z7087,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z331 71),Z4642,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R Z6131 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2258 12),Z7273,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3432⟩,⟨⟨(R u12 Z553 12),(R (R Z5046 u50 50) u114 114),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1579 u29 29),(R Z6794 u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2463,Z7535,Z2463,Z2463⟩,Z3649⟩,⟨⟨(R u12 Z770 12),Z5438,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1816 u107 107),(R Z6907 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7767 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),Z5772,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),(R Z7129 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z4688 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1355,(R Z6717 u68 68),Z1355,Z1355⟩,⟨Z2310,(R Z7358 u28 28),Z2310,Z2310⟩,Z3489⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6818 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u128 128),Z7581,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3712⟩,⟨⟨(R Z809 u76 76),(R Z5476 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 Z1847 116),Z6953,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2854 120),Z7831,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4494,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z2173 110),Z7163,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z430 65),Z4956,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z6739 u68 68),Z1386,Z1386⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7448 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3545⟩,⟨⟨Z680,(R Z5167 u84 84),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z6853 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),Z7614,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3758⟩,⟨⟨Z864,Z5609,Z864,Z864⟩,⟨(R Z1921 u102 102),Z7003,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z2938 57),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5615,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u38 Z1928 38),Z7026,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z2944 57)⟩,⟨⟨Z287,(R Z4555 u107 107),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5816 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2191,Z7195,Z2191,Z2191⟩,Z3322⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4962,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1391,(R Z6744 u68 68),Z1391,Z1391⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7464,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3563⟩,⟨⟨Z689,(R (R (R Z5178 u50 50) u84 84) u114 114),Z689,Z689⟩,⟨(R u65 Z1694 65),(R Z6860 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),(R Z7647 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4182 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5667,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z7069,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z319 71),(R Z4602 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5856 u50 50) u114 114),Z1193,Z1193⟩,⟨Z2247,(R Z7249 u28 28),Z2247,Z2247⟩,Z3382⟩,⟨⟨(R u12 Z503 12),(R Z5021 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6772 u68 68),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2441,Z7515,Z2441,Z2441⟩,Z3614⟩,⟨⟨(R u71 Z736 71),(R Z5283 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z6890,Z1765,Z1765⟩,⟨Z2740,(R Z7744 u28 28),Z2740,Z2740⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),Z5703,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u38 Z2045 38),Z7092,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z4651 u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z6311 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2279,Z7287,Z2279,Z2279⟩,Z3443⟩,⟨⟨(R u12 Z564 12),(R Z5066 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1589,(R Z6799 u68 68),Z1589,Z1589⟩,⟨(R (R Z2480 u46 46) u64 64),Z7547,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z778,Z5450,Z778,Z778⟩,⟨Z1822,Z6918,Z1822,Z1822⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7799,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4447 u50 50) u114 114),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1105,(R (R Z5778 u50 50) u114 114),Z1105,Z1105⟩,⟨(R Z2131 u107 107),(R Z7136 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4906 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z6724 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u46 46),Z7407,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3503⟩,⟨⟨Z652,(R Z5149 u84 84),Z652,Z652⟩,⟨Z1638,(R (R Z6839 u28 28) u68 68),Z1638,Z1638⟩,⟨(R u121 Z2544 121),(R Z7590 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3719⟩,⟨⟨(R u1 Z823 1),(R (R Z5488 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R Z6972 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u120 Z2860 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4138 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5628,Z917,Z917⟩,⟨(R u38 Z1943 38),Z7039,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R Z296 u102 102),(R (R Z4567 u50 50) u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5824 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,Z7204,Z2200,Z2200⟩,Z3333⟩,⟨⟨(R u26 Z459 26),Z4984,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6750 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2404,Z7471,Z2404,Z2404⟩,Z3569⟩,⟨⟨Z705,(R Z5192 u84 84),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z6866 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z7688 u28 28),Z2656,Z2656⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4223,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R (R Z5674 u50 50) u107 107) u114 114),Z976,Z976⟩,⟨(R u71 Z2010 71),Z7077,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z324 71),(R Z4618 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),Z5868,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2251 12),(R Z7254 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3388⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5029,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1559,(R Z6782 u68 68),Z1559,Z1559⟩,⟨(R Z2450 u107 107),(R Z7524 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3618⟩,⟨⟨(R u71 Z745 71),(R (R Z5298 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z6894,Z1788,Z1788⟩,⟨Z2745,(R Z7750 u28 28),Z2745,Z2745⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4347 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5757 u107 107),Z1077,Z1077⟩,⟨(R u120 Z2073 120),Z7100,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z342 7),Z4667,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6615,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2289 u107 107),(R Z7322 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3449⟩,⟨⟨Z599,(R Z5072 u84 84),Z599,Z599⟩,⟨(R u93 Z1594 93),(R Z6807 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2485,Z7558,Z2485,Z2485⟩,Z3689⟩,⟨⟨Z798,Z5466,Z798,Z798⟩,⟨Z1829,Z6934,Z1829,Z1829⟩,⟨Z2843,Z7809,Z2843,Z2843⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4466,Z194,Z194⟩,⟨(R Z1125 u118 118),(R (R (R Z5790 u50 50) u107 107) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7147,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3255⟩,⟨⟨(R u65 Z415 65),(R Z4914 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z6731 u68 68),Z1372,Z1372⟩,⟨(R u110 Z2325 110),(R Z7413 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3512⟩,⟨⟨Z663,(R (R Z5157 u84 84) u107 107),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6843 u28 28) u68 68),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2613,(R Z7594 u28 28),Z2613,Z2613⟩,Z3737⟩,⟨⟨(R u65 Z843 65),(R (R Z5497 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6978,Z1871,Z1871⟩,Z2868,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4154 u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R (R Z5638 u50 50) u114 114),Z938,Z938⟩,⟨Z1977,Z7046,Z1977,Z1977⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z304 7),Z4586,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5834,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z7212,Z2210,Z2210⟩,Z3351⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5012 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6756 u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2413,(R Z7491 u28 28),Z2413,Z2413⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R (R Z5241 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1723 38),(R Z6878 u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2700 116),Z7705,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3821⟩⟩,⟨⟨⟨Z35,Z4319,Z35,Z35⟩,⟨Z1023,Z5683,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z7084,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4628 u50 50) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),Z6031,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u12 Z2255 12),Z7267,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3427⟩,⟨⟨(R u12 Z548 12),(R (R Z5042 u50 50) u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1574 u29 29),(R Z6789 u68 68),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2454,(R Z7528 u28 28),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R u71 Z751 71),Z5433,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u107 107),Z6898,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,(R Z7759 u28 28),Z2764,Z2764⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,Z5766,Z1089,Z1089⟩,⟨Z2083,Z7121,Z2083,Z2083⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4679 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6699,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7355 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3456⟩,⟨⟨(R u93 Z628 93),(R Z5097 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1604,(R Z6813 u68 68),Z1604,Z1604⟩,⟨(R u110 Z2493 110),Z7565,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3707⟩,⟨⟨(R Z806 u76 76),(R Z5473 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1839 u52 52),Z6947,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2851,Z7823,Z2851,Z2851⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4486,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R (R Z5796 u50 50) u107 107) u114 114),Z1129,Z1129⟩,⟨(R u110 Z2167 110),Z7154,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4920 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z6735 u68 68),Z1379,Z1379⟩,⟨Z2334,Z7440,Z2334,Z2334⟩,Z3525⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5163 u84 84) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z6849 u68 68),Z1659,Z1659⟩,⟨Z2633,Z7607,Z2633,Z2633⟩,Z3754⟩,⟨⟨(R u65 Z851 65),Z5591,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z6988,Z1911,Z1911⟩,(R u120 Z2914 120),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4166 u50 50) u84 84) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z5646,Z956,Z956⟩,⟨(R u7 Z1987 7),Z7055,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018⟩,⟨⟨(R u7 Z315 7),(R Z4594 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5841 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z7223,Z2243,Z2243⟩,Z3372⟩,⟨⟨Z493,Z5016,Z493,Z493⟩,⟨(R u93 Z1487 93),(R Z6765 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2427,Z7498,Z2427,Z2427⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5275,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6886,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2725,(R Z7737 u28 28),Z2725,Z2725⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1051 93),(R (R Z5693 u50 50) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),Z7088,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z332 71),Z4643,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),Z6155,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2259,Z7274,Z2259,Z2259⟩,Z3433⟩,⟨⟨(R u12 Z555 12),Z5052,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u93 Z1580 93),(R Z6795 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2472,Z7536,Z2472,Z2472⟩,Z3651⟩,⟨⟨(R u12 Z771 12),Z5439,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1817 u107 107),Z6909,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7777,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4438,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),Z5773,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),(R Z7130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z4691 u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z6718 u68 68),Z1358,Z1358⟩,⟨Z2313,Z7364,Z2313,Z2313⟩,Z3495⟩,⟨⟨(R u93 Z637 93),(R Z5128 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7583,Z2507,Z2507⟩,Z3713⟩,⟨⟨(R Z810 u76 76),(R Z5480 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1849,Z6955,Z1849,Z1849⟩,⟨(R u120 Z2855 120),Z7843,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4500,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5803 u50 50) u107 107) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z2175 110),Z7167,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3317⟩,⟨⟨(R u65 Z431 65),(R Z4957 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R Z6740 u68 68),Z1387,Z1387⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7449 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3546⟩,⟨⟨(R u110 Z682 110),(R (R (R Z5172 u50 50) u84 84) u114 114),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u1 Z1674 1),(R Z6856 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2643 116),Z7623,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3759⟩,⟨⟨(R u26 Z875 26),Z5610,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1922 u102 102),Z7009,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z2939 57),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5619 u50 50) u107 107) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1931 38),Z7031,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z2945 57)⟩,⟨⟨Z290,Z4558,Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5817 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z7198,Z2194,Z2194⟩,Z3325⟩,⟨⟨(R u12 Z453 12),Z4981,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1392,(R Z6745 u68 68),Z1392,Z1392⟩,⟨(R u110 (R Z2396 u102 102) 110),Z7465,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3564⟩,⟨⟨(R u110 Z691 110),(R (R (R Z5179 u50 50) u84 84) u114 114),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1695 65),(R Z6863 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2648 116),(R Z7649 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4186 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5668,Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z7072 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z320 71),(R Z4607 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1199,(R (R Z5858 u50 50) u114 114),Z1199,Z1199⟩,⟨Z2248,(R Z7250 u28 28),Z2248,Z2248⟩,Z3384⟩,⟨⟨Z519,(R Z5022 u107 107),Z519,Z519⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6773 u68 68),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2443,Z7518,Z2443,Z2443⟩,Z3615⟩,⟨⟨(R u71 Z739 71),(R (R Z5286 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,(R Z6891 u28 28),Z1773,Z1773⟩,⟨Z2741,(R Z7745 u28 28),Z2741,Z2741⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),(R Z5753 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2055 u56 56),Z7094,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4654,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6435,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2280,Z7301,Z2280,Z2280⟩,Z3445⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5067 u50 50) u84 84) u114 114),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u93 Z1590 93),(R Z6801 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u110 Z2481 110),Z7548,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3670⟩,⟨⟨Z782,Z5453,Z782,Z782⟩,⟨Z1823,Z6920,Z1823,Z1823⟩,⟨Z2825,Z7800,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4450,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1108,Z5782,Z1108,Z1108⟩,⟨Z2136,Z7141,Z2136,Z2136⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4908 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R Z6725 u68 68),Z1368,Z1368⟩,⟨Z2321,Z7408,Z2321,Z2321⟩,Z3505⟩,⟨⟨Z653,(R (R (R Z5151 u50 50) u84 84) u114 114),Z653,Z653⟩,⟨Z1640,(R (R Z6840 u28 28) u68 68),Z1640,Z1640⟩,⟨(R u121 Z2550 121),(R Z7591 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3722⟩,⟨⟨(R u1 Z825 1),Z5489,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1858 116),Z6973,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2862,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4142 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R (R Z5632 u50 50) u114 114),Z921,Z921⟩,⟨(R (R u38 Z1945 38) u46 46),Z7040,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z297 u102 102),Z4570,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5826 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R Z7205 u28 28),Z2204,Z2204⟩,Z3337⟩,⟨⟨Z484,(R (R Z4985 u50 50) u114 114),Z484,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6751 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2406,Z7479,Z2406,Z2406⟩,Z3570⟩,⟨⟨(R u7 Z707 7),Z5210,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z6869 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z7692 u28 28),Z2665,Z2665⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4230 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z5676 u107 107),Z982,Z982⟩,⟨(R u71 Z2012 71),Z7078,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z325 71),(R Z4619 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),Z5871,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u12 Z2252 12),(R Z7256 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3390⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5030 u50 50) u114 114),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1560,(R (R Z6783 u28 28) u68 68),Z1560,Z1560⟩,⟨Z2451,(R Z7525 u28 28),Z2451,Z2451⟩,Z3619⟩,⟨⟨(R u71 Z746 71),(R (R Z5299 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z6895,Z1790,Z1790⟩,⟨Z2757,(R Z7751 u28 28),Z2757,Z2757⟩,Z3859⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4350,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1079,(R Z5759 u107 107),Z1079,Z1079⟩,⟨(R u120 Z2075 120),Z7102,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3107⟩,⟨⟨(R u7 Z343 7),Z4670,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6639,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7337,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3451⟩,⟨⟨(R Z620 u29 29),(R Z5092 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1595 93),(R (R Z6808 u28 28) u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2487,Z7560,Z2487,Z2487⟩,Z3691⟩,⟨⟨Z800,(R (R Z5467 u50 50) u114 114),Z800,Z800⟩,⟨Z1831,Z6940,Z1831,Z1831⟩,⟨(R Z2848 u56 56),Z7811,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4467,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5791 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7148,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3256⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R Z6732 u68 68),Z1373,Z1373⟩,⟨(R u110 Z2326 110),Z7419,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3517⟩,⟨⟨(R Z674 u46 46),(R (R Z5158 u84 84) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z6844 u28 28) u68 68),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2626,(R Z7596 u28 28),Z2626,Z2626⟩,Z3738⟩,⟨⟨(R u65 Z845 65),(R (R Z5498 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1879 38),Z6979,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2877,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5639 u50 50) u114 114),Z940,Z940⟩,⟨(R u7 Z1981 7),Z7048,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z308 7),Z4587,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5837,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,Z7216,Z2212,Z2212⟩,Z3353⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5013,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6757 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2420,Z7494,Z2420,Z2420⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R Z5249 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z6880 u68 68),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7708,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),(R (R Z5687 u50 50) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),(R Z7085 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,Z6111,Z1222,Z1222⟩,⟨Z2256,Z7268,Z2256,Z2256⟩,Z3428⟩,⟨⟨(R u12 Z550 12),(R (R Z5043 u50 50) u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1577 u29 29),(R Z6790 u68 68),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2459,(R Z7530 u28 28),Z2459,Z2459⟩,Z3645⟩,⟨⟨Z758,Z5435,Z758,Z758⟩,⟨Z1814,Z6900,Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7760 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4431,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R (R Z5768 u50 50) u114 114),Z1092,Z1092⟩,⟨(R u57 Z2086 57),Z7124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z4686 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6713 u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u76 76),(R Z7356 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3458⟩,⟨⟨(R u93 Z631 93),(R Z5098 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1606,(R Z6814 u68 68),Z1606,Z1606⟩,⟨(R u110 Z2495 110),(R Z7568 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3708⟩,⟨⟨(R Z807 u76 76),(R Z5474 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1844 u52 52),(R Z6949 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 Z2852 120),Z7824,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4490 u50 50) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5798 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z2169 110),Z7155,(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4925,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z6737 u68 68),Z1381,Z1381⟩,⟨Z2336,(R Z7445 u28 28),Z2336,Z2336⟩,Z3531⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5165 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6851 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z7608,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R (R Z5592 u50 50) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u102 102),(R Z6994 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u120 (R u116 Z2923 116) 120),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5663 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),Z7062,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z316 7),(R Z4595 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5842 u50 50) u114 114),Z1182,Z1182⟩,⟨Z2244,Z7224,Z2244,Z2244⟩,Z3375⟩,⟨⟨(R u12 Z497 12),Z5017,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u93 Z1490 93),(R Z6766 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2430,Z7505,Z2430,Z2430⟩,Z3611⟩,⟨⟨(R u7 Z723 7),(R Z5277 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u114 114),Z6887,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2731,(R Z7741 u28 28),Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R (R Z5694 u50 50) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z333 71),Z4646,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z6195 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2260 12),Z7275,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3434⟩,⟨⟨(R u12 Z557 12),(R Z5058 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u93 Z1583 93),(R (R Z6796 u28 28) u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7539,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3653⟩,⟨⟨Z774,Z5442,Z774,Z774⟩,⟨Z1818,Z6911,Z1818,Z1818⟩,⟨(R Z2771 u125 125),Z7778,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4439,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5774 u50 50) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R Z7132 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3211⟩,⟨⟨(R Z386 u68 68),Z4702,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1361,(R Z6719 u68 68),Z1361,Z1361⟩,⟨(R Z2316 u46 46),Z7398,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3498⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6831 u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z7584,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨Z811,Z5481,Z811,Z811⟩,⟨(R u116 Z1850 116),Z6958,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 Z2856 120),Z7845,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z247,Z4506,Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z7182,Z2177,Z2177⟩,Z3318⟩,⟨⟨Z436,Z4958,Z436,Z436⟩,⟨Z1388,(R Z6741 u68 68),Z1388,Z1388⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7450 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3547⟩,⟨⟨Z683,(R Z5173 u84 84),Z683,Z683⟩,⟨(R u1 Z1675 1),(R Z6857 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2644 116),Z7627,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3760⟩,⟨⟨(R Z887 u50 50),(R (R Z5611 u50 50) u114 114),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1923,Z7019,Z1923,Z1923⟩,(R u57 Z2940 57),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5625,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u38 Z1937 38),Z7035,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u57 Z2946 57)⟩,⟨⟨Z294,Z4559,Z294,Z294⟩,⟨(R u7 Z1149 7),Z5821,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z7199,Z2196,Z2196⟩,Z3326⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4982 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1393,(R Z6747 u68 68),Z1393,Z1393⟩,⟨Z2401,Z7469,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u110 Z693 110),(R (R (R Z5181 u50 50) u84 84) u114 114),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1698 65),(R Z6864 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2649 116),Z7656,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z5670,Z971,Z971⟩,⟨(R u7 Z1997 7),Z7074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z321 71),(R Z4614 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1204 u56 56),(R (R Z5859 u50 50) u114 114),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u12 Z2249 12),(R Z7252 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3385⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5023 u50 50) u107 107) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6779 u68 68),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2448 u107 107),(R Z7522 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3616⟩,⟨⟨(R u71 Z740 71),Z5287,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,Z6892,Z1779,Z1779⟩,⟨Z2743,(R Z7748 u28 28),Z2743,Z2743⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4343,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R Z5754 u107 107),Z1072,Z1072⟩,⟨(R u120 Z2062 120),Z7096,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4659,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z6559 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2282,Z7303,Z2282,Z2282⟩,Z3446⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5069 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u93 Z1591 93),(R Z6802 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u110 Z2482 110),Z7549,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3675⟩,⟨⟨Z787,(R Z5464 u107 107),Z787,Z787⟩,⟨Z1825,Z6926,Z1825,Z1825⟩,⟨Z2836,Z7802,Z2836,Z2836⟩,Z3878⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4455,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1114,Z5784,Z1114,Z1114⟩,⟨Z2140,Z7145,Z2140,Z2140⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z4909 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1369,(R Z6726 u68 68),Z1369,Z1369⟩,⟨(R u110 Z2322 110),Z7410,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3506⟩,⟨⟨Z654,(R Z5152 u84 84),Z654,Z654⟩,⟨Z1649,(R (R Z6841 u28 28) u68 68),Z1649,Z1649⟩,⟨(R u121 Z2551 121),(R Z7592 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩,⟨⟨(R u1 Z827 1),(R (R Z5494 u50 50) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1861 116),Z6976,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2865,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4150 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z5633,Z926,Z926⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z7043 u28 28),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z298 u102 102),Z4582,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5827 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z7206,Z2207,Z2207⟩,Z3339⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4986,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6753 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2407,Z7483,Z2407,Z2407⟩,Z3572⟩,⟨⟨(R u7 Z710 7),(R (R Z5216 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z6874 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7693 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4231 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5678 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z7079,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z326 71),Z4623,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5959 u68 68),Z1210,Z1210⟩,⟨Z2253,Z7265,Z2253,Z2253⟩,Z3424⟩,⟨⟨(R Z545 u107 107),(R (R Z5036 u50 50) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1562,(R Z6786 u68 68),Z1562,Z1562⟩,⟨(R Z2452 u107 107),(R Z7526 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R (R Z5301 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z6896,Z1791,Z1791⟩,⟨Z2758,(R Z7753 u28 28),Z2758,Z2758⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨Z1082,Z5761,Z1082,Z1082⟩,⟨(R u120 Z2076 120),Z7103,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z344 7),Z4671,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6659,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7347,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3452⟩,⟨⟨Z621,(R (R Z5093 u84 84) u107 107),Z621,Z621⟩,⟨Z1597,(R Z6810 u68 68),Z1597,Z1597⟩,⟨Z2489,Z7561,Z2489,Z2489⟩,Z3694⟩,⟨⟨Z804,Z5469,Z804,Z804⟩,⟨Z1833,Z6942,Z1833,Z1833⟩,⟨(R Z2849 u56 56),Z7812,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5794 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7149,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3257⟩,⟨⟨(R u65 Z421 65),(R Z4916 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z6733 u68 68),Z1375,Z1375⟩,⟨(R u110 Z2330 110),Z7420,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3519⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),(R (R Z6845 u28 28) u68 68),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2629,Z7601,Z2629,Z2629⟩,Z3739⟩,⟨⟨(R u65 Z847 65),(R Z5589 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6981,Z1897,Z1897⟩,(R u120 (R u116 Z2910 116) 120),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R (R Z5641 u50 50) u114 114),Z942,Z942⟩,⟨(R u7 Z1984 7),Z7049,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z309 7),(R Z4590 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5838 u50 50) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,(R Z7217 u28 28),Z2213,Z2213⟩,Z3357⟩,⟨⟨(R Z491 u90 90),Z5014,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1484 93),(R Z6760 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2423,Z7496,Z2423,Z2423⟩,Z3606⟩,⟨⟨(R u7 Z719 7),(R (R Z5252 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6884,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z7714,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4323,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5689,Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z7086,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z330 71),Z4635,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),Z6115,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2257 12),Z7269,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3430⟩,⟨⟨(R u12 Z551 12),(R (R Z5045 u50 50) u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1578,(R Z6793 u68 68),Z1578,Z1578⟩,⟨Z2461,Z7534,Z2461,Z2461⟩,Z3647⟩,⟨⟨(R u12 Z765 12),(R (R Z5437 u50 50) u114 114),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1815 u107 107),Z6905,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7763 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,Z5770,Z1095,Z1095⟩,⟨(R u57 Z2089 57),(R Z7128 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z4687 u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R Z6716 u68 68),Z1341,Z1341⟩,⟨Z2295,(R Z7357 u28 28),Z2295,Z2295⟩,Z3469⟩,⟨⟨Z632,(R Z5120 u84 84),Z632,Z632⟩,⟨Z1614,(R Z6815 u68 68),Z1614,Z1614⟩,⟨Z2498,(R Z7578 u28 28),Z2498,Z2498⟩,Z3710⟩,⟨⟨Z808,(R (R (R Z5475 u50 50) u107 107) u114 114),Z808,Z808⟩,⟨Z1846,Z6952,Z1846,Z1846⟩,⟨(R u120 Z2853 120),Z7827,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4492 u50 50) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5800 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z7158,Z2171,Z2171⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4931 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z6738 u28 28) u68 68),Z1384,Z1384⟩,⟨Z2339,(R Z7446 u28 28),Z2339,Z2339⟩,Z3534⟩,⟨⟨Z679,(R (R (R Z5166 u50 50) u84 84) u114 114),Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z6852 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z7613,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3757⟩,⟨⟨(R u65 Z856 65),(R Z5608 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u102 102),(R Z6997 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4099 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4172 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5665,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z7064,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1183,Z5852,Z1183,Z1183⟩,⟨Z2245,Z7244,Z2245,Z2245⟩,Z3376⟩,⟨⟨(R u12 Z499 12),Z5019,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6768 u68 68),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2435,Z7508,Z2435,Z2435⟩,Z3612⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6888,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2735,(R Z7742 u28 28),Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4335 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R (R Z5696 u50 50) u114 114),Z1056,Z1056⟩,⟨(R u38 Z2032 38),Z7090,(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3071⟩,⟨⟨Z334,Z4647,Z334,Z334⟩,⟨Z1235,Z6219,Z1235,Z1235⟩,⟨(R u12 Z2261 12),Z7278,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3437⟩,⟨⟨(R u12 Z559 12),(R Z5061 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1586,(R Z6797 u68 68),Z1586,Z1586⟩,⟨(R (R Z2477 u46 46) u64 64),Z7541,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R u12 Z776 12),(R (R Z5448 u50 50) u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1819,Z6912,Z1819,Z1819⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7787,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3874⟩⟩,⟨⟨⟨Z153,Z4443,Z153,Z153⟩,⟨(R Z1102 u30 30),(R (R Z5775 u50 50) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),(R Z7133 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3231⟩,⟨⟨Z387,Z4706,Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z6720 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u46 46),Z7400,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3500⟩,⟨⟨(R u93 Z644 93),(R Z5134 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6832 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z7588 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3716⟩,⟨⟨(R u1 Z814 1),(R (R Z5482 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1852 116),(R Z6961 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u120 Z2858 120),Z3967⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4510,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1143 7),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2180 110),Z7188,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3319⟩,⟨⟨Z440,Z4959,Z440,Z440⟩,⟨Z1389,(R Z6742 u68 68),Z1389,Z1389⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7461,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3548⟩,⟨⟨(R u110 Z685 110),(R Z5176 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1689 65),(R Z6858 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2645 116),Z7639,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3762⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5612,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),Z7022,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z2941 57),Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30046 ok30046)
