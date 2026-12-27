import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8559955859918876213260) (lf 57349)) (node (lf 12013854883) (lf 131956428636171) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 1080958476085968940) (lf 7047028807) (lf 7047028807)) (node (lf 57731273269289) (lf 1117024657037197414) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13490004101) (lf 3219847) (lf 720660607472500762) (lf 13490004101)) (node (lf 33538124898317) (lf 981870486714007580) (lf 33538124898317) (lf 33538124898317)) (node (lf 184725470298184) (lf 123158187737146) (lf 184725470298184) (lf 184725470298184)) (node (lf 16040706222) (lf 1130531059885998102) (lf 16040706222) (lf 16040706222))) (node (node (lf 10537312403) (lf 819749693805658123) (lf 909818389160575014) (lf 10537312403)) (node (lf 3691405347) (lf 900819985864507432) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509781) (lf 9150539929242110165056) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531562716496056) (lf 127555697811560) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8043492070650799079562) (lf 954868683179196480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483375) (lf 7084369473998944649260) (lf 483375) (lf 483375)) (node (lf 8265145767599913156766) (lf 981901274113589332) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277079) (lf 7231844327605877866504) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335429) (lf 3408215) (lf 7969759128750899150860) (lf 1335429)) (node (lf 1368103) (lf 136347495743499) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 7896071254737473241142) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355549880548) (lf 1130488177992351752) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10537279629) (lf 100064618266635) (lf 972878684917268506) (lf 10537279629)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 981901273039798330) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731804336) (lf 1130494776672829472) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1252047976952643590) (lf 864791193073483830) (lf 1044936280431722544) (lf 1252047976952643590)) (node (lf 12349374612) (lf 136347495383080) (lf 12349374612) (lf 12349374612)) (node (lf 15101272265) (lf 1080987068757049408) (lf 15101272265) (lf 15101272265)) (node (lf 974943) (lf 1044957167193227358) (lf 974943) (lf 974943))) (node (node (lf 88521223397525) (lf 1116998269764829248) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1026915279751823404) (lf 1597507) (lf 1597507)) (node (lf 1153045214430691488) (lf 1117009263874359380) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195173) (lf 7969741112153366380552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 999900282278887444) (lf 2483101701)) (node (lf 57727112241189) (lf 963856087935942684) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504387) (lf 7896161326730020814902) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 666609718516678668) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 123155772399644) (lf 1044936279357980704) (lf 1302663)) (node (lf 11879702699) (lf 8855392004271011168284) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 1117012562409111610) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 14563942551) (lf 100064887095350) (lf 999906881764573252) (lf 14563942551)) (node (lf 1107986675685179542) (lf 109958276907048) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287405265141786) (lf 954873079279550536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 8559919828922833928200) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 963886874261880843) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 8412616112101741101100) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 1080981565830152278) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375405) (lf 1044936277747367944) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 792716002487304214) (lf 13221666949)) (node (lf 58827831861283) (lf 819740897981153308) (lf 58827831861283) (lf 58827831861283)) (node (lf 647243) (lf 9150566945342316298294) (lf 647243) (lf 647243)) (node (lf 62129856929871) (lf 1130494775867523092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812111379) (lf 109960491499560) (lf 828755801064947750) (lf 1812111379)) (node (lf 11216124826914795126824) (lf 123155772162076) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215151174) (lf 7822320312737077985344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 1130511270018580522) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878685320429716) (lf 15033524282) (lf 1044942872669372484) (lf 972878685320429716)) (node (lf 3959840795) (lf 119853613269032) (lf 3959840795) (lf 3959840795)) (node (lf 14832853149) (lf 9150611991234194735176) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 6124994647185017716744) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454621) (lf 117657073172566) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543813) (lf 8855401020266358947884) (lf 15369543813) (lf 15369543813)) (node (lf 65428391780391) (lf 125359358787684) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 8781623031379431981064) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548869) (lf 3293515) (lf 6272586616372495335436) (lf 548869)) (node (lf 55528357437477) (lf 125351171489803) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286981) (lf 900819985864540214) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 137999447662624) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 221195) (lf 3441021) (lf 747682205236772890) (lf 221195)) (node (lf 90671650296583557193433100) (lf 85769020981276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728595) (lf 1080969471201902650) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 1130494776270176282) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108525670547) (lf 864785695515344940) (lf 8560262118987189125158) (lf 117108525670547)) (node (lf 1499315) (lf 100062403674152) (lf 1499315) (lf 1499315)) (node (lf 136904298930391) (lf 963875880219361344) (lf 136904298930391) (lf 136904298930391)) (node (lf 893021) (lf 138001863196740) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 123158188318784) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 8043600165833586163756) (lf 4362477601) (lf 4362477601)) (node (lf 1004422578034032798) (lf 123159530225748) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195163) (lf 8191075019440519381000) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3277145) (lf 1044936278015803404) (lf 1335431)) (node (lf 56628540153895) (lf 136347495776263) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044953874296242312) (lf 864791190858891318) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1117024664621449416) (lf 1130496974085505032) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11610988677) (lf 131950455947275) (lf 7453367395972985421850) (lf 11610988677)) (node (lf 1062946280693858444) (lf 1008916278163341340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 1117009263874179130) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 137999447277600) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 954863185889493046) (lf 8191237171017337569328) (lf 14429642899)) (node (lf 30239992635415) (lf 981890277923356712) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 8855464081656258527296) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 5460866824533992112136) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 963880280480464968) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1116987273641410604) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 981902373625217110) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 765686708141637640) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 909808493555925012) (lf 4630618117)) (node (lf 26940786647049) (lf 6715389547731715719196) (lf 26940786647049) (lf 26940786647049)) (node (lf 13624713357) (lf 954863183406465078) (lf 13624713357) (lf 13624713357)) (node (lf 7584194661) (lf 1130491476795719692) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695903) (lf 85771235967004) (lf 8781623044573571514400) (lf 1695903)) (node (lf 16040452267) (lf 8412679153700431380508) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 131956428636218) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991349) (lf 1130500274633703462) (lf 991349) (lf 991349))) (node (node (lf 10805747849) (lf 1116992771199516683) (lf 127555697705030) (lf 10805747849)) (node (lf 16711622839) (lf 981901273039798312) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 963880278534307912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 6051198663690790535176) (lf 3482023) (lf 3482023))) (node (node (lf 19327623196) (lf 116555078336519) (lf 19327623196) (lf 19327623196)) (node (lf 117111478853827) (lf 9150485875051465343020) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132901) (lf 123159932878938) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522861) (lf 8560172030501967134728) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3391859) (lf 972878684648833046) (lf 188423)) (node (lf 90068884532267569981440010) (lf 7896026204447548293148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1080987068085960758) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 1130514567077117972) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 15033524264) (lf 792724798580326438) (lf 10134659219)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 132504104607919) (lf 132504104607919)) (node (lf 999917878962176150) (lf 8412616123096857378880) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577650871) (lf 1130525563669954602) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 6845579275) (lf 999917870841004102) (lf 1269787)) (node (lf 4094124077) (lf 125359358771240) (lf 4094124077) (lf 4094124077)) (node (lf 1810645) (lf 1080973869248757832) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 675614715594063880) (lf 3211535) (lf 3211535))) (node (node (lf 8265006124671624773776) (lf 1026940568519524359) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 981879283881033772) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 15033253990) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 5682263784414951669772) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 720652910891106316) (lf 548875)) (node (lf 11611185315) (lf 1080989262411497483) (lf 11611185315) (lf 11611185315)) (node (lf 7047159881) (lf 123157516599350) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 138001863581764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269899) (lf 3359103) (lf 8191120065332397817882) (lf 1269899)) (node (lf 90673421238057828838834188) (lf 7822284264148849655836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 981894675969933370) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 138001058578458) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220741) (lf 94564845453323) (lf 999900283755282474) (lf 1220741)) (node (lf 12282388627) (lf 109955995090984) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 8412697187890150195264) (lf 16711885015) (lf 16711885015)) (node (lf 2105595) (lf 138003205521478) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 1026926277485690944) (lf 33537051025429) (lf 33537051025429)) (node (lf 141300197695665) (lf 819749697295401004) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179297) (lf 1026937270118940756) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 738665110377365512) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3440987) (lf 7453178241490100633620) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1117024657037197323) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 7822320307239519846454) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 74774642999304) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187979) (lf 85765799510027) (lf 1071941381092065306) (lf 1187979)) (node (lf 401455) (lf 8855337961075482624028) (lf 401455) (lf 401455)) (node (lf 48933972254741) (lf 117654589980730) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 1130531060557086752) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118209782145171) (lf 981884783653765174) (lf 1071953475719970864) (lf 118209782145171)) (node (lf 101717107957927) (lf 105560230330408) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 1116998268758048832) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248821441) (lf 6051162634893771505672) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084556) (lf 109958008471563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 8043645201829859950636) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 123159664476246) (lf 15369789603) (lf 15369789603)) (node (lf 3408169) (lf 7453277314084833198088) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 828747003898052630) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 7822194192156302082076) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15906414733) (lf 1008923976489680950) (lf 15906414733) (lf 15906414733)) (node (lf 1974509) (lf 1130500272888872972) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 100059182333963) (lf 8560054952304818077732) (lf 10805715085)) (node (lf 35737416622121) (lf 1008926173768138780) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775720983) (lf 1080989262411497530) (lf 52232775720983) (lf 52232775720983)) (node (lf 991351) (lf 137999849930790) (lf 991351) (lf 991351))) (node (node (lf 14563844233) (lf 109960223064122) (lf 1044946176573243466) (lf 14563844233)) (node (lf 1581241) (lf 1080980466318344232) (lf 1581241) (lf 1581241)) (node (lf 9224371956382669815962) (lf 981894677043822664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 666607516339306504) (lf 3211529) (lf 3211529))) (node (node (lf 10805829789) (lf 116557561544788) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182403) (lf 8412670155297269645356) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 1026940568653824090) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309873) (lf 999873890375745544) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8560172038198548529174) (lf 1237127)) (node (lf 95668988559498) (lf 819740900933943324) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 1080963973644075062) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 1130491477466808342) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013756563) (lf 9328967720) (lf 882806693175001126) (lf 12013756563)) (node (lf 864788446912544912) (lf 864785690750451752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 9150485886046581620800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583272) (lf 138001058758704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738707987) (lf 9329000506) (lf 1071978764487606342) (lf 50031738707987)) (node (lf 4094009373) (lf 136354475212840) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 1008923978502946900) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 5903651732698609958920) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 119856096428122) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 123156845903916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1117024664016584816) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 6272559594774731063308) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 747674508655378444) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 7114375179) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527523827993837576) (lf 1080963973643714614) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 1130480481410842632) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 24740957888517) (lf 3473791) (lf 792718201510559770) (lf 24740957888517)) (node (lf 130304007577771) (lf 8412580074508629049372) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 109958276907066) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 1130525562596212762) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295474325) (lf 1116987273641295883) (lf 101166881488944) (lf 14295474325)) (node (lf 12349489316) (lf 125351036928040) (lf 12349489316) (lf 12349489316)) (node (lf 136903762026697) (lf 9150566950839874437184) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105565) (lf 1130525565817438282) (lf 2105565) (lf 2105565))) (node (node (lf 33537319477261) (lf 105560230330379) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750441873584) (lf 900814488306401324) (lf 140750441873584) (lf 140750441873584)) (node (lf 1013431976714764448) (lf 116555346919508) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244321) (lf 828753600028393480) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 828753600833699860) (lf 7158066364012550996100)) (node (lf 100067236438150) (lf 85765799608348) (lf 100067236438150) (lf 100067236438150)) (node (lf 12175328519692063694858) (lf 8412616117599299239990) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13355938164705535475754) (lf 1130522262853320712) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695889) (lf 900805696441352220) (lf 747685503771656224) (lf 1695889)) (node (lf 7449468971) (lf 1008922875233206300) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 1026940568519524410) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 1130500274499485732) (lf 2023603) (lf 2023603))) (node (node (lf 12416376981) (lf 1026920777309929483) (lf 8781695110963702595632) (lf 12416376981)) (node (lf 828762948696850582) (lf 963880277192015912) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765570287955625001034) (lf 8043735289215570313288) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227907) (lf 828739306377019400) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 1080973871060746312) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692867) (lf 864785693569187884) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304280612) (lf 1026938369899003990) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 101164197134344) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 828753600967917590) (lf 10000375941)) (node (lf 1400875) (lf 774704904660156444) (lf 1400875) (lf 1400875)) (node (lf 129757137682572) (lf 8412697182392592056374) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941677) (lf 1130534357749841932) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 105557411561479) (lf 101166076182564) (lf 11879587985)) (node (lf 62125695672361) (lf 8855419025868775440412) (lf 62125695672361) (lf 62125695672361)) (node (lf 65427317907527) (lf 136347495743546) (lf 65427317907527) (lf 65427317907527)) (node (lf 974951) (lf 1071947978631921702) (lf 974951) (lf 974951))) (node (node (lf 14564139169) (lf 119856096297018) (lf 1044957171689521246) (lf 14564139169)) (node (lf 4094124083) (lf 1026938369496236072) (lf 4094124083) (lf 4094124083)) (node (lf 6241820701) (lf 1080987069293920328) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 8559955857719852957704) (lf 3326217) (lf 3326217))) (node (node (lf 15100813471) (lf 123159664312331) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 1008923975818592300) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 1080983764853375066) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 8191264170624869285896) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989884648439812) (lf 3473785) (lf 8560262110191096102934) (lf 1188989884648439812)) (node (lf 26941055131661) (lf 864776894657544220) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 900825483422728250) (lf 16040845519) (lf 16040845519)) (node (lf 16108085422) (lf 1130500273559961622) (lf 16108085422) (lf 16108085422))) (node (node (lf 46731190509573) (lf 131950724382760) (lf 999900283486847014) (lf 46731190509573)) (node (lf 1080969475564880016) (lf 94564845453352) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882121) (lf 8412670166292385923136) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 1130525564072607792) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10404369013426299748362) (lf 136348770959418) (lf 8781695132953935151192) (lf 10404369013426299748362)) (node (lf 4362526767) (lf 131948912361512) (lf 4362526767) (lf 4362526767)) (node (lf 123710025162911) (lf 8855401042256591503444) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277077) (lf 7453178234893030866952) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 15033491558) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 8855464070661142249516) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 1117018059967381604) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211591) (lf 666609715362562060) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3490121) (lf 8781316788803793485836) (lf 90117)) (node (lf 15235113123) (lf 136354475335800) (lf 15235113123) (lf 15235113123)) (node (lf 4899528713) (lf 1116987273641803820) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642341) (lf 1117024657037197418) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900799099506311300) (lf 3375485) (lf 8781370839695903424538) (lf 900799099506311300)) (node (lf 33538393350181) (lf 123155771768860) (lf 33538393350181) (lf 33538393350181)) (node (lf 22549495886) (lf 1026926274868150330) (lf 22549495886) (lf 22549495886)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 1220755) (lf 819749699509993516) (lf 972868784883286054) (lf 1220755)) (node (lf 3691405331) (lf 954863182198259752) (lf 3691405331) (lf 3691405331)) (node (lf 119311441764553) (lf 8043744292016778559552) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058409375531192) (lf 138004280049768) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 981871590655615114) (lf 954868683447631936) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1432179869768663086) (lf 7379517379178834346028) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 1008928926708973726) (lf 8855419056655101018196) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293463) (lf 720650711867850760) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3490135) (lf 8560054939110678544396) (lf 1597573)) (node (lf 56627600613411) (lf 136348770959462) (lf 56627600613411) (lf 56627600613411)) (node (lf 127557845983428) (lf 8043645207327418089526) (lf 127557845983428) (lf 127557845983428)) (node (lf 131957033566408) (lf 1130491476527284232) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11611021453) (lf 105562176487435) (lf 1044936278955327514) (lf 11611021453)) (node (lf 1062946280693907620) (lf 7822320292945868685340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 123159530078266) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011597586608) (lf 1130496975696117792) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1252047979033059334) (lf 864791188308672523) (lf 1071957878195994672) (lf 1252047979033059334)) (node (lf 1499191) (lf 900825483422728232) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1117015865776078912) (lf 16711950553) (lf 16711950553)) (node (lf 909407) (lf 1130531064717836382) (lf 909407) (lf 909407))) (node (node (lf 88521223397517) (lf 1116998268757737483) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 94564845568044) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 9150666041026793046100) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 8191102041038283653128) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 1044936278552674324) (lf 4630585349)) (node (lf 26940786663433) (lf 981870486713860124) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 8043735279319965663286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 1130484879725854732) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433735) (lf 1026906486276390940) (lf 882793492593016864) (lf 1433735)) (node (lf 11879702695) (lf 9150539909450900865052) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217476) (lf 125359358771258) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859763) (lf 1130531060825522212) (lf 1859763) (lf 1859763))) (node (node (lf 12416376969) (lf 100064887128118) (lf 1044942878038360132) (lf 12416376969)) (node (lf 1107986125593821334) (lf 1080973869248479272) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610379350171) (lf 8855392028460266979400) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 8781280757807751200776) (lf 3326211) (lf 3326211))) (node (node (lf 999887088878043286) (lf 123159530496084) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11953868501719538221060) (lf 900814490319781932) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108474425509) (lf 1117010363385987158) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391789) (lf 1071957875511640072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 8781442895090918227990) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 7084369465202851627036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647239) (lf 1026943872557416502) (lf 647239) (lf 647239)) (node (lf 62129856929839) (lf 1130496974890811412) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 117656804573224) (lf 765703200816054310) (lf 1812127763)) (node (lf 11216124835161333678124) (lf 1080987066341130268) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511405016791359471638) (lf 7896107289032050409536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 138000118366250) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684649324680) (lf 125351036928011) (lf 8560262135479863541828) (lf 972878684649324680)) (node (lf 3959775259) (lf 119853881704488) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 109958277152840) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 6493929528659879837704) (lf 3293453) (lf 3293453))) (node (node (lf 12953329809) (lf 1117010364392734806) (lf 12953329809) (lf 12953329809)) (node (lf 125908377182341) (lf 9150548925446248644652) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 125359358820452) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8560289124092278980616) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 828747003226963980) (lf 155655)) (node (lf 10773096719422698307588) (lf 125353654534244) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047028805) (lf 954863182198292534) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 137999716098084) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 352267) (lf 3473789) (lf 828755800259641370) (lf 352267)) (node (lf 90673421238059478307651620) (lf 1080949679992553500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 765696606900404250) (lf 7584161841) (lf 7584161841))) (node (node (lf 14295408787) (lf 864785695783780396) (lf 8781623047872106397734) (lf 14295408787)) (node (lf 1466531) (lf 1080963973643681832) (lf 1466531) (lf 1466531)) (node (lf 15101272279) (lf 963875880487796800) (lf 15101272279) (lf 15101272279)) (node (lf 892989) (lf 1130525565414785092) (lf 892989) (lf 892989))) (node (node (lf 18143888236565) (lf 123158187737099) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221944865) (lf 1008906383632285740) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025212121) (lf 123159530258516) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244315) (lf 8560009900915381501960) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3342681) (lf 1071957875780075532) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 136347495776267) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127557845983368) (lf 864791191127326774) (lf 127557845983368) (lf 127557845983368)) (node (lf 61030211084363) (lf 1130500272620437512) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 11611119757) (lf 136348502523915) (lf 909811792090808346) (lf 11611119757)) (node (lf 1433647) (lf 8412616103305648078876) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 981902372551442490) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 1130514567882424352) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 963870384875814966) (lf 972874282441424944) (lf 12282224791)) (node (lf 3691307031) (lf 123158187737128) (lf 3691307031) (lf 3691307031)) (node (lf 52233044189259) (lf 9150611986836148224064) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018049) (lf 5534653800828964536328) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682637) (lf 981894679258415176) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 7379562415175108132908) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 8855419057754612645974) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 828759097586614280) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 972858889278636052) (lf 2483200005)) (node (lf 57727649128485) (lf 774704901707366428) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832722061) (lf 8855392018564662329398) (lf 14832722061) (lf 14832722061)) (node (lf 7584194605) (lf 1130493675819008012) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 6272640672762163413028) (lf 1695919)) (node (lf 16040452263) (lf 963856089278496796) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573102740) (lf 136354475212858) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958565) (lf 101166210785318) (lf 958565) (lf 958565))) (node (node (lf 12416458901) (lf 1116992772475125814) (lf 130854232637510) (lf 12416458901)) (node (lf 12953526455) (lf 123159530078248) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 8855401035659521736776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 6124985639985762959368) (lf 3514795) (lf 3514795))) (node (node (lf 158333969637404) (lf 116555078336523) (lf 158333969637404) (lf 158333969637404)) (node (lf 125907571876035) (lf 7896161321232462676012) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 123159932911706) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178801) (lf 8781532959386884407304) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3473779) (lf 999900282413105174) (lf 319495)) (node (lf 783720904639398026) (lf 8043600157037493141532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1117015865104990262) (lf 6375989323) (lf 6375989323)) (node (lf 7584210991) (lf 1130525562193559572) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 125351036780555) (lf 7453277330577507614758) (lf 10403094675)) (node (lf 132504104607917) (lf 1116978477548781596) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 900825485436059712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136356019486902) (lf 1130531061228175402) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 32437539397651) (lf 9328967738) (lf 1044953867785797702) (lf 32437539397651)) (node (lf 4094124061) (lf 15033221160) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 1117002666804592712) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 7453160220494521352200) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8855419034664868462636) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 131956428636262) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 8560027917512914272268) (lf 286739)) (node (lf 125905692565667) (lf 1080989264223535204) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286921) (lf 1026920777309962294) (lf 5973286921) (lf 5973286921)) (node (lf 62129453998121) (lf 16845283398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1400971) (lf 3383707) (lf 8560054946807259938842) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 7896071240443822080028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839151171) (lf 123158724673594) (lf 5839151171) (lf 5839151171)) (node (lf 141303419363505) (lf 1130511268944838682) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408773) (lf 94567328956460) (lf 1044936280029069354) (lf 14295408773)) (node (lf 12416606373) (lf 116553870164008) (lf 12416606373) (lf 12416606373)) (node (lf 123709622493385) (lf 981890278728876096) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056429) (lf 138003608223814) (lf 2056429) (lf 2056429))) (node (node (lf 18143888187405) (lf 105562176798784) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 8855256905078282829868) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 1026937270387376212) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490077) (lf 7969732104954111623176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3473755) (lf 8781343814799604269076) (lf 1335443)) (node (lf 819750800901554310) (lf 1117024658312331376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 7896107283534492270646) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 137997836664840) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 85771235573788) (lf 7969903251635556663322) (lf 1187975)) (node (lf 7449485359) (lf 9150485866255372320796) (lf 7449485359) (lf 7449485359)) (node (lf 51132995510293) (lf 1080981565829988410) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 1130534359092019232) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551422750854) (lf 123157517230134) (lf 8191327243009885143088) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1080969471201902632) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 1080969471202246720) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 6124949611188743929864) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 109960491745352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 1008911881190506540) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1080987070233444438) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 7969786148149640167432) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 828750302432985110) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 8043555121041219354652) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 129757137682628) (lf 8855401025763917086774) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177901) (lf 137998105100300) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 100064886702120) (lf 828759099465662500) (lf 11879456909)) (node (lf 62125695688745) (lf 8412697168098940895260) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 1117018059967332410) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1130514568285077542) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139157) (lf 109960491499578) (lf 999917876880851032) (lf 14564139157)) (node (lf 16711688377) (lf 1117009263874179112) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1026943873765376072) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7453151213295266594824) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 1117009263874179083) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295834821) (lf 954857686116761644) (lf 14295834821) (lf 14295834821)) (node (lf 1062975421309026468) (lf 1026940568922259546) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 1044909887320539144) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3408249) (lf 972859988790263830) (lf 1368199)) (node (lf 1417261) (lf 819740901202378780) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1116992771199909942) (lf 7449862223) (lf 7449862223)) (node (lf 7449960527) (lf 1130493676490096662) (lf 7449960527) (lf 7449960527))) (node (node (lf 7748434236364146507923) (lf 7113867275) (lf 101166210400294) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 900814488306286632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777753) (lf 7896161332227578953792) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 138000521019440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10404224881745549475850) (lf 131948912001035) (lf 1071984262045827142) (lf 10404224881745549475850)) (node (lf 4362559543) (lf 125351171489832) (lf 4362559543) (lf 4362559543)) (node (lf 1576312102422495310) (lf 8412679184486756958292) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178773) (lf 6125012661583527231496) (lf 3178773) (lf 3178773))) (node (node (lf 6644097059) (lf 1080983766665396314) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 1080987067414872108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1080989262411513956) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260741) (lf 6493920523659648335884) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 828755799320117260) (lf 1106053)) (node (lf 125905692565637) (lf 9329000550) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 1116992771199549494) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 1130484879457419272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887652997285959254020) (lf 85770966892555) (lf 7969786158045244817434) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 864776897207730204) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1080973869248479290) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107210014896) (lf 1130531060154433562) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295408773) (lf 1116987274916986924) (lf 909828291610361904) (lf 14295408773)) (node (lf 12349489300) (lf 6845579304) (lf 12349489300) (lf 12349489300)) (node (lf 14564368585) (lf 1026943873228505152) (lf 14564368585) (lf 14564368585)) (node (lf 1941725) (lf 1130531063375659082) (lf 1941725) (lf 1941725))) (node (node (lf 51129505521677) (lf 1080969472745799744) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750441873568) (lf 954857684640153644) (lf 140750441873568) (lf 140750441873568)) (node (lf 9445746397716005191840) (lf 1080980466318491732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 7231871349203642138632) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3514795) (lf 747678906701889556) (lf 1089541)) (node (lf 819750800901554310) (lf 864776894657396764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 900819988146356278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535279146) (lf 1130525561388253192) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1302667) (lf 954848891969896476) (lf 792721500045443104) (lf 1302667)) (node (lf 385063) (lf 8412670146501176623132) (lf 385063) (lf 385063)) (node (lf 102762974726246480931749908) (lf 119853613269050) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 138001058660388) (lf 2056419) (lf 2056419))) (node (node (lf 14563860629) (lf 1026920779927552054) (lf 107764488126532) (lf 14563860629)) (node (lf 1107986675685277862) (lf 123158724673576) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625000986) (lf 1008922878185996360) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3252619) (lf 630578719320277000) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 1117002667811340360) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 8855301941074556616748) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598382910851810972958756) (lf 8855464093750886432854) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244331) (lf 909828288926007304) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 747680006213517334) (lf 11074117765)) (node (lf 58827026571307) (lf 774704904928591900) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970471896088716) (lf 981884781170737206) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 1130485979774369812) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 105562176487464) (lf 1044936279626416164) (lf 792721505079361672)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 131948912394298) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 1130534359494672422) (lf 974935) (lf 974935))) (node (node (lf 14564139145) (lf 15032860679) (lf 1071978769453793374) (lf 14564139145)) (node (lf 4094124075) (lf 117654589980712) (lf 4094124075) (lf 4094124075)) (node (lf 15101305051) (lf 1117015866312949832) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8781316786604770230280) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 123159664746582) (lf 10805813393) (lf 10805813393)) (node (lf 125907571875973) (lf 8412679162496524402732) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 1080983764853407834) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162431) (lf 8560199052099731406856) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 8781623039076013375510) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 900805692213379100) (lf 59926672416811) (lf 59926672416811)) (node (lf 130856783569098) (lf 954868679756480570) (lf 130856783569098) (lf 130856783569098)) (node (lf 131957436039342) (lf 137998776188950) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1243008891726479364) (lf 136348502523944) (lf 1044936279760633894) (lf 1243008891726479364)) (node (lf 1080969475564863632) (lf 1116987273641295912) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865737) (lf 954868680964603968) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186392) (lf 1130534360165761072) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407194837147) (lf 900825487650652224) (lf 120407194837147) (lf 120407194837147)) (node (lf 532535) (lf 136347495743528) (lf 532535) (lf 532535)) (node (lf 122610245099727) (lf 1008926177526235220) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 6051252706886319079432) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 15033221131) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 94565114363948) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243881) (lf 9150666049822886068324) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 828744804203675660) (lf 155653)) (node (lf 8338730055520019054755) (lf 136354475212811) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 9150666019036560490540) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 137997837049864) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3391869) (lf 6272640667264605274138) (lf 1138699)) (node (lf 26941055082509) (lf 1026906483658801180) (lf 26941055082509) (lf 26941055082509)) (node (lf 184725470298184) (lf 105559961894970) (lf 184725470298184) (lf 184725470298184)) (node (lf 7584211049) (lf 1130491477735243802) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295408787) (lf 94561892663307) (lf 1044926379994955814) (lf 14295408787)) (node (lf 3959840803) (lf 981884780365135912) (lf 3959840803) (lf 3959840803)) (node (lf 14564384981) (lf 1008923977160769600) (lf 14564384981) (lf 14564384981)) (node (lf 2056411) (lf 130854232694894) (lf 2056411) (lf 2056411))) (node (node (lf 981870491076804746) (lf 963875882433953856) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 9150566961834990714964) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 7453205256490795139080) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3178841) (lf 828759097855049740) (lf 1138823)) (node (lf 30239724216359) (lf 131948912394251) (lf 30239724216359) (lf 30239724216359)) (node (lf 118760746287240) (lf 1008911881861595190) (lf 118760746287240) (lf 118760746287240)) (node (lf 136355080077512) (lf 1130493675550572552) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293049477) (lf 117656804573195) (lf 1071957876719599642) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 7896107269240841109532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1026937269984591930) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 1130500274231050272) (lf 958515) (lf 958515))) (node (node (lf 10256777044238822162438) (lf 864791193341919286) (lf 882802288686039088) (lf 10256777044238822162438)) (node (lf 3691405351) (lf 954868679756480552) (lf 3691405351) (lf 3691405351)) (node (lf 16711885001) (lf 1026926275002662976) (lf 16711885001) (lf 16711885001)) (node (lf 210014640652382) (lf 1130534363252768862) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86322065875085) (lf 1116998270033264704) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 94565114003500) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1008926177660452950) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 8560036922513145774088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1071957876316946452) (lf 1409392645)) (node (lf 57727649128487) (lf 123155771621404) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832722117) (lf 1008922876978036790) (lf 14832722117) (lf 14832722117)) (node (lf 7315742821) (lf 1130485979237498892) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 85768752300043) (lf 1044923081460072480) (lf 1695879)) (node (lf 16040468655) (lf 8043744272225569259548) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217428) (lf 15033221178) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 14563860617) (lf 1080963973643681803) (lf 118759604551750) (lf 14563860617)) (node (lf 12953526455) (lf 1117002666804314152) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 1008923977697640520) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 123159530528852) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 900814490588217388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 125909316706469) (lf 9150666042126304673878) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440941) (lf 882780298453483528) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3482023) (lf 882806692101259286) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 123157516959798) (lf 778319) (lf 778319)) (node (lf 7584211047) (lf 1130500273425743892) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 119856096297000) (lf 8781415882289246978086) (lf 3422773267)) (node (lf 11216124835161333678120) (lf 1117015863360159772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122610110881943) (lf 8043681241621995257920) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 1130514568553513002) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320429704) (lf 125353654517818) (lf 999910174259494982) (lf 972878685320429704)) (node (lf 11584825526706189451290) (lf 1080983764853276712) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843421) (lf 1080973869248725064) (lf 1843421) (lf 1843421)) (node (lf 3326221) (lf 828744803935240200) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 123159933149274) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 1008926174841880620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 1080989269927788644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 8781695088973470040072) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 693631313126834188) (lf 155659)) (node (lf 88255274378863047984037892) (lf 125351439925259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899512329) (lf 963870381587251254) (lf 4899512329) (lf 4899512329)) (node (lf 57731139051561) (lf 138000118751274) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 614411) (lf 3506557) (lf 765696603746287642) (lf 614411)) (node (lf 90673421184014633310388236) (lf 1116978477548388380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107603027) (lf 954873077803057210) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 1130496975293464602) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1286293) (lf 900814492534374444) (lf 828759099868315690) (lf 1286293)) (node (lf 1466515) (lf 1116992771199516712) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 8855401031261475225664) (lf 136903762043081) (lf 136903762043081)) (node (lf 761917) (lf 1130534361507938372) (lf 761917) (lf 761917))) (node (node (lf 18143888236557) (lf 1026926277217255488) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187618913386528) (lf 8412535047308448284716) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025212065) (lf 1080987070099226708) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277083) (lf 8781370829800298774536) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3359067) (lf 972854491232124940) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 136348770959466) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296242312) (lf 8855301946572114755638) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61030211084331) (lf 138001058430984) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 972862187813519386) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 900805694226759708) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 123159664312378) (lf 51132995625029) (lf 51132995625029)) (node (lf 811059) (lf 1130522264463933472) (lf 811059) (lf 811059))) (node (node (lf 14429708439) (lf 963870385144250422) (lf 999895880608301104) (lf 14429708439)) (node (lf 7986405415) (lf 1026926274868150312) (lf 7986405415) (lf 7986405415)) (node (lf 52233044189211) (lf 105560230641728) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248952545) (lf 5682227753418909384712) (lf 17248952545) (lf 17248952545))) (node (node (lf 720662262378037388) (lf 123158725189704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 7822284272944942678060) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 1026943874704900182) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 7231916385199915925512) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 1044916484390305812) (lf 4630683653)) (node (lf 57727112224777) (lf 7084324429206577840156) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906463885) (lf 9150539923744552026166) (lf 15906463885) (lf 15906463885)) (node (lf 7315693613) (lf 1130494775330652172) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 1116978477548142603) (lf 828753601907441700) (lf 7600842271574581133446)) (node (lf 1071953480082866342) (lf 8855401011470265925660) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761367) (lf 125351171489850) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 138001058676774) (lf 958549) (lf 958549))) (node (node (lf 14563942549) (lf 105557411708939) (lf 972888582535184458) (lf 14563942549)) (node (lf 136902151184567) (lf 116555078336552) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1008926176720928840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 828743704423596040) (lf 3383707) (lf 3383707))) (node (node (lf 19327877153) (lf 116555346771975) (lf 19327877153) (lf 19327877153)) (node (lf 14295802051) (lf 8043735273822407524396) (lf 14295802051) (lf 14295802051)) (node (lf 1062977070778040516) (lf 1080987070501879898) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244337) (lf 909801896486158344) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3506547) (lf 1044936278686892054) (lf 581639)) (node (lf 95669055742090) (lf 1008906382558543900) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1026920777712959542) (lf 7449731147) (lf 7449731147)) (node (lf 7449960551) (lf 1130534358286712852) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161191059) (lf 125353654517800) (lf 8560081975002093977638) (lf 14161191059)) (node (lf 132503030833297) (lf 9150666010240467468316) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068054) (lf 900825485704495168) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2039929) (lf 1130534359763107882) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 7114014727) (lf 1071975465952673862) (lf 50029725442067)) (node (lf 4362575917) (lf 15033253928) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 9150666034429723279432) (lf 1810589) (lf 1810589)) (node (lf 3260687) (lf 7969669054559328321544) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9150566939844758159404) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 131956428636266) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 6051198665889813790732) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 6272640659568023879692) (lf 548883)) (node (lf 15369281699) (lf 1117018059967332363) (lf 15369281699) (lf 15369281699)) (node (lf 7047028745) (lf 100062403706934) (lf 7047028745) (lf 7047028745)) (node (lf 66527500509225) (lf 138002266234954) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1663115) (lf 3408255) (lf 8781415875692177211418) (lf 1663115)) (node (lf 97318390292645) (lf 8043645193033766928412) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 1026930672914726970) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856689) (lf 137999044624410) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1745045) (lf 94565113888779) (lf 1071957877793341482) (lf 1745045)) (node (lf 12013838485) (lf 119852807700520) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930389) (lf 981890278997311552) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 138004682096710) (lf 2056413) (lf 2056413))) (node (node (lf 33537319477269) (lf 105559961894923) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 9150404810258172526636) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890961569) (lf 8855464092651374805076) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 6272640657369000624136) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3490139) (lf 738671707447132180) (lf 1597587)) (node (lf 95668720124038) (lf 774704900767809564) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175256455500754599946) (lf 8043681236124437119030) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 58830516477995) (lf 909801899371872264) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 864776894657298439) (lf 8191327230915257237530) (lf 1302673)) (node (lf 3154468903) (lf 7896161312436369653788) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 1117010363385823290) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 1130494776941264932) (lf 2023651) (lf 2023651))) (node (node (lf 10805764245) (lf 123157516566539) (lf 8560262124484747264048) (lf 10805764245)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1116998268758081600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 6272523563778688778248) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489035404) (lf 109960223342664) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1017928978064244931) (lf 8412580083304722071596) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731139018789) (lf 1117015867252473942) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457321) (lf 8781442887394336833544) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 720658408449245206) (lf 11074084997)) (node (lf 10920940892388331929608) (lf 1008900885000323100) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 120959836651660) (lf 9150548930943806783542) (lf 120959836651660) (lf 120959836651660)) (node (lf 1941733) (lf 1130514566540247052) (lf 1941733) (lf 1941733))) (node (node (lf 10805715081) (lf 3892641803) (lf 792723699068698660) (lf 10805715081)) (node (lf 62126769446959) (lf 981870487519576092) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470535) (lf 7114375226) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 1130522264866586662) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 116557561364538) (lf 1044953873154637912) (lf 12416458889)) (node (lf 2039993) (lf 981902372551442472) (lf 2039993) (lf 2039993)) (node (lf 6241869909) (lf 123158724919368) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 7969660047360073564168) (lf 3260681) (lf 3260681))) (node (node (lf 123705863954589) (lf 981902375571374166) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369576645) (lf 8855392013067104190508) (lf 15369576645) (lf 15369576645)) (node (lf 1062977070777794724) (lf 8855464095949909688410) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391803) (lf 1071931485487415304) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1044917583901933590) (lf 1122313)) (node (lf 26941055131685) (lf 8855256896282189807644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1080963973644107830) (lf 14966972619) (lf 14966972619)) (node (lf 7449927759) (lf 1130494776001740822) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 9329000488) (lf 909828290939273254) (lf 1220629)) (node (lf 1080961229026328720) (lf 981879282806915112) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 8043735284817523802176) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988130267224) (lf 1130514568956166192) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10404368996933625331722) (lf 131950724382778) (lf 8560262138778398425162) (lf 10404368996933625331722)) (node (lf 4362559535) (lf 1080989262411497512) (lf 4362559535) (lf 4362559535)) (node (lf 123710025195735) (lf 963886875335639124) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 828747002958528520) (lf 3195157) (lf 3195157))) (node (node (lf 3422904355) (lf 1117012562409111563) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 1117015864433901612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 1117018059967348836) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 828743704692031500) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 7231889365801174908940) (lf 1138821)) (node (lf 15369281669) (lf 131948912361483) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 7379562420672666271798) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 675614718748180488) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1206980094170578948) (lf 9060024331) (lf 882806692369694746) (lf 1206980094170578948)) (node (lf 97318390243469) (lf 864776897476165660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1117002666804314170) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587504) (lf 1130534358689366042) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 100064618299446) (lf 972878686393663536) (lf 1237015)) (node (lf 101167016476820) (lf 7114014760) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711885013) (lf 123158188048448) (lf 16711885013) (lf 16711885013)) (node (lf 140754267504860) (lf 1130534361910591562) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85837127663781805736280076) (lf 1080969471201902603) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441808032) (lf 981879282807029804) (lf 140750441808032) (lf 140750441808032)) (node (lf 1153045214564941984) (lf 1117009263874326612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326241) (lf 747672309632122888) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3375461) (lf 828759098391920660) (lf 872488965)) (node (lf 26940786663461) (lf 900805692213231644) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 8855337975369133785142) (lf 13893198019) (lf 13893198019)) (node (lf 13355929156955920744490) (lf 1130531058946473992) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433739) (lf 963856091224653852) (lf 101165807747104) (lf 1433739)) (node (lf 7449468967) (lf 954848889755303964) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 119853881704506) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 137999715713060) (lf 2056403) (lf 2056403))) (node (node (lf 10805764233) (lf 100064618659894) (lf 909834889216999492) (lf 10805764233)) (node (lf 1107986675685277846) (lf 1026930672914726952) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955624935450) (lf 8412670170690432434248) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3285391) (lf 7969624018563054534664) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 963886874261880839) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 9150449846254446313516) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 117654858547286) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260715) (lf 972878683709308936) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 8781415873493153955862) (lf 13221601413)) (node (lf 58827831877675) (lf 8855211860285916020764) (lf 58827831877675) (lf 58827831877675)) (node (lf 129757137633420) (lf 981884781439172662) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129856929895) (lf 1130491477332590612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 105562444922920) (lf 972867685371658276) (lf 1204243)) (node (lf 62126769446953) (lf 1026943870812586012) (lf 62126769446953) (lf 62126769446953)) (node (lf 65427317907479) (lf 136347495776314) (lf 65427317907479) (lf 65427317907479)) (node (lf 974903) (lf 1130500274902138922) (lf 974903) (lf 974903))) (node (node (lf 828750302433935496) (lf 15033491514) (lf 1071984267011932264) (lf 828750302433935496)) (node (lf 4094124059) (lf 123159932780584) (lf 4094124059) (lf 4094124059)) (node (lf 14832853205) (lf 1026930673049174088) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 5903633718300100444168) (lf 3195149) (lf 3195149))) (node (node (lf 12953329821) (lf 1026938372113596502) (lf 12953329821) (lf 12953329821)) (node (lf 15369674949) (lf 963864885103083564) (lf 15369674949) (lf 15369674949)) (node (lf 57731273252903) (lf 1117012562409242714) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 8191327221019652587528) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 8781695096670051434518) (lf 9740205152082650513412)) (node (lf 33538124898341) (lf 954848888547131420) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583948873) (lf 963875879145439290) (lf 7583948873) (lf 7583948873)) (node (lf 131957436039342) (lf 1130514567211335702) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10182981046450943836164) (lf 136347495235595) (lf 1071957877524906022) (lf 10182981046450943836164)) (node (lf 1466419) (lf 100059450884136) (lf 1466419) (lf 1466419)) (node (lf 1549287205854937160) (lf 954868681233039424) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153058410315186360) (lf 138002266783818) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407060603027) (lf 900825483422728203) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873583) (lf 1117024657037197352) (lf 3959873583) (lf 3959873583)) (node (lf 122610245099679) (lf 8412697198885266473044) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211543) (lf 6125039683181291503624) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 15033524326) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1080958476085936172) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 131948912394342) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 6125012663782550487052) (lf 286725)) (node (lf 1351717) (lf 136354475368568) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 864791188308705334) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227497) (lf 137999045009434) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 106507) (lf 3416479) (lf 828753601236353050) (lf 106507)) (node (lf 59926672416805) (lf 85768752545820) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549495880) (lf 105560230330426) (lf 22549495880) (lf 22549495880)) (node (lf 7584210993) (lf 1130493676758532122) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537312403) (lf 94567328596012) (lf 8781559997477323096102) (lf 10537312403)) (node (lf 3959840787) (lf 123157516566568) (lf 3959840787) (lf 3959840787)) (node (lf 123709622509769) (lf 8412679173491640680512) (lf 123709622509769) (lf 123709622509769)) (node (lf 958525) (lf 138004682702958) (lf 958525) (lf 958525))) (node (node (lf 981871590588432522) (lf 981890280943468608) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362575921) (lf 7896026213243641315372) (lf 4362575921) (lf 4362575921)) (node (lf 1008928926440472734) (lf 1026943874570682452) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162395) (lf 7969714090555602108424) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3227993) (lf 8560081960708442816524) (lf 1204359)) (node (lf 56628003282983) (lf 131950724382826) (lf 56628003282983) (lf 56628003282983)) (node (lf 127556839309448) (lf 8412580088802280210486) (lf 127556839309448) (lf 127556839309448)) (node (lf 136355549880520) (lf 1130494775062216712) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 10537246853) (lf 15033491467) (lf 882790194058133530) (lf 10537246853)) (node (lf 1062944631225090188) (lf 8043681221830785957916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 116555346772026) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1130511269347491872) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 900819990092513334) (lf 7969876242132420296752) (lf 12282159251)) (node (lf 3691405335) (lf 963875879145439272) (lf 3691405335) (lf 3691405335)) (node (lf 9150593986187843240136) (lf 1026926275271098432) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17249018097) (lf 1130534363923857512) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 954873081225707592) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570601027) (lf 1080958476085575724) (lf 5570601027) (lf 5570601027)) (node (lf 6778806307) (lf 8412697199984778100822) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 8781397851398063046664) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 882786895523250196) (lf 2483134469)) (node (lf 57727112241161) (lf 1116978477548240924) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906463941) (lf 8412670160794827784246) (lf 15906463941) (lf 15906463941)) (node (lf 7315742765) (lf 1130488178260787212) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 85771235934236) (lf 8191327234213792120864) (lf 1433759)) (node (lf 11745452199) (lf 1008923974744850460) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 15033253946) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1126035161941164210) (lf 1130496976098770982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14564139159) (lf 1080963975456096310) (lf 122058139484230) (lf 14564139159)) (node (lf 1515703) (lf 963886874261880872) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 8412679177889687191624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 5903624711100845686792) (lf 3449251) (lf 3449251))) (node (node (lf 158333969637404) (lf 1026937272601968724) (lf 158333969637404) (lf 158333969637404)) (node (lf 13490495683) (lf 8855337969871575646252) (lf 13490495683) (lf 13490495683)) (node (lf 130307766132933) (lf 1026943874973335642) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 7969876220142187741192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3359091) (lf 101165136658454) (lf 73735)) (node (lf 90068884532267570048622602) (lf 7822239228152575868956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 909391) (lf 123157516992566) (lf 909391) (lf 909391)) (node (lf 62129856897071) (lf 137998641971220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570256915) (lf 15033491496) (lf 828759099599880230) (lf 5570256915)) (node (lf 132503030849709) (lf 1026906484061798428) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568621101266) (lf 1008916280579260480) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130743) (lf 1130522265135022122) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320413320) (lf 9060532282) (lf 1071967769371164742) (lf 972878685320413320)) (node (lf 4362575931) (lf 1117012562409111592) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 1117002666804559944) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 7231799291609604079624) (lf 3162383) (lf 3162383))) (node (node (lf 15101075617) (lf 123159933182042) (lf 15101075617) (lf 15101075617)) (node (lf 47833655337027) (lf 981879283612598316) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 1117018066946818148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 5534689831825006821388) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 8781343810401557757964) (lf 286731)) (node (lf 10773348921001831055364) (lf 125353654567012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166948361) (lf 981884780365168694) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 138000521404464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155211) (lf 3539325) (lf 7453250302382673575962) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 7379562406379015110684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5704933395) (lf 963880277192015930) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363561) (lf 1130500273828397082) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295474325) (lf 123156846141484) (lf 8560081977201117233194) (lf 14295474325)) (node (lf 12282388643) (lf 105557411708968) (lf 12282388643) (lf 12282388643)) (node (lf 14564384969) (lf 1008926176184057920) (lf 14564384969) (lf 14564384969)) (node (lf 1711431637323710524) (lf 138002265882694) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15944730714125) (lf 1026926274868150283) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 819749697026965548) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490649) (lf 1117015867118256212) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293467) (lf 828752500516749320) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3391835) (lf 828747003763834900) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1117024658043895920) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 59930564976683) (lf 1130511267736879112) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1216014783430606854) (lf 819740903416971292) (lf 1044919782925189146) (lf 1216014783430606854)) (node (lf 3288719399) (lf 900805694495195164) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 1026938369496236090) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 1130525562998865952) (lf 679987) (lf 679987))) (node (node (lf 14429905047) (lf 981884780365135883) (lf 1044931877553094704) (lf 14429905047)) (node (lf 65424633159703) (lf 105559961894952) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 1080969471202213952) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952513) (lf 5903588682303826657288) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084564) (lf 123158724673547) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 7896071249239915102252) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 123159664443478) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 792708305905909768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 8560262109091584475156) (lf 4630814725)) (node (lf 57727649128457) (lf 7379472334386467536924) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832672909) (lf 8043744286519220420662) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 1130496974353940492) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940489) (lf 1116978478823964700) (lf 747687702794911780) (lf 9731940489)) (node (lf 1450033) (lf 9150548916650155622428) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 125351439925306) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 105562444922938) (lf 999910180299456586) (lf 12416360585)) (node (lf 16711622839) (lf 116555346772008) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 8412697192288196706376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 7231790284410349322248) (lf 3178761) (lf 3178761))) (node (node (lf 158333969637404) (lf 116555346771979) (lf 158333969637404) (lf 158333969637404)) (node (lf 15369543875) (lf 1008922876306948140) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070778040484) (lf 1117015867520909402) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260721) (lf 972852292208869384) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122439) (lf 3252619) (lf 882787995034877974) (lf 1122439)) (node (lf 94569476931722) (lf 8412535038512355262492) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 100062672502838) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833871) (lf 1130488178931875862) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 6845431819) (lf 8781442903887011250214) (lf 10403111059)) (node (lf 132504104607889) (lf 94561892663336) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568621101206) (lf 8855337980866691924032) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13872496543863466164312) (lf 101166881873968) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738724379) (lf 7114014731) (lf 1044957166320730182) (lf 50031738724379)) (node (lf 4362575901) (lf 131956428636200) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 8043744303011894837332) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8559964864919107715080) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 119853613269003) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 1026943871886327852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 136354475212906) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 6124985642184786214924) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 828753600296828940) (lf 548899)) (node (lf 11611185285) (lf 1117018061242564708) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 100062672142390) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 138003608412254) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3441023) (lf 828759098794573850) (lf 1155085)) (node (lf 97318390292621) (lf 1008911880116764700) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 109958008471610) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 1130514567479771162) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537312389) (lf 1080958476085461003) (lf 1071950177185087530) (lf 10537312389)) (node (lf 12416491669) (lf 15032860712) (lf 12416491669) (lf 12416491669)) (node (lf 15101272277) (lf 8855419045659984740416) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 1130522267282505802) (lf 2105581) (lf 2105581))) (node (node (lf 51129505521685) (lf 105562445234240) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115221553312) (lf 864785690750566444) (lf 106115221553312) (lf 106115221553312)) (node (lf 1153045214564942040) (lf 9150611997831264501844) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211553) (lf 6494001586253917896712) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3277151) (lf 6272640663966070390804) (lf 1597603)) (node (lf 100066766635142) (lf 819740897712603164) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175328513094792527882) (lf 1008916279908171830) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13355938164705535475786) (lf 1130514566271811592) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433745) (lf 864776894657298443) (lf 828753601639006240) (lf 1433745)) (node (lf 385067) (lf 8043735265026314502172) (lf 385067) (lf 385067)) (node (lf 102762974726248130400632852) (lf 123159932780602) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023635) (lf 1130496975964553252) (lf 2023635) (lf 2023635))) (node (node (lf 10134659209) (lf 123157517262902) (lf 8781623053369664536624) (lf 10134659209)) (node (lf 135801968320663) (lf 954873077803057192) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 9150666030031676768320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 109960491778120) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 864785693300752428) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1026938369630568534) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 882806691161735176) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 738672806958759958) (lf 13221568645)) (node (lf 10920940892388331913224) (lf 8412490002516081475612) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 129755929673868) (lf 1008926175512969270) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906676909) (lf 1130525561656688652) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 9328607272) (lf 8560081973902582349860) (lf 11879456905)) (node (lf 35737416605737) (lf 981870487788011548) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 131948912361530) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942537) (lf 117657073008698) (lf 1071975470918910040) (lf 14563942537)) (node (lf 16711688377) (lf 123159664312360) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 123158724952136) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 8191020976244990836744) (lf 3293449) (lf 3293449))) (node (node (lf 12953329823) (lf 123159664713814) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 9150539918246993887276) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482311) (lf 119853881802842) (lf 57731273482311) (lf 57731273482311)) (node (lf 3506491) (lf 7969903241739952013320) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188972292462395396) (lf 3449251) (lf 1071939182068809750) (lf 1188972292462395396)) (node (lf 33538393350187) (lf 9150404801462079504412) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 1116992771199942710) (lf 16040714443) (lf 16040714443)) (node (lf 16108085454) (lf 1130496975025029142) (lf 16108085454) (lf 16108085454))) (node (node (lf 46731190509587) (lf 131950455947304) (lf 972878685722574886) (lf 46731190509587)) (node (lf 8855301943827497320592) (lf 123156845396008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882133) (lf 1008922877649125440) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 1130522265537675312) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426366930954) (lf 136347495383051) (lf 8781650096957661364312) (lf 10404369013426366930954)) (node (lf 532539) (lf 1117018059967332392) (lf 532539) (lf 532539)) (node (lf 123710025162959) (lf 963886875604074580) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227925) (lf 693629114103578632) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 125359359058020) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1026915280154820652) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1080989262411546724) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 7231790286609372577804) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7453250294686092181516) (lf 1204357)) (node (lf 1026915284114751620) (lf 131950724382822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 1130485978969063432) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1206988890263601156) (lf 100064886702087) (lf 101165405093914) (lf 1206988890263601156)) (node (lf 130304007577765) (lf 8855301932278463594524) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 963886874261880890) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 1130493677161185312) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1252030384766599174) (lf 100064886734902) (lf 999900284157935664) (lf 1252030384766599174)) (node (lf 11946721428) (lf 131948912001064) (lf 11946721428) (lf 11946721428)) (node (lf 136904298930377) (lf 123158188081216) (lf 136904298930377) (lf 136904298930377)) (node (lf 974959) (lf 1130525566756962392) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 1080969473014235200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027619828400288) (lf 123156845510700) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564909216) (lf 1080980466318524500) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178789) (lf 7453232278088559411208) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 101165002440724) (lf 1409359877)) (node (lf 22542605918217) (lf 954848888546983964) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 9150485880549023481910) (lf 14698537163) (lf 14698537163)) (node (lf 13355938164155175485482) (lf 1130534357481406472) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 981870489734168604) (lf 972878685319921696) (lf 1695883)) (node (lf 909359) (lf 954848890023739420) (lf 909359) (lf 909359)) (node (lf 119311307415701) (lf 1080983764853276730) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056371) (lf 1130514568150859812) (lf 2056371) (lf 2056371))) (node (node (lf 12416458903) (lf 100062403674123) (lf 972885284000301124) (lf 12416458903)) (node (lf 9076626847213796245654) (lf 109958008471592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 954873079011115080) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293443) (lf 8190984947447971807240) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 963886877550231636) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692805) (lf 1008916279237083180) (lf 46734143692805) (lf 46734143692805)) (node (lf 107598678076771388835266596) (lf 1080981565830119510) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309867) (lf 999900281473581064) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 828759098526138390) (lf 11074183301)) (node (lf 58827831894059) (lf 9150359765465805717532) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 8855419040162426601526) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 1130493676355878932) (lf 7584211051) (lf 7584211051))) (node (node (lf 1543675923) (lf 109960223064104) (lf 6494019617145101828134) (lf 1543675923)) (node (lf 11215908654132681343016) (lf 123155772129308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 65426780905495) (lf 1117024657037197370) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 138001058709546) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490509791368) (lf 15032860683) (lf 972885277557702724) (lf 972865490509791368)) (node (lf 3959840811) (lf 1026940568519524392) (lf 3959840811) (lf 3959840811)) (node (lf 1810651) (lf 8855464086054305038408) (lf 1810651) (lf 1810651)) (node (lf 3244301) (lf 6051207670890045292552) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 117654589980683) (lf 15100813469) (lf 15100813469)) (node (lf 14295801989) (lf 963864885371519020) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365607) (lf 9150666044325327929434) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 8560262102494514708488) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1188989886728839174) (lf 3187075) (lf 828750302701420570) (lf 1188989886728839174)) (node (lf 24741897609229) (lf 963856087936090140) (lf 24741897609229) (lf 24741897609229)) (node (lf 22549217352) (lf 981890277923356730) (lf 22549217352) (lf 22549217352)) (node (lf 131957436039342) (lf 1130525562327777302) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1243039678052057092) (lf 136348770959400) (lf 882796791127900198) (lf 1243039678052057092)) (node (lf 3959873587) (lf 864791188308672552) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486510664) (lf 8855392024062220468288) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153058410315055288) (lf 138003608961118) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 711654513434574986) (lf 900825487919087680) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 483383) (lf 819749694074175532) (lf 483383) (lf 483383)) (node (lf 1008928926708973774) (lf 981901273845153876) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227927) (lf 6493974564656153624584) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 131956428824688) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 1116987273641771052) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 136347495776358) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 8191020978444014092300) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p38174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79c633522b880602bc9158078a66b007c02881b503094cce98893150e224c4a998c85d0ed94cbe3888149029e0e6a996c139265704d41cd532192e24c4498a83510e0a1c44748932107351d2e3a5881ca6530b0c91053258e2a031c05a81b7264a0bc2993c6d10de14c9614e81b4a6470d4418c482f910e20ba990c1b703ba060a43ac87710e94c7e3b780ae9033221c40c531d821a0c6a98dc50b0b354c4e1a8839aa6230e149899310a6331a1c66d5317974a0ddc5dc5315990e4c4e1bf837718554c461bd8c16a61f1a0c33b530d8d0619e2985c09104de09b401980c724354c260758186a60f06dc93953058be24682981d27d073d48c60de9230a603024438280eb034a061293ec0d124f91dd63ba88810ea14bfe74686331d2d160e2c18e20a5fb0ab41578ec6a5f70ea400c52f988de3b4297bc2491d694bd606792bca44f02d405d9226a5e70c5c70d52f18cf21a04341845f05c51cf639e867580d61db43d580af0cea08c2977c0af24b61ee2976c87f0f6d4bae0f885e304614ba643787a8a5cf047c73b52e5847a090c71252e38f324b864378752a5a301ac12192d0a5bf18cc76952dd88e23b4296dc069015e4a2409252d982aa389a96bc705099a136c2c48ed68fa7224c3e952d587561172969cd2d0cca4a32968c03f00ed4b3e76985e31e1d4b36440875ca45b48b417052cb9d12178c74a51a58d621c3c8d28866a48316e4358924110794b2602d80aca5734ae495e52c78f4e4b1644087b8a50f4a1c3d452c380d64a8a960c18d015e027495fc76710fe1d6a95ec08f00a202b295dc65f19a94ae638a813d026e06ba39ac03d0e8201ec116874f002e1cd43fb83f0a56f11b42388f0ea50320043a2c0af0e8a1dc23a0c7a50f5a1cd43a0874f0ffe4a0295ac76b015d4ace159927f1dc638a4238873b815e1d9c3b587350e761d3c3fd9281a50201ea958c0af07e21dac957c86f0ff54ab614d826ca5571eb441c87fea55301ac0368ed0a54f11d42c452a583d609c2951c1f104594a86779929f8bc60ea41fa529d8752136c1fa529b806609c294cc4711de548c60489230a52f1dfc08f529581c64a12949c077000a047a171c2e3015d4a0e2339282a5234a240575285a50a02ba947c86f0efd4a36699866d1a5d4a2e598865f16654a263bf928790de1daa942c73d0ed94a0e15980af0d0e0b8e3b782e30fa31d043e8528180120fc293fc08901163a3293ec08f0352489a93dc87f0ef549e603b9277815e48ae915874e8f1b21743c65275870a071a39ec73d0f02047a923d2470f4949ce0d19252a4e321fc3d2526f91021e22936c2a924d707e4138526988923c5478683f924c9499e43f87f6a4cb118c0369263815e49863b3873524bf203423f525d8f12496e4408768a4b31e540e45257838e02bc92ad22b0f29494e38292518122060a914d229031a023c72c524f816a0bc2926c78110ba1eaa925c11f00ee49263bd924790fe1d3a922c0fb0f2e490e4408774a483224c43351d7812a475a91fc7410f5948f60aa8e3ea477221c42952398f5a02bc3a0876ea4631c1491852378ebe1cec3bb80faa46b0244918523383e208aa918c0ef030d48be16f922d815e1f2c915c87f0ecd48a60c4818b031a39b472c922780b202b2912c46f1e29488e762922183ee08ca90fc3490df9218e34687498e92218a90ec7150d7a0f5c261521b8e0a48660488186a42f0f4c90ac56909851d2e3a5887aa42704bc19f46df8dbe0fac270521186120c6a907c6e706921bfa906c6e70e560d3437f520b825e13b20fdc1fb007148260fc805b043d481e0658586a40b0d5418d520389321414900c56b021e13128ffc351022a0c6a379c6c90de547f62af871ca3f71b9428891f98e5647de1a986fe903721dc40d482d912620b28fac0d905e147ce30e86fa903f07842d0474d9126207a3a3c2ef05d2033224bc6bb23510e9e387888311121d343a3882d1092210429c85b70b721aa41d3804f0bce07b424b51f1858e09aa8f7c5690caa0f742294497891a125c1e180190fda21fc39951ed8b9a1c6c26151eb8d9a13d424584b4a3d3478c2008fcea3cf1ca438151e58f4a21fc3e547db90fe1f6a8f1c41107fe3f4a000c009000a000423183ff09a60fbc09091e18ffa477e42e8780a3bb06ec2c251db817e031401c51d98d9617040fec70f108221dc44441fb83f607f436351d788ea110a8eac6e50afd474e23c80cca3a3159422c51cf837616028e6c72b0e05472e2308482a3930eb41d783150d8d471e2b2845ca38b02cc06081e8a387147c38151c18cb21c728dfc0c703d146f603780d7010546ee03791b9883e020a8dbc0d9071e0be28dac47f23671fdc8d8c87f101946be0818211007146b6162867e89df13bc35b84e88b0738dc29a8e3a8aff160c064857ea357087410a8038a35315b438e51a78e1e20b48d2c8931105468e164826ca3431b2437885b9233f21cc41fc887107d467638787c710ca222a8cdc6bd233319648cbc5650e3946564388891912622428c9c6b723231ca41a785230dfd463e6c684f71b65463636486d70de5462e8c5836706de2a2a8c5ca9f06d632228c4c36f06e22eea8c3ca9f06da29728c2c49d093e00e28c1c6610cc602ba8c0c1ff058e08ea8bfcd0509f2339a8becc5109f230da8bdc2db0c960a2a377c6c90ddd) (ReplayFast.packedGroup 6 0x31c05d80670e0a1d9c3b5887f10de1d6c3ca877f023e4d0c06e83850712061476e818905e2096c139809a83074f1c99f8067030600149ed4183a78e4cfc05d80670e0a060c0c280dd27b7047c3c0885d0eda4f6a0c1c183056e06240db8067015e1d9c12d887f27ba1e5413c81c91d49060e0c4806703064f6c12dd3c7267e06dc03387670ed621fc43787950efe047c06f81c904b54eae1a3833c84b739249808e5c830706249c0816926c606dc03387150e22025c0da93dd04e6096c13f80af0ece21fc3ca818327560c5c1cd53dd80ce026c3ae88810ed24f6e15b80aea7b34e049e3933f036e06fc05a80c70176019c3828eaf1dd2022c15b93d9015e1d9c3b5887f10de1d6c3ca877f2686047c1c2838901ba001406f8ef9030a39ac1788189260209cc04d8e56a7b306fc2318f12a7af0324063846d0d023c929e3d3c7037e0c8c7588ed727023ba40b493630192031c06080bb0e0a08cc01b92a508863c949eac6331e314f1e75881b70192031c05d80670e0a4f1c75092f927a24f3c763930b04e209cc019803703f206142218eb503123b4c04693d511021d7404d8e4d27223b241c482b1049248ba9eac7690f2e02bc1bc81c6a79f3ac497c816926c60324063806701160adc057876b10de1fec9e78ed30c664f4e3408edaa7a300f401f8e4d260239829e7ceb125f24cfc06480bb00ce1c142218ed107420eac26d83ef07fa3b3a9e6c2bf1dd94f2e1c482e4a7934e0475b9221818e030491053c786464f12911c323018e030491153c5818e030411c53c387fa0fc29dbc1f704694ea61c282f8a67f48c40df8e7f267e4a960649293818e1a02758c1bf246203240638eb11cfe1a0499f5275818e02ec919822b254a39da758ceb124ea05a49b181b7037e032406380672526090c11f8ea51d724ea442e93baa52749d415d8782a497031c05d923304564a94751478380ce1e0c41c87ad0456004c003924a9d6349d40df80c70176019c75882bb276e1e0c41c87ad246608ac9528ee88f07019c3ab878325254ede75882bb24ea03240638067276e21743b687ab0456003c0578681277b11cc91253b7a4ea4eec9db5287a50e08ba9dbc1b70192031c39193ad8d023aca758c0c7016a4eb417c823f048e49d40b49363037e032403393b72752217475893bd0e464d3c7604eb1836e4eec75886911d654f0638293bf86ee303a9dec23f048e05a49b180c7019206fc05a93ad05f24edc05d87150e0a1c4c319872325aa3c629ddc79b0f0202ec0338705023e03740c293b9831207229dbd3b726fa3ba49dc8eeaa76f3b0476187230d223b129d6c23f048e06fc06480c7070a4eb49db8eb71d824c2c175867d0e463b129dbc1bf26fa3ba477593b727731a449d953b7a6fa0324063867d27671c8c77653b190ba1f7a9d7cea326fa3a7a9d6d27502d24d8c0db81bf0192031c03393a910ba1e043cd93431d5e3ac4391938d1d654d0e05d80670e0a047c0e380dd275949d61959274a4ab02bc92a81cca5ab4b542215275836e48c403387111ce20aec93a839d264a090c1c4934306fe25329a1d231036e39c41c481bf1cfe4ebc06380af0ece21fc3e582e50d064d0a93ad23124ea391401e81bf1cfe4ebc15d81b71ce2019c06393b1015e1d9c43f87950eb602d405d8705276606140c481c701360e149dac27305e14ece91881b71ce203ac72d8193013949d691881bf1cfe4ebc15d8067018e4ec4057876710fe1e543a793011cb600fc03b823f1ce649d49a553b18116021c73b93911c894ebe2378e7aa75b06240c25325865639e293ac189036e48c47398e7124ea4c929d5c0b5018e1c4c1538e9f24ea0bc29d4c2b503e2022c3b687ab015e08c43378681244a3c929d3c0e301160d8c195817326e24a3c3c553a5a622321a92dc019015e496c39b53a390721efa935c6910cf13ae675c8edd012649aa9c7d3a307060d8c3918e9b271e3a729d1c7e110721dbc0578473244a4e861628680a7374e6c74e537d83f24df29cfc4431d7d4e763fd83eea7370d8c77647f190de1fc29ccc691236d4e5e3f18800a72b0aac9c882b71d8d4e4e34882f8a723023c14b826ca71f0b149c6c6910cf94afe95f80aea71722049c4c769015d49761b180af24ba05ca8d8c0af090a46c43b35387858a1a629c2c0e101be3a249188e74a7070d8c76e538181264d123f2c7e507194dfe06982f0a6fb024c14a826ea6f74b8c0e3537986c605ca9bbca9906ee2a129bac06726e9397e01e803f1cbe390c9a58e64a6eb026c03c9373a5c21d7a9b8c0e3023d4dbe1b18262a6db01cc994536b8116098a9b4d32704a21ed443c5331a66202ba993c6c9264d060e04887150e0a0b0c17880b501a6060c90d80eb03694d9e1b682d707194d961608270a6c74c849a6834724621afc359833c8fab221c3ea536180ce071c08f935fa51e1e629aec7150e0a1c442d0857ea6b71fec1f85359902a4d5e3f18764a6ab1efc9a9c8390ec54d46743934f81a60a74178534da6420d1c748534b811e034c14e92c8a693079c2d047e590ea1f923a2c74510294d1e103831ea68b07fc16382708e7f20e439f5343a46203240df867d268339fc99fc7231d054cf61618232a6771bc4999c70f10e6221c44247b590ca1ed2990d33306fe4c8299cc6b30d7a4cde278814109cd4cce98893152666)) (q (ReplayFast.packedGroup 6 0x3a0a1bac183038239bc04481bb1ce2031c05d826d272209cc96a8e4483ab022415d80c9018e02ec38292750f5a1ea441c886f0ede1f74057838306c639dc13880370886118473e41c38d7e1acc08e83750f9a070c1a1832b057607543c14eb188e23aa233ac27304d9075619582bb030603240338243047e091c0ea8e8525fa3a447478e87071e4df4491938f1d19075611f824306560aec06480c70112075475293af03e20d8c1c187df10ba19d49d641d5847e090c19580c725f20d8c75c8eb1071e4a5c0b78a6303aa3092758cedf26fa3aea3d5c88710d21ac20e1c3850f9a0dd408e81830d7e1acc195834303864bf43d58eb124954d4e9a987aca4970ddc57e4eb181120aec05a80c700ce090c11f82471df23b0479182f105f24df434882731dd23c940f8836308ce4bbc13147ab81120cac15d80b5018e019c0dd93710f0221743d587bd2496090c11f8ea5275e0bc40f88eb0a72b09cc131538590de1dfc9b852fd9d3206ec74241c3865604740c1856f03860ddc97cc1d918211f361ba811d0306032406380bb0e0a1afc35986bd1d123a840dd83431dae1f343e785351da6110c76884f1006e136c1388ec706c64b261bd8c0c8f9f0dec9e047cd86ea3a840dd8ed725f2031c08e86bf0d660d0c0c18e890112032405d80670e0a1f3476d867d0d061f3c763827104da00dc13984431da614d494b82eb1d920ac417152978e0a3176611837f18fd1f3e1ba8ea103763b5c08e81831d121c1435986bd06c61f3c63f857109e231f23e7c0c706ea3a8415b80c90f9a3b6c33e868303763b5c97c81d30f9e3b241c78ecc8f9f060c7448089016a02ec03382e304e609e413a8e4d25923ad23e6c3751d4206ec3918ed68cdf019c11f804100ed0dd63e787cd252e0dd40e280c70176019c38882bb0f0608fc1238c5d04da4bf4071937126c21dfc0c4818d10de19bc3ee839d07060d8c727934b1d6d4bf60c180c7017609b493f80b500ce3a3c74d8e8d05ea07c43488e9d08ce02bc965876b25d208c262ec7cd0f9e4a5c08e86bf0d660d0c1ba81830192031c62e93631d1e19bc175867d1d3a4b2c32f8c7098bb0aec3c1823f038a032406380670e0a1c4404480e326e24d843c0877f10ba21bc337876d0fba0e7417580af070619f41b1816f268631743308c5e8f9b1f3c0c18375018e019c74480e326e24bf49b0877f1c9a06240c5886f1cc21f7491387cd1d8e4d4615b933f86c60e0a3e7c18306ea031c1958e8901124bf472687cf0312062c730922704e61f3476382b706c64cfc9a58eb503de098c3dc88810f2e073299fce611d9a1c4c18b82a28f9b09cc033939105363b2475a82b10492010416f807725c21f323e7d2fd1c9a060c7448375018e02ec0e392dd0f360df41b1885d1d8e1f3c138826d272207e41398ec91d6a092416f52fd83063a240448375018e02ec0c681c725ba1e6c1b1885d1d8e1d841368273007a026a96ec0e301121dec0b94ec3a4ee01fa3bdc78911021e5c0e4437586f60e140c180b5018e019c1ba866f1d1202249b8877b0f0221fc42e875b0e9e1db476180af25ba3ad4020807704923b24178939504e64e1472652dd816a02ec03392dd00ee00ec01e8e4d269602b4764829b25f94b760c18e8901120e1405a80c705a23b249a582f11c9a09cc96ac03d27093b0e06480c725ba4f4a337c183019202d406380bb0e2a1c14389866f252e3b0c7479363267e3a1c9be8e8d056a1e0c12382f91d361a4474e92d525fd4cfe0c180c9018e08fc3c182bd0d023a72761d2970cde019c04493710ef61e0443f885d0e9e1db47618e51267e00f411f8076a52f090c15787829d87019c9b8878110ba1dec43f874f0eb619bc06480c7252e3b0c3c18077057a010434093429d8702d4063823f048e0bc417c8273274e4d4415e93430d223bac9be8ec2a74f022406380bb03d6001c1388e4f270b063404d53518112032406386810cea4d0e776937d1d894a5e03393710f0221743de8089016a031c0f882b505e23ac6139936e8cdf02d406380671d6202249b8877b0f0221fc42e874f0eda1eac3de9297048608fc123933f27220bc417c934f04e63adc76181f1056a1a4413280af046219bc762533f8192031c75c82b5015e4a643408efa86eb0e140e281830e2a06c41ba8eb101121c540e281830362019c75893710ef621fc3a79297047e090c3bf886f0f16038c0c480c702e64cfc75c825927054cfe0639391269e4e9c75b52978192031c033878300ee0abc15a82bd00823ae49c893429d63060c0638eb10f060abc15a8e8f27223a32758c183018e090c11f93511d1d0dd638a81c5030606c40c4811d00ce3a2404480e326e21dec3c0877f10fe2174437874f0eda1e2c0b9817506ea3b4c2248ed11d9e2766201804300f10dd604486bf0d660d0c9888375086202ba0c1c0c9018e02ec38281bf036e3ac499f93c703063b5c75093d1279e3b1c985827104e600cc01b818508860624769808d13b20e2476493bb272221747268761013527669e881c726c21e6c9c2885d1cc21d84980809b1c99060e99f81b7037e48c49c093d904b611940c1425b8e2a1acc38886bd01163b8c26d84f10b3a27620c1d3c7267e019c0c193db015e1dac12d886f000a4a5a9edd3810192031c15f93438d023bb212dd33f036e4e0475193c7016a) (q (ReplayFast.packedGroup 6 0x1da444087b9244d4f9607193e386c605e29f0c00900f14f760e193c727b94f7e0e193df018e03249ed53dfa54a070c16f93c727b24dc40c1938124fe019c057876911021ee43c4927f27be05dc1b193cca7bf4f34913c363244d4f5639193d4a79f05e400982628ee31dc40575371a78e4dc40dd93cea7a71c8c78c4e7f9cfe14d473e53798e463c4a9b8d3d326e21dee0e093c70306070c9c0927f1d521dec9bc53dda7023b8a9edd3810d024be29bcce7b1dc6038c9bc5371a6e24a949e3939588ce3c529b8c1c327024a9497c93d3038205bc9e382df0306070c9c0927f00ce02bc3b488810f72489c9b85225a4464892913c1891d52062c0c68e671ca64d2c91393951d794dc60c181c3270249fc03380af0ed621bc3bf80c7018239dc9b8832304714f6606480c70d024ef478953d3a78e4f3e95293859e261c8c78a5341a4fe4e140bc80e326814e169cd836327094f369c28eeca7933a8c0c58e62a78f070c9c0818324fe4a9497c93c388c64f0603380af0ece21fc4069274a777100c03c539583de4e529d7c06702414eb611c82f106460e141c153a7a6c64bfc74e538f8c6610ea9b0c36106ba469297ec373038d4be615b93cc93b3276474952dd864608ca945c4431dc94886970881085bf0b7c9109299254a3bea912c633086d488e15b8363002a005c0bc843304d148860c181c3270249fc16f8edd056e019c057876b10de1dfc0c182df1d1e070c9c08edd06c6019c38992a51df6488c75287231df2070473c80e3023e4b741918189031606347328e5124420a8c913522383763a9e3918ef885bf4a9416f473b849e101c334c0670e750b7e94581c327020ac4334818324fe019c388922326c202bc16f876b1d0a3a8c1ce886f06c6321c3fd86331d4d0b7e0dd866903864e04158928b2446060c93f8067015e1d9c3b6887f10ba1f2c3ef872325fa3ba41b183830646488416f8ec0a447060c0e1938124fe019c7598eed273606ec7929225015e1d9c3b6887f10ba1f2c3ef838324460b7e124827505bd4a2e0e19381056219a40c1927f019202ec033870525163a74759939b037206ec7418f2501c6489405787690ed6220443787890ff605e429a8f1d08863c541d083ab09b60fbc1fe8f0ca517019c0c181c30cd24e04158927f25164e3c3199361015e1dac43787fb1d4f4d8406480bb00ce1c14391866d25f206ec75584431d520e841d583f107fa3a9a97cc0c90176019c3828f1908863c4c1d083ab25f14d86758847326c14e7e1e785d2a51749fc9a6928b271f3a8c0dd93858e463ba2945c3630e464a2c3dc88810ed202bc758936188e206ec789528b84ce0b5c58e47dd89b64b6a334c389271e070c06480c70cfa1c440e2839d26c24a2c9c082b103061c4c3348e9d1dda4d6c15181f703864e040c1939b1d3a031c060806704663c1c191833307063a0c9c287dc8cd3060c0e1938124fe032406380c10176019c3828669245e09249d3823327924c5401b81f70c664e7a9d3c18303864e0493f80670cd202bc3b6885d0fbe1d9c43f87950e0a0c8c1c1865f269a34540b781c6a5170b6416d8b0f05b20b6c06480c70cfa060c0e1938125164e6a9b0c711038a070c06480c7271e19f41ce938103061c149d383891a2e3224699825d1dda3a34391817102de0dfc77481c126c239da9d3c1c327020324063938f0cfa0ac438881c5073a060c033838924fe0b8c6448d330ce64e6a9c7c7110e264a9434f52b7a56e3c542348f1ca71b1d9c057535b87120d8c5cb41c38192031c34081c2a5ab11bc74a526586c632da0e1c1c303ab0afc15d8eda8387070c0dc81d50306031c05d806725aa3b6c74e8eb31e4a489404480af0ece21fc3cf92651dda09c413681eb03f209cc762823f0082082a932c1831d3a02240339225015e1da444087b90f12032405a80bb0e0a0d8c0f8826304e648a40bb85351e3a110c78a83ab1e1a0ff493252d583aa060c3918ed71d324b54774836326b611c4789535ba5aa3ba40f881831d32022406480bb00ce1c1405787690ed6220443787b90ff609a43198f1908863c4c1d083ab0bc64be69e18f0aa5ab060c74c80890192031c05d80670e0a09c401b81eb03f2110c7608f19047e11b41ba85e31e2549d6201847e8f9b0cb419291a486eb48e411641c38386032406387cd038607543918e7e83ab070c0c186bf0d6607041a18e6f1cea0754121823f048e39e47398e8126fa39dc1b183751d0649d4114866d182d49d60e181c11cea07541218e79030639bc11f8e7326fa39dc1b18cd50382070c73a81d5048639e41238e8106ea3a0c0c18e6f047e39cc9be8e7701120aec06480bb00ce1c1431986731cfa02bc221876b1cf60e84437840326b50dd606480c7271907560e181c11cea032406381d506ea1f3275dc461015d0dd61ba81831cde022415d80671d761eb441c876f2307119c0574ebb85761d8e1bd822a83ab070c0e08e7506ea0aec06480c700ce075411686811d06178c73d4375818e02ec0f581f104e239da0eac067038607040c18e6f1cea06ec0ea808905761afc35983430192031c38887ad0f4a20e443f876f0f960dd4992839d05ca4c5434191830cfa3a0a1bac1c10386060c73780891cea0aec03387ad10721dbc05787a910de1eec3b180c9018e0dd473b81f106c609a433987cd8d02) (ReplayFast.packedGroup 6 0x2bc3b3876b10fe21bc40687fb02da4e0477292691dc53ad60c180670e0a3ad2934c40327ca1994242416da6e20afc0b893f702da49a40448ed1057e019c05793f581261d9c43f87cb0e9e3bcc12193f504e609bc0fc866f1d794fd615f868705c149a615f808900ce02bc3b5886f0f521d9c43f874f04163b4c9678ef5048608b400380768417022403380af0ed621bc3fd81830e0a0ea47258ec90416032c75ac589099a49a2105c0930ece21fc3cf826d04e209cc0f581f91d6a0104124820a9c97019c057876b10de1fec9fa416d8126022403380af05824df41c3826d04e209cc0f5816d0ece21fc3ad808927d6394a0b6c08900ce02bc3b488810e6e1d9c43f875b1c9601049fc8ed31c9a0ea40b653f980ce178c11f83749c971da444087370ece21fc3ad808900ce3afc72583a9007a05b60b6809aa7ef0afc0448067015e1dac43787fb1dca3b1c77193f58bc64f929b8c17126e23c742308eed01264d1476d81d50112019c05787670ed621fc437874f0ff64d0c77d82431e2a4ab61d484030126060c033870507de01ec266803d0082162472c8ec501964ab29a1c76710fe1d3c7768093268a3b6c3379342a6e311e49b893f185961a029b8cf0b27de4fc49b853f384861e0e1958782a7e3118c2308f0ea7df0ac415d8ec8a6e311e40448067015e1dac43787fb26e24fb6771939185921a029b8c705030611e42c484cd00ce4f1c1d4926988060fba785c4792741385e071828786564b6a0b8c17124d20a1c39dc08906c63c9415c93711e2611c403380af0ece1dac43f886f0e9e1fec70b93911df21cec38887130d0e1a7c3368cda8e77019c057876b10de1fec3b488810f7219a41f8873b0492005c1d18f231d82098c78581f70b96018c139821ea7234dc47928f1308e20ae403380af0ece21fc3a7876b10de1fec70b80730ed222043dc880d05864e449f3823503d619b413453918572005c134865f0901385e7928f1308e2019c76b85e327c20fc2143c17124d23c941438f1308e202540448ee9268a3b5c15e85e3012a4d1476b93711e26385c33482431df14dc62018f129c2f3c4c04a82c1080614ca2f0ced71e4a3c4c2efc5e319a90e1e1609390850f49a478c817124d23c94236808900ce0afc057876911021e243dc8807050e4e049128ee8850f05c49348f2508da022403382bf015e1da444087b91dae0a1c774863306c607c41344287a4d23b5c0b88f2508da022403382bf015e14bc29b93711df2090c143846d015e1da444088070cbe199421b801706e90a1e04982bf015e1dac43787a90ece21fc3e58e1705ca48b41c3827304de07ac0fc837504563b042f085df064a0a1c8d2537181261d9c43f875b24d20224160939104da395c13993ea82db05b400c526982e249a4044872326e14f0e1d580d308b94dc615b93bd00ce02bc3b3887f101a3c549de9274a4d349a4155937127024f0c7715371a4d2032c15593ed058205c43829371012a110c1d593bd0112019c057876710fe1d3c3918f0d80ce3b6c78a8efb1e1a090c02183fd00f54fb60b893b2a4d305c49349381276549a60b881d526e24ef40448067015e1d9c43f875b0e4649a29f5c03d013d49a604a80891dda09b4138827303f23b149348041013e39629f4c13f06754dc60b885350f9b1c8c78e452d827e3bf20b8c7050a5a05c404a847708863c4c1d58f0b00860ff4044806708c61a0415582c505963be476b8243244d05c62968f190a5e14dc70b81710112019c230937101960aac16282cb05923be476b8ee9048607c405787690ed619dc440886f0d061ee43d4922d04d248cc13d82770c6a1f329b8d3710d014f96230806707524f929f3c06727cb100c1f853718a5a3c642968f13080602fc230808900ce14cc77492fb856e4a2e0578e158ece21fc40686790d061202299c067268a09c476b81f905764dc4760452da5f60b2c16282ab019602f429685330a6a05c404487052516385422183ab0cee1a0c9f25227a44e02ba9f2c08900ce11949e180af1e121d9c206887f101a12029ecc24306e938560338e151dea3b4c23281f1048602bc1ba87670ed21dac43f888110de19dc3e587b90f521a0c17082690456191c13b85a90f994bee9ef928b056e4f62945c53501121c1494592fb012a11dc0158442a6b709e49ad53df88ee1a029ecc0890a6a019c23280af0ece21fc4068f0f08064f629edc00500f14f66232847ea5f714d4044928b27ba4f64771528b88ca4f1c787417182e24bec29a870506c64f6c01480250056030c062827125154bee04483631dd2024c9a282c927ba09c476b8f1903d607e415d8ec10082019c23080af0ed2220439b92fb1e254f6e29a836327b63b8c78793dd81260b2413880370e0a11dc22153db86c64f6623785350112060c38a87050e264f649e3c0671dca024c9a282c9278d4f6604a8477088600dc1d5845d27b24f0e04493c2a7b30aac15880cd04e2034c76e53c784e2100c76981f905763afc9b8c0af047e0104913c76b25c201ea16fcf2509b63a0a0e1d3d31e39060e0c193c71d2a4f1c0c181c3270249fc06480c700ce4dc416f81b903764f6c9ec80af0ed222043c4877b9cf64f9477142dfa7be1dec9529371278e1c149ee82df06c632f43398f1485bf4f7406380c903864f1c9ed82df03064e0493f8067015e)))) (q (q (ReplayFast.packedGroup 6 0x201e0e19381100e38540b687051e2a3b8c1b18cbd0cda32ea70ac1c32702201c97c808900ce02bc3b6885d0fbe1da444087b90f12385405c82c300e605b4911836302f2004c13182732759488e9c08ee908ea3c463b5886f0ff61d9c43f880d27024d0c9348ee49c2b201c0448067015e1da444087890ece21fc3a7840302da4f1c3919342900f070c9c0816d0112019c23b8e151dc63c3c15b8533815e1da444087890f72201c2994e158112019c70a80af056e070c9c08f111dbd0e0638a8711038a16741c04f1188f202e40e182c3270201cc0b6808900ce1acc35e92231c2a02bc93a838f05f21a4411c8235066607dc2788f11056e1c147758e771d6e136c1268b54a4eb0adc751522382da022403387150e2207142ce8e15070202ba788c2b71dd10e063828381196d38560e1840305863852730d287015d2006175826c8a67488c21a44399102201a0e1c1c308be118c23393a11e29070e0e1843927420754299466981260b0406645338e0a060c2c484cd2742022403380af0ed621bc3fd843b0ece21fc4068ed11c2e39ec2728f108877019c20188008873070c044806708f20754057876710fe203421c92751da110e60448067015e1da444088070ece21fc3ad8475019602fc0b6843b08064f847878439086a18cc00485328877022403380af0ed2220440387b90f121d9c43f874f08f211d40b686691e1e10ec21a46698112019c057876911021e243b3887f0e9e05b49e3808900ce02bc3b5886f0ff64d0c9fb85e326fa19a49f2823f1d7d070e73081c327424e129e3c36326e34f6c0bc534180ce02bc3b3887f0e9e01ec00383749cc3070c0b680671cc24e1275ec7231db5398622f80cb017e022423b8f0f1da20aec05787670ed221fc440875b0f121ee440384350012488c299cee3070e09b47298273013d10ee04480670012488c03d8ee3047e4df475e41c38a664e840ea840308c605b404481690306019c38286bf0d6602bc3b4876b110221bc3c487fb1002133421d80d903860254221802b006a0334160934127d204ca0e1c76b10de1fec3b48881100e118c0b6808903864f9c7308435259d4d5e76383871c993986231816d03861da44408807011210d478e41c38752070a21dc46308064e843b5886f0ff61da444088070ece21fc406874f0e0a397c21d809508860e84240866527cd10ee201846302da02249b893e7259e10ec32e84849cbf1c4438a859d02da1c14932934290030fbc1f983a107524e549678f1c8a67100c23182cf0112019c40081d5015e1d9c3b4876b10fe2204437874f0f121fec9ab84cd0a66397c09a8079001200fc9f38e6d0bc6398272fc0c502da05a40c180670e2a1afc359940902660cec09c8079035e010472f45338112019c057876911021e2406580bf02da05a49a082df0a664df413884db1ce607ac9fc8e74a6af1dac43787fb0ece21fc3a7840308c63b5603394009003118c0448067281a20049ab80af05763b5c26d84cf1cea050476a53578196100c2318e14900311dc06580bf0806118c0448067280e02bc15b82bb278e3b1c1d4838704da0fbc726827310024d5c9f5540780ce1da43b5888110de1e243fd940707dd503623b84630112019c38a8713281a02bc15b82bb1d8e503e1c38458a81b11dc06580c50806118c0b6818300ce01d438286bf0d661da43b5888110de1e243fd940707de4f9c26686790d223a04a04940b026610ac19d834b19220ddc6724e819d02177476b84db1ce93a0679184db1d01502e06286bf0d66502409981470675502606580bf011200cc06e80e904e205e40ba83632791501e0b68089002a0ea40bc8363278d501605792890241500e05787670ed621fc437874f0ff6500603c800907dd4e5638292b3812a110a912ceb50cca336a784c76b10de1fec3b3887f101a100c9f285e327823b2275ad2bb19ad082e75a808900ce082c77a8ed304861a1c9164eb585660af47644e1380ce01d476e8ec70486178c95947b7807a02743ae8881101e49d23d2c32b0ea718cc60b43a780e60b0c06641718f121ee4403922482db05c40b682b706c63ad423a940128060e9c243c46727e23c521d3c0950e0a05c423a844307563c2470983a1085e15bc0448ed1272a196c9d08ef3048607c40218067081a01ec3a787510ea621fc440886f0f4a1edc3f78811045a09a413183c3078a121c2d4864704ee15542f783a6a807118ca00c70502e23ad423a809508860eac0b682b70112019c057876710fe203493a8f0927ff103423f53fd812a1c1422183ab00561c4c16180cd01a6471a788cf11082611fa75aceb508c63c3c2308eb4a7eb0e246434eb582da0adc0448067015e1da444087890f72201c75a93f5244a3c3a9faceb527ea3c3a9fdc2c30d014fd60b893e102da0adc0448067015e1d9c43f880d1e2a19dc34191ca9c2f022470b53e188f23c529e0c68709014dc603393e0a44b0224912485390a6221c9a2c8950e493ad60b682b701124f020b6c171011205b475a8ecf27ba118c9ca4ecf88c63b8a75ac705030611d42c484cd012a110c1d583a1006e019c75a934527ba09c40ea82c1015e1d9c3b5887f10de1d3c3fd8f0d1d9e4fd47684ecf80ce0fbc1fa83fd0bc63b3a75ac70508ea025422183ab07423b8c7708eb507fa46d20b6d37108ce4dc415f808900ce) (q (ReplayFast.packedGroup 6 0xcac08f473d88be032c05f80670a663c7476987cf0e7a39f2708c0cb017e1c140c18187006609c497c840308be019c70893cc9d7b3acc9398e588e7b022c0f8832b0e7938460459262900f3bb42f18ec68e6b03949b18e9d0e6a4e04403473581ca3a7415f840308be4d8c74485e30e6a201e97f8475100d1cd6072806726fa0e1c7438e47047e1cd2655c0e510973a74403c7231d311cee1628681100e039422f80c5017e0b140c180670e0a1cec74a808b056e48c40c380af1cf603743b5886f0efe047c75e832b1da1201e072847908ee117c05f8807058a060c38286b30d7a212c3e78e971e32022c15b9231030e39f427880dd09b632ac1bf92da9097212c06280bf058a060c3828e111cbf061c01982349c23212c9c080e508be0b1474682b70b75212e072847908ee117c05f82c503061c147088ed30f9e3a5c78c82bb0116212a708c47908be02fc16281830e0a38449188187006609c472f8e81856e0aec7634e5f8752023420182c500ce14cc057876b0cf221bc34887fb1d020fba708c0e508be0b1474482bb0a66177433c86911d35382e0489253030e009c0758e110199201e9d0847908ee117c06280bf100e0adc04582c500ce02bc3b5886f0efe382c72f8ebd81ca060c03387051d2a48c40c38e7b0066037408f83232679397e072818300ce1c142dd8e971e3248c40c38e7d01ba488a705c80701160adc22f8067015e1da4440873708ee02fc1628e0b011603949b1818300ce1c1474a8ed11e1e061c0f8843301ba03ac00c803f1ccd382e072847908ee117c05f81830e0a16ec74b8f191da6212e91881871cfa03743eec32b0fb9201e16280e503061c54382884b27023a34403809124a6061c0758e0b074e384606980d90369382e0728e8d246239dc38280910306061c0758e63007e4d8c033847708f21f3c774873b0866100c26d807907de21a6933874e90974e8416280bf08ee212c39d87cf0576117c16285ba8e7703940c187051d2a1cec771484b81ca060c3828e890e763b1a3e7c0e503061c1474b8ee50e774a6c0c345bb811a100c033928a8a67019c046928127c9121e1c48c7e88771f3c94b427ba5323bea105c45f2721070e266858882db4b7c76d40e58386039422f8463090e3bcc233846308c23c540b687051da23c3c12193dd26be3b3a073c3630656303a072c0e702da082c07281c30e221c4c34f8e131e29039e0e1820b1de50396105816d0112019c21d80e527024fc415884771e1e14cc77140e5841610ec32d81c302da022403387050e221c4c15880af0ece1da443f88810e9e1e243dc8ebd0d4617b439d8363197a397c0bc840d0026039c072826304f609d465d85a90db21794424884b1126221c41e88690b761ac465c8e0b0b96384239dc20b08761cec9f64ebd841610ec33b873b82da022403380bf01963b4415d8243015e1d9c3b5887f10de1f2c3d486790d0648b417282730f9e09b419192331dc510ee0e18ef284171cec105938125f2022403380af0ed222043dc87890ece21fc406874f02da070c38887130d3e3c242018f0d27823bb2105c1c30e76082c0b6808900ce075405787110e261a7c20181830e0a1d9c3b5887f10de1d3c3fd843b099a16247538ebd1c271a1c7094ebd80ce3af476d4ea79d4e3bea39dc20b27e2100c04480670e760adc05787670ed221fc440874f0f120d8c72f4ebd848601fa72fc16d0112019c9b8473b83864fbc39d820b08064e440448067015e1dac43787a90ed222043c4876710fe1f2c3a7816d1d8e090c03d8005000e19dc0bc822b0d060dcc172473b83863b74164873a841705b40e1820b2702397c38887130d3e3c2497c84030112019c05787670ed21dac43f888110de1d3c3c487b90ff63af4786c36302da0224033870502f232fc002801300f60b641314f098e0a4e0c77d8cbd0cbe32fa75ec7110e261a7c3828edd1dda1a1c6ed87230cda3ba49f284751dc93ae677c84db1cf1397e06584030112019c97d820b2702032c20181c30112019c76e82b12515384e3828ddb0cda3762105c1c31cbe075410582590112019c05787110e261a7c201816d1c263af475c8ed71db611d41b18f09259e3ad275ec7051d924e0c77d85e31975384e12c81c303aa384c75e8eb98112019c057876911021e243b3887f0e9e05b40b48243268201ec2f18005273605e2709c7231df5082e38981c3019602fc0b484031cbe384c136827103f20aa4139808900ce02bc3b3876b10fe21bc3a7880d0ff63ae4786847b04163b6c78e824325593c36201844909021a1c7864e139c263bb275ccec91d723bec0f693f8a6bf0d8c58a4e5f81961cee20181c30112019c9f7928a8387070c39d880788be118c243473b900e070c39d8e5f27e24e040b681830e0a3c4c2c28f1527fa3b8c1b18cbd1e2318cc787473b900e070c9c0808900ce100c72f935f25f202bc3b5886f0ff61da4440878903864e040b680890306019c382873b0b12161426693fd07de3c4400a93e28e771cec774535fa7f6070a72fc1c327020224033935f25f202bc40381c305864e04039816d02d2060c3828e5f01b203344ac87232735397e2b787231cbd4e16047809508b14d7e0e182c3100e1a029a1d35f03994a1e1d4938ea4d31c1465b522389b6048270ac6bd0d6613c438887150b3a1c1473b84db1b49) (ReplayFast.packedGroup 6 0x1ec1b18143050f160c934425b82863882117c76d10ba20dc3b488810f12117c7728e8d1dc63ba429a8573099a133ca058ee6830711e49f8416d81f6039642e877880f70b7c117807b27021f3c0b68705012a03940c1825b1e2a3a540c38035088611d49bc425b8e0a02540c18067091e0a1c0c3803501d6110c22f84751d4e0e842dd80af0116021c73b8ee91c9e49cc12d45bb8ece21fc406840327810e860338eed0f6e39b2143c0e50306019c3828e6f24fe3a7423880af0ed621bc3fd8287272a0e841d58e9307fa0fbc26684db0b123a62247c0e500ce48c493f8e9d08e202bc3b3887f0e9e0a1c9ca83ab13b105b623b93f080f70b7c9f780e500f63bcc74a8ed12462399a03dc2df045e4fbc03d8705012a060c2478187006a05b4221448fa7de01ec07280671d3a3a3c74492cb08e2090c143939507563a4c1fe93410e82003c116428788ea32aa03dc0e50306019c23b93dd272a00d41d5921b1d263a3c74a8e8924fe010c1fe824300f61d3c43f876708c602ba117c2871e1e16ec117828701ca4d8c9c08f150c663b8a117c2df0b760a1c0ea8e11246208bc72d8ef2845f16ec0ea82df050e38442478461261609cc04687050122060c0c380dd24a606249188067015e1d9c3b5887f10de1d6c3a7877f1e121cec11793d10136393403b829b25ed08be0468067015e1dac43787a90ece21fc3e5875b04e603949b1824305c219741ba822f000e07b4195809f1ce60a6c722473b80ce39e47678ec8891f123c78a42878b760b7c0729363050e4e0419692890e0a02440c1818701d64be495b80670e763b9473487b7811600fc915473ba5f2019c04680af0ece21fc3ca874f01ca4d8c38280910306061c075925303121cec3db86331d7a1cf61c481c68e6b1cf4741432d9dea3b743198efa850f16ec0ea87350e0a02440c1818701ba00cc35992310d7a392c3b185bb03aa1cd404892310e0a060c0c3803301ba392c95b80671e1a02bc3b5886f0efe382c2dd82df03aa1cd49188f0d0e0a02440c1818701ba4adc19687f7261609cc1434f0d8d7a1acc278808d1e3a39f478c92cf09b6277a143c24300ce0a1c917922d0bc64aec1b98e608fef3bd49928e791d72023496d432d8e6a024491887050306061c01980dd1c964adc03387f7279a0cb477a808b03e24b3c9ec4e4b819609c47864735a56e039474e8e971d12023472545bb8b764fc439a8ed105be1cd4708923127de399c16f8ef29ccf4fcc73d4e638a6214ac8d247358b764fc42dd873524620b7c9f7868105921fdc77a8e5b9da64fcc73e484b8b2213b23fbc3a908d202349f787050122060c0c380dd2462019c05787670ed21dac43f888110de1d3c39b877f0f521fdc4258e0b9cea4b5c090484b8e0a02440c1818701d60374918806703e2006401f8e651cb6090c19592328fef1c140488183030e03ac76e8e6325a23b1a3b1c589252e1612299c4690a651cd62dd80e51d2e4fc416f80e51d1e039474482430d020b2474681f108d202341588067015e1d9c3b5887f10de19dc3e587a90d061d8c17245bb85be060c0338705017e0314065845f0e6a48c40c3803301ba03ac13887cf0b763bcc7878e7b1cce023405787670ed621fc437874f0efe4b4408f92dd1da116ee16f80cb017e1c140c18735030e00cc06282350b751f3e15b82b11db91cee0338e63007e4eea2ddc0cb017e1c140c182df0e6a061c019827101d60374918845f00ce4fbc3e7808b015e1d9c43f874f0b763bd476992d11cd116ee22f82df27de032c2dd473581ca117c06580671d1e3a5c74a82b1011a100c94542df8e76060c38a87050e261cd416f93810586382c944809508864f0c1d342df8e6a03940c1870505be1fdc04a84431d2a00d40c347f785be1cec0ea873501ca4d8c0c18e111c160b0478a8f111dca123e38280910306061c06e923101ca4d8c033808d08da18cc76392231ced0cb638280910306061c06e923100ce3bb47928f0901164ef494843258eda02ba16fc73b03aa1cd4072818300ce1c1416f8589099a212c04a8443006e00d41d083ab24363a4c74e8e892596010c1fe847107ea1fdc3fc87ff10fe220441c87ed0e6e1eb41e283c326ca03949b186450b4a381c033927f1d1a07c495192eb0032091c11f832d064a123c920484b8e6a1c140c182df0b1213342c2873b03aa1acc35e884b24624a5e28584ec90974adc07280671d3a3a2474b92890bc60ea49be83f51d0e1ffc0f6823f10721eb411642df8e761cd407281830e0a0b7c04a8443006a486c42542df8e76075439a80e526c6060c95b8cab1c160b049e6808b27aa0a1e38280910306061c06e92311d060b7c1438eda9c171c543828e0aa51303949d34e5f81164b6a39ac0cb018a02fc0c187050e6a4a2472f8e10a5131cd439d81d508be032c05f818300ce1c147089231030e00cc06e82711dc63b4473d808b24470cac9424f0d88be03949b180670f9e022c057876b10de1dfc78486331da63b3c73e4f0980ce3a0c7678eda8f9f117c06580bf00ce1f3c7638e77011a0cac057928925cd38460728e948e6b032c06280bf0e76060c3828735030e00cc11a816d819602fc3828183030e00cc13880dd2462384423a816c8e7b18cc73b416da5f2117c072936300ce1cf4403808b015e1dac437877f02da019c2f18e831d9f))) (q (ReplayFast.packedGroup 6 0x1c543828cab1c0e1674954822f1d421edc76b422f81124fbc75d876b10de1ea4388839d0d7e1acc7058343087614d41178ec1047a08aa705c08927de3aec3b3887f0f9619e43418e0b0a6a050c4034e0b9d5e3b0411e93ca9c0f01ec7138e2325ca01ac1c4922e99571c5438287111df214d42ce8d0f06ee32da0bbd2a502ed2006064868082ef039c03d81771c6e2004637c1551df9200677283631dea1c543828711073a3aac1c4880118b71c1463f87150e223c642b88c7d26363202606c71102aa0e6241bc07b1c5620dc77c41cb83962a7454a879b08624cc24ecc6bf0d663be43b7c535100e10ec0a18342890f1c5438982a50362121c1b1876f13b214d4757935b1cad27663828c7f173a0e2413c8e488edf1c147528e511df2063429a8a80890f1c1476e8e4f1d463ba40c683890a6a2a521b0c07b0e0a38a47158e230b060d8c243417781ce0d840bb876f02aa3b323b7c1771d8e0d8c0738ec90e2a1c14388839d1d420e2463f853510023b5a0bbc0e706c24fbc044870500d605dc4ec84790b0a16443908c0d06c607c462d827304c61efc41c876f1d75316e06a81df2579303623c87050b1213349f780891dce1184057876b1dc621bc1d483ff2739276603593ef0e4227641b181f1106e118406a8089015e1da444087890f72098c13992bd24fa062473580e102e5276677488378a6a0554403c6bf0d661c4419d8399087505de073836127de1c543828711073a1c840bb880188f21fde2c285890a1616820bbc0cf00d602243ee836303e23aec3b488810f121ee41318273257a1fdc0c4817702e6038c73f47f7819e4ae23eec7110e2a16743828edd1d463ba43dbc3890f4b14d46874361a7de022403d8e271c5238ac035846106c607c405787690eda220442e87890f721f7c131827304f209d470c8e25011e016c1b0927d01a2386c05680e1031205ca1b0c36300f61c5438287111c460a1c1c484790b0a162499f85a10656139470f40e781ce02ec06383611d2e3a24046806b05764a949d38e9d26fa0e1c136846d1d0e391c13980470a591d8e31993a48e3f492c57f45df8a421682143c7110e2a167403d82868b7709041ba448f8e0a305462d816f14e10d8635980e701924e8406380bb0d7e0d847698f1d259e123c1a18e7d06563054637836306ee197c7728c29100231c2247c1c127a50d8607380c92742075435992b72552022435f836106861c8404b83870e3e123c2ef85bb26ad177e19585df06c639da247c48f0ea70d8c3a9471fa56e022403d87150e2638fc76d8e831e2a4e6c19580e3182a4b6c2ee83eb1e4e30242b9c41f08a50d8607380c92742075495b92a901121afc3598711037207043b18573279a4df40a1833b073610ec29a8ec11d5e0e1c72b804725810d761b0835d0e3e46923b1c07b1c7e1cee3918e3a81cf039c1c387218e261c5422c452da57e027a117c5351cfe0cac76b40e78d66039c39093a70d7e08bc1a183630a5a3b4c73e8f1d259e0cac60a452d8e42039c9d386bf0d6608bc1a18e8124fe14b439d87050d661af43b1477994c20dec53c473b86c61cec95b92a90ef2177c2dd8eda8bbf0cac73d8e830e6a177a3bcc0b9018a1c543898c17182a18cc76d8f150bba11642298f2700a246e239dc07b1c4e387c3d28e3e8a5b0d8c35f86b3068615cc3bc85350a5a3c92390c0e7274e1afc359822f06863b947638e770656123e7768e0d0e0a3b8c4038c1518b631bc1adc36106ba14dc297871f0c6218ac8d240e78d7e1acc117834301ce3a5c7468e891cde0cac9a686350c5e381c38286b30d7a3c2c74a84f11d32136c6068c4f04b71c841ad835f1cc5039e117825b0d7e1acc1a18e8124fe3c2c07386bd0d663c2c27893a106c6123c3bc8e7f0e763b4c7878f190656136c60647798876079c934473b8d7a1acc2788e7f0a6a3b5c789832b181a134c0ab8f1e891f117c95487150e2216749348e7f091e038c7698f0f0fba3c62247c45f0a6a39fc76b80e32445039e35f86b3068601ec3828e271c3e160c073425b8d7e1acc1a18ee51d8e39dc1958e770e0a1acc35e8f0b1dc613c477484db0a6a313a117c25b045e4e9c39d848e8bc30d8c236863312da16ea247c48f027a01c438283630bc23b4c7878f1d0bc61c8c75a896b1e321d1c2c48c8506f604bc60a45e18e2a1c1438885730b0a162427285a08ae70d8c2b986330e4617822b9c7150e223c9429a859d0ae51cee117825b091e04f412d822f091e1cec0a18efc8e7708bc93f825b091e3a041b192a908be16ec22f80b91db63acc0f880af0ed222043c487b904c609cc914817301c204dc73645bba71605c22b9c70524c914b631985e0891f01ec7138e371c7e0d8c31985df1c6508be9d0822f00f6123c09e8e20891f11e4117807b0a5a123c09e8e3a891f08bc12d853508f21c54382871106c632dc0a08596845f4e84740822e88870d8c38887150b3a14d4934425b84b649fc7728eed08da3b1c0358e81015e3bb42368ec700d601ec714876b10de1fec77183a9100e0fc41ff81451dcd096e03d8e29027a0b1403d8e2901ae3a3477280711d021c543828711045e3c2c066859d1dd214d44f3422fa55211e422f80b9058a49fc057876710fe2034117825b09061a0c17c43a18a6a3bfa16fc4010909096e388871508f2167403d839b04b6) (q (ReplayFast.packedGroup 6 0x11b477180d700da02bc3b3887f0f2a20341368683090a4e0403983f707f2020c02b8ee084db4e0475180d705860be41c2932f2792071a131d38125f201ec71f85e11c5105c607382c302e211e4340417181ce4e040b88ee506c601ec71b8f190e2a1c1435987110d7a167465b8571195a139c0a284f082e3039c161938124fe05c49c08073276e118438887150b3a4be414382631e4a3ba41b1863303de25b4977826884c7110c9d9417181ce0b0c9c0927f02e2035c136827b05c6098c17882f904e61a0c34882e5015e1da444087b90f121d9c43f880d1dfe14d41c08ee305be3baa172c2c301ae0be4341938105c609b438887150b3a02bc3b3876910fe2204406878905c90e061b193ce85cb0b9479182df1e250b969c0853508760ccc3bd926906c63852131d38105c609ec136826285c70adc93a8ee90a6a0e0213dc2c308be1a02136c7110e2a16740368ee306c6256a131c711073609b406b938124fe02bc13d86830d220bac35d87130b9e02bc3b6885d0fbe1da444087b90ece21fc40687110e2a16749c08705050e0b8c29a826316b90b8e161938100e63ba41b193ac84c71c1429a82e306c607bc131820919710b8e3828eeb090a18346e342878e0a3adc76083630a6a32da13dc76710fe2034388839b04da035c161938100e61c4c17a82a700a2020c1fb847e84db01cc1a5932882e301ec7148363050d039e073817104173a4403d81551c41039e0b88e9701ce4fbc7478711073a3a141c4820b04da3a743d38e8e84db3a24230808d04da01ac057876d10ba1f7c3b3887f0f960e249e582e304e609ec7468093234509ee9a6825d070608a4642426d88f24c3a105c0e702e23a249f78e8f1d0a3a5c046806b1d324b54057876710fe1e541c481cd1d0905de0378055010505c603d8171074205dc073817127de0224136827b04163b3403586871d761d9c43f880d2395082e0b8807b25b2022407393ef02ee05c438887130d3e09b4236820b04f60b940aa807b0d7e1acc343813f0686387c195835d86ee306213dc27b1de1082e073817702e20d7413686bf0d66082c297833b1dbe14de1b187628a5f1c44389869f0a5e09b61368f0686bb1c449f78089070a0e64136846d06ba09ec172c155012601ec713806b015e1a1c941876704e621fc13787cb03f24b94172435d8e220e6413687130d3e0d74297c155091f01ec71483630c664c621aec7110e261a7c1969383244909ee03d81551c5509b603d923c82e305dc07393ef01121afc3598711073a05c405d80c704da3b4c77a8f1d1d5601ac1c487cd1e3207041a18e7d262a0cac60383630ce6197c772867505c509b60b880c701761c44073839d02ee1afc359827b03820d0c318826d0f6e0a6c2478ea11c123a947598e711d3e0cac11e924b06b9123e13986bf0d660d0c21d93ef0112123c1c49315086214bc3a98e7500d214da3a9d31500d614de32f82e28a5f3b6c762806b047a48ba247c6bf0d660d0c7648e0f1df64c941ae9311015619b4247435d887614bc29b835d262918c635f86b306861c441ce93ef0ede18c47508ea31d6639c419587528c6310ec297853701120e2498a84310e6a01a4057876d10ba1f7c3d286330c6218ac7068ec70656385c60386db26c11e9676d8eed06564cfa3b7c32d27064e9213dc71101ce0e7403d876f13b238aa0e5c70518fe321c29a86331e4905c6073817727de02240b88ed31dea3c74755806b071207343cd885d0eda460a0b8c71101ce0e740bb93ef01121c54382817104f61dbc0e587a51d423acc3fb806b1d62024c065826d04e60a6c3438e9f047a48b21aec6310c560d7460347a5a7de0e243d28edb0f4f1c44389869f0f4d1e961c4808900d61e9423692548f4b01ac1c48089039a1e6c42e876d015e11a478a41cba7de022438a870503621edc0658589099a072c7508eb31d6201ac057876b10de1fec94f8ea8839702241c487a51c9a063445a81ca8f4b022403581cb031a396423680af0ed6394c43783a90bc61fec1fa41cb8e0a072a3b7c0e702ee1c441ce87150e261a7c2ce876f1d663abc29a8e128edf1c44389869f07121e9c38287a51e4909ee388839d27de022403d8e2b1d9209ec77d876f1df2201c02880cf00d601ec715806f1de63aec1d485e30ed621bc3fd808307ee0fc2403c06b01121c14057876b10de1fec3db80cb0b12133495047b781261c4c936826c8edf1afc359876e82e31c44073839d02ee4fbc0448713059a082c117806f0e42023c06780cd08be1a7c95487b706c63aec3b488810f72201c0f881711db5201e06780510e2a1c4c13486331d66114c1c491bb19121a2c79347b79dda3a8c1c487a78d0e4a32117c07b1c7e38a4711863306c64fd2105d3ef065a3b2476e938304f63bec4b68c8706f605c444087a725d63bca0bbc07b045e05dc10583a198de38da0bbc17705922002105c71301ce05dc04982c904da09c40fc82a9045e034401493ef0112082c0668479255220dc3db81550742201a3dbc2c9012609c40fc826d04e601ec71392e5261a48b2117c1770592024c13881f904da09cc07393ef011208bc7698ef51d7e3aac035823d0712082c917422f81ce05dc16488010e26024c164826d04e207e415481eb005209cc9f7808900f6082c1178479019a033c7038e2a845f1c441ce93ef0112) (ReplayFast.packedGroup 6 0x82c143c78110ba1db41b0427b80e60b2c06682331de611e41918eb925b5096e046817127021f3c073923104b60a1c2348e7a84b701b473d40af811a48c403d8e2b1c3e388c034838904b6386c06f80af037e38ec2359254815f01ec9188e1f00d2023438292530312071c3cc879b10de21743bf876d024202bc266845f08d6162471d425b80f638a47158e050e0a1c4c98080eb1c320a9490d8279262e2ec40df8b970c5e18d412d8e3a8397039c91881cb02e201ec13d8e371da63bd47558e7d029e0cac1c48e692686082a13dc0e724621afc35983430e2205c41ce843b27de05a499081cb011a10c4143827b016a0b7c057427b81ce05c491886bf0d660d0c388839d087605a4990843104f60b94037808307ee48c40e593ef24c20d8216fd231039602443829253030e062406e82de86c3023475d42df8ece1dac43f886f0f2a1dfc08f832b1d921cf47504287a46239c473c838924a909ee21d8169264210c404693ef2462072c03d8e271c56387c711832b071202bc57f876b25ca21bc3bf92f30417037c08f417182e20b0c03980e724621afc35982df02e201cc1a3827a82e3039c0b881d3836e49cc390418380f638b20b8c0e724621afc359834302e20b940c181d501ae01bc0b4932101221c54382808307ee082c1c382c104e200cc0c281b5265e053c17c868303a63bf2105c0e724621afc359834302e2060c0ea816926421c441b0839b050e1aec35f820507021c44389869904150e0603780d705ca020c91880910d761af4210841f02c20ed4075803885cb014c1c0420b81ae01bc918871305f60a9c980805102c2020c292820a850f05c406b87150e221c4c02a82e501221c1417c8287018e4c221c0c0910e2a1c1499a436182e2053c35f8361063d082e0e580510702082c7698ee51e3a3afc78d81f10116119c2ed85ba8417072c046873508c20e843198e6d01be082a1d0cec71dda3adc775832b0bb60904730438181ae01bc04186bb0e26107c2e9862086c31c440b88715029e035c389805506a20a1c172c6992376114a143c71505f20bec063829d036a494a105c1cb011a1cd423080af0ed621bc3bf811f06563b1c3198eda83071c54389940f0305074e046820a83070b1407392310d7e1acc1a1817101ae01bc38a87110e26060c0e9839b05e20a9c980805102c209b60418267883a114a0e9c1710d7e053c18f418381ce48c435f86b3068605c406b82c51d02060c045816926421c4402a91bd07ee074c1cd82f90d063bf4105c43b039610c48d841d3858a1c543898351269e11620e5c06900d639d20c1d2311dca3b1c73b808d00d60cac23080af0ed621bc3bf811f01ba200490d417182d24c84918809100f6389c71b8e1f05760cac0b88e3f0c6638a416082710066486c0df873a82e30234035807b058a1184057876b10de1ea40b8823103d607c41388e2882e30b1403d86790d2238f42ee8e3281cf039c9c08171274e060c10593811d0a3a3415b8e8f07120b2c03993b71d1e3a5403682cb27023a3493f8e8704ea4bc20c1c1711d2e039c9c093a71d2a11a41658e8d056e49fc1368e9b080201b49454171839605c407386bf0d66060c0e98155027a0cf413382871e0d099e16580730d7e1acc16f41d382e2060c1338c0c8307072c1b1826702e2039c9c0807b0e0a1c4c71582e503a6060c58a8c7f05ae2e74151835b83ee0b8a0c1c07b0306160a0e9c0e705c600840e942e580f638ac71b87110e2638fc34f848e83a74e0439080d1011e01ec71580730e0a1c4c16582e303ee38941518275015a2e740e991d30b050b8e165823580e608d2143c5371df9099e073807302e20a1c9c092f90396099c35f86b3027a055419e827b858608e2133c363270249fc03d8e371c660ea403d8e3f0c6611b406c82c304f60bc413982670f7e20e44048436850f05c403d83a101ce05c416180730d7e1acc0e58287027a055416fc33d04710a1e230807b1c661c841d4807b1c6609b471e840100da0d8c15b80d905864e0493f87050d761c4c13d82f1269e09cc71285cf03de4dbc3dd886f0ff60fc434084790b062c542fa8cb884f701ec1c78e2c84db0b0c93541cb81ce05c403d93811c52055476f41718e2205c41ce80e72702072c77a8eab1dca0e241b18c8718b6060c78e82638cda3212117c1f7043d072e07381710e220e74117938104c609b40e5827b0e2a1c1438880b501721fda13dd3810e220e7413d81cb00e61c5438286b30d7a020c14385a10afe13b40a1812f0a6e3c1a143c7050a42143c2bf427b8e221c4c34f87051dba3bb47068ea307121a1c6998d1706b632220e5c7dd08860d8c77c8eaf0712072a136c7150e2609b2131c0e7059605c4388839d045e4e0403987150e264fc405c8479090e014433c82630d4508be9c0807b1c560d840c1822e84c715cc041417184c60b8c03d8e3701ce05c478e93811dca4be4161927f04f6119c05782df050d0b8e0368f0e850f035c16187690eda220442e87b90fbe4dbc14393b485bf01cc16f426d80a2015c22d426381ce4e0493f817104c64be4136836304f60b8c95b80af00da25b43198f1485c7035c16180730ed21db4440885d0f721f7c14382f104e64dbc16fc1eb04690a1e1b180d7058601cc17593ac84f7035c16180730e220be41cd834b047109b69c092f91dda))))) (q (q (q (ReplayFast.packedGroup 6 0x38ce43a88549c5f21d43794e2d811a022c3278a09143238ae2d2863c9c531cc438e4e27891a14fa3ffc06b0ffe4abc91f92b5001e08b2712c55f0a9d1cee2f3879b0e751e5e0e387970135388e95983ab238d38861d4840710d30fc4434807c9c3f064c04d438385620e2498f82330705386e2b381b49c33010c1fe83f11c2f21a403c4e159c2a44ac20791249c2b0ff420291268af715ec25085489c2706f4077817e9c23196422d459f8a4216662cf87190b31383e04d879703913836078817e9c1747348f381e89c13035c02b91ba9c0f0cac08f4e058942156c2ba8548834303ac0db81a102fd32ae10f830b063531be024809e98b70154210808282e305c41164c0d8a52162257fc08f0365276604582b724b925b62b28452916b491c1164395872a1c721c8c3910e39224e0f6866f248e08aa447c3090631223617a888b8e5e0e6a444c4650f91220601e8880910f00f4206884c910b1944441c6970e3922060c6809c8d271944349871c90ff0b1434882f4909b213403c48778ca21c72437c6512351140e2818499242d21b61d183ee90d703a40994867839202743cbd2cd0f2d21961a083e490bb08b400b83f090af1ddc3af4851a44211fa427c75f013921363a892cd013921263418622908715a4262484187ca19548e8483b8242493411848398fa61d4a41bc12124f61dca092c4db024920d63e49258905712c407e4829a48a0722413c5dd10470e8c1f8481d8c921d722dfc1fd0b7d20561ea8655092e1732405c5cb07c920262b281e886830ebc1d686c686730ce435c8340900f4aac1f847bd8f7a4ec41c1452d810e14b21bac06b06e920160358e608e8301b43a04803822246ba400c08b26dd1fee23284848fef0ac49e547f5811a4a1a3f7c46b25391fae04393748fd317b48f447e388c64f9a3f0c08727d51f7e20991e280ef019c03b407d80ce01f203cc06700f101fe033807e8b7b1b2c2de45bf8d9616fa0b9c08902e508ae035822a813f021c04f4265811609920bac08902e905e6044817887e301b41f8409b810e026a21bc08d086d0fbe03683ee87eb01b41fa43f380da0fca118c06b046108b6035822c824b01a4092412180d20482091c069024510d60468434813b021c04e44b98d9a12e225ec6cd097912ee36684ba896f1b3425b4269811609a2378c6c90de11bd636486f4896b1b3425a47dda312461a3ecc36d22f5170636585c08b6f1b2c2db45b98d9616e23e7c87710991ece43b87b28f9b21dc420475d910e1d723e1c8870f851cde43787368f9721bc41347a390de1e8a3bbc86f0eed1f2643f938c8e6721fc39947c790fe20123dfc7eb0fd11ee63f587d88f6f1fac3e447ad907620d23d4c83b10451e9e41d881c8f4b20ec401479390761e4a3d0c86510ad1e6e432884e8f132194421473991261ce23c3c89310a11e0644988488eff1f8c415477b8fc620523b7c7e30fe91db642e88288ed721743cd473591021cd23b4c8810fdd1d9e44087a08e1f223c3874763911a1c3a3aec8850e1d1d4e441870e8e87222c387473f91121c3a358c86d0d611cee43586b08e73219c35840198e86006239bc73900311cd639b80188e671ccc00c438180ce0e02390c0e3023f01a408f467580e64cf2339c09323e118c639391f28c5f018c8dd423b80e608ea11bc073046d08e6039823884e3024c138426b812609aa137c09304dd152e382854a8a9b1c142a6454f8e0a153a2a4c7050a9104ce0388132815b023c056408380de020a0c0c091030105fe048817e830b02440c245518e0a15422f0c42f015d16ee02a91bc8b3701cc8c0458380f638fa2b9c07b1c7114de03d8e368a5f01ec71944eb80f638ba247c07b1c4d121e03d8e24888701ec70f443b80f6386a218c07b1c310e8603d8e3c870f195438e4381a6f601da1b0c08901c2062c0b9432d90ca1f1a172c731232d0b7e32c82a2850f1b9437d427b8e624662136c65908a5099e0dd858884b716142c384a10a9d08ce41c87e083a7303c1bb8c22839704dc18d41878fc6202a073c87f0f0d02be07381d3015e060c07382e500de02bc91887150e26061c05a80830e424c041338160830f039c172806f015e48c404887150e0a1c4c929818701d606d40b080cf04d905c600c873f0f5902be0b880e700f602bc0aa8e37011a06dc92981a1031249cc918807b1c56387c70c8e1b056201a402281cb01361d7444087691d75072e03d827304f24c2c71440af8e2205c41ce80e7246201ec38a86b30d7a02bc71b8ef51d5639f40a7838902b63c5c0e581bf1e32166c27584d11a09072e78b92311cfa39a406f80691d56494c0c481c70f3221bc3bf8121099a13449ae8f18815f05c40e593810f9e1c441ce80e7015e053c0ad825b00d209ec06381bf05be08cc72e8ead1d5e037c268832c84671acc91886bd09d61c4438a859b050e0e2411942df88d64f5a119c069011a02443828233030a062492b42879dee3be42688d0506ee32b2119c06900e600cc06e823306460a1c08f427b81ce05c49c087cf04b601a40488705030e0374230827b05be0cb6143812085bf3ab426684d126ba3aba13dc0e724a606240b88711073a4e043e780af04b601a4046827b0712495a13dc0e70e2a494c0da80cf0e0a02440c380dd006601a4046817127021f3c91881691cca09ec19693210646) (ReplayFast.packedGroup 6 0x1b94367835906fe29a21acc48b06d2081c1bf8a49043229bc1ac87078e161c1c504c5a3248127be37386b913de0dac4fd837f14e127be3738c1506f627ba4fdc355263927be642872b06a633144efc1e70735272e395871c92d3158c38e493f8ac638a2488c5630985231637386170f231c9c37e46a58942152a2a0c0eb02fd06764b488c51cca150442c8e3b033915063c88a211c6e399c2a0819d8f5a1e4c4f78969118a0224043819d038a24444fd8e470b4115064f786a513961b342a08e370ec515063c88a21011a022c488854113be24fc3938ea8927f1e44510893f0e05277e3c88a210c36187450486491439265635c92048faf1cac40d46a58f22288428e86a50ad2277c4ca8a088d4b27bc71b87630fae1a924f7c969118a1e4451085590aae272c4fd89ef0a2a126c90b85408d4b38dc044808b0d4a396a71bc9691d012866359871c93bf15043c88a211cf20f5c30d89b189861b042e649958c8a2862488c7911442148c4fd48ef8936485a418c49b09851f0623c867e8a831e445108e6713f61e4451087c1122215041b8836d118a26540f0881b86a60e6a3e0c9b11d7220c43e08a090cae1c7440d86bd0986272a3e0ceb911de47022a0c9b11d7220c43c88a210f822824365864d11de15044e58e71077a24fc72489de8a83130c2a08833065a38da49fc79106aa2882477c83113621af471c84c3077a272a3e0c79114420234043808b127e1bec30b8a1d11de192c16c828f0f821e1c753493f93623ae441886b70d663adc38e84c31cf2272c3d086cd1ce21d0a418c8310f2228841db893f1222196473789cb09820f7450489fb0e521c7471cc79114421acc50c86fb0c8a169471c85ed0b6e39d63e688549cdf24fc4888659136227ec40dceb90f222884394881b13de1c1438e481b8112023440d8e26927f20c449f89cb1d6e39d47374eb78c8e286275ac7270e3939be75c8791144227ec73787290756111c2cb8475272a1c724efd1eb0dfe1b944ef4e6f876e26c43c88a211c7639bc27a8eb49cdf26c441880f51d7227ec366808d1e2e39c472484bc9c771e447338a20927f0f7449f8e3b1411399e39489fa9c77193471b87c10f0e39ba71bc64d010e022c71b493f86e2399a418c9fb136224fc4e58eb90f222884044808d0e5220c471389ef0e0a38ec38e4e738d86174a724c7a70ec538ee4d8893f13963ae404680891062389c4f787051ce21b3432086591c7624443d08e490e8539c63848e730ca238ec32a8a1d1432215450485a50f9a18141de85b69c5b1ca438e48318f222884394893f13963ae440d89ef0e0a20cc3d08e2d10622872716c79114421ca4716481b90661e843c88a2110360edc1de8a091cf239c4418c8330f4202340458ea690371554418881b0f223adc5104eb98aca27ea75bd1eb1d6b277c3728eb386aa1bfa758c6e523ed39c650e86170b9a1ad437d493f8ad2131435b8791144227ec39491930dfe24fc1ab8e709cbb157424d84c48f233ac443993270f2239745044eb18f22282491d8a191d5f191471c4e83903220fc2db86ab09691506044808d0912126c24c89ef13be15c42a04791811a022c7418873247627ec3c8872d1d532874753ca190c77190c31d47918f223a0c439882f13f6391c753923b1cf21c72753c089011a1c1475489ef07ba3a9a756c49b099139e6046808b0c82193c73c4eab84320c7a754c089011a1af438284c913de3a9e71389ca9d4b18642e64ea381561172750c35106413a7e37484f09d371ba419e4e839d0627ea74cc3d709953a4e39885969d231cb42d04e8f8e861e8431e4e8789321312741c7910aca39642798e83136213ec4e58e8587ba132a741ce5909e60f5421185ed264d39fe184831c9cf71e1c3e04e5d8c1623ba3c8c7911cba272c2ac88c512d325a44fd4e5d9cba27bc24d87910aa61b4473d86f10de613cc261921707ba26c43048a089cf71e4472e89ef0e0a154c3848873247638ec73d871c9cfb0f742e94e7b8f2248ec4fd8709011a022c3968e799cf22872737ce39143139763c885570aaa39ea3c8c0f50112021c73e870b0f22067c73f47d38dd204bc19e47918f221f4c73e870b0112022c73789ef011a20b472e853e9cfb39f40868e819cca231273ece6f13de03d43648089011a021c3a98763105a1e4c713819f1cf539d61b88e7e9cdf39bc73e8651143939be73a89fb0ab61c1407a8e6f0e3a1cc44ca836f1cff04344624e6f8d921d8c3c98089010e39ba73ece750d9202340458e7d0ea61e1c73c4e7d8e2e39d44fd855b0da202340458a190cbe18ec42a87a110ea2264392856f1cfa180c50486571c92244273ec6ef09e6165a73dc8c50232272a73cca190c77197c31d4e6f833e23144b4ce6f12d139d673a89fa9cef1cb438e4e758c82156c3828e7392d20ddc71489949ce30dec4ca4e6f86fe24fc1bb8995068a39b639881e1073539ae1eb91ec9cd316c401c4e67821e2312732c36b12d1398e43d86f29cc3206c25b4e5d8d5e396e1b289689cb31b443794e578e5e1c72729c5b10b5e00e2728c7870ea5393624d85489c97023404586430c75389e2aa8e269c930da44b44e2d8e3a19047164e47811202342a9855b0ac627bc71389ca9c8b054c0d74e3fa6661bba71ec1f904d538ee32a8a19141238e6046808b1c5538de148820911dd)) (q (ReplayFast.packedGroup 6 0x47322a8c72b0df90a0610381b18cb20a9a04cc0990aa225e4496897506a2247c36b8f1703621b244838f1510e61d744ba8907017a02c4047809311ae0bd416c9025050244320d8c961036222cc2ab8559125122d645a807c925b026479189609253255431689588d5b444c81482792241154604c8907123e0d4400e802f0e5615444f786ad0dfa25ac494896b120e02fc05e80b1012a024c4ba88d705ea0b6411490eb21be25c433d863321dd24a630b8965043e235c104822921991ab605f80bd0dca0c148ea895712d61ab44b886810cda456a420c095011e00c400e884108a9240e32a83e4915f173c3618318913f08242e0483986a21cac789409986fe0262356c57113cd154605e8433805e08ea182c0bf0176025404886b70b0e154204cc9370132252c1a88305036222bc0b7918b12050c1e2848f08860b1cac1a880bf0176025404889310ab638142a6854f0d6e1bfc771839a81330d4404a80910d923c9c1b48f0f06fe3c644578937231a24a42ac80991262156c702854d0a9e24b42b784890daa13dc80787530eba1ea4448887309c21c9437785d91281026649485591e320da4364816f091a1d4c41687871c4e14ec235816f1252156478c889f06d2023c042809301223c8c4a3894304ba10cc804883901321ab418383050c721cd433193889e471594791518d8c5a24c40b7918b81260244845825d128546260f3839ea30f1cc41a889dea3031aac19080f509751ac6358917b8f4e12d2847c64f0e39420e2b684589e1f023c0488f0ea0671d7443986f4a01f0da4364887b0ec6463478c4f2786fe240a791c65127093c7e04780930cae460278ec51309853c5e74588d69d63023c04982eb1d6106c6047809103613c5632389709e17158c2808e869c5f38bc39f4f07817e02ec04a80911e2a161c2a64eff8b4a16e2745c6110de106c62b381e103611c3e24684b68c5b0254048855d0936153a29eceff1e2e14f477f802d017604cc745870f0a2218b2745c72b0c591c3e77f80bb005a04cc29e870e9073024c04883651d1620e2758c6530549218e43187428e1f3ac4316c37f129518ae3a187890b6d14f629e8eff1e163c74791836b0aa618ac8178f070e1e0dfc316470f817600b478f81328c5b1b244818f190e1e1ee41b2825d231118ae78b8efe8a7b3c7477f853d22f63c5a29ecf1d01263bfc7858f2306d6154c36480bf017a0254048867f230e157c7939189201e18ac847862d0ec61eb4391853c8c5718ac31987630e1e1eb43dc83650d5e1c8c29d500f8122403c81981392149403e048808f201e064c841813f214946261bf8942a30f02ec01681331dfe3c2c7918f1f82de3c9c04a8e051e3d460e15280bd01620be2710c4691c41460610c82a69ca3394431c517b8e36023c04982eb0549449e0b7825d21153c1e1a88f06a0ff1b0c18f502f8e324cb2805c60b0c0623e2507ca0f0c9219145134a0f941e190c5094f1d9e163bfc78e8f2386fe22ba78eceff1e4604ec0a3900b02823c72805c02d017604cc78a8eff1e4f0dfc4984f239dfe3c8c78bc37f1e2d3c8e7918f258e624d22791ceff1e3f0dfc49b4f1d82de023c048907f2016064c8174f1b8b760e7a78cc64712853c5e1bb89249e2b025404884a10a9d1f8601e807926e61f82787c1dd1e1d3c4e0ee839a9e23023c048856703be06c2785c08f01223c4409a8f0a9e23023c0488f0f821a06b2786c74b096d3c2e2b681b29e131b9437f4f0785fa0c6a77fcef71df33be439889609dfb02f405882f49df71d243a14e619cc21cfa724ce49096938fe3648e3e9df33be477b839b03ce258277cc91f06a20dec4a74ef7929e0dec48f4ef583fe08d2779d249023d3bb61618ee69dd71a9c35584e09dd3022c156931e9dcf07dc11a4ee38b22161a06cc0d9071e0bc21fac46d0752178c1fa4ee18bc60fca76fc08d08d61f2276ec2bb25693b6e2b284470e393b5e06c8ed383760332768c40d227d3b3e814804520853b2630486031ac93b1e32483589d8b17dc2fe85f11abd3b068cf86f09d7f01c42774ebd8d1a1d2443c4ebb9c2e0fba3bfc4ff0efe1d6275cc27901364d549b54eb7a6e6026a415c04d10551dd620784b10eea01e2754c0df01c63fa23bac77501f93a9e07892189d031cd43a84e7980d25012738c063007139be32a85d29ccf0ab40f7827504c939960de80ef02650bee948812285e70bec05b82f29cb715b405581b4864f1ae419392049c8f11e48d64e3b8cca17ec3464e3991221c924f7c35714e11c1e29191e6864f27bc37386e50d9e1ae41aa89fb022a0c6410383271c720d9c1b583691522298c5498a4d05fe122c10c8a3b153217d43834e398ef2081c1aa870b06de0dc46038c7d19022e5c29191e7043217b45878c830452168c1ac883d0f0217a42f383eb0cca31e430e918a9c6f29f41b78c7a86b3168c2dc432786b20dac3958355022a0c9c4ef8ca2864f1b3c37389ef06aa1ae418c872b06b20dac1b88e371c721b941938cad14e3079c5384e3993be3042193c48b042208dc10c820706aa29c40f38135162e330c11485f50e0e0c9c82c4e378e56277c5cf4a718e560e6a1acc72b06aa0d641cd4a218bce28763c0883c86b31ae44fd835513de079c0eb81e3029a382c2f68a830d7204544fd86e706b20dfc53343598d720d5418c89fb0dce) (q (ReplayFast.packedGroup 6 0x270c25e8559021a23028d6c4b90926054c7f18a0313f217f425c84f30da61bbc43888911dd601cc0378f990bc61c927abc3f91f6d12e67ab84b89c731bbc71c887089733bac7f18a0300de270c27d91ad09720fe47e344b980e63f8c50189c309f601bc8d68fa100e23db477583b70fd21bd443988190972122426b89d709da1ba492a51ad88063bae7f18a03092601bc7758f57138613ec8d691dd9f9e10348af51ad80de054c930516986ee257286ec06f02a63ee2775c4931eae3f8c501806f138613ec86e8eeb0b8d43761fb807300de054c7dc90f3082a452440591ad11cd3d5e08a84929dd73f3c8a2866f862e47742de45c780e648bc88145bd8826437224ac413082a45aa249c5c700de3d4420a904d207e104c82586f9092a280c453840d1e9e01cc81d80650b7a45a41ee89d7092627da2dec06f1ea210548268f4f00e640ec1fb880b23ba40d224ac5c700de3d4420a904d0826412c7a7807320760fdc015801b0a2e202c1f28f572069124e36a86ef10e621c441f874d1dd613842de8493092a01040f68e810cdd171e20185c6a4ab0cac49951dd847e239a7abc5b323b93d1e72e85888b8f01bc7ab85c71e8e229c26680731e9601c47a2806508c60bea7a3c07100de3d1c285815ea48b01bc03982bb1e953d1e2c88f548b8f01bc7a685c71e8e05647aac3ff1ea9171e0378f5700e210ec1fb81c502be49142c5858f0a2e3d3c92a85c70e39491603792451ead4a363fe92af23be4ad40068120a517169432285b8a5131b0435a84ec8f4b1e9443d5287818602cc34a86290cae0bd2941c5a30b6d49fe15d8782a4eb15a474351dd808249fa405c02b0036202a86cd1ad21b2010433781ed24e942062e5829d043d215e0c98856a01b4034840818f202140360c9818b201945a6062807100de14148b4815f1cba477293fc1ed047e19bc93ac7510ece083a939c74f24db49ec703526b8da21c9217dc32b05760bea934c5470b093a8e32c8ea2a4cb0ea421a4f718182009c8d481809e5b3cb4797818f1ee13cb60c9818b1e59215e04e885701f949060378087011a3ce42248fbaa3e30af41578fc30d223eaa7f1d1f724823f8c8f883f70df201bc015801b0a3a14444eb92690c2e4992934c8e71312030c059806f13fe0be416e8fab08064462932c9f907ca0fac930d23d1f7149767408078a4af01bc7dc84011f8149560378f5908023d42434c017000e21a27c4c5871f113dbe038806f1ede10047b44f8b80de3e2c2008f82a35f239c4fc9225235d3f8e8f88fe323ee031406085110b0d47c692091f706aa47a492b91f124a9495e29291f6a4830d4c92052558a4a249a929c64f0b9949360218079078a1da43a85241a3d247dc28880c5018201cc9129240913f193444f524b89161b7a923c2eb073d491606280c10b0d49062c390f89e9f3d3c201840d208d3d3e0378f5107f23d3a91ec403081a44ea2e3c02b0036171c1f2516f8dce0d342a84fe380de3f8c8b784151fa13f8e20184011fc548ce32b871ca2d301bc7ee840322d148a624584b4a3ef239c9198353237248a48fb523380e201bc1aa816502c604348e251b98dce0d248dc51f780e647dc87c438d85ba0e3270cc3a31c3143a6039806f1f3a433c12490e8a45f01cc03783ff08263e72915c9ad09ea275a8f9c0c5018201c42c391f30b0948a6499822913f1489649989f90452239a8fbc0c5018201c42c385850dca47ce25084eca3e30dec4bd51ed8aa21ae4395839b029a48128f4c07300e20ce28f1c0df1cf14756039806f1f32439c12490cca3a7090c11f90d2a383195c10c91bb9ce60c628dcc07300e20c2419f51af80e618041f59104a35b01bc7dc823f21b1468e3aa87fd08063b528cbc2af06e9464e3a0822c840b1b043628204a31b15840da518b87460fec1f750eb857a08b2339c1ff053219ca75cc0b9016e1a023c7c36304f21e3c0b9800500263ae23c7c78f0f1a4e8c3b08801000e026a86fc53502f13ae61568eb8a01f03440d180ac9e4f0ecc36346a1856a08c234ec69d0e2e1a8278cc1a50a8115ee2af843f0af53c5e067808290671e844194f1580e608d401780cc9e2721cc41f85b69e1f1ba43634ee3877a289e2d285b693cf159c2ce49b9868e4842429c8530c6d255e37484e6928f0c34085831e928719742d4863692530f2c1ed8038923f19341b6820905ae0a4a41ec5171cb90a0604c88b3107a250c4a089471276247c047809305023b1a48fc0991166247c41e8943128e24ec324894112521cac41f885f06a225561cc82cf0d19251e78f809892870dfc77c49318a4a188a41eceb1128e3c7c7588a13143e023c0498a0f126220f414083589263287c51385a90dc223e41148781125b19b42f3491f81323ac448f8f1f0c41247e45980bd005e08ec04c8eb106a224b44a388f9123e287a496c8b301323ac41a8892d11e202fc05e88f50cf619748ae492d916602647588351017e02f404a8093125a444c8a8867b143618cc8ae492d916602f404c8eb106a202fc33d80bd005e08ec48f892922b921863e68860925319744a1491f845243ea474ca230bf623fa459c5ed01323ac41a888e911f2287c2ff8601146622cc4dc48e991d2241e30885f711e123a62f68351120e23fc478872b0bf223848e188e8920f17b41a886130bf6288c4d988b38a4a) (ReplayFast.packedGroup 6 0x22f4465848b0daa13843d48e6289bb01ec07a841980e201bc0ae4393832648dc1a1432f9f2643a411f90d482eb01bc0388f6900f63ee419781751f06037c090928f0f3207240c4806f00e23da406f8121251e1e640608027039205fc0c58f768687064c04e417580de05d40ac8fce83571ba41a1417580de0fdc06080b309e605d425584b109f63f1420c81ab072615940f4835714050e4e481806f0a5e1c741c991c50b261ca475f89e288330fdc0ba84ab00de12c47e2890309f601c47b480df0ada106426e80f503691376279806f0a5e1c7426e856f1d7e077c91544dd80de3f442c991f7140510661fb856d120601cc0378f9d00e23da429784491f9a02343ef84610f463ebc1578e7882eb01bc03884f301ea0304013841909ba3cec0ba8f7703021dce0d1815e82eb01bc0388f6901ea106426e8f3b09e6037c29780c50166006c090877d24de05d4056865903561dcc4108837137e2754265816f08923f3486f871d1fa2164c8e748378cb201c4277871d0726164c8e2482180de113c2048fc48ee722f493a88ba835701bc03884f301ea057a0bac06f00e23da406f81210efa490c93784dd1e7613cc07a818901fa05d40268fc508923f3429a8fd102be1144037852f018a03040d5871d0b26161226ec06f00e23da406f84dd1eee20dc45444dd808a01bc0388f6901be01cc7ce80c1004e06040c480fd24da1dca20cc4f300e239744df84ef0aea270a197c07b00de01c47b480f507ee133420c832f1f9e13442048fd11f8a137441048a9808a063c07e48218aca01bc29780f5018a030438e8f4712051376038806f0b26057a197c4f300de10647dc85170a46056426e8565065d137603d806f1f7210640ac88fb1f0601c47b4852309e6037c0398f9d0b1e3f4426e8465104207243cc887ba51e381a410c4190e6201bc0398f9d1c6201ec06180b3032e065441082f91f5d208615788210d1238bc1c489a0904301944548744865f01ec03784191f0623ec29783f70166006c2ce871d0ade23dc48185ed1f8a0cbc0c481931e761964056432f80f6013403780711ed2037c0398f9d1c6201940e487990eee4a3c07e820b09160ee4194832f09c220843d487ab10f607cc37a88ab0e6d23ee037852f10ef1cb42b2887690cf064c43348f780de3f4c47d86150c1e23da47dc06f1fa628bc30988fa90af011442b49e58b9a1e9636084c8883301bc7dc80711ed23d447e784190df20d3c8d7441980de01ec0388f691ea23f3c3d284dd099a03d41fb8527140610641db85690992126c4f244198832185447347a580de133406280c10b0e3f4220cc6ef0f4a10627a8c4d109f23f8c5014f4f80de3e041fc8f829e9701bc7a58fc508163f4a7a5c40109270fe47e442fb87f23eb203dc2fb00f601bc2498f571f713d26038806f07f23d9a249c07b0926054c7a74f4587f23e6a17dc40d05f5259e142809e85f7100c03d84932276054c823407b85f6124c0a9807a91074a1c3d1c3911106162a03dc07b0f4611bc037840308023d644b3806f1e96172c7a4924500ca3d143a2c74509053d2e043808d1e5211247a94f4580de01cc7a581ed248a01c47a28065256a4ba47a8832b04613d4634180c5018601bc332867f1eb5259e3d1840305f610040378f5909261be403d846f07ee4364037924500ca120c4068edf0f923d4c04384491e511e8e17d849300f6259c0378f51082a413481f86f908ca01cc81d83f700ca3d5495a87710f461dec81a848321b31a0c31450358b66172c81a8041047e07b4107504983da08aa81fc073057640ea7aac087011a3fe4224904892cf0bec0a98492927b264c4b3837312793d3633285e493cb15c44f242fb892601bc17d84bf1e9a100c81f42fb80f63d54201806f00e23d9426d924108de01bc0388f6500e63e6403282fa9eab01bc86c8fb8914b1ae4278466f8daa1bca249c07b0ade43747aa922f114a124c33785c6914b15bc452922f82961662825c32b04553d567aa84030826412a7aac06f1eaa3d4286ed0dd0806104c8a2438788060ffc1c34f878ca2162a452c40307fe15bc75f807100de3db426d89d68973229417d44938ade3afc038806f1f9e3da426889d6870f01bc3f48fde80f70e1c2018493097201ec1c38f87082648bc8a251ad856a4b0a449c23f11253e4e167824321d13e1e398872d1f0e100c2c58f91882644aa7c3c4030b8e0abc121878308fb01c42099072870f01ec25c849300e201bc1c390dd1f0e171c7b483171f2207b491787310e5a164c2c58f831f5e08f41c4923908fa266a7c3d0dd00de0e1c1ff84630aca0c5c7c991ad00e601bc7d081ed00e23db4398872d0b26162c7c38fb3047a48e6157806506560e2411588a3247148be2b291ad8296168286ec06f1f720ffc7de4fdd8ca61c721c3c06f1fba0ffc7e8407b80f6124c037838702a63efa2c5c0c301660be21c3c493097201ec86e83f700de162c2c783f902a6145c0c183871f6d1786062806f00564e5429bc5e10a6d437603d90dd09253bae2aa870e80f701ec25c849307ee3bac2c5858f02a6145c1c3923ca1b300ac00d83f707ca16cc0398403082a4524879880b21b1240e015801b12053bae2018153228d0e1e015801b070e0f9225cc4931fc6280c77584b909e627e41f585fd0da6275c3778873103246b41fe84f30a0a)))) (q (q (ReplayFast.packedGroup 6 0x7cc2c9817083e7240c22c417185ee145c282858a803305d403d822505ee0a8417d80ff0802118c05783f700e601bc00c8f9f1e663e94046844f0df205c44418f9682e3037c0b882b11cf105c61fb844f00de01cc06280c1099a136c7d184470b0d006603d8175044a0bdc15082fb01fe02bc1fb815901be01bc032847d0a2e159448181f31f0a3e2c00c808d0752202c3d183eb1ef63dfc02581ed047a0abc0b841f387ee0bec17b847d0a2e01ec0ba82a101fe240c2b2850b08c602bc03783f507d60f9c26d84df09ae0aec25c81f3011a105c7ec41f388c6037c0378065263e0fa42e392850e8a48fc21c81cd03920ca4344868707160b740c58197232e4b0c0f987831c6a46923c1c435086e14ec4198638897301ec0ba8225054203fc2008463015e037c03284b9011a488a25cc06f1f621e8c7ed43f580ca12e200cc3f701be0314061806f00ca3e147c5808d0752202c7bd804b03da00649cb83f50d023e322c5c2f7044a0564150817500de031406089d709b63e2223ec17500f6229c06f80650576118c91144478a2e11f207fc2fb005603149ca82a1044a05d42228447089203fc1c887830b1601ec02282a105ee08940ac87a310ce3e2a2c5c2a102ea01cc03780651e66118c2008f410b161a0c3488745057a3d0a3c1c06f010e10043d18f4081ff0bec22483f705ee0a840ba807300de03fc0438f331e6e10047a088a70a2e202c798823d113903fe17d844905ee0a84112815902ea01ec03787831efe3cbc2318f8b008a01bc0398f7d055e037c1fb806507d214b4921828501fe3dea3c1c2fb08920bdc150822502b201ec06f8175018201cc0378065004e164c7998f3708c60abc73c85c709b6072479f81891e5a1df62a381808b2701ec022886689c31cbc1ce43e98efa0fa49c442fb82ea0a84270806f0b260bec15782f7044a05647a7807b01be01943c181cd0b8e0d44451478380de0a842c9817505f60bdc112815907123d3a3b3d36b27463ba22e3c7990f2a4a3c3e483e987d204822c9c2a105ee08941fb8f4b0df2164c31345bd83261e5a2c9c17500de0a8403d822505ee3d2c348859308e2138437c85e101be0fdc44185bd0aca229a2dec2bd00ca488a2c9c3f91f951386039806f1e8913761fb888288fb240c20bc58f0e390bde0ba840305ed0e3e75f89d685ef05d41ff82f6870f21d499342f780f603d4038806f02be08940ba807b00de0e1c1fc84631f8e0bdc1c780df00de01949428087011a3cf42248fd6871f01bc039832b1f410bde039806f1f42030c15782bd1f664e647f0422582ea01ec038806f003600a41508f6501be0fe423192571f6e089426d84171f560bdc022804b1e7242047c742f788fa01bc15083f700f601c47b280df21ba05d423183f91f6e089426d84171f560e3c3be92cd09ba495c0398f990306030c059806509c2240c4058f8f03da1cd41d48fbb088a11241ca8f39013e39e413991f105ed138603780711eca01cc7cc850506720cac495447d854201bc0ba83f924823eda20bc06f00e23d940398f99055e490473c422589ba0a8403790dd00e601c47df8591044a01bc0388f6500e60cac7cc438f854201bc03d80711eca037c0398e071f310a862018174841f456c8a786332221082e26d812082eb05d403d807120ce037c105820f054216448a3846500e2419c03990f300ca0ce415d832b11424a12150c17500e2419c03990f30656089619c8932841f01ec038817500de03d40b14175841605d415087831f221e0c1fb838f00f605d401f802b003611f406f8225092a171c12182af25a21d443ab92430ece1f4407f85bd03da105c1f285b3041d105e059801b09560f7407e8189015a09cc42482e0844b11f406f80730b26138420b82252209164e23e80df007e0fdc2e392d10e9e1d4493d92cd248603fc2c984132059164e4b3859281ff202c25580fe8f070564105409b850a026a2c9c07120ae037c703438f841605d4150807300e2056470a84e1081e41bc1c790fe89c301cc038907322060e3e12182af0f050a86150838f1f0d0cbe206841522c10a861c7806f0a5e0a843d1815909290a8606080b30ada2022105c17500f6082c85e832f217613843d482a100de14bc20a90c50f46113c2c947a980de14bc06180b3003602b42b68415218a1e8c34a82f489c300fc80884e110521d7c04d8273018602cc3d4482980e2415406f807310f642e22c9c40d218513860608027031205fc806432f80f601c4105905501be01cc85c8175044b49cc968420b8b26082c0ba807b007e0fdc0398071081a10540e4879925c21ddc03b832f09c24b4482d90ff044a4412270c071224a44bc83082259016037c25580fc841713740ba84150826082c2c9807b007e0fdc11280df10510896037852f00e241cc83a86f90ada220a105c59300f603d4038806f02ba057c279889b02ea01ec01f83f700ca103420a88c10a2e142c29184e1117622f4465846509161b540e486ef0f321e54439887125c24a3c3e488190e9a01dc25a84e30aaa082c45f822500de14bc03991050abe1be444147a986a20bc22c9c07b031205d420684150f52164a410c55f08b11ea601380c102fd164e0c5806f0a5e01cc032900d2112427c85390af089e112422890ab0f460234230909925a20abc93b44e189e6145c28585231176) (q (ReplayFast.packedGroup 6 0x3f862aa8d0e9fb740347f08fdaa01b35c46c784f91a753f8627b84fb1a893f6e6ad84f51b693f662d4865d0c7138be3648e2e9faf197c2234aff81222bfa0edc1db036a033c0af4fcf985a30ac47b8c289f97197c9354fc980d24a527dbcfb71bb6191c5f54fb78c86192c5f44c019802191c3218c049f67191c3218b929f6315ac087851b09953ebe3278eb49f5b190c3238bf28a7314e42b88d049f4b3af49934fa38ae21c927d0c1690a7d3e6e97a84269803380c3258c0297ef3004325864917ed30066fb864d1801016602c80ac9f2f31841bd8d189f2715c46da4f91a33e1bba453c5fd114e3d427bfc6451efd3e3623b869c9eab193c7aa44178ca6105a7c5cd7b0aae2ae2760c6451d82289a7c4c64d0eb921164228a2694430ef45108845a2f62112568c55915a13e1e2aa8dca95a315545684f858cda1b643924f83841246827c0c7270c3a1c0a7bfc64717693df67b093de9ef711dc34c4f718aca165a7b7c2f10d393db63c088709ecf1e6c2f24f638b461b4c9824e698baa173c1f08e689ec34e1c3514f5fa7421a8a143c511050d39263668e489ebb0edc04b845c9eb718245104f598a3e18c2793c3b11e4d3d5639386170d313d4e27b8dac9ea316a433686369e9f467c37a4f4d86f6310a7a5c4f7158d3d2627b8db09e8f169432281fd83fa16e27a2c0b925653d0e30a85fd16e53d0642a87cd144d3cfe27c8db0937700644dd497b803225ea4dac01913693cf616082709e7700cc01a827101964aca796c0c701923cb2774c6491dd13ce60158f388fcb1f943794e2b8c8a38aa79cc0c525650ece1d992b29e6f16a436987ab1e253cce3d388449e6311dc1648f2c9e5f469c7134203840607e42e74f2d84e200dc9594f2b8bee3b8c1c3c387112d3c760de80ef03013c5e27b8e2e9e2721cc37848a78da2229c42a4ee98c0640ca771c6d90cca1c92770c8e30d1a08f42f34edd9b3e19946cc481b83ae206a768c65f0cda37aa764c65f0cda366a344c4a50d8d125624a86889d8f15c46d74ec59da23ef275bc6451a353a8e396859c905320a40b24e9d9992238c66240298052030c138463f8b5219b431f4cb386ee32ca669c37719a53a5e1de91ea9ad31e5c6b44e9587c23a3e10d85d29d1b18641ea84269d1306dc066441785d6105a731c3e108b938e63ae8873264d38de1a583389c6b39d42dc4e318c8637ea70fc6d1234122e600c88b89c3b38cc31d49a78032269a70ac6cb0c8a16947474df99c0619246fc478f85621e3a116c5ef045905d6237817480f717c403d4e078db23d32517c06b1db9138e36a84e2908315944204a218c8a3b8a4f1c4711dc127562f88ec8937f011470f49678e5a1a8a400c2b710011fd623487f48fdf01b43f747eb807a1faa4a1c5631e39162e031858a87eb11841fa43e7837e0f9a495c1bf0ef90d0e0228342920715b475148fb8e5e491a182c6e5060923de321894291c717bc76348cb8e52470a455c089011a3a5c74a808b1d1a4e0474493dd11563a72460c705030a00d492880c9256602ba183c729060d22fe08689b880a3014478b48bd8bc61fa245dc47905920332455c5e3033922a62898596914f21d437848a383ee08ea450d19d051d226e3e1828e9107217c346487b8a1e13ba435c5f5041219341ac4867858608e2430c5f5041219341298359107e1ec2424d4030006004475d483783ee08da419c74f00f120a64358166901711dc404c2c90cf51fa643491928d4307c435047df9c6e0d9c1b58a908f530d9c1b58a9289c713dc24584e28f47158c26246798c0a19e23cfc403065d1e5e332865f1ac51e0e3c185f70c222cfa3c1cb450bf6359a24ac4950fd11d1606b82f88d1312543ef8fde892b100c24a46798c26183c5bb46778bde18143018d668b8f35847628d5c87d300f41f445b590c21a322c9c4130909162e14a85cb09bb07e410f44b98936152a23ec4670a59111e3688e38882f1cbc34f43f5874a10d21f4ceb700ed013e027840b0b6a0f121f3c47524d10e2e39382fb86aa1bf217bc72d1fb90a8633b80cb0cf108b62d18ec70cca2882112c2c30469083602e80ac832b0224071925a82eb022403684cf2502462a03dc6d30b463c4c3784065938613dc4eb401b8bc643aa00cc1750032006c201807100de0ffc7b6401b80e201bc00c822502ea006c20181591eb9006e0ba840300f60064038806f00ca3cac0c981c5003603d4460809b8ada06d2032c06f003201c40398f611c3a006c2798443044a05d403d83f705ee113c23184011ede1be44418a031ec60abc04d88c100ca06540cb86f513fe21cc344875c813701bc00c807100e63d841fb822502ea006c7b786f905ee113c22188831ec60abc23180ab121e01944ff82d911cd019645380650d061d12025c1930135006e03d8175044a006417b82a11ede1be41fb856500e201bc221802b0036056428b850b1eba0f9440585b31ebe012c26e8f62809701bc03880731ec207b423182af047a08b4037807100e63d8411e81ed009602cc00d875b0f2a1e7c4068343041a120c795827305b602b40c481ce845b49c411683eb11c50bde2018f4883e715a426441718aaa123425a40ff8e4a4654379401985ee01ec112806f02b20a8407f80af0032025c0b8871b0e3215942af8f710ada3cb4460417181fe0bec00c809707ee) (ReplayFast.packedGroup 6 0x15bc40c92dd23a64aec672c17119ca185459452bf8c9e4bec05980c3018a1a047b752b7807e01e2884d10922eb33c41bb8c9ca213014404b86c90da203fc379856f10e61f0c40c9109169a05c48ba875d096a191c244929f1aa145d6384829319ce0b5c59d5109a2ea3f7c884808d08c2019c15d91b0a527014432792930d2e112429b91a8a527193c22492930ace1cb4977869ea5270f7495b8d2325964a4a95bd2b71376172c02e808f25e54ade2e585ed252613cc7ed810d117e0c7c96f86c50d7215bc27352938bda11242e583b7021a22fc18f82630d8a2c3e2b7929f23a51c7e587871e84c74b7c13151d3a56e4b027d5cfab1f1e474c8664bc39a020ddc6544af980ba0edc028808f0c9e02ac94982cf01a60bc42b6844907ba0f3c061853725ee39dc97392fb040e46ac083831b117e2be424a8b8317862bcc5e482290bfe4da257cc4f31c8a05f495f8af917060dec5d54af9a60a185457c52bfa57e2fd2980c401082a3ee297fc1ab0a4d4bde0289293089214dc327869723511a263748688a52711249494af98bfa2be2949d2f70c9e02ac351872d0e321c4434e805d076e0144047890d25f617141ee83cf23564b9c94988bf25fe149c24a8b8306fe2e6297fd2dd094a04a436384ef0d9e13cc97f930117924c165ff860115f54c063798b4d10e620640b892d517614bfe95f92bd17794bee2e786c30b5e16c418f92f9820e00e2949d29308f206fc0be8584a5ef172c055805d011e2434979c3cf25e342bc973c30b061a00e2187c30f25cd4bbe34780af0e3922960e081648203040409484a5114a03ca95fd2b7257e2eb2975c6c91e6d4b76250929e9f574b747d552e7862200e2587c37b06fe2c3a46fc01911bd4a4e23c929304b503fe36880fea29b322c1bf8c2e9f7b453487b91451f7a455c15e85e30a650956035806704aa2362972c3d1021e111e4a3831f061600e2131c44725ca0dfc13152e5985619b4614426384c6321a96fd32710e20ddc1bd8891182e3e1460a52dd849208f47cc52d99f824b5e890824321f504262b59185007204242624e778ace39da96ac37b06ee3042909c6e924254b460559082a59f043419052c986ee4b22965cd2319ee13ec67352c383be166295bd2b70de94b0695d92bf8dea21cc40c817118b935ee27d8c8e9ae335c42b88d7a9ab336346d984f51ab13eae87391d31f5521260368848a57b0dec1bb8c1aa577307c95cc37f18f54ade1bd887306ee20646058171181d4ab61bb8950a557159c71646dd8da21b72952c1bb0b0d4a5694a90e7048e3eaa708c56d1c214a8e3c18b431aca17fc6b652a18e3206ba94fc5610a914a761a7833aa537239c2ff89f8a53312a42a55297858a0be294ac245049e3e62948c2190ba50e1e1c3926aa50f0b0417a52818da212be3658ec1095e38e2939c1df0b3d47460e285a09c47388c8e8526d88b2388e711843d23ad352693684fb09ee3522936cd4109f235da934cce109f233ca928c8ef24a1495e24685550ea5495673281aea4a3159c1e9921709961274928871708ba114c0d491d70b3149462b385a10b2e06a48eb8454921b0064486463d84b218f21f4c28507d149160a484248c7b10bc31e46378b4a18da920c5f31c0148e6246848b1a0548de32f8ebd0de948ae2908e90a447077c2d041a3891a15542b381690a76389c2b7842f0b32068c22a4f5982a61682416c6e71eb11d4e4168752a1d343a414946dd8db61b7462a4e7b9cf60a3a901c56703be480a422c3bd0c0a2112901c7290a3e16828fbc0b90b1141c683286f920e136b68fb92031b5947de27c90c31aa547c62d48638a38b0dec68851c38d1648b28d7c6d71e19469e1e684c8a33f00dc10f519d8c0645ee1c38fca84ef197c13b4f0d8b4a19147864f4f9e9e16e27a3c64522f53c363058f829dff194422e42778c0609da3c3c7c70eb509f678686f484ef193436582770eba1d4c7a3885f0f0e1a3413a90fe84ef09dc42f883f24763bfc13e90fe9e833d0487f515b8412456c37a4767855a1d9a8cbc5f10c162daa8cac64517d1464e326864517a545ee377915ba33e3bfa318c83f10323bfc31884b6a29f0db45c251478c8a181c16e85b51dfd026e08b80a7013544ee3e688e2a24b18741ab510582d206ba318c0f5268d1436372850d0c61440e02f822e9c6b0edc22d4bf985ba2fe2141c50d0e0109de2d2868d04ee0a0c71a90fe97f3181c3464bf797ee190c323864517f143fe2d28638a1d70a44874c7b7108d228616d88a090c308a443050dd8b521b8432e90d98452179a86ac139218b04fc0d750c387a63ec22c0c4750b0142f623b8f27256542ee5d8820916513cce3658f468b833ccc2e050b98172161a857c10d063d42ae25191aaa14f11e42c0509f85b60b64592508185ba2eaa81ac64b0bee199481a507585b60b64594507386a24c72837c2d90d19418625186c6a0b7197c7d25057885e0edc229505586924842416c82d0a75413608b821d063d0d5e29283572399411e1a78700a07f0b6c3464e4582b23912752c2db05b22caa3ddc75d26891cde3278ea483df07bc39b87bb26d50f1639987ed07893c5e36a8f169a7f193c2ea41ab825e06aa5a6cb4d0bfa17fc59b4b4d9a7e18545a64e638ada19540538e62a06b0b647d2502d85b20a2a808c5551b9d403662284fb186d))) (q (ReplayFast.packedGroup 6 0x10c03c4ebba346100c8ef93af002a001475d4f3980aa07ea787c6cb1f113a7e365875c8a13142437d4ced82660c3418d4ce7858a3b5a375cf5f0d31116e047809508b51a26098833e8a5b0c3c34444bb8b5e0f442e6420399d619b467641d58d861ad419e4109891a12ea015d00d18d500a6327802b0212086415382a927020bb467383e10106086432782a90ada0b9c15382730052080c84186eb0d2e1a4422f91a9090e07549548431008e14b2731c5b10426173a101c20304e139160db921899cf193c15382a90ba60b9c2d88270969b1ba48304b3b9d721a7a367c2a705520b9c1384263843a1b3a084c26309e615b43278b3b0232131435e8e77021200644d64b3b84c613cc2b684eb0056193c6738b3b1699339e3968e770e0a49b42cb4b3b84c613ac59d92ca969b4b2c45f837b18d52cee1bb843c961f097414549b5a4d213dc27d8ce292af15d4352490da1b640a413f9112859b020c0af426384c613ac16681098c9e15b408c8aff121a237c01581090369243626486c1121904261f192e5042a1b3c0ac8108921b237c26485d3093e46aa46fc3d1093a1322131c56d0056193c22e8263137613ac2b6802b0c9e237c22c864f121a15ec4ab48df87c20f3c2b6802b0c9e172c22c809525e10ece5d483771779098e015856d11be098c27583b3121a193c22c493d98f20dfc60e469d9d721a72486c64f1f1a255a1d9c97b00324ab2131c02b0ada193c1d982630b96116a131c3b30bda13ac32790af0d8a1b0c18485d304c60edc58743b38ada00ac32783b30b9611721d9c42f09d617b437a88732476193c85786c306160c3418485d31cc6139c4da890d076624f2273c09509cd2bf61bd837716fd237e2b684eb0056193c2bd88df0dd6116257cc0b1017a0bc2375c64f0dd6255e4ab85af079e17324abc0952566229c8d58e6891bf02cc06182f0914f041c0be81b28dd7193c34b871d272a0f3c22e468f82fa4a622bdc0cb0af517165a684fb1aaa17fc59d458585ae095a2bec0c7249d15ee05c82f08ae7012404e453f83f209ba275c1dd0e5e4c4a273c3ab0071110e1a892ce887b324c27d8ca288772d2c1148d8887cf037c090402b80561cbc327856d0e3a1afc83940ffa72a02ba015c08f0c9e03fc015856b02321324360849d093e174c8d582cd917e00644bd837b124d05ee1f38689215500ae07f80510c9e1a0c0158e770d76174c0bd8317030505ee27581df087601342b38189035e48c4297844308c60fe406f8485020303ec921880e814302d48fb402b80562be407f864f020210f42798fdb259614fc25080ff011e193c10a826f0142173435a928909ce47cc09491aa8143158432787050e3a12842e1868f0d2e0f9c41b82cd0bda023c050857b02f615bc2be92df137603320bdc4a10ac2139c75f817a887b04040158af901fe193c29f8561011e025c103805b087a46ac973810702fa12a4375831a887b10f44bd43b38c8e3d42080caf901fe193c2b680a10202173436183b2887b243400c88df05ae1712080caf90b0a085401580ff0c9e17b4050856d00b6081c047809708a610bc9598f3923ae032c23b91db25ce08d421e8d2302022ecc640825d1a3d10f62b980cb05e210f22b9cfdb02521aba21ec5ed0ae610f496a46eba18a03ca1d9c6b50d76114c1d990bd01963dba357c4f309de3f6a2c2c0ff0c9e14fe2e986c3215d14e636490328203041c18d9327190221cc3e187d5105e2ecc1b482910e1214fc0b490d5117e040407984890a720dfc611453f86d20d94357853f1a1d15ce0e288bf257a4c9c43e87bf06ee2e7c1bd936715f9128e1bd8c10887b4bfc86387230dd500ae07f864f005615840e843e786123c3a0e8c44108a500ae01b8af90c9e03fc2d785d30b9a00ac0e884f31fb6128c2b680a104de114c21e83e709ce13bc4ab86b3106e46a434786971fb6023c166812d01990746327805115f200d407f85af0b9a00dc2e9856d01423914137802b08a610bc21e83b103a2348c6738bb31a3e347432388a683a315b422980a100a2023c1f38e9f0b0a149c2b991a90d1e074406682cd117e20da74fc051229a069490c81bd21923a7c96a4e458d2e0bc438e80c7030615cc90c8e44a18f431c1c491328b0b074406688bf267220dc8d4868f05990f9e2c283e70376453608681aea193149c0af4af995f21b0c10c90ae95f3193c07f92908dd743241c4913682f720dc37582cd019a15f40bd854a8d9f46ac97386ce8ee74af48a640ff8c9e2be4139929301fe1cb43518f6126fd1b3e083831a81ff2be4139808f00ba4a4c95f821507ba03fc1038051012e1b3c16780d305e2030c1e792e70072041c24a85c51fb61294094877301e517162e28e5922e917162e288730f860a4c3238ced22130ddc64c46cf95f209cc047805d25264afc10a83dd089203fc10383b700a21a0c34e865b05c6125436792cb117e339261fcc3f06fe3272672c37b06ee3022367d1090b8b0da41b68c7881ff13cc047805d15f209cc94992bf042a171410383b7012e112429388bf015e474c16780d305e2030c2b683cf25ce00e498e84a51c8a1b1c0be86cf2582453437980ff10e6206496e8ce516994b763918262a5834af41b686f310e61f0c149837b0c8e305e1bb8c16a3a74a4c34e865b08920edc96a914d01ff1b4437980ff10e6) (q (ReplayFast.packedGroup 6 0x267c1bb89749437285c4b2916f13670ddc4c8425b84b63bdc2ee89b314353bde05e802f047602fc04980911f2a3dcc7b4867f251a0d8c77b4f69817a00bc11d80951f3e024c7b48fa70bb2286a4d9c53d017a00bc11d80bf01261a044d98f690bba25041bf896a9ed33e543198fa6936702f4017823b012a3dac7cf9101065625024d6d2af07e11fbe07184db135a1fba49dca17129623fc3038a33251a0dec4d2478f8e2e0a92286c18d0f1d096e4d98fcd04b63f4449d85f50be602f405d802d005e08d44708f9d0a1a0d3c09988d306563da249dc25b017a00bc47682351f3a08a41a4893a9fa33f442fa85ef11f13f4650985fb11d93f3650b85f511fd096e0488f7701263ea404a8fcd0a5e02fc05e80bb0bda479c37e87190e521c9c33f825b0a9a3f547e8863313e1479e05f80bd005e1b9c340823b13fb3f542ed8f9c936717b451189b306aa479c4fe49b391e2282c306852513654b9605f80bd0d0139a632a8e68a5c7197c1c752df8d720c6296ec6550b993ad63298eb48f4b15a41ee87a51cf94b5e30486d51f214b065418559194544be01a84a71c4a44bc2a44f919f22289a95fc6092449328632f86030da21c24377923724d221e253ecca10aae155453e4ca19502156465052bd952e155c68752ad87a61172747c65707c63a3a954c5b1042639f294dcae10aae372a94cc6431c5d4a4e28385750b2d4a463248e3ea51b3ac404c51cf8a8e473a942d267104949b69668342a1b3168c3154ce799ce1a6286ac05102bd275e02689d68dc31b8486c469ba1aa219c34d48c586922312934c2cf10f508061008318a49f08249454545876215149594b0f86d22c3a921c30b063148c632b85cea44f15a41ee84c28a5b14b401c4ce788f2339a905c6e9241503fe07f83ab015d48967ad84fb1f2147f6348880aa12719542ea40ed81d603b42a54c85811602248494c29990a0dfc61448bd88e222f28fbc5690995441e36685590eb932ce6598d0ca20347dc88085d9220d47de2ee85db22cd201e7fb8fef1ff211c40f683a307f6201a8f9c3fb09622a8a5bacb7323e62ddc5be85ef16f52dce8fb91fd16ea17dc5b951fd8be2180c5bc51f78bfe182c3088df2a3e747cc6fd85fb1be947ce2fa86071c0110ce21980cca34701048d1424f849e01fa8edc04100f13f467e885351f99474e3768628a347092403b51918ed607328c5c2bb0f9145a61d4846907e1453601e80789783192c3248bc0a25f06fc0bf5125831a011c04e476f8ede1d923ffc22f06eb0c241a2805f0635005e3ff83f10022005c1ba50ff87fe11fa876c3f50c6d43561658238a193045419050c790e219ba862c46109011426394850885071b9414150bda5ce00e4081831a8f230d243c8427d891613dc13e4ee186123b82855c1150a36131a08cc119242141de08c8e5ca0c719941ac883f12ab217c4aa5061998640ce1bf8c629fc70c2419d4fb584420cea44cc79b11313e2e25284ec9e6f07741cb4e4b868a48423dec5570a630dac3ae42d3868a223a0fac65f0da21b242d49327070e3e941c7887310f20b74169923b0f36392c47b86390bca179c235806d075208a43b881f5030e3cdc298843483eb0d7c0fa87bd26d521ee2d287890f4221ec2dc439d8cbe0e741678fa489c30bac2704f838e0a47f2789c06309cd3b861a387d292bb13dc4ae8e589d1b01d494a92d69d03178c2ed9148836f06dc0bf4e3780ce489a501c46f231527fe23184d3231527e623483a907dd27de077892a8eeb00fc3ba49d787460fec25883c28973157425c45eb845217aa4e1c32b21ed26b63fe91df024124761bb891c931301cc0388e369267071c9718078921f0f5c39b48e785fa1ce2113c66520ed01ee740807c80cb239c0328a03237201ec11380651406006489289ac80f726241bd893280cb275c113807b13f200644d680650c3227dc2d186d325361cbc175890f0cb61bc443c879b0732179c1a2922490f721ec7c5490f80f6105c113487b840e0964151407b93f200644d6822700ca18644fb85a30da64a6c487864d1f0501964fc86d325363c4c41f89f92536089c032887b13ee21ac487807b0ade0e1c32d89c313af45a44c449c38ca61cbc175869a90f700644d689ff044d01ee00c89ad00e221ea032c019135a089c03289ff13ed01964eb8019135a27e437689c300f60f4c03249c3803226b4037842680f7206400c89ad076e01ec384922907a6270a4ffc06f1d19257643988192451089e11380c5018619fa37cc5a30c92225444b8899107e1f3c3a48ee0844f089c039807112ba0dfc71b8932871f184416c864b1f49089e4ff898905ba02cc06182f913f217ec8199061044e0e3c50186270da60fdc7458871112201c40378ee30cca44c48318fb509b611bc424438f85ba17ec81980711fc615bc33291312246418c26d86f9071d41864fc89ff13120b7405980c305f201cc33290eea06701cc89c912f0bc643b2032c4cd00ca280a40dc72b103508b636c822c8097011402548a788c6468a284c6e50a1115862b088a69c2302ac70846378c8a18da7c5c64521fd2b465688f8a9d2b196474a4a278c8a289a73ec6551cf9255e2ad89568d1f15843474e638cae398a418c55d1061403637391909f1301a4942445780d24a3222ac4570e361152403c5e3100e006a7b7c40d1ebf) (ReplayFast.packedGroup 6 0x30a60a38ff4982b118c7fc4a1f847e26ce7fa83331fdd1fe61a08e708ce301cc72191a300ee3fb401d81f7008600e41a08ff68cc7288c33189b31fe5198e50f8fff075201b4230808d0ce20fc43fc92af0872204495a8437218a0aac34186630f82400a338c0d7136e0ea40368461011a43fc407880d102610e43e4876b086e0aac0e68671070a4e4c8014a1f88c211fc40892af143d304e33f900293672bf4036808d08c21f2440689b308c243fc7fe4b13816e02e433f4afd85560ab41578ff11dea3fba527c2af08c601b423c84771ffe3fec04692b5255e287c511c3ff136d287e4fc84db099e3f9c0a28ffc94373fcc12482b30d0e4e0417082751fe127f606a8f2913fa0924020807c836307fc0fb81b0900307fc0fb846300da09cc4ed82a70e3606d44004a1382663f9a400c1ff1fe2022c0f58033056e05fc9c488011fd1282e345848493fb100c1ff8f2902ae3ff24f9c3331fe9151623a854493b705547fa49a58bc611c434389ab1e523fd40ad8ffd11ea0ffc40892af134a0fc24dbcffd1367056c7fa49ab857a090c45ec403117922d6001800f1169269600882b30d0e118c03691b0933f4e047f849979fea25e60a181471e5210147fe49758e463ffa425c1431fe913c642584f092d70fe42018fc692d30ddc589496586ee32924a9c925184e253e1bf8c82924b0dec1bb8c12865f30a41bd832e92272bf45c0837f172d241e96a8c2511ff0dfc64048f9861e3a6a091c4d3024523d623183ff09092006962880091d34d6424048e5a7023bb415348e19cf2115c463c01507dd090612090db21f608fc7e04241918e091c1208f8e918f43341268f9883b307642cc48b3a52a4b62456c36f06ce29ea420c19b123d1fbe1bb8b1089270db41b78a4e865f0ddc60a417381c61d7c3ad8761251e039c3b5872125fa05ca18bc4010806124a02bc057010500be29185110afd009618b896b004a0c5c1bb8996804b0c5c3f78eb112261fbc7588099117e0d2c19780930122009447a88ad224e235a012c317004a1854017884112d500be0178283136d210612e87ef1d62026445f834b065e024c048908b02de231a18bc0250bfe00bc2fe828311c1097e1bb8952805f097c01283170c1600bc46e48218ace077c915425f862e0094305825e862f25944d9802f803a00bc18b47ef804a241c47c85ff143d0cbe197862d10821fba3c8c20708670d1c73f431791660c5c505432f8f2221043f7882108660ddc197484191fe00923c8c3170f2223944744791804a1e442af8f0703ce1cc42ef8840904302540478655104123fe49288fe91cb249447280249297271427b89da924b157c7918f0691ff23fc4f688e5850626ac30a88e491ff009430588e4918f009445685ff118d23b624584f7096d233e32a88ce91d300740178a0b1165234e3968968919f15a41ee845a8fdf00943c8c9f30c2223923c7c5630a263a6229ec5130f4510ce01289910c06267a197c02512ca180c4ba4317804a3ac478f831711da18445094317a0160092182c505022a49d2141c095011e0f5422a426186aa0a0a12dc7050ab61c720cac9a506ee25e20b5c659235102fe3218a2c817717b4203832e804b096c2f6816b032a009405d86e7017a02c404780930f220d2417c878f0df902ee05d8025032a02f4058802f05e20d2411a853c81770654130402586aa009405d80bf016202f42198195012a00b404885ed062e1bf437283050266162434088cf048e43e482c90f5210e43cc87e85d90fdd233e46e88d306e6235a29ec5ed1d190c5e2f680bd01621c9c17c8e8d04c3237412fc37711ad06562f6916f050105ae4bc802f017a08d412d88ff048e28b40b58195012623a4758891b04ba0d14870419580ce02fc05e80bb004a02c404a808f01260244219853d06a243d480b908721e6438482c803d08d20ea4130825f032905ae4d2894b117e25e447f8a2d04b6093412380bd005e08d40b542a5892214ea0b5c8cf04b605ac49282a5011e024c0489085202a432c0c78317206d2496047809120324224867818f062e40ea152c25b011e024420382a506c6401a152c25d0fc105ae0338095011e0214049809121ea405c84390f321c200f40b584690752097c130925a84b702fc05e8093005e096c1528235129e3da45168a2312f23c7c48d825d0d0224924a7c2a504b623a42f686e712821c6490f49418caa4e12492c9250bb617648714925a22e177487248f18dce1e42152c2a511e23c7c12d48e991d228ca478c0bd01620a0417842a584b6249415280bd005e250411d8997129e3bdc2ee88f09283096c4928941017a02fc340802f0476286c4fe494186f6250277bc09301223ea41b18f769437177477b4925943624941bb8f6b0e5225827b5c5ed1ed52496152894f054a0dfc4924f6b816200747b94a1b854a252c4d242a5811e024c04c86570549252e4a5837312f124ee87785dd2261096e12d8a1b1ed624ea7b9c0830a4a0d543814f6b81620074041852506aa3daa182c09501221adc182854f8ab6153a7b5c095011e17b438187170e32116250dc25b0bda286c37380b1003a020c29290469437285c47f85f51445282e10f82d291e3024c0488f9506c63dca12dc25b1436282c5118f69143e181c4784f698dce17b43c84a1b84b617b450d85f50bde23fc8b786e70f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c7fe800718b63ca2119c2af08ee3fec511808d08be293c79480411c6d08ae80184771ff611e47ff8a23075202340f5806d08be390411081f703fe3fb47f882ad04ea3f5498f92b50ece1a2c9d192af1cce0fbc1f8863509b213541af873a83873fd40e181251fe5070e15b825901160c8c03980670026032416781c304923fd47f6823303ee08ac1c0807905863fdc0318332870301cc009803b00863fdc199c4e71ff611a47fc422b871208aa161c3fd1ff108ae00980c90e9e1d543ed876b26a2071c7468fe883870c8c7f9801301920e240e18ff506660cd41988fe70ce20e0477941c39fe202447f4836311ad061e433813f9fea0496199899f1fcd03ce7fe8405106e0ccc7f384d311c1009e1658f1480273fe423180130586009c09f8fe7210a037473c4013804e061c7f78ff9027e3f9c84280f32006178c00940f3804e061c7f7813f1fce421406e82c91fe20cac72f4027827e3f9c26681871fde0cac0e1813f1fce421406e8f89024a3ffc0798fe9004e00b4064808d1ff611d42a380a10199070e0928fff01e63fa406480cb038602347fd85470b11070e09f822b1fcd061e81b81251ffe0b1c7f882cb2006022c842813f1fce01a43b881870c66032c06e80c9038639e2319c0f31fd23fe429485470fea3fea138c475239d04967fc80dd027e3f9c3198125251e09c47f784db00d2421496d8e711fe20b1c161463384e23fbc1918033046d09c609f8fe706563fe413890030bc604fc7f384db210a037441d92da84e309c47f9813f1fce3fe426d908501ba0b1473c82c38066022c8674271827e3f9c7fc84db210a037475490031cf200cc0458ff1059209c2079c0f31fde04fc7f380891ff2421406e846306563e220bcd3e51ff503ce0b480f3006605e416140f39ff204fc013802d0066032422f847108de400c7ff82cb0476033418880f30952129405042c3827e3f9c044822b81ba42147c4400780fa001c1154269848e22d44024179864608da09fcff90d0205e480182c51fe60b2c7f782691fea050c7948979027e01fc4038fea84d3090c805417982f21a048658ff305863fbc03580ef1fd202248429089271105e60778fe90d02432c7f982c11fe20d8c1618fef03e2032c84280dd006a4b14937826902f218cc29492b31ff5432e7548fef1fea00cc19982369d5326947fc478d848e01fa340c0ef1fd2037401990cb1d521e34340847908ee437c7ff50e3819209141238ff318523ca2340c6812195437e7fd90df06c6433a754c0ef1fd23aa47f7806b0112421460a8324a19f09c47f850cba00642247fc8ff51d523fbc2f1806b01de3fa40449085256a4b84957814312f2209c794508988e23fe2754c9f31d51421609682ab206f00cc11a4ea9806608ea511c40314463ca2609cf6f0eb21dec9ff438181ba00147548e8d0701267e0348c131ee64b847fc84631ce2267a7b9c07908063fe2609c0411f5126b623382bf2569202e0358ff1011649da334cff71ff20e8c231806d012a0fdc06484751016400c609806f01ae0e9c3348fef1fe2178c4d68e709827025423a880b20063fe47fb80c91e52304c2f18fef1dda0e9c7f693811ee63fc2609c4631c31202e23a8ff91fee03241628c29084e1a440648475058a30a4794846300da202c7f8808b056e304a7d3cf6f100f1d543b58f8e8f5f118423f41ed936e3fbc7fc81ed00361ebc3bd880711ea1a1c3428ff31c12400211cc40308e201b415c808b064a1f243b891df0e9e4e5c7d385e31fde3bb44338fed0646010403e82391fce136c46381249f4f022c15c847100da1dc49cb87c90e9e100c7d35015a02a40da81dc2b90a6540de23a8ffb057e14ca80ad0151fde0b0c43382f905ea239432b8621069a3fd280ac5e31c8e400a7eac08b04ea48b222bc45707dd3f1e06482ab056630a47f94c13a56a4b847b740c981923fe2096c2bb1fdd03267ea8fef00d603240638fc71fce06f40e08fe91ffe0aec044812d1e52100c7b48683182604b479484031faa3fbc0358fc71fce118c0de8fe901120aec95a92e1255e178c413c07900120fc2096cfc71fce209c0a2812c90db0fe4436412d9f8e3f9c0dc81c11ffe3ff42cc83ff099e04b46a2482788c63f1c7f381bd1fd202247ea8fef00d60aec95a92af03823ffc06480c707ee3da434188271ffa133c4f18c129f8f118c7ea8fef202a136c7ff81bf1fd23aa415d832b1f8d209e1fb8421083a40044138ff6a02b118c75d8f29136e0ffc23190150f0a40663bd847ea02b3f547f7832b0245402e4258f28a00f49fc7f34fd5a78a0d1c7fa4fd185ea3fca7e6c56309913f1e0448f889f533bb47f64fa780f200243f14f9f8b36022c7f84f9d852a0bd2674c4751ffd287e6748377192908e61618eed0472287c7f64f958d164312027c3a5009d3e3e1c481cc802701a4195883b256a4b6c9748013046120ee006800f10753dde34391b084670e243e48795263e08cc191833326a23f9c7f48f89038e03747464f73982a3fe406b8f2900ce100c7b5d1db25c239c2509c4cd09b6284a7b4c46523613bde04a80251ff640043318ff89deb177433f8691200130a603780d70199265e7ff8997099e30a47fe4e8d831205fa4cbc99724ce30541f7801100123fd403c833325c228bc7f74e7f85621f22738c08b056e4ad2652c13f1fe9) (ReplayFast.packedGroup 6 0x1c3e4874f016602c40098e4301923fcc06d8ff506620cd40798fed13fa3fe2079c1f70ff10326122813f1e5101f619180271fce0914794806724fe224c12382431fda40047f9800580fa1f247c4874f000a3dca03ec0271fce0914794808b001a3fc408f858b23be3fdc3aa8f6e804f009c1228f2905863fe40649267004e01f426682451e52100c23189e313f20fcc8018ffb0bba40048fe8ff1056a2122064c027048a3ca4161874f004e01f426682451e520324123823f20023fb47fa81471ffa104c7b78ff70b163fc415a8ff908c62122064c2451e523fe4201807e80fb004c0648133136601f47f98ff900260324099800701720914794824301b6100c0f2807f0e9e161c4cb407d800e3fe400980c90266305419180b9016e01f47f780f30bc63bd480140f3848a3ca415d88931fda100c0338e1904d23fdc800858b03623fc203ec013019227cc09940279fe6091400382cf194a036a00dc043081a01f2003cff90036009c7f782af048a3ca412180c91356001c2018463200604947f880930592033444e80f282f3150c0c04125804e3fbc0458463048a3ca4201801b055e090c079c0671d85009e1228f290036049415582cb20060b1c7f88ff90806009c7f68467011620dc0e18feb1fea056407940278116019c020824900fa1d3c3ab92ed0fa2399c01386610f9104967fc801b059e091479480c91dce3fb4020824907fa1d5c3e88a1b046a08ac78a4027855a0b8200dcff300363fe412680c9024a3fec0138ff101260e9c7f782451e520aec29940279ff209341228f29024a3fec01381791fdd009e7fc824d048a3ca40928ffb00360324013903b200505e615a8532824b049400d80c9012a0e9c7f78ff9049a05e480182c5019a01c47f3823910123fc211cc463048a3ca4033832b036339c497486a082f3118c1228f290806093403382bd053208fc7f681791fe2202c73892af104d05e61608f9c824b3fe412590010d2a1a5c721871d048a3ca4231824d088a38647fb401b9ff2006c092845f049a06c47f78239200611dc0bc8ffb255e02345174239848a3ca415e8299047e3fb414a8ff1047214cc1c04299848a22f47944179848a3ca423b81788363049438d88e4824b092c126900110fe400c1228f290806117c03381b11fde3bb47f68ff5024a166c7b58ff08363091479482bd0a663fec23a89748037092c06590011c86006c0d882f50af61a541c841b18496032c80082451e520d7c34a8299053e3fc47f6823f1fde3fd48db8feb038606c433a435f8496032c8008e430829006e125824d1ff240041228f291c86006c43f835f08ee3fec9f293970eb20ff40208fed053e0e4200dc45f1ff20914794824d08061d04434824b01964004721900300363fbc2038ffb08ea3ffc11c8ff10ce6105638e869705f20e461c88ff4880f3fe41228f292006092c8008e43085e11ec442901487fb100c03e435f8d224a5a126c1871fde092c800824d0d22400c2f18ff8849b061c7f78ff90bc60a84801424b848a3ca412582c2830f09140c38f288497092c2ee8ff88497092c1228f2900e63fbc1238071200d092e01282451e52004c0648e430496091c1268fef1fda3fd41d3936d03ee0cd422f83310ff23fdc70c8ff884970914794824b0587061c7f7424b8496400c1228f29057a3fe423884070fd1092e01282451e52032416280cd082a11dc7fc8ffb27ca4e5c3ac82c31c4201047f68eed04963fba161c2451e52091c1268fa91fdd092e122878d1e5109167fc82c3200200941258fef048a02dc05c80d721c60d7c7f942459ff20b0c800824b1fde17741fe9003004a01bc06484d5048a3fcc1628233019a3fec231840108f20ea47ff83f123661fea122cfef05864004012806f0192091426c8007019913661619001048a3fe42ee83fd2006276c7f582c91fe246b48f287f689ab3fe4161900104963fbc2ee868309aa1a2c7f944d59ff20ff480182c3200200944ed8feb01920b1411982f91ff60e14231840107520fc48c887fc84973fe41fe900305864004012806f01920b2c9c082e31dce3fc40108fed0496033404183f710021354341868b1fa113564ed8feb07fa400c23c8fff08be022c7fc806d090a3da440982ad0ed63fcc0e683850af5092e0458ff900da0b0c80080d71fe60ab413a824b08c6470a1fec2c320020ff42ec8ff885c309d417043fd936e06747fc82c320021004342847100da009447a88110ef64abc1f883f30752133c7fd8fff08ea3f1c3b8438199d23fea1afc2af08c610042ee8a0b10224abc974885c85873fe41618ff315fa212c7f389b70667118c1ff81ed89a607b400888e083db0ffc0f642c393b63fac77b833320060b0c7fa433393b63fac06482331ff2198c7fd42c39c123fdc4ed8feb1dee0d7c0ad83331ff23ff420484cd08ce276c7f5884b1fce198c1d18457058613ba1afce0913b63fac7fc87230cc63ffc3348ffa866738247fb884b1fce056c7fe833309a63fe2199cffd0812276c7f5846710963f9c6a285991ff2198c1d1845705873fec23a8fc6846711dc1628c2883db134c22b401788c60fe441140079ff23fbc0038fed0466400c4d581ed1e51001e157806d08be02e400980c9134a400c23b84791ff63ffc04683a91446005c98f87c9256a177491f874f255e40041f78a13099e)) (q (ReplayFast.packedGroup 6 0x414c730838920bd3986231806d039a1e543ce87c90ef6022c0ce84850cca417272fc3471c9b0c2419e44a98e0a1b1c253c4a9094e00e2721c659238d390627b8b569c730d441cb4b7d88c6119c23091668a9f167c2a7858895f72df457d82db166938de4dc88369c4320dc4dc810300aa01bc0fb8235017a0f1c01c45978b4206ec2cb4639a48a3a4213ac6f110e648ec40482750c7109968c78df083e307c415a82649c030ccc84d4dfb9da237b26f9c6c9267535b62058f949177024c45d4ca588c23b7c92f4bcb89f213ec5e5488d88ce3dda0dcc0c7016a06e4446857c8727037c0228392909f03ec3bb884e835b32940d64ce99c1a03c4060855f133e4b9a673c3c703a132968c688bc98b71c6c38b922298431cb42b286a308b2034c106421b8cae186410d8e6312510c761b6864d05ae082418e4c15837e11d490d80352729083622c820d08a52c3e28d81b095fb146c4774aad8d9619242984a03940621ca555c0d502ed293e36985ff0de128f655685ff1479086e10d85cc944719144004a1b8dd2286a10dce530436175250dc23b09d923e605e88f88ef31de41bb837f14c5284e23692da893312644884a0390323baa4fec7d506c927ce4f183772581278e67b8559152d276e6c386451b15275667d866d19f926de75b8d1e8d4b15d442e44e985760adc87044a189421a9470984e893671ae427649ab8c06183c64a836b155503c60788184934b041408980388e471b64391499f888244ba4cbc647161d25e6289925092eb11a493242cb869e0b2a436c46310d925b632c8f8287e7193c1f9496b85364822119c095046524b62b491a6920719444b648e5899e280a46bc55d1c9922f60de9234916b191494048a380de3ce244ec6cd1e2d1ac636686b08d9f194c36748458c8a21120e8c55f03a1177e2b285de912719147a046098c123d0a11fc547047d07ee02f81fa834f08dc11a832305563e22013c29d004d03262b280c90b4105e60df80eb034e05e2164c2c91c79221644283ff12d522168ee840908263f12434c5650caa0f54229485d8e5a3dc231ac72b0c6907fe08a81fe9097146c74c45eb8c0217aa424c60d0dc60fac2d182290bd10f162d185ad078920ee30b916e904f193c30c86a282db05b419242878e4e0a1a2f5c6e307d617aa411c6d90df3199437c8ee2903f1b34730480b8a2e48023a9c55702de1d4a404cebd0de120162b3881e8e1f1234387853b01ea4412400c6c91c711b862d186e08fef0dc4325873e8feb0dbc39f47e98e5a15942ce47db8b4617cc2f242398e5e08e23e8c64b20591e3632192368edf4454815827922451d9e3ab8e010cda380a3abc65f0cca37fa3aac6450c9a2ee23a0c347217a044490847238b5224b2198c2d906611a5e36586cd1a791a061ea87368cf3339c351467789363c2c280857509d204d42cc46738bf64372338c6170cd3193c2e746638692223a330c377173118d61a9863386321ae437f417b861205ea2e3c10d02cd162e17f87aa8b03081c4474543a206223a299c377173514162318480809301241e1876f013913f633691f089b30d3c26ac5111e11131e2318eba89830f54849447b88f629341b38a4a88f70db41b48a78888b0dc41b78bb2882b0dc41b58ba8849711d4125440788ba157c959845487e718642e743a788de133c1f7928509f9070e12e81c2873f15dc2cc43918e5a0d440f392468703394c10c814686eb03ac0c04363843207e638d81f91ce60c7a1afd2c91841001e003867906be18242fe8df286bf19e46fd85b30cf2490219ac033003e087a198c6070c9619942da886a863b43a42dc42e186d638ba165c5250dce1c02163c72f0ca60bac35142c3a5ce0c7a160d07f0ba10a7e38c845c85330dd4169427186120d1c088831c84d30d1c44741ab861206aa126d11306c6428a125c3ab256509260f2859e848f0dbc1b38a80848b15645534243812a11d476940138026409c8098275204508fe0df858084771adc362833c84730bac1cc422b8932489a0ffc5051d0d07e61e883e30982111a083c30d020e3aaa0e1c6431fb106c61e991f6830f0f5c26386c10e6d051e32b85d2827f0edc481412da5420e7a092c36d1e1d046e10b811b063d03ce57285591b1d036e8088d8e81931c5c229407d8d9a495a03bc65925a1009e069934b0ada4d3c72b82f48027004c887827f21ad004e142827921a1003e38c81b4800f171c4ea86771ad90016002812d000a0ac40074005982a009c7f382451e52019c0038ff300263fbc195927f048e224c80080051fd9004e003800f830e3fca003c013048a3ca40038249048603247f681f71fdd001e1228f29004e3f9c003927f1fdd001e00982451e52003c0208fed03ee001c05b823a801f0914794806724f2004c0138fe7000e02dc0458003001e3fc403e8fed03f2032403b874f24e2412c4518fee8193001c05b82451e52090c11d8fee80ef091403b8f2880fb004c0138fe7048a3ca4124807d1fde0cac468407d9f3e004e03e8fef01b603cc7fb801301163fc40ff808d1ff6001c0598f131fda003419180271fce091479480c9024a3fca099c59104e1049608f9249234503ce06d800d00060c8c0138fe7048a3ca42068ef300f1036e00380b7048a3ca403387c90e9e032406d8ff31fee006c1248ee71fd9036e1228f2900ce) (q (ReplayFast.packedGroup 6 0x2f1a4c3c36706d62a3a4c2c55915511f4612e87d09303043472d497b8cb2272a4aec43d193906ce0558e11036610bc7d04927841a02b401191d6924319343228bc4848b15541224225844a4a2a301cc950c06326a48ec65901560a9a484c7490c9249a434647d984ba1f6246dc5551dd1089611288469173081c33146cf8c1617c459f4589822a39722a7c04324b90bb632a91c685cf19448e34077879a4852039c019022e4be2032c0190156162417382ed0ada396c0d9854f00ee10fc36780331c890066039801906a60192038c5ef20c5019600c807100c922a61d183c29127122c40f470f8e62277a28dc649220d030632a82e480df1b144d9401980de26ec032801900de01cc0f389a70e1e030200cc06f00e6006428d8989124d146e039837f0a35178e2f1831e90471cbc847406f80de01923a5c6511cad01be037870f86a201ca37cc36b220d01be290806e8de7097444940718a4601be039807100de079c0b2467f8bea4a0a2aec55d1d5919be38c869e8c63118c1f742f98bee0be22f1c6c509911786310842885f31b4c2f0407385f20d1c03945e18c86197440445ab8dae37ca2c4c0ab0cb20aa2062c559018910662aa870e85f347a4039c07306f62472061c9c320d1030620c80f5003201c40378165021a13cc28588b913521564337874b11d902ce2ac895c80e725ec4c985ab13421b4c2f085890c42266c46d85fb018602cc17c80c100e601bc7d582191212192c16c911921ce178c40445ab8b12030c2f080b305f2236c4c9899b018246e430d8921131a08a48ea8207045916262f080c1018602cc039806f11b60be445945098ac622a21e2c6450c61089e2d583c4818b13dc91440c180ca35844bd80c1130a141c28440c192f614840608d610d0603140618071044e264c332867f22da136c83d42278182358411389a10da21bcc43888910b11089e341897b018a030c03980710a3e264c33f85090db219944c2916d20f6442c26d85dd0df245e2060cd610d060314061807109e614244c280c11342208c4c9867f099e134411340c19ac213cc284898512f601bc27b8981018217b4301842907ae2632060cd6109e614244c284f71302030436d86f110e2224471b8571130e48bc41e4e379ac216267718992818335842798509130a0314060856f0b12208c4d084f71302380608a883c904735842798509130a1a0c4bd80c50186264c33f88230bf6236a411c6650db601c437c917309a641f237cc61b131a1be446d450992f63afc2b78e01134214242f6861b11b6264c411898c9c033cac4c94df58b4617bc2db4d619336178603285e110ed27961b4836b14bd2546700895123fe0c3436289e5022a3a841a885690992018c01c88df19552d165a28d611bea18346b34d618c0217d46b04b45968a2ddc2f98b7a9c0325448ff830d0d8a279408a8ea1042e38024a8c11506a248441404843a3fe1b1408a88428f3f018c655451ba3fe1b1408a851b03e50c5e3cf83171fa5146e08a8ea100c60d449088ef923fe1ae418686bf0d8a27944a880390032146a4a8c11523fe1b14496451b8072228c03889510a36058a710cb7f06e22982700c92d0071279618591fe936319541ee856913c9146630d83d70a321bec38b8719136115ae2b584ca97b31ad435b85191cd5061e28d818696fb2f6427b8bce9437289c4cbce750c6d2386029808283b3142c0ec488d8d0a1a2c89b4785a5ea1594136454f81223a2222bc27101050d3e29382e39fb64552117d02903264302112c7b7132d069e1bf8a48824700ac1bd92ca819701540658083016e3b9a06ed16307f245aa065c0cb05563b9a065d3811cc2032c71b8ebb07ee07dc1128837046a0b8c19180c70246119406e84db00210376232806901ba42c4700908d0d0e022c7b44123821a1502008c8e10022115a06ec0891f91032e41b81a71c6e053c75d81491cc20474710805503ee4e0411a82e3017a031c065823b1436455c191814f01ba048c07592190a8e0ccc8b84123845e048c231914a824701a47c492b501c64a3c09190b0845f022c044909481bb053c08e81d5064601bc1da8b7d00720374075854f1f12161c1a741a78cb63b4c71b814f1d76398408e83f703ee01541128837270208d406380cb1436069c30c822f0ca6040c086869f02fe1cb42c3834f00d22234726434f8116022484841a79cc2047441b81a70dce0d3a0d3cebb1c6e053c41b8e61023a07dc11a8a1b0476032c06380bd270208940a48e2107ee01543c28eb70b3216242a3938100d2119c76f8e010112038c0d34e019c02426276fc88d011602248454eb780d2161c726888d01164442726d12d066644ca3c2c14f023a07540a483970646196c1fb806f076a269401c80dd01d6153c08f85870f0a39349cb8cb30d0e3adc8994ed39d7638842114dfb9bf63b443328de89d872b6c2b88ace9d7b02842cc4ebb82a238da75bd12913fe44b2754c2d705ba30126cbc6cb0d9a365a74cc46108fe4d6404f4e918116021c046901e9d1b144c743c56309952d368c284c88a5b2d342964e4d9c9a134c13284d1225a1a1c8b84e4d80d23a1c26d90b522ee39348994e87a15a45b48958e4d81122232238c06d08e24ac21a7c34f1c9939ce09b89b89ccf124467a4e61906e26e40fb823505560b8c9c0822507ee052409b814f20ce) (ReplayFast.packedGroup 6 0x75632780250bda0d1c138821d042a075492983cb137509c61a385ed0b9e09c40ea4d479252270c2e64d4587ae3ec269ec153029e10b20eac02503aa049c4e14d3b804a335a69ccd0509ee33da692cf4b1571101e22a84070af63e3234ec0ad26961a72678c9510a4d03a6074831e999b101c7bd8454993b0d1c012847b199a0f3c1f0830f1dc21bb43278c9d0a4e34946788127133533c63278025061e349467881031335349601285ed0b9e269c35a8127067933c60b18aab02c1335e10a8740999b11ec2f6864f0b9a1ad43618025199a270c09393aa999b11ec2f6821d2125327601285ed09760f744d885cd193316c44d24c218c2a17f45b54bc1868e058a5b9c36d06de295a58dc72d099219447be8c2093132ed41b48c8288f72dcc10fc21f131217fc69283771999087e2f8860b16360ddc597403788f62f041b58371172d008e01b8023043d1b3e3678b6896e72dcc1a5c34b0e5e08e464ac34505a6392c5e3c39b0ffe2cf609a83388d9f17fc6f046098c121b3c3048bc71679324605a90b894ff0dbc53f4c3f9ae249aa61ec36d173d150e2a1831a898704ec19e43cd8ad230d426284c3079a269261ac569093a264c4d283df0995307602b815e9793351c27b8d3c97830dbc23d4b998aaa32da58fc85d0cf2146a264c72d0ca21a620fdc1fb09912c661b48cd6830b03ac0c24b1188f20b140664b01822a2c3a558c377163d04661a28118954703d44dc4a7b8e62079c2ef4a658ab616824d5c5590aaa2b4a4c4cb2d130b0ddc58c495d8ab22b72401c30913720d1c401831890df30745328c310d2f0dbc8834499987e03c649e895101e10e46280849881e321bc078893d07220dfc34b49098e0a156c714469789e61a5c4ae439190de0dfc1c8487b930a34ea1c8c0f109c224f4437887b1cb221cc64a8c8d0ab222b45cc8391192522b61b88f0e90f70dfc53d486f81e224f42708c3912a230dc5328c310ab21b44604886f05c2191461d486f89e61a5e0f3851b8e5a15942d044e18a360dfc078893d0a361b5c64a81dd09c1180e322887a8a37146c61b457586d23c3a28dc93d01e2146c36b837f03c23254270c4e117322c447868c988a3724f40f080f118721b442708b8316023c3461d44a19a9a15c46a241718e0a21ba0b3c70510ed03c60788951127904b6398918881e330fc003812d02ce03c40b884a10d2e03c4096816702e2128427b837f09e600ac619855b032112862798c8d087a13dc2ad8c8f032315d4250417182e22a8c34b86f510e60dfc61e851b14c905c664a8c8d193629ec32485590a7104b6003812d127a2a8c0b8837f187905c6324837f186e0784398839d187504b664a8c9b0c061924649812d1279059e0b88167193a0dac559416782e206440b8816706fe22b464a8c9b14f6394c1b886f5173221e432c8c9911b7197c484417182e232741b48bc906ce33c413bc1dd130105c600380f102e20d9c13b88db06fe0d4469c48db89e626d40d992ca917b0d44736427784ee2a8a34bc37f186109de37a8873107e0da41bf8b83131a30ea0b8cc95191a05c427984f7087a323c0d9c1df0aea16620b8cc9b0e1a1bd4439883f193209dc4c68b98825b0784398839d193103c661f800701e204b412281b306fe24f409680f11c9a05c20d9cc95193619244004171848a05c436b837f192a4a4464d40f1825a03c40c8c60313560dac55840f1825a24f40788e5306d6461c55440f1825a059c1bf812d02ce1b5c3778873103224f46468a7b19223bac07a819106a20c6c07886292145059e604836b14c904b60038c3f186a24f40b38351025905c661e8c391782357a0b3c69702ce1b5c377817106fe323464d88db192105c6439882f103234f46a78555091a3bac0b8853901ea0edc0d9898882cf1a5c61e8c3917823ba2096c4f303ba0434967816702c216ec45e812c9a7339b40154c35987e24f499388731a7230d4726837f1ca7461c21e4e4da30e00aa61acc3506fe20bc40c870d0e16323464d8c911d06123477583b701ea06cc5cc8277193106ce2b681b2986b20bc40c870d0e1630c46048c351d060da42468eeb0ada0edc5c180f5036534e664a8aa386fe30e2122c2451a722a8a6afc6490a712f066188555186926264c48bc11abd2a965528aa29a7315642ab8d3899cb063c443493d99ca24f2722c56703be386c0d78051117a057a315c6cb0c5538de1048f629ac30d1c5e24bc78bfe35723c8c1150f2110ce08a8432978b04549084b4d94ca155c61a49878992178c24f849d042e084401c48ad915a261c63c4b3fa1920c6c10b82110d8a24b44dd479f816e46fa0f4c51703d10c4e189879e8c07180c64e4aa5956613dc55249df8daa37ca00cc019169922ee00c88ba8953006425444a78032129a296c0190a59254600c895083f700640fd49a58032269210dc019043523e600c88f88e8300643a04679803219e21b1c01906c50b0e00c82c2870300641c042438032090a0fcc01903f11fe600c87f89387006472949bb803242f24d9c01925f5139e00c84e684c70064131417b803205ea4d4c01925cd111e00c8446861f006418749a7803239a2494c0191251268600c8ed68e8f00643a348038032200a4cdc0192355033600c80cc8073006401c4993803246124c6c13f144d124e2498a8f06e22eaa4c4c64d0c92)))) (q (q (ReplayFast.packedGroup 6 0x122636b810b0de221cc417883f11fe1c340ef84890a76043441e89b509c2396c3548988907b23fc2b381df02161b5c378853b10e22244915859f0ade20f427b8fcb1a1920f62b786d702161bc443988710e1a1b2440583c506fe31f2405cfd71a5114ee08588ff0e1a1b5c3788873107e20bc244923b19f214ec4da8d97152d14ee36b86f110f21e6c2b381df24563122244c56703be202c0878517107a12240d7856b02d20edc5138d111c9a14ea6fecdfd17653d0663f83691761381678f8219020e3aac3618983861624a40a3421b9306086c624ccff164a19cc67d44e18dda1382295ca6706de2004624932710e22244439923b1ea23e14217852b1c0a3d3279ec6d7175a33e47868b249b4b2b1c2ab8da49e7318642604f2984320f5c08d4f178ce6342217bc7050ab60bda78ac655079e0742789c64722b53c2e610872d1d753be677a8a749def2c0c34b8a369deb0b743c64ef38432251a774d2e314993b7e1538f3d05513b5e11487229da716a411483eb0bd13b1e30c80289d7f29341048a3a9d7725b45854bbb8c8e190c5dd4eb7975a33fc67d81c318f53ab615091569cfb37cc94c8647177537d663d825d1759365e3228d968653122c36b832893673c7c32b85cf0d8626ca6cbcf470b4a3e4431ec207076e18f25a2cead15090ca62d492eb07d617a419484e2936741344d94a6186de0d9c5304b4386de0db452449479cfa233c5a187a48237251c1c081470d86046a078c6ed01e11a7e396869e8c1318245a241f58c8607d24d3cc99134d357e30c8d5e900b1cc440245798c9237d20ecc57903b12f6630d8bd8933f157c4cf4c998b5e32625cdc6c91b2d24b624e892c80f7019c03d4b818ad24ab253fc4f925ad247623190fe83eb17fc0fa43639e3e0d8a1c0cf1f0701098e13181168c7b247431e8e10944328841b883691511296e1b58a4894432e941b58a5a8f531ea453f88e68d531c3491286a914412a5e54b8bad06d231ea54bc36d06ce2e6a531ca6306e22e02222c445152d3ab65d7837115250f162d283c4980f301c1b58a629ccf2a5c1b58c8091cf1ea463e43c58916239c1e24d6fa64e236c43c4b1f9e462c7a2d5ce3f0b5645f21e4c3c9128512b636485a51d8212b439c4c83956a155c6b74b0b961615642aa8a6a9617310c2ab8a66961329bc2ab8c5895332a642ab8d1095df3e1c6c54a8b8cbe2552542ccf3220e2a4a51ac559152514f65c2910714910f667338cf287930f641e489a5132614f2508ca3514720dc457747838f062a141b88ba08f070da41b58a56843f087c542836f1905185623d8a8b06d2297223dc36b06e22e9a10fc36706d62a62085c1d508f617dc3088b09043e042c30a447b843e11ec085821f1615042e085821f06f61e0a085ca7b02151d4e5128eaf142111ee23d8b6e892312442b887529d1314847924e8394ce13dc5344e699b12156456f4b0b83aa39a45854e759b1a15645714e6b9b2a13dc6dd4e698bfe31c26afc3d71a7d09c61a88238843f09c40858025043e0b1e10d82191636040c18f421f84e20b1c10f49899abe26225f7cf531b0d2ed67638dc896371b0c185830d0d0324a439b4271963609c408585ed07aa1a043618b73a63a108c0ad8426963709c4275821e84e317b458d8270950f2dcc5da8a9894b32a1c52c836b17452a1e1b88369150d2ede4578a5906da2a6a457c36f06e22eda367cbef0c8e378a138c271021617b43678407880e130434ec05b0d3909c608580250bda1b3c3278351115e087410a8e6b04e139062a0831a8d9f465c3674dfd86d2320208bc3190642045c4d4407380e626a418d4d3b9a760db41b38b7e9a77301c1b48b809877298c2ac8c1e984337f46224b8d98422e343228b909843191c3268c6c96831d547bf8d2695e71cbc1cc4a3da3262f443238d9292bb25746c344c98a2623ba0fdce411695042e26486ed1cd207ec2f68b1b0215171661d86471705042e0fd8c210c12042c6aa86d30bfe21ec5798a3d168217141b88d3a984307ec61086ed1cd107ee01285ed0c12086473192311a7e1b0c2d78eab00c2040c01c410b8ad219442f683dd136234fc08581fa984330842f68b1a9cd700d44dd4b41968217fc6b14e6980521822730cd2d0c8e2eda0ffc56303fd397624f899a817702ec200840b1f892ed61b88bb49cb3159c10a899b00e6077c0da81af00a203bc0af4e539ca60d9c1b68ba69ca72eec1b48c8898332e4c1b48c189c9b15bc9614e418ab22912717c37106de2bc26fec55914d928d61b583691469359627c84fb1ae5357e1b3836d17410b1e2f682c68e8f1cbc1cc839b03ae1d1a6a7c14d02a60e6a2eac65704321752697cbcf0aaa2f9264cc3cf25b9167664c859c8f071e0c30885ff1a5d101e327868107aa16bc2034d4d87ba4b726a3c4a70a9134ee3238e2e993b195c7144c998c86192c5fd4b79842a08744c990aa8f071e0c5994b438b5e32623c1c5f7165d18563c1861108f717fc6f541d583aa132423d83d503aa132423d85ed0c2a13023c1cb6f0bee2daa30ac5ed08f64b742d78d3a8b3b37f43238bfc899313243768783168617fc6b244c98c2a183c2fe8b78897739045a54395872a16720fdc5ed097600942e686c10d761ad40fd41d583aa11ec2f6872d0c9e13247be80af10ed075623d81d5193909c601285ed1a8d) (q (ReplayFast.packedGroup 6 0x11144d98e050c4d12be6fe8367187905a60ef810d1c3606bc732816921a9124e32284ae888f077c4c0444585ee04344108e4487c7195485783e18d860c3418585d3079e0f8401c43df9be6191c48942b99b0e15546e341ef9d5e18dc71582b903dd076e2b1811503be49540ed43d991be178c1f1844680fb0dec03e43c59b8e155c56e4249991a13e464f421b8dda2ad427c8aa4828f35e427c8d428237077c28d41078caa14841ea91c725ea109206cc0511c120aa2052cd65179101f636b807d014a046c0a3824902161bc443980d91776041c10d8037220d086e67f8bad25c62c92083ca9f1dd228ea082c5551529036608286d70de2041c43c879b01b215aa083c6d70de221c43a688790f36041a082c6d70de221e43cd88731032041410d8bbb1892441c3ee8e2f0ce622ba10dcc490ab2086c2b5432984323c7c8e0831907960f6c4d442498a2e158c08a8e84843f233c9548c35244d051e22280a50236028403e8146830f0dfc53c41478dae26d408586ef10f21e6c43983d9028e061c5d786471689061e36b810b0dde21c43a688790f36087c2ac81871c7e124c1948bb6830f042c323855c828f1b5c4da86ef10e6206417b818701b233cc6848559096e4bac07a82fd1d55036610c88790f3621cc40c86d7043e156406288ed076e03d41e281468143193c39685210c320b1c4b383df1ec20bc406c824914ca0282222c11b0c9e029428b81150f461af446943df8c9e1cb4290861912ce3d842be8af90af647d4614882887b328ec76b8a9a8237046c4a942678aca1cb429085df08a621740afc47504cd046e2d28645023601f436b810b0de23b048d0887307b2057c5a283df096613821efc81911da156475f43d98dae042c37888791d82046c05286ed07b219641ef80f1257e101e46d8cfe87bf0edc173887700a214bc1fc849887b31b5c2d2810b0c8a468410386f110e6046c052807d0d920f6418f82fd0f56061c17b83df080d0f6636b810b0c8a1bc4439811b00fa0f64203c8e715090f6636b80a50236042c37888730b4a19148d0820707b21b241ef858b0f560bf418c814b0b3e15bc8ce8c8887bf042c3788879091612d467f43d98a42169436482f7030e1eac17e83190296146a0c3d23907b1046e052807d0a2e04542b184c50996380436b83b7093a04540858ec113222a641ef8c3502362d045438df28237084416140a5814a45fc03e86d702161bbc43c88710f361d340c3811b13c6101c68284451be6191c5d6855d97560ca473044078dae0294085917f0dde21e43cd84071a123b5c593453b876e0e02203c1870cae086403e86d7014a042c8bf86ef10e6046c4f188710e9a21e43cd8819020e087c05988ed076e03d42e983c58d863aaa10fcce119f63b4c592411b822a0f1408d810b043e16aa1e2d2bd06c70f742ae411b8236191c48581f387ba251c4968e5d03e5087e01b811b86c63c7c10c811b1d56237c1f189a8830f042c36b80a522fe087c3778873107e061c6718d071eb633ca0c3c07d043e278c08586d7014a061c4db85aa830f1b5c8bf8d1b13c6061a10fc6d7014a01f40858115080e45fc10f83c4880f4af42ae83b71d82346a1e2c10b0b5619144a9421f822a087c38585a51d823d3c1db82070ad2178a052c3c500fa1b5c08586f110f21e6c0528d39080e14ec2b5cd0d1e2e2c9a29dc9e30dae1bc443c879b10e6206410d8e7d1032278c10d87dd165619cc5db421b9e3e086410d8eab0d860c344c1421b81ea040c476821a880f0b1c30c8406858f3c7c16340a5878a01f436b810b15fa3ca405292bd1776138601b8df2896b196446d43c580fa1b5c08586c90de221cc58089e3078a26dc3ae43c58f522c0468d89e31a721b5c0c3c6f110e621c436483c50fbd041e5478a9315220ca454d410594762a7c3398a9a814b18641eb81871abe243c0898d3d020a20dc4e190fb1a3a08a446e407d91fe159c0ef86d702161bb4052807d020e043478881af02d200a472d8bbb1be6155425a817d805205f4244c627059910661e789a8859b32644cd89a6851f00a410c8627136505a6086856703be06bc434859f0a8e06fc9534107859a159c0ef86d70dda04340da809702d226d401486ef020e33fc4398bbb175a1f0c84f8df5051d05a659281df021a159c9158e0519fe4b8c5d6407d8dae042c20c84ab00fa26d43778873107e03c47ad895280fb23fc0528419021a159c0ef81af02d21b5c085922b0a421bc4439883f1cb6167c62d8b410ade01f42448d0709ee202a244ca27251642ec1db854708a5106605288ff0ace077c36b810b021a06bc0b48e650832041c0ed89b50dde31ec6fa887305fe27f20edc56703be145c2b581db183910660ef8e5b12f23cf20afcbad235e2c92083c1df1cb5029647f856703be1b5c08586ed0e1a3c443788873103220bc91d8489059a138429d89b5005204340da81af1cca01440af80a5020e34345d792e3164d041e2b381af0dda00a4439882f10321c3491483b7020e1aa47a0857108311aa632a817d03a2266a25acbb116524b8c68b41078c4e424a052c567020e3aac05283810d8a1afc18583b709ce48cc25a858f253e48e229dc56703be48ac290810d035e38141ea8869085e394c2cf81a311ee151c68944e1a5720b362b381df021e145c42581af0ad639941f181db0599) (ReplayFast.packedGroup 6 0x5bc6ea40a195be155c6e44065948a155c5ae402b8056019460b8c2a8057019401581e50142142c06285530166064458540b3829602cc01580a10a16076c3768f1107c639643138c9882970314032802b01420794085814b18761c241cf852a829700ac05986d100ca042c939856f0de221c44488f851f9631c2062c0650166076c08580c50296068c1ef815883471bb40becf1f04aa040c244414b8056076c32a80c500ca02cc08583d50da2471c0a583df096d052e12a80a902060e02062c02b0142142c08681b31c8a028401586ed03b611140ef810d0366159c0d7806501663ecc28581e502160f5443486d1085e37cc378849310e620bc91d81a3095a3f3a059c6ed0056076c05084b302a6028401581db0a16146c12a814b083102860be81db0056079403280b3021602840ff81071876111c6258b85018a0c120ffcc3b0e12095408181110da20e0437883d510e621bc77b81ff0ab213ec77c41ff9896031477a417d814202cc2a981db0056019408586ed03be04340b481af1e2213cc290828f03fe15540be8b8918be41d43c641ff821602cc2a981db005605a427985210dda0a3c05081e500ca307c62583051709028605981e503b600ac032810b0dda1cb405081ff005230ec1cf87090e1a31045c28a671606031460586d505ae1bbc12e87e510e6066c44d41ff80523aea062cc4109f230c2059c4bd03ca076c0158065021603141ef80b302b33ecc40040b38216019401581db03ca12f406280a105c207fc32385c514922e1c5e580b30daa122c37783b710e20b9c3a68b8f25ea0fac36f888524c215bc0ac87e883ff0f7c20381ff1865101e1ef889c85c331045c28a67181630c436a864709f20b82062c4e104aa1b440818111080e1bc41c08df310e60edc321881914ea312c0628c5289c31cb42b282550832052c7ac44bd83b600ac032810b0dda159c0b484f30a4200a41478fb31a7614e2256c36d1711124e8a78c1e888f15647418ef9146d0c1616d878c83ff13ec29c41e583e6076e032802b03ca076c0ff8305188e1564537430580ca00ac0f281db03fe30ec384870d02161b443788873060a14f47868ef6860b1bc443c870d0cb23c2c18285590926328453a430591b6312a0ffc95303ca00ac03281db0216169408687090da21bc48d08871040e0c7c17e84ad183e0ddc60541db8aa6145c70081ff022a132c1db81db16122c3c5a68a7f189e155c53441db83fe25e40ed41e580ca0794297810b144507960158065080e111c69d402b860a00ac2a9806502161bb40f98c21021a095457f83e303ca081c63484bd0f8a21d427086f0897b30945c587d9182112d6536855718ad0c16015870d00ca042c25a84bd18c622d40328305184a042c5c28c0b160e082416b8224897b042c032802b096a318c5c58f13160d12d625e83051842318c36884b4860b0c1408a8b0f22f912f62a986f5097a21cc08a883f18c624dc51383b7130d12f637a8873247620fc3848c2118c616947a7863d144d106612a8f1f0432470418c8111083100ae032810b09e200ac69d8c650da637cc3238b8a805707cc376825501ea040c0888381076e0f5401586f510e6206425e8c4489e313c4032810b1446318a297c925184d13c60328c2506ce3042270c6d318c912de7d98df2880f298460343df9686298a1ddcd8b0ab22b820f9c8cf022a07ca1cfc5590ef10c0e049808f23050766085880080cb0dec032837f190d061e086825481e3024c04782a680fb01447cc406586f601f4182806501e207645dd80370dae042c6f992b90ab2061a0ecc10b0dae01f4182806501e2054c4f1803707bd03c6078807d0ada0434181850b03be06bc0d98e45073e21a495981d9006a4862181c0650dda03c42b6810d15fe0f8c0f282070dae042c59586f110e61f0c1818bb319021f44690430380ca1bb407881e502161b5c59586f110f21e6c7298673065d07962b6810d15fe00a41ea861916362dca078c06500fa0c14078803716821b5c08586f11be621c44a792b90ab212b417f8a7882a71594285865103c903c6032807d0ada043407881df035e06cc0ec8ea724320cd485740f180ca346c59591af1225019603e830502161bb403280f11e3e086412a811102060b341c083cf13520c641ea814b02a60c0c28d862686071b5c37689e325961bbc439881906064ae212ac2190cb20c7c12a86c3273d0c0e07a8111020614ec25e425584323c7c18f82c30d863a52082c559020907be7068e4081e301f425b86ed021613c44a986d70de221e43da8873247620fc1828659080e159413986c90b4a138495f8ec1251603c41db83c10776081c22981d9085e38ac12c82df059e14bc3d5858b060609540f7452f840e02a40478659091a14bc4ab8ce71e320b0a278c50b0cb2146c3968f2310ba21dc8cd85770cf21acc07f84f1027a1094312452f91b6345a203c6d70de2101c43c44b7821601f4032810b129e1b5c3788873060a278c36486451cce1d72032c56d021a2bfc032821907c50196223810d00ca1b5c2238d210c86346c3788873247620fc25b44b5827e3b02032c6d700ca086425a44e19d820edc7214407880e33e225bc5a51d8218f494541e58a361a9442e81e5124e388a25ac6f110e6346c41f898c8237142c08d41b38a1606ca259c8210051111610c850b021a))) (q (ReplayFast.packedGroup 6 0x78e8a283f9227d075e20190f2837312848a940bb817612620dbc35323da47320b1c35325be1542061c06107c903060608351018614f41a8872f0a5d030e0618351018206dc16983190d720e2c0dc83510632058c36186690d720e2c30481ee83731afc47d81b90af906de06080c3036e058e1a8872f06361ae41c58162836f030c1a880c10e5e017c08181b703ae078c0f3814d026a382c7ed823907323bb419c928d059a15ac30483a1093107b601282cd0c1106de1a8888b0181030e1a880c10e5e030c07bc52f0a79030e1a880c10e5e0e641a881b701820b4c946832102220c6418589bb0d7e03dc34a86910cea395c81781ed02ca461c0618fdb110a0eac7de41ed86a206dc18c86bf018203dc0dcc8770a4d06de1a881b715e603020dbc0f706a2030439781b702c748448c3839b0a4e075c0b140c3826a030a0dbc0c106a21cbc99581b71dda03dc1a881b90187079c0a68fdb0672030c61b41b981820bac02f8175269603dc1a8816505ce149a0dbc0c105d6017c0ba8351044d05d62e5856a81ef0d44060872f01ee0c846a78634825b433480b827f21c103de06083510e5e0e648c380f70182185c1a882eb025a481418982271aad04b606082eb230e03dc30b805f0ad6355c3978d4f110903de06083510e5e03dc1cc84f323f21ae4902805f06a21cbc907855d040e185c2f682cf05d606e49a5856b09ba04d4946874703422214222812d0576115423a832b20ca41ac828817520cd04b6279888508be416487984e903d903de10380c10c2e0d4439780f7241e47e42ae86b9240a017c138857d0ad604d41cc85ed059e2214061844481ef03041a8872f0732030430b80f706a204b4655805b240a0c4c35f86f7067e1cbc2ae8335040e461c2f682cf0d2a395c3eb8141036e0d3c1138445092a0cac8388f65200a33948284495a1e2405c7cc8ce5210d11165c18c39044a30221a7c2270abe00bc2509040825b03043978d4e81ef0d4411c80c181ee0d44060812d0b76035c4708320818303dc24a80c1097a149c22283510a7a12542dd8177069e02dc05c8e030cfa13c224ac3510a150f8e6a48dc31b4213d46b540f7a30e111406084bd01ee0f8c15084b7021645e424a8d68896f380c25b8d6a888b03dc313416399da058a07bc0c1070a1bb407b43e387c611122b5d19f07c90f8e27980c107c512461b58490867f0d4472583090ffe04ec19f455da6da0e621d0d163081a3f7a1a7c35102161bb42dd812d069d030606083510a7a0304171c5bb155638e20f7c1e7029a0b8a060c1ef0aee15742bd810b074203041a8856a8afb06e41cb457b83de1bb43134577a30e0d442ae81ef23a615ae08586ed05c515760f786ed088914f619080530292020c29dc0d71c7106e60b281b91051142e395850b0a5f2aac78d452b932e4a2a18bc03f007a001205dc0bb062d142e31a81510641138698084e0896f1d9c1508627096e45e2278c88d22f21a1c89a44e19f82100c8a443b58d860ed225bc6130bf22dea223c781102d07be8c381ee880f197c2da43818ab2155456d41ef86a207bc6ad8df10c8603cc7ed8ae51b1e36d4245865f108a379c20c8bf516e20dc430982d9220e220a0f7c3510e5607bc8fc91cd0c6a1ae42f6820705420c6c2038ed122ae3c147e18d590c860e0443d8d55155201c45458d530eba08641b88bbe870310148a541ef83de0d441508aa915be2b1c76883eb22950d5e6d985711b9907be395835105423b4440d8d4f07320c84822934b03de40ac0c790a4844f498491e8f5681ef0e0407b84b681f3452c87e85dd22b903de07b80f9230e37b41ab861b044e19246f1422789e618d410383570c360d443958de900e2378a07bc0f709c23b8428540f789c203dc6e140f994f637ba07bc95109c2368424586cd15d615645158a2906a20fdc2788329088e300c1b8852b01ea03e407b831b24220bf463b86e31c9246941138dfe8a5725446d08559103d13c627083511bf214ac2788aea8a5703d4908850b99ba0dfc63b44f192a236842458cdd0ab20dac40f44e18a4a461c1a8872b241e18cc41b90f706a21cac37f86b90636483c1cd813520d20cac63344b7870212dc256895123f6461c25ecd571b1613d46d844b787c612b68c38dee8927040c166444788323002222d1870a4d0f8e1f1851d10850f8e395835107c647342a886b91a9e0c6a1f1c72b06a20f8c8fc863505421ae48ab831b0c46172c2038ec51ad1101e0a48f1a87c7148c6ab84070a460eec2f691fb06a20f8c19082071bda36c46c58de30c920ef42e08e96880f1cac2038d4f1c95101e2918ae10a461cac1a883e306360c8410e85c9106e0a045b68de918ce331c1148f8319d2421c0b78dca87c71cac6a743df82de4c821cfc6cd0e861e241de85b70d5639221c0cd35070213cc15092d31a3e0d546968729201a1bfc61586b9166208a487e883706310e0668f83550a464b4c75643059b06155c56042e19eda1bc200cc7a5119e0f742b4865511be117402d8019255202b405c92b323dd0a3e2b2872d10ba240c2cb92a683ff16a43368f85099e17920efc1df19f107962b186390995077e27b8d0683b7290c2aa8a3e83672a442ab8cf4834728d46794191907e48ec51390570c6d05664d58d7d0aae2aea0a5cd730ab22b22062c62d1186155c4f640b395d2) (q (ReplayFast.packedGroup 6 0x2cd41bb8b208ad7086444743118bbe4842109c2130ce6250a098c3db079604c4494430f8b5e1ba4187856b007104c6098831111f208d2109c6570b62084c2e946738d823a3c4c940b381663342188c6e9062108ae280822a8cdf19541ea8f9b238d18f631e85b11a9919a62d48e508c7b32644d289b08c6f192c2fd86650c6d0b2e30d82ca8c73192c31bcefb20dd18b65dd8bb90c9634ca302c5210c71180e1508767227117969958338898b131452345e3969615545ae45df8dce1c9c37f813b1cbd176e90685d98a4a003a2e4cbcf0ab229522e3c7270c3a1bf2188c3110d11171633687ba873f19241cf45c18ad2114a2dfc6cb141116ee7f08cf68a7714ec27b84fb1671168613e89e08aeb197c0c8454f876e286a297c02b0a13069c264c5b30135129e66a836917f5026e086835103ba4b3c04d8e5b1955030632680c0834f00ac08581a6882f15941e985090a26250c74685a10a8a49f422a43df8cb20bac20b41a792a2069c1ef8271264e21e432c88db001e4c9c43986450d9629ec73a84a70eb90f7e0d3827107be4c9c43c879b06fe336c58e854f19a90f7e8c38c66834f4c9c43986cb0b660f7c5fb81a7001e0fdc264852f230e2fcc2ba87bd173d15d63688ec1264e21cc91d865f233a43b423287c724bd14be25e84c9801e069c2d983df17ee4c9c439883f0da20dc445691070aae14bc2d2928b1e1a09d45a88b6509922dba297d32710e616cc1ef8bf7034e0dc488388ad001e461c94d8afd1b1512f65d2837f172109d6368865f04e9069e36885bf034e12f41bf8a72897b1b441bf8f0d146d0f7e99388730d9616cc222857507be12f42e0853106fe2e3225ed32710f21e6c2dd8b17144212f476b8a5887bf15d4222800f0ca24c9c439883f0da21b2c17285c506d60f7c3de8531220e14bc2e383b503cb0f4c0f245c79e1a227c6c083b703c90f7e322864d07be2fa22e2d32710f21e6c2dd8a2106e2284425e8ed7174515d6222932710e61b442df91870b8215d40d345c186fe12d22dfca8914963c3451c45bba64e21cc36885bb0aae3c3c4008645174916ee5ce8cbd1e1a14ba2dac36b173916ae6e6855715c5167e5f2855714a9079628981e48b170754400457d94061bd22bbc2090521153e33285f50dc112763968576888b1c142224077893a01da28ccbd90a3109d63238274872b1cc41ca439d80ce153a18ac643073901c6324807086270c54189457b822a2cfa20bc4170cb6180a1ecc3d91be515de2ad92928493092427b8d7a89cf139c6a3456b82620cf22aecf3f1aad14f60fa8a588a772cdc27c8b4688fb085c49e83eb065d0af615e847c85f30b7417c452f960a0dfc58a450b84d2142a28ec72d04b5142e32a802b001e0f541a891ba89e3026401544eb8c3234fa25dc4bb15f513163038aec83e34b1c0f844bb9d5234dc75484ba8223040c0888038851b0b6414643c9879237ca25ece2106d2296a25dc2d9177912de1148cba894f33241b58ae2818308240604363846e20dc921401986c6006224ccf491b15125610a848883b7076c2ab85591691124e25d8b708913270c340445f85b22022222c55f0e950e7e302839e86cf0d9c550836b1915110e6fc86451c61105625384411c4a069484144118bda0302205d13b0e7d100e01080ac88031b2c2df436786de0d9c54643fd80820ff21cdc0ad01a60e6a1f2cfb50459051e0a384f709f6352a1ecc6a701810c1618285590aaa2b621dac3b50ab2155c5e643c98da61b5c63243b594a2155452943a19b9a15546c6439b9d721a7a1c0cd6b0cda359a1afc6cb21b10d3e337845285d319445c042e385d20b8a19fc5550ab22b12177c8a510510ba61b4836d19150b8e5d4836717790b366d0866d1b390aa67648edc84c71b141da421786be0dfc9648c7c81bb0374208840907fe458206ec0dd081610048af41b3870236142ab8ac2820b04140d941fda5760ddc1bd8c0a822f147426287190dfd03de4c983c881831b2c0fe40bb933e157c783803880632cf41cb400f86a200c405d805103ba03dc086800e817700c405d82e3006203dc38b83212376052429d8056817700c405d80f70e2e03042dd8aab072d030602883210552014c8de40bb80624bd405d80550a5e254438b87190ad6117205dc53d006302ec45f8030817702ec13b803080e7045c108821700e502ee0188351018202ec13180290c2e0b32131c0c123f6026401883510176098c01a8488817702ec2758030817700c405d9072859b1b942a840bb859a0c5418986b906a2188c2a880ba859b110c018c0c123f600c477080c084ff279420a8a8c80630d4413f872f07322544018827f0e5e19441a880c105d20bbc166934b07360cfc121867908aa0c362e58624859b030419083190d8a1ae41a7839a84ff2544018862706a20e8418d830d059a09fa1d0c9510062189c249827f8c4e0d4413f438ba2e6100c7f24031803a00c404c928d1e3e18a41f280ba869f053409a84ec867f0cfc18d86c50d724cda19fc135029a13ba19aceab04321b0c91841f983f20f62060c0c1021a0d4419a80c1064216ec79b4335818220e419a80c1117a33c219ac0c106a207742e340c192a203020ebc1d71f310cae776839885774d2c981427f89c212620dcc57f037107be0f785db0bba452a0f7d0f30bb243f207bc35101ed) (ReplayFast.packedGroup 6 0x3e6400d901701a242dc0698fa721cd006e05880b9003602dc05a90b71342439c0678f99057209e43f040b5819e3e6401e801b057201e43a88759259a1dec15c80b50686027423f903908c20b7a067d0f308c6035485b80cf202e028c87b801b05722474408880f255e10e496683432072063400483ef0387134c0ccc13720b10636067901701aa42dc1a19039016a02740cc8189031a14a41ba90868147070c05190f3202e3e6423183a0833302d41a1809d12ea0caa0bad14d0ea21da43a79267007a118c4438c6f10da0d0c24088a90332066c3258892814743cc15c80cf01a63e6487383fd21e2017420382ad00f2093c01f90fb2072106c25f80a302e9101e879846305721d3c3ac877b080e1202218c4cd09ca131c82c440781a20ff487890b701a6439c879846300da0ae434590fb0836101a20ac44921e9101e1c48e7f072e25f21fec0d321ce033c7cc90f3057202e405b804300f21d643bd83fd0d061a1c33d90fc87fb118c15c84848593119c3c0401ba1f243cc00d82c9202d0eee09a90588593021c036846505721e8c1dd8f9901ae0ac4873401ba1e643e400d90f501a6439c03690f905720ac465242ad9f323eac1fe90cc8037119415c885108ca0ae423f80cf1f320ae41c980d321ce0ab487082b321fa033c7cc80a308920b248788fab00350eee23283a18572214415c914c8727019c408880d25c22224001807884f309cc1428279219a38f487042b985720e3e87b83ff21e50cae81c82df82e243d215cc1c303ad08960a290588387033c80b80d5216e05440a29039072641620b8c189031a421c075877c81e704ec82c40db901a1e540e682dd0b2501ce06d837f01b601cc21840db82e230441bb8171184a01ce07980db05be0ae4039837f162d01ce15c8b07057208940ea8073162e2dbc5b586d30de221cc91d81c316d90ae615c809b01e50b7e38286728573036c382855310460ae4664855301e6036c3828823057237ec4a08655044a37ac2ff837f18d20e1c2b7868f0a160d149088299042a10544cd42b981b6154c38288231bf608941c78072844b036c11284451be20ae41958b7100e617ec332873f10be48ec0e18dee844b03cc2a980db0e0a089215cc0db0e0a03cc2a98ccb044b272c32a809a81b7154c2f182df05a608941d080db0a12142c15c43a186a6272c35f8318844b01cc328865515de0e8415c83bb05b2082411242df8bc601cc10382df0ca2195457783a105720eec16c82258c0e089216fc55305be17b4203810b01b5101e39583531432154216fc5e3001e01cc079870905be0ae420380db0da2123c39783a11bf6117a247c0f3001e101c06d83d50bc601cc24b8aef0e6e4b8c1d044078e56186c40a42df899203ca039c07301e609dc5cf817106fe2e2a039c2df00e605c43b942df85be101c0b8852e880f03cc0c38d1b02e20dec631407380e60b7e5d9817117160dcc5cf4171917e03ca039c2df02e201ca09fc6e7253901ce24780f30aa63c1c039818718d22c1c6318c2501e6154c783807305ba181c09f8c6680e702ac2b087050dce198c184834904221fe403984411c2104fe07987090b4a101c09f85b6891f0dfc218c37b19010b7e2dd8377077505c639382df02e10eee5cc8ca285bf03cc2a98eb50d7e27ea0b8c0f302e234ba15ec2cf05bd07ee4cd850a81e72b44382855301e6194472b89f281e70af407981fb1cea39a40fa83ba857b07ec15e895d086239d2243c99f100510c656887050aa610c42e4897b13e510c61988e68857b154c56887050caa272c4f9429b8dce0d2437e8931241d036627a924a808f1aec02382192461011e38a86570f56011c2e5829b08b9011e3d593810e0a1afc35d86b30d7a195c139832107aa0364243848f00d61e942188537008e3cc415e85828f571aec32b8219054e39bc3d2c449015d1e8e444925e8f1f3cb490d478d8c36003a2f2c32b1a620ddc66c432b99b20cac1bf8c728657392c1a282d30bca0cac3b345e585a60d1472580311bfe33643c68bff04ba4454150832b8e5e0cac2f2478d84720864150862116ea4572018ce4b068a0b4c9c0937d00611b1e36d865f1f450c862e987130d8d0556555814902aa0c823b6c4cf07f623943fe876d09fd1e1e3c3809c8f031a14240477993864b723a3c5290afd1aae47183568d4b14443524117822a1aac08b473f8c9641ba38bc35517891bde10c850a8deb003c67783771935080e1c082030dc3003c50f420384060a8432d86c10db618242d186d70dc20e1c8d08571124219146a882f71aad1b860079174840718943048203068e45721c0c00f19d60ddc64b42038d821b6c30483810de221cc41f82031aba1b7c6b14203801e080c33691088d831b8436046e58216387a371c6430216416a370c377191d1b7e94586d7840e09a2360c00f19c51aae3629204862f0c5c03c46a980da023423492b4847b0abc11e9048853f1c5c14f45bf9f763efc29a8f7487b307541ec440b8c92102a245c48b0b7d1a9e1048b0c8363144c0d846a58dca1c0234fc00f0fde2c8a34ac7270c451a4623093fe8a0b0fe42824689a4f6499c26d846f118e082a340c729233119f6033806d1f7119d608a878e818b00944ee89c7142e031413e40bf817e28ca062c8c30ab203144e3417ba422017c10a830f02f519ce2b6874a8bbf))))) (q (q (q (ReplayFast.packedGroup 6 0x40e402283ff019d036e8798683000240e4022846301b643c41fc80ce81b700bc001841d00ad030e7cc90cd21ce3eac1f4403d807a036c7cc403d818600f407990b6807b000481c8193007903ce26690f3016a229c8ef800107ce40e206dc449202e030c8798463099a000481c80db21ee03cc09e90b706864d6448e40f3899a43cc000800320b213bc0b082430556004206dc0012072055c0a290b720b20d0c058875a81871334879800120720ffc0eb90f70892055c80b90b7028a0d0c82c875f251e0f9a05cc0df041501ee26784db044a43da030c85100f101060ab8f98804f3dbc9108690800343cc00090f7004e43c41fd8463182611fc7cc8811026e4abc4ff9058804f43cc00090f708c60ffc0208811101a4b8401390f50892405c8a68f99026e416426980b0808343cc000891d21ed009e00090f707fe009c95792e113f2134c0e190591f3204d48a690b700f6405a000c00102a23e6476690f30082075c2318c1321e211fc40892e1001245348ed9017219a11442b285cb1c5a1892020c5210001009e0209017035242dc0c481c90f3a1dec013806121ed009e01390f10082405c0d490b7031207243cc92e11ede093a013c041202e06a485b818903921e743bd802703ae01fe224807e80830624013802f9f32075c01e402781b6054487b818921e60ffc23181990392134c058879480371e5416881cc800300bc09a90590002118c8794001804e43dc00084d321e50006879802721ee006c1fb800101621d3c02080791f3101060a4802f808243c401390f700360fdc85b802f083e04dc87990fb20b2134c2318333055602c43ca880d039a23d450583850d061d1487340b1a4ce49ec1f78015024100be85b802f21f20104878802721ee006c1fb8f99021a01ec80b914d007a05943ac81c10ef605c403fc7af21e901ee22490f5011a118423f881125c201fc8ed90cd269602e4873403d807a2132017c01b07ee119403d8189005e42dc05881c8805f0eec01390f7003600bc0798f98805f01ec0c4801b07ee43cc01780da80f7009c87b801b018642dc09a905900f603ce1fb90f300021a2441940c3804e0104878801b018643dc82c84d1038a15bc1fb8165083e43cc27790fb0d122d5c41284ff101a18443fd40c388ca006c1fb81371f3211fc051c81110260e4c970876b229a01fc8ed81cd202e0b44866934b21cd01ee0a48f9880830edc013801b0082416409b84248083009c87b80411022018648e90f28083009c87b92af13fe43ca013d0f3029a42dc09d905902a23e64033801b0a1e0fdc23184c709b643e4030841b0146421c04480090ebe4ad415890e7004e220480b402782a23e64033813b20b2006c28784c709b643e4030841b0146421c044846307ee002495a82ab01c643ec1db84d709be149427981151d963b34013807f0e9e499c93d872101864334020841500e60ea48b4807b0bae0c043588739218e2d4a061c10d2695009e1208451004d002687d8f991d9a4abc970914d00f201fc80b8009116609043f1845103de0b1401340a3a1f63e6400d83f7047e06fc87a80a325c2453403f9017116609040d2934a8147009400188110d520aac0668479059243f2030c13b20b2053485b81511f32131c26d90f908c6006c28784f307ee000c76590f1084e010c7b783a31c3217b43a787510eb24b8493d92cd0ef605d480b8061210e06940bc823f04da0162030c4c709ae137c033808901c61c8439a83010b5a26b439d402f8d12496200dc123018604ec82c801b0a221b0403090f1005e0e8c879402f899a43cc06181511f320184878804300f21d3c3e3801b0d1243e401785290abe25d478390f5047e110484381110112038c0f5839c8037030c03090f1022a149c0a88f990086028c341812300f21d643bd801b0ff643e2051c06121e2030c08a81511f32010c09d90590a4e133409180790e9e49ec9d78015014603ca091c0c300c209e487840f38c52001c87d40c3822a030c87b8fdb001e06ac09140c380c243c400180c301e623842bf85291f323dbc3a787c707ea43d423a92a5114a161a079c6ed21ee018487884cd08120ab47cc877f1edd030e87c86ed21ee0184878876d21e50186001806121e603cc06190f7057243e4267818c8573030c08a80f321ee3f6c87983ff0d82070c2699059026a070417785870dce11d423c89af0dfe43d487e872707521bd4332866b08e1030e08a80f3029a42dc09d905902a23e6429390f303ae118c26384db21f20ae406183ad075600bc87a85291c4a25d40df87c70b0e203423c84810f2e43f215cd0f30a4e0b7c37a832b0b9643348ed874f0ea24b8493392cd057243d4224823f202e449484342b98d5245a433382b8865743ec345868521ce391c87e42df8c9e185c7aa872708f21baa079c2df02a23e6416f84cd21e6131c07942df899a43cc87b82df1f32118c202891d10224abc9708ed485bf0184001808285730a8487e418d8d8210140c642ad8006238213cc40d049f05447cc418d81063e6206dc149216d03461398e98819f23a404e40b582824162058d0190f39028e2d9924c803710c487940038036405c05890f10006118420a40038036405c05190f7019e3e6406890b701a6439c15c80b500f201fc00180b980ce39fc06d40b58036405c06890b701a6201c87340b1819e) (q (ReplayFast.packedGroup 6 0xc65292b521e600540eb9059002e478a001c04120b2000c00ad0f3004e075c1ff8014804f004487a83a925c24abc00090390c62005c95b8f98800700bc80b802721e20174047800b0ade004487a80012072000c3cc8811039207348e5818903160b54056844f210e439c14b829d01de3c7427382050a91010615580030082439c022868300924a3c3cc93a903990126000903901be01240054045800240e406f800b002243d423584831022204c947876b023e0de40e64041800240e406f800b002243d42358045090601044084049841643ca022c0012072037c00582d5039a1e64020d0f3251e082a013c009005e405c00890f5004e01f2004d0f307ee00bc80b800b002243d41d4804521e2002487b84cf0c624abc0204045802243d41d4800b08d6009c23f8f991022005c957863080130fdc0179017083a106c0048041902201fa00bc07b001500560a290f68017004487a8461001643f400a90f9038a00040018045002e13a402088ba808b01b487940418382058200bd0f9001643f423c801121ea0234000903900061f243ca802f202e023c00b818b210e06fc06682c51f1e439a00bc01121ea023441a400b801600bc80b400b802a0e3c00590f1057e43cc036801121ea023400b877080170afc00a90f7002243d40468001207212c401e8f99008201a4005905910ae405c022801121ea0e940009039009a0f0c3f687f30f8e039421a80fd0a5206240c58f1d210d010600890f5011a005487b82bf007a3e6400090390082011480b926d271101161fb80508083005487b801121ea023415f83a5000240e4258804d256a1fc41e1403d80ce103c93b8f5e802f1dec03f4015a1f2005400b802f03ae014480b4017800240e487c80171f3200fc03c87590ef61d3c073927b002243d4879846900da023401790170082416406f811f0f9200f40df908706fa0d82020d0f9005e405c87980012072005c7cc803f00f21d3c3ac877b038200f6047801121ea11a41d4926707e201b404680030f920aac066847921fa199c2404017802e00540018056805f00040229038802f004487a90f308d20ea400b8041005e203c01e83f100da023486293890d060aac33387c121f90106878801121ea43cc23480012072009c23f8f99101e204c966876b0686405c9dc8784807b004487a90f308d246d2017c439002243d43a38434802f43cc00890f5000200bc81c4015a1e6004487a800120720fdc00b8521002a00be26684e513f2030c82c401787ee004487a90f3075211a403680012072000c20e841b1f3243ec01f807900121d3c3c5926724f60fc40f78e7121c222ec0df81c1210e4164070818b06c224cc1b9811e802b43c400890f5002a10847cc8f6f0e9e1f1c3a383f4802b43c400890f507ee43cc87d8015210e06fc01785051022203c9578439002e0fd40f78529214d00be01280030d161a148738b1121f9005600890f5000240e402683a908d201b404680e10316005480b803d1ada0b2401790e721fa4334162804f0fda276439990e103d60a5c135403d831603840268100805f004487a80030a0a35b4164868321ce43f4162829d05e900460009039008242dc0088045202d00468798041216e000481c803d21e20044843808901c2062c017804900060aac27482b121ce0a5c201826a809300040208011089606ba017c46300da01340b640118092033c01e90f107f2118c226844b005e02540018ecd037e0334155871d0b1e08fc26684e500224162024c03d21e20fe42318041216e43e405a81c908fe062440880a3255e01247cc40cf807a43c41fc8463008242dc000903908ea10fc87c80b5039211fc0c4818b101a421c3448f1d20b1030e8f083e6816b43cc01e90f10f324b847b78f99255e43e4024c07b10d90106879802f016a118c0178041018600f487880491f323dbc3a7927b25c2019c001820b21f2164411f8243210e0aac04492b48187000481c80df016901260ab802e808300f4878802f00921d3c7b780408093133401e90f124ce21b4879403d805e000481c8449202e00f487980150326063c85b908702ae3e640eb83170e9e050482c8689026643e2017c02f202e112487890f7000240e487989d70fe2204448e402f800240e401790b7008b064c00a402f800240e40179087031e0052017c049005e43e47cc90f721e6101400a818913ee0112024d0f721e60ffc8798001207200540c4818f210e04f4022d059008a43e42a3892b006a475a022c4630d12497a017d0f7000240e47cc803f082611940304015805e00540618063000240e402480df20b2038484381bd019e0114001862f21f6020c1fb80f30d0a1a2c87e90e704660b1487a80d105e903ce00a80030186018c04190f3083a03cc87b40c3819e025c00190cd018609cc0968285250e439a061c00120720114061804901be416409e8e0f216d030e06780c31f32000481c804901be41640709087012e1fac20990f7028206b470940c384e6025c00180c3250e04b2024c001009240e206dc17301390126022884e802b000481c804521e2221c2b98f990ebe1ddc00a84090091005687885730ebe1ddc4438f99000240e40228015009343dc07d80012072037c11240158ae61d7c3bb84b11056005402440cf81b643dc34180012072011487983ff08c6033a079c4630002) (ReplayFast.packedGroup 6 0xe14019807d19960754993887310fa1f0c3df80d91986142c37b8207173e12bc16b936701c6200414980730336351454140e38c8e331a06cc07d199607549938873107e09a4103928b198d01f603e8663040e330c01983490dce171c664830907ca331203ecb1700660d2437385c719920b741c283290c360bcc66285fb224100ce58b8033199603bc21e8c93198a17f436986ef10e21d3443c879b0f6a21cc40c80e500e6005c4ad895f00fa32b429388ed07d603648f584e307720efc06f80e301d2094c12b82af0446119492d40e99822047407a80751781038e1f582290bd609442f482b308e616b492d407d99263b840714033998a324c07980e90066185c6498287195a0fac03e4033998a332407d80f901fa003c64084af0066331a07ec1b7162e33245cf82d905e60d5489040fb81d20d5420c40f99926184c58b40e5840e09a407240f38c022c5a019c0ef002e1b3403980e90c2e2c5c66482dd0cba00ca077c1f301d3039466180e91996331445f8347162e324c306932710e620fc4b0886b173e26e4401857b01ea267c00b843d0afa32da074c00f120e1b9c0738c931986005c0398349001e320445f8a8306de03a465684f506220e7c66440e98692136434a86a481cf0d5408b40e5801e128c64040e387ee003c48340d38cca17dc7d240d186ee34da067c5a50801033630d8260816b197c37940a38c2e3b1a04ac09508d611cc8b34095a2ca11b48b8407d86aa452202dc9b506ee0922023c0950fd20b7c25980950fd21594327872d00b6147438e8a190d7a1aec35f80470642092c03e405b812a1fa42b2864f0e5a147438e8e23008e4d2c02d86a2812b193c39680a3016a025430c85650e3a00a4023805a8187191c40040958e5a193c04a86991ec21a8c2ca85910146030c8fa81e1072a4d2c0668efe8187011c91940958c9e1cb442e858d0cf21a8c34c8095015e1a4a05ac64f0c2e030c2e6872d1eaa033405a92e50cf22172066c0af08ee03fa061c6170e5a1aec35a86fb016b16547d740a3814619c430b872d0d6a0bea051c50b03ce09a43b940818b5e174a03fd0a32182444c890850d2051016e32885cb1dfe016c1cd407d8ca2116410680d3167501ee00785630a2648747144003898208540018929085101e636591d90ec618ac10387a7230101b60858ec0803300641ee86550ad2145c0898077043e11740568f450b8101a6114800080cf2b3c1f58ab280c31b9c823405d80ba0184321864918d9018603086490c861c240ea8db9154609f2030c6430c92364a02ec6490646254c3218649001e29ec6f140558da60b842f3402f8e4e3c22013c3110dce15ac01386230e01009e90883090dce130a00bc017004e00ba027c2dd0c0e192474f87b1009b3ed4128402f988a10ec017801700930d4c022c363000101063c681628067190c4314017802e361c6c7802d0a5d005e6c780170dee2f3a016c02d006633da016c02d19460dac55c830920e500b66c781d500e620040168d8d138a002c4ed402d802e2f3c6c7802d0c921bdc6c3402d83aa0102013c0330bb633da00bc0271b1e01cc02480171b1a192c0ec4027806633dc024802722de17b41a68d8b002e3634039865f16960a847828638804f31146c580171b1a00cc67b80730cbe0d4c5a58d89054210ec1b185fb1db218e200bc03319ee01cc5a580271b0e193410480171b1e142402483d8802f00cc67b8353001e171c3738017005a3112013c03319ee1cbc32780450c2e20ec622843b0d36009a022c03319ee2714022800b801e0b4c1a2829900161252024c369194501165a58d8f188a36242ff8a4f10f21e6c76b8d8a808301cc400403f8216277a019c377194500be67b837b188900b621d802706f633da013c3530001005e393861d0ca21a6a009cfad17e2192c6f640118982000c0c1817b0022000419184cd0122024c0428095004a444c8a890a3056a04bc972906d22ba038c50940118982000c41b8ee7017a060c0bd400384c2000c28580170022024c04780130cae0a9a009c025011e024c77e8013123500460018011004e0f6c1e5814f0585009e0018011029e0b02008c2610006142c01385e50002005c1508010804f000c0408027040204c411b40278ba216c41878236802f000c27583f307b610743619289002e03a44e14017800613ac20e83f32512193c28582610126023c01282a71236050c48640038196098401380170796000c4cd401784c2005c0658027843206ac14084f10329005e00180550ef1000e1ea8002802b0d4400540119d0203e2001c00300aa002e01a802d006626ea001c50f000500266d185fb16a5000e25280cb04c2053c094920b1f164a2435c92531d560a841a882f30056179425d87671276180a000d0f3001643dc0048003216e04f47cc8405002243d42348001207200fc030400b800642dc0a08009a1e6000c85b90590012002c269815721ed002e0049059002243d4879800b13f2000c85b815707fe43da005c001018640e2004d0f3002243d400090391f3200fc00481d71c2e27e2004cf9920b243cc26684db09a643e487b81d7000642dc2c881bb000240e401f801121ea43cc1d4846900f21d3c3ac92670f8e1dec8b48975086e120432e8529214e43f2001c02f202e0024001806700f9000e005801121ea11ac04680012072))) (q (ReplayFast.packedGroup 6 0x48e2978d61022f045c08dc3690015045e08b852e82330c2416983450ffe484a08bc1d500e6044e326880081c7053c9b340c38bba4512060c5a30bea0302050c443030e3002038c59b10ce0a8a034c35300d101ae035918a80d31cac38180690c3a003a034ca7101c618d410380a10e56030c0388703001e186c906836300d22da2071c635040e028439580c300e21c0c007861b241a29c463140c38c6a081c0618a7101f6028439587030bda48346f68c691dae287494540c38e561c0c0078a710c363792052c75d12a902868c380a10e561bfc35b800f242e005a050c72b0e06003c30e80a1230e37aa050c72b0e06003c30d80a1230e3782050c6490e561c0c2f68635040e1bfc8c380a1251637a2050c4ab00e61b343c483270e85016e65783771a0d00fe32286431b75006603b80a1230e029436a84f700b6042c378887910e21e6c44880191b26046c6c8401980560d1c07180a509ee1b5408586ed0de221cc01588bf014200641f189d119fa2afc092836f17a600fc0a688030c82367c28e8116814b028400c86ed018600ac45f80a502260f8c4f08d0b159603a41b788731e1e05345ef8dc110060bdc08bc3c7022d044e05280c3029600aa071c5a50c8a160437240a5818600ac45f805b0142006408580a503be36e44ee8b59159204cc1b78e6b10021cb43238bdb12da045c1e388028187461c050405b81c6016c050804709e6042c08984f70daa13e40618d41157e29ec67e8b4f05520dbc745838710fa15bc3df8599038a0e32061c11300b6028406180e30c861b5427b805b0246086a089c0e300b6044c6bb8643156a028436881190247003c00c810b136a0dbc6f9411994f633cc0998b468227028427d80c30d81038e02d80a1008e051c061c6f7020d016e02d80a180ee0284376810b0932252c7ed8493018600ac2978bef0dee142c10e8b7d002a4b8c0808264818722fc13480e91a4a081c4398371107e2df494586f717dd028600c810b01421bdc03b849914462fba050c0770032042c24c80c316f901de08a8951137200aa00cc4f301420064402806d917e00aa02dc4f30225006605084f30216016c00c807701c613dc36a810f00da0edc07186d50de221cc41f928b0b4a154c147830504ea15d432c83b4821f36042ab8abe80ef006402d80a109e601dc36a84f9021e046403683b7022a3a1a08cc119155d043e27c8557021e354408cc1150361043e0d3810b0daa1bc4439883f0f224a2a03bc05b021e00642d281a70e1210cc10386e48033016c279801901c6046403b8ac88233038c2ab80771b4d038e19f8c828033006402d80a109e613dc27c81190aae038c122815914f6011c08281db1afe0be46c140e38aae01dc37089e913d607940718dd4823304645538ad30cea2ada08cc119048a056453d8047020a076c55e82f91581046608580770dc20f4c08b8ae90ae245ea03bc077119e489c24f81fa8033016c050810f09ee13e408c855715ce006455f41199aa2374c4f88d810246041a087cacb0aae36a202dc4f30dda043c02d858907c5016e08780a10aa613cc08c86d100da0edc41884f31e4a016a08cc10f0142003c08c853b136a02940998047028d043e0508e01021e059427b8169014205b46c883f7008e366c4e4819d01c505b6050810b0cda16a40b6817194f600aa0b6c6d501d20e1c43c84cf1ecd05a61fb80a10e12364c4e689cf008e367c0778d9882cb043c27b80a10aa613cc0d3814b1e4a33f41bb8ca6829703a4439883f02161b7a087c3f701421c2438684f3021623bc087814b034e1b440748873247605a445a806d02ca0edc6bc8903085e3d446ba4169959615646bb41658e1a22d44e089bd01c5043e27980a107aa23bc02381650e0a154c384810b05da109436892f5193a068c08782dd10120aa432f85591595059656685591af1043e5208559168d028608780a100e604662798588821f01cc2799077021e430c039410f814201cc2a984f30aba043c26586d1076e01b403983dd1b59028608c810b070e4a6c33680a08233042c08c929b1b4a1b44378887910e21e6c448811b01410466005807302ca01cc1bf837718a20464682416589f2430c25041638d3e1bd416c908082c33a9457b4139a0f2455409c904e82a7188c383414f86da19343e188411d3d0536365881c8287154c8e8407580ea21820a0c2190cc5038e085865f0dc6038c1c3413385ba1b8a098c6b71d6503ee07d8b6e822722fc089412d8caa0f82094c7050f1d048e1eb8212821315540844121919e18f208fcf1f09e1046e36c81fe822f194413341138ace05a2080c21d092903fe328834e81fb046c0a940fba30e2ac459940f986aa18ca079c8bf0a5d03be79580e301a503a60ea932681cb0d2418840e388ca0ac4931407d91da005a02cc5a3112a225c41f87cf0af20fe4703403387a6140c4a18513082e0a7c24d805924fa3af2005cb1700fa32040728ccb0016330c284860b05a64c9c1038873107e3a7403e8c8101ca332c0058cc306961422005c0e901ca332c0ea932710ea21cc0198b9f01c61b2403e8c8112c222fc4a88a83002e01cc00587f708f6441a074ccc501ca332c58b8c110a16085403e8c81045208dc1a8800081cb01f46408cc506a62c5c2ed8c1101b30d8c034403380661bdc10c8ccb0c36130203ec4a3162e) (q (ReplayFast.packedGroup 6 0x80a048c69f0dea4a8c890824d05ba31e2047c11503d2057203fc66d1aad01ee1c08063868e018c113888f00c6032c03f807b2422054406e808d8c4a011c313407f861204fa03dc07b111e032c0d58c910612018c18d813702a2045435781e280c709a403f83470162047418480631ce6060c4dc80f5022a04ec43286e70c4a1824047407f81620d1c18481cb016204bc1a3811d0612060c03f83d106821b9c19b8001063609a407a813b061a023c0ea808d0bca3f6c061408fa2923f04202813880ff003c05883470ad60c2418d826919ae04d42e580910126023c0128af900fd02c61a383391cbe1b9c1848319061a032c270408d83aa17942fc86010c12011c07d408b82f6198a038c83700e1015e1ee8056810721242238e9680af1ca428a81311221014e07381151329007e00f801480a3045c8ca404b979a048c6be40458bf61cfa01dc52500d10086114801d86aa011200dd149003a118c06a90c101ae448405b8051007645541ff869f004204dc83684d3066602c400d4021a18244848149043004208bc4df87610eca1dac3bd81cf05ba23d201dc01d01aa430406b9121016e0144010838901150086890902904e60a143568e3d21b5007600280512052020c0bb805700a6436c8a19043003a45648a4846f011a1d7c3cc802122aa05140ab906d218208bc06f84db009626fc0e38e79224209cc1c282ab05e100861d184b107f60e9a00ec08300a605dc00f805100424b3c00e4021a08640a40c4822f031e06ec0bf90a2803b45240418057228600ec00f805120520e8c00e90a3037e0604495852922a211a43c38434803b014481480830042007402b914300a6410c05c90c1007603840649155028a036c83640c98962215a05cc15722aa0f348f9408da55e4a3c4729155028a02e4836408b80a205448148ecf0b7a410a044c6210c4e172c2124087919e04541eb8b7903f10216576865f15d501ee0bb84568063191c27e4005800a053c0184005800a00c41c2802b00f6215443a80e880f70674046808b0c7d0136321875c8063001401886d102161bc2018c04d10e648ec03d80850ea6111400280310a120322018c089010e022c1a28e4b0062406c84581a50309021643980ed01d625cc00281d5001e0a6437b82d31c96085404240eb800a21cc07681d50f86021c045800f05321bdc1698e4b040e0854042891706d20a443238a24810b0214244861901d614fc64240ed800a1bdc3ea87c301da25cc023800a81db0014007850b040e03b41bf890081db0224043808b06d20d9414482ff059e2514055c72f104d01ee026807b000a142406480050dee21cc91d808d011618ec002850910e61f0c50689150c96001428588f3040e02aa064c93906fe258a03dc04d10e620fc03d8649000a0754169820706b2067203dc8730f86001406486f705a6081c076807b122903b6043808b0c9602ac148836911a9032603d8a0c8157021c045828c80f70014046808b1c3a03a2026c04d133a02340458005015603a4439923b0c762662026c98b008e263c002802b133203a47198eae800b01ec00280ab00f60014086900d13150016094800506ee2412002c04d000a0dec468404d809a081c002810d019203b41b9800a81db04340268207014d032649a80a78e52148c07c404d85ae05341b7808701160a24026832d0fce4d9a026c005021a01341aa837b010e24d44a280470e0e055449c404d85ae04341aa812900f61a0c1798005029a0214044808d010e022c77790252236425c88690d3014e25ac2a98557032e032481e85471e2a03b44cd400582520434002807b01121b9c026868305b60bcc1a48309212e384c19e404d809a081c331810c809b0434026900d1401013608686e7029a0dbc043808b06920c2446288f1033a17b4026864d0b4643ac2dc404d810e022c47582d705121f143d9804c82ab06742f685a30639053e1bb896e829b001403d88b106ee22da094c129021a00140a7807b0d02262a094c10d000a053c1bb8681001504364bb807b06ee268a053c36d010e022c0864005800a029c45f8948814f01ec002837b1345001603d8005014d043632588a081930dec49740ab929a0dfc49140a7931600361bb800a800b0014394816b011a021c0458705115602ac72781291ca90016394808d010e022c00288ab2616393c7729307182a279a002c72903124aac08692030a460594002844d00a21144053814d201e0322002c5670312021c0da800502aa00320b2c53f04de0c2c18f400d9d223b6c006808701163cd48108775203905360068089011a42cc7bc90310eea42a203dc14d13de01ea094cf3b0251053e46088aa80f70534046808b145605cc0a78a15008e28c403d89d302ca216431d407b829a053c50a817300f5053e0b98a2b029e2334757885b0f7205b448c816912ed05b6757885b0f6e19140b688fc82e71c6c38986411456053c466814d011a021c04588fd02e6285464e8047123228c41b8863b05b239ea0b9c8fd0c8228ac0a788cd1d5e216c3db816d0cb224620b6c08701160dc42bb4169829e23340a687310112021c045836b06ca0bfc4a48909068a223c725818507324d2c14a900882cb05343988089011a1eb4713825b13e9053e0a68e6d068a25241bf8976829b28140a5c5d900d1051e2bf8bb522b104ce72f813b2421) (ReplayFast.packedGroup 6 0x54020868300ae13042f6861b036636142f287671bba1b3402686430cd2217c12c82bd0d19015e02a82191e3e04b418c868306aa05f202ac0150082015402b80c517da2d9c6ef80870366361436686370bc9031602b80550082186c28c80cd0cde3edc039857f018a03543668b491afe35c42fd8f2081ab37245ae863717c903160398d831b56376c6ec83570d9a1b6c2e24057801e005406a80c500ae04140298d1880af005406a80c500ae07cc0d9405781aa031401380dd00ae0dec58540dd86f612d206ac00f004e0382062c055001e005402080c51762345c68c8053008a1b3431b8d12818b009c032c37b277d015600a80910066012e013800f1f2d00ce30c864f1e720f5464c869d053e333200ac065002a009c019850b0c320a0c64c8cd6806700540748873004e0154020804b00a203540918f0f006603140ed40d5973a0ddc5d8405181de32e2025c01501d221cc40c802700ca015402083451c960b4c39780f505760ba47708a7b00e6012c2c588ed00a2369a00ac1a701aa0194285821d023e0374080801500550376032868301b9019602a804100ca3edc0ec406580aa039c03280df03b5039e2a98055018a039c285821d042a195405683d501a6116c2d580f70609039e02a83c502b2037e01980ac818b1c2402a86d1034e03a4013887301be048c786803301d501560768055007203143228cbd06ee345202ac0ed0082162c02a8d6114f9015607680410b16154c06280e910e621e401381d501ce015432981e501d606441ef866d01f1015607680410b16031402a8d610609015632c81d500aa35bc6eb40f986ee344a075c04115ae441c6c040c581da03a4439802701ce1bdc3768041197203ac2c5815907a603142898621084503ae37b8cb901d603b2077c3771a2103b637b80ec81cf1bdc07380ed834e0352073c6f70d9203a443980e719722b4c1e2853101d70ddc01c8d1081cf00340ea80411ac201cc40086450072345206fc59f076a00ce01981b081a71a0c7db80b905b24b8c0698dd681bb003c01380dd008e037a070cb2906f62c1206fcc5706f6343a06ecd1706f6317a024c37b14d5010612380e106d62c5463f80411982176c02484b7181d0106070836b008232e41238c7f01be069c16980dd1979038612380410e162a5456980e115b6069c16982071ec62b52070ca430bb60124535822915a9010612380e10dee0864073836b152a010456d40e798fe010466040e181be16d452940df86d20dc454040dd81d221cc41f810b040e4a2c65c86f7173903163648ad30a620f140f2815881732fa45f381f515e900961a3864101e2081c01c830301ca02f490880f51dce0094384870b035635840628f3313a21684516403985a6086401c8eb1141d00e616982190bb608441a28e4b05320c24013801f007202e435a83af067a04dc09a813b11f6178205cc2d304220a6400f803904320d144cf82390bb60b4c103834505321904184844305422dd431080e922ba3c0c43982e50a5a20fc2bf814722b21aac05c40db8646035e0d3895281ab31641bf8cb881931b2c3668b7716a6021c01340c38bf2183c2f240bb8a1e482a05cc66d0cca37da05bc665207d02c6013800f127902b600780270055024e0468698811f023c049406b815a192c03540ad974e190c5d2401b82b6006a055c5652709024e7318219066a173c2d781108123024430b81b6812303940238906811f186430b808b0dee009c3b9408b801e0bac055407f83e21a82031c0631a120ddc6584063829617940318db70a1203a40ea8873107e0b4c103928b1b79018e6d780471b7e179437b8b5b17ba4b8c6de404599f601fc67f866500c633e40fe808b1a02050403f8cff175a33f475b923b10be0114592408b83fa03a443c874900fe33fc0ea808b175a1cfc592408b8116018e03f8cff03fa01546808063117208b2031c1fd0dce08841a48fe280ab19942f785a30c920c8c074805501a63d8c43c823d0f364ba4703846300c5022e37b8cf880ff005c0238cf919f601fc68085f100ea194c95c8c1f01d221cc2b28cfd13aa064203fccfb164a40340108c1e80eb2c9403a8027257501d6023807f1a022eb467c8cfb0c3a20b428f8c1f00ea10aa03fccf9175a193467d8e371649017e158873d0ed6017a035c64719b50016002806a80f70014077403d800a00f2031c005145d0186002838280bf00141924027868e0c2418c802700be4842013c08b03ee01841ad8063004e003c31386251dda08d49c0808d0052086405b80ad012201ec03f876e811706ac0308027011a4844031800f0116009c45f808f22ea142c3708123012319845d5408f80c6017c0138061020604542938fdb0372189410a80ba8117009c030856b0c49009e013808b0dce0c242a1833a8117018c007808b04be25fa045c063001e23140b182f31de2022c00788c505e6018c0b183090632018437380630612087410a85c3095240342bf84a1223d01861848347063202440478061068e018c0078ee12546024c10c820281270bcc0b191208123018c770808f00c20d1c6b0809122aa024c7ed4091868e0c2418d8103011e01840f6408f811e0d1c099408f811e0d1c184831b068e04ec19c408f80c61ba437388bf068e0c2400780cb1dda4e0419b8ee7016e031c0478527063615040488093808e)))) (q (q (ReplayFast.packedGroup 6 0x3b5c60c4013917e006437b8025006203a44398073005a1b2401b80130eb900de510853d0c2900c60158019011602b41849073006500ae00c86f7015a00ac0748873004a1b240368b01006601cc01b875d0c5a0ddc03540258072006402380310dda195401280ad07aa471c97a84270a42022201cc6f7003100c60368a7b015900962858019815a2c0401280770072006401d803f015a29ec54340198076006401c8077021600b40218801005a01dc01c8019007600fc01281590ab22b9c52b92e300622ba2021c03f021600945e88d9310024b8c0ac80311b2900fe039802502161e0c400403b803200e401286cf01fa2fda018c49d0159006601c8077005a0094018878300322fdc034804306ee2d0200cc03b0032042c29c802502b21c142a9803f0ab22f446c992e31b2a1d2c4b28074807f1c140128ae714ae4b8c574874b26ed00ee03980250032042c01d87830a7100ee51e8bf70032042c012803b16820ddc034403b9c96111407a803a80630094830802502e200c201cc077004a042c99388750072019401f8de3004a2b9c0128df7015a15940128d930ab21b24744802b1a4e1fd4770805c807f00946b08b01006100e603b803900ca02b4085932710e222444398659160202ac0b88487105e009400a815900f23b8401f4079802a1b1c2b880b3054900fe01286c9159232bc01f87bc80cb194c01c80ad10ee159428e922b0a42019442e815f015d00e603b810b264e21cc0058079015a00943648add160201cc298803906ee346a03cc025206501de45f809b005501a66678647174100be01980ac805b00b4015802d015a007c017850b0dee087410a811f091203ec085918715ee192c4a8807302362002017c0ad004a29ec5b4402d805a392c07a895101d221cc40c8ee1230e2d5c039807c805b02b41fb8025005a2cb446c8b2b0dee011c5788b2f01f6192c03d402d804a261445f80ad0dee041c37b88bf015a00b401980fa805b05843718b6c804b02b4580802f0a5e03a4439883f03aa16cc45f8269040e4a2c0168803119227444b880250df100b629781d501d221cc41f802f04d2081c94589b901ea22fc0568b010cb20f1c0168ee103a200644398819002a3bac0878ca7157e2ab46cf402d815a0f1c4dc80f504d20d1c45f8b01061203a4438889110e6206432c8ce7002a01a49a5802d120603fc32d87d300323bac61f402d802a0f1c07a8b0101d221cc40c86ed0762112c05d8605005901a6056865919ce00541e389b901ea2c04074887310321bb41738455076202ec016c0191dd600b2021c72f192900be01780430e5e14242d98c94808700bc28480e910e620fc0ea804300d24a2a021c077008600bc28480e910e620fc0ea83230b661bb41698299068a081c3ff84dd11c6000403f8621222501de021802f0a12392c07a81d5117e29744a88bd50ab23b8413e8be080d3081c16940438246461c017c0f300ee069c0748873107e0754041802f149a28ec9278a9c805f020c2d980db00d201e40d380e910f21ed443987c3107e075432680870412227c43582d7005e247c2dc828b04a2010c04e85a7056e4d4c118408786ee28e2041c1a701d221f43df8873010e020c07181250ab225a2041c1a7010e020c2ac85328107021c074887300d21b24041875c810f03a443986c9008a15640438b970eaa14c2043c1d500d2044a041c64506ee2e9203cc377149501a629788bf006d0196770806500d2079c06b406980ca069c830406583ba01b202cc4f50161015e6698d2b06a2379c669870f1a55014619180d90bc9013e0b38014809b0844991404ba28244f429a909c8093221421280b08083157c00a403b8afa0052018c00f12a5005600a80310082317200ac015001d008602c8ee2802b005401d80310a3e01a46898729241e2ca40108c22807700c4687803b002b012400a8041005500c60208064802b012c02780510092042c9938873247601340188015005300a402ac72f01462052018cbeb1bb609740188dd880a30124085804d002a014439881e1062a0152028c049009a014402ac0d316c5014632f8b5d0092042c99388790e92013439f80b8809f012c0268049009e32f458a92e31739013e0258015197e25640148b1b20e5013637b80488097026c00a40499982012c020c8bf002900761de80b0802b005400e803b008200540248c2316520084689404980ca01060248015009a01042ed80e506920c243738663040e1c5c14d872900e601446e68309009e0f945b040519a2e0f946894049802a013402485db00a101265af8c590042374200ac0150092373a025c37f18c1012600a80491a3229ec00e4049802a0ddc660402f8412161200ec015009602c4026804100a60d5402484f300aa13d4017801d1b4e0c1c6e3402f96aa0c1c5ae401d86aa009c058860d00ae00bc031801d0452313a02bc0b1077a0d540a980731b9a192403c405580a6009c02a404980a6009c02480559692310c0108d7e8093003c01380e1001e009c02a804915290156058805506aa003c0208559010e0dec02b84d51a06020c6894087801e009c0e940578e4e0e7c68b4055801e009c02691c518b1013602a8ef300aa3c7c32b8015009a015c0478dde80af015c013804d012203ec6ec802118bd015e02a832906aa013402a8015058e377a026c0550432) (q (ReplayFast.packedGroup 6 0x3c13880d30049000e006800f003e143c0118619000600449464023801a003c28780231d424c8c03781351115008e00682710232026404d80df00ae003c287801f00e600a4103802300761b1435f86b90626228c07985a3082210b201dc00d001e09c404d831b01be143c445814900ae01cc006800f005210ac024807701e500ce1a8800c806301ec015d187001b003404980d7015600ac02e837700a900ae01580b30062081c0194031815603a4002803101e6006c06c80b100ad00ce1bf8269011100c6366803b00fa18dc079402b80521a5c42f80ef05ba38ec079401d808617ec079400d805200340198057173600c403480ab000a03a43b187a700820edc00e802b007e3bac279800b0e5a240c2b2885d0b2e11d40288c0c807f00fc005404180521d0c3c480430cfe03ca018c0d9117e00c400680331736010406c80e90052001406b849102de1d8c3d38793004e00cc02b8273091a2a8c084819f103e0f0404f875f0f960242020c00d0066010402b40338ca600ca020c00d008a0edc06c86530082116c22980671005011606c800d007e011445f80e8808b01cc01486d7015900fe01f872d009a3f72006c0f7001a011c5cd804501c21944014804f1cee00fc036855501ad01b602380570aca19443a1832d00da0ddc021406d8412247c7ae80ac809f011c02b800500fe03ba006c00d008b011402b8047015d011601d807d01c2022c070802f00da025c03e80b304ba00ec10480450ca200a42b6808f0aaa013c039408f805e3854056842f1c69022e002807f818203ca036c07d0076082401480b304ba0a443e287cd10d603ca019c0f9011d00ae55180d8805300a402b8645005d00a601580290066022a014c06d00520282036c06d06ee01fa036c18700da01f203fc18700ea01b6323802e80670f5401986190ba900ae05a806d016a00bc323807f017e00ac05a80d08057008401540b58c8600ba015c21904aa00ac08840638ae2018a058c21904d102b6067802e815722fc06c409d8aaa3cba049c0ad06ee01b2048c3f7019900562a58014811b153400a406788820052026c55b002900fe382801480430c2c026401b8d96102a004c0e50535001e4848014800b001458080b1001203cc07e8007045614041c8867700ae0edc00a85570122006c04e86510e5a023458f4007800a03cc07e85530db2008402b8007007e1cb43288b0101e6019c2b78093160202c42f98725112a0644017406789362c0405885f31d46235c25c842f034200bc7e6866d0a9d00fe07e80070e5a19440028b01016203cc01080570db200542ab80f500ce00fc049c65b012500fe3ed88990e49001e0558005160202c4079802100ae17cc004802f000e0fac01f80b907f202d2055c021000a2c0405880f3018a0fac003c0dd0542001a010c00501fe03f200dc7090be64a0c41f885f01fa154c01080b70ade3a4c02e40078c3e001c8b94009801200542ab801b00a900c61bb805c803700542ab800506fe358401b400981fa001432c8705127e03646b08005801203f40188057008e001400d4031805e00c410480ab0122156404040ab81ce03f405582f7003502ae07e80e70e0a09ec0558659005e154c38486070cbe2fe40c8885e815701742ac80448063039c07e803102ce006a018c0e70e0a03f4303865f2516451c41f885f0e7e00c42ac805d04f60242018c08104f6011200dc0310ab20272004c0ab0ab200d2002c0050d06037434182a10d06189c05880c322e60ffc1c5801b22f1001607980fd03e61a0c38483f710d210bc01780dd000a00242fd85590155001647b88550f9e16a436c88530e46381c237800524bd03fe580808d024103f60398b01001e009c057837b00f103ee01380d88117009c00780d880ef17b41db835e80a3141c42e89030aca146c3288545084a04f450c84ec805f01dc01783770115004e009805080af004c02b40c980260322042c0130109028600980a081a3004c06840f980260652004c013001103de00983b280cf004c03340f580263b0a079c0130bc903be00985de817f004c05f40ed80261a9a075c013098903a6009836681cf004c0d940e380260b32070c01305c5037e009827e81bb004c3b340db80261d5a06cc0130ee5035e0098bc281ab004c7c940d38026281a066c01309fd03160098dc48177004c62a40b9802632d2059c013191502be0098d22815b004c69b40ab8026291a051c01315c902760098aec8123004c52f408b802634d2044c013185d021e0098c4c8107004c5b8408180262f5a03fc013180901f60098bbc80f7004c6f84079802631aa03bc01319b901d60098ba880db004c66f406b8026306a034c013195101960098b9480bb004c550405580262a32021c013164100fe0098be28077004c59a403980262c3201bc01314ed00d60098b528063004c6d1402f802612b2016c2291db100ae32a83cf0101009610a8741006a0404011401985a6392c3978bc6802700ac4a88013004a01cc0158019021600b40188039005e16741e484a7006e2c645fe4037a5c62e8c1bf8b8e8063004c012802b003200b437b810b005e4c9c43c879b006212f40fa803706fe2e4a018c6d100e6042c018803b06d237cc325837f18e900ee81a8cda80634c9c43c879b00e6191c0fa8031079100be0568055005d00de76b8b7e8063) (ReplayFast.packedGroup 4 0x540018007001a0d1407986650db20c247258005001e037c00580290eba1eec052885f0ade1c64398868d059e0e5c09a81a11d3608ec0094015801a03cc00185fb230e020a003c0f3000e000a007c003117e03cc003c0db001e000c0058005000e17ec1bf8065010e0da43668638800f001c007401381aa0052008c0c7240d003e001802f0cbe01a4366800b000a00a4008885f0eba003c06f4011800a01d4001804305b200a400e868c801f010c0068351117e004c035400b801a461c0394005801a000c3418659000a1b345cd803504320b4c07980e300e20a840168086800f0dfc01c4005801a003c53d802f0006001c103821900ae00143038082800b00440028f3300160dac0514007800e10bc00680210cb2003c0788edf0152005c4d483c704c5005e991800c800f000c008800500520064017800706d61d0c3d088f701e5001e0068659002e001c0054019802201540018683001a00bc042837f006e0b4c103821900ae03ac295401780220034007801714f6028a00bc00d230e005c00c836b00150066014809d02de002a008c2770019000e018803300560044041800d001e09c4169809906322c6c02b82fd00061b7401480f3002617d404380bb00ca03b424540118056020c0188033005600440098078802300341388019001a))) (q (ReplayFast.packedGroup 3 0xd6c82a80bd05561e7c008811123923c9c33e808d0b7e012c005800d001e00f488e90bf2142017c0b78060801f0fb404a400d9966016c3d4801a80170004031820f1bd1001e00182cb004d001648380018006002c4658007000a20dc30d851f1f02461c103871f065e254c0008229001a244c69d800f06ba000c43588470f7e1ca41c681430035003e1988c2c801b000c00587290a3e1bfc35991988017000c0039187060e085c029852303fa016423e9144800f40340014005814e000e0028003160203ea002c9510007003400280030d06001c1a280f30cca005400586cd01923c147808081162621fc16c8eee8017) (q (ReplayFast.packedGroup 1 0xd54001814b0006001418486e7067a001c00080e50676009c1919381025e22fc029812b0a4a049c0bf80730012198c3888719040e032c77681f71dce) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38174 : (runProg 6 (evenMask 217) (s38174,get4 s38174 0) p38174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h99 h102 h104 h115 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z6899,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4663 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1824 40),(R Z5307 u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2676,(R Z5866 u115 115),Z2676,Z2676⟩⟩,⟨⟨(R u76 Z182 76),Z3868,(R Z7300 u99 99),(R u76 Z182 76)⟩,⟨Z1084,(R Z4971 u93 93),Z1084,Z1084⟩,⟨(R u40 (R (R Z2053 u8 8) u38 38) 40),(R (R Z5514 u48 48) u93 93),(R u40 (R (R Z2053 u8 8) u38 38) 40),(R u40 (R (R Z2053 u8 8) u38 38) 40)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6228,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4195,(R Z7612 u99 99),(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),(R Z5090 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2269,Z5615,Z2269,Z2269⟩,⟨(R Z3121 u122 122),(R Z6561 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z647,Z4430,Z647,Z647⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5209,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2449,(R Z5764 u117 117),Z2449,Z2449⟩,⟨Z3427,Z6785,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3718,Z6978,(R u65 Z22 65)⟩,⟨Z917,(R Z4703 u115 115),Z917,Z917⟩,⟨Z1864,Z5434,Z1864,Z1864⟩,⟨(R (R Z2714 u84 84) u115 115),Z5968,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩⟩,⟨⟨(R u102 Z288 102),Z3915,(R Z7358 u28 28),(R u102 Z288 102)⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨(R u121 Z2121 121),(R Z5543 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2929 u104 104),Z6300,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4318,(R Z7695 u28 28),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5113 u84 84) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u76 Z2286 76),(R Z5635 u48 48),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6701,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z679,Z4462,Z679,Z679⟩,⟨Z1659,(R Z5229 u93 93),Z1659,Z1659⟩,⟨(R Z2506 u104 104),(R Z5784 u117 117),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3489,Z6814,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R Z7134 u28 28),(R u1 Z38 1)⟩,⟨Z974,(R Z4912 u84 84),Z974,Z974⟩,⟨(R u102 Z1902 102),Z5464,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2772,Z6029,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R Z4094 u48 48),(R Z7451 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5018,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z5564 u93 93),Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4352 u115 115),(R Z7745 u28 28),(R u76 Z579 76)⟩,⟨(R Z1392 u95 95),(R (R Z5134 u84 84) u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2321 u61 61),(R Z5668 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,Z6729,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),Z4555,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z5252,Z1732,Z1732⟩,⟨Z2586,(R Z5811 u117 117),Z2586,Z2586⟩,⟨Z3527,(R Z6846 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R Z7241 u99 99),(R u65 Z70 65)⟩,⟨Z1041,(R Z4952 u93 93),Z1041,Z1041⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5486,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2828,Z6120,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z392 1),(R Z4144 u84 84),(R Z7568 u28 28),(R u1 Z392 1)⟩,⟨(R Z1205 u8 8),(R (R Z5038 u48 48) u117 117),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2210,Z5588,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z6464,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4396 u48 48) u93 93),(R Z7801 u99 99),(R u76 Z595 76)⟩,⟨(R u31 Z1459 31),(R (R Z5167 u84 84) u115 115),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u126 Z2384 126),Z5696,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,Z6751,Z3376,Z3376⟩⟩,⟨⟨Z800,(R Z4608 u117 117),Z800,Z800⟩,⟨(R u102 Z1757 102),Z5282,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2631,(R (R Z5838 u48 48) u115 115),Z2631,Z2631⟩,⟨Z3611,Z6880,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6920,(R u1 Z7 1)⟩,⟨Z877,(R Z4675 u115 115),Z877,Z877⟩,⟨(R u40 Z1829 40),(R Z5419 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2680,Z5894,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R Z7325 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1097,(R (R Z4975 u93 93) u117 117),Z1097,Z1097⟩,⟨Z2083,(R Z5518 u93 93),Z2083,Z2083⟩,⟨(R u40 Z2894 40),Z6244,(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨Z473,Z4202,Z7628,Z473⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5097 u84 84) u115 115),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2274,(R Z5620 u115 115),Z2274,Z2274⟩,⟨(R u62 Z3191 62),(R Z6604 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,(R Z4442 u48 48),Z652,Z652⟩,⟨(R u31 Z1614 31),Z5214,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2453 u127 127),(R (R Z5769 u48 48) u115 115),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3443,Z6790,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R Z6999 u28 28),(R u65 Z26 65)⟩,⟨Z926,(R Z4713 u117 117),Z926,Z926⟩,⟨(R Z1868 u99 99),(R Z5438 u115 115),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2718 u84 84),Z5984,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u102 Z292 102),Z3963,Z7371,(R u102 Z292 102)⟩,⟨(R Z1128 u94 94),(R Z4995 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5549 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),(R Z6324 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4332,Z7709,(R u76 Z523 76)⟩,⟨Z1355,(R Z5119 u84 84),Z1355,Z1355⟩,⟨Z2295,Z5640,Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z6713,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z689,Z4478,Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5233 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5792 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z6822 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7152 u99 99),(R u1 Z42 1)⟩,⟨Z982,Z4922,Z982,Z982⟩,⟨(R u102 Z1957 102),(R Z5468 u115 115),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z2783 62),Z6044,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4108 u117 117),Z7485,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5023,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),(R (R Z5569 u48 48) u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6408,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),Z4363,(R (R Z7752 u28 28) u99 99),(R u76 Z583 76)⟩,⟨(R u90 Z1424 90),(R Z5149 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,(R Z5676 u117 117),Z2342,Z2342⟩,⟨Z3335,Z6734,Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R Z4569 u115 115),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1740,Z5256,Z1740,Z1740⟩,⟨Z2599,(R (R Z5818 u48 48) u115 115),Z2599,Z2599⟩,⟨Z3534,Z6861,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7253 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z4957,Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5491 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2833 63),Z6148,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4164 u48 48) u84 84),(R Z7581 u99 99),(R u65 Z415 65)⟩,⟨Z1217,Z5044,Z1217,Z1217⟩,⟨(R Z2237 u99 99),Z5592,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z3060 121),Z6484,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R (R Z4403 u93 93) u115 115),(R Z7827 u99 99),Z599⟩,⟨(R u62 Z1509 62),(R (R Z5172 u48 48) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5702 u117 117),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3384,(R Z6757 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z808,Z4625,Z808,Z808⟩,⟨Z1770,(R Z5288 u117 117),Z1770,Z1770⟩,⟨Z2637,(R (R (R Z5843 u48 48) u115 115) u117 117),Z2637,Z2637⟩,⟨Z3619,Z6885,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z6939 u99 99),(R u1 Z14 1)⟩,⟨(R u90 Z895 90),Z4683,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u40 Z1835 40),(R (R Z5424 u48 48) u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2684,Z5922,Z2684,Z2684⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,Z7340,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1101,Z4981,Z1101,Z1101⟩,⟨(R u57 Z2095 57),(R Z5524 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2911,(R Z6256 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4235 u115 115),(R Z7649 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 Z1277 121),(R (R Z5103 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2278 76),Z5626,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3195 126),(R Z6640 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z658,Z4448,Z658,Z658⟩,⟨Z1650,(R Z5218 u117 117),Z1650,Z1650⟩,⟨Z2487,(R Z5774 u115 115),Z2487,Z2487⟩,⟨Z3451,(R Z6799 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7062,(R u65 Z30 65)⟩,⟨Z943,Z4723,Z943,Z943⟩,⟨Z1885,Z5444,Z1885,Z1885⟩,⟨Z2731,(R Z6001 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z318 71),(R Z4067 u93 93),(R Z7382 u99 99),(R u71 Z318 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4999,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2151,(R (R Z5554 u93 93) u115 115),Z2151,Z2151⟩,⟨(R (R u57 Z2948 57) u61 61),Z6344,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z535,Z4340,(R Z7717 u99 99),Z535⟩,⟨Z1369,(R (R Z5123 u84 84) u117 117),Z1369,Z1369⟩,⟨Z2306,(R Z5645 u115 115),Z2306,Z2306⟩,⟨(R u126 Z3306 126),Z6717,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4495 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),Z5239,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R Z5798 u48 48) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3509,Z6833,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R Z7178 u28 28),(R u65 Z62 65)⟩,⟨(R Z992 u28 28),Z4927,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1969 102),(R Z5474 u48 48),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6060,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4131 u84 84),Z7510,(R u71 Z362 71)⟩,⟨Z1187,(R Z5029 u48 48),Z1187,Z1187⟩,⟨Z2196,(R Z5574 u93 93),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6424 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4374 u93 93),(R Z7757 u28 28),(R u76 Z587 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5154 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2347,(R Z5683 u117 117),Z2347,Z2347⟩,⟨Z3352,(R Z6741 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z785 76),(R Z4576 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1746,Z5271,Z1746,Z1746⟩,⟨(R Z2610 u122 122),(R Z5823 u115 115),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3550,(R Z6866 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7270,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4961 u115 115),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5500 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2838,Z6176,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4172 u84 84) u115 115),(R Z7589 u28 28),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),(R Z5060 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2241 u99 99),Z5596,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6496 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4408 u93 93) u117 117),(R Z7831 u99 99),Z618⟩,⟨(R u62 Z1520 62),(R (R Z5176 u48 48) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2413 63),(R Z5754 u48 48),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3390,Z6764,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R Z4636 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R (R Z5294 u48 48) u117 117),Z1788,Z1788⟩,⟨Z2668,(R Z5850 u48 48),Z2668,Z2668⟩,⟨Z3635,Z6889,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R Z6964 u99 99),(R u1 Z18 1)⟩,⟨(R u90 Z908 90),(R (R Z4695 u115 115) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1842,(R Z5428 u93 93),Z1842,Z1842⟩,⟨Z2704,Z5956,Z2704,Z2704⟩⟩,⟨⟨Z264,Z3884,(R Z7346 u99 99),Z264⟩,⟨Z1106,Z4985,Z1106,Z1106⟩,⟨(R u121 Z2112 121),(R (R Z5528 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u104 104),Z6284,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u90 Z485 90),Z4247,(R (R Z7690 u28 28) u99 99),(R u90 Z485 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5109 u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2282,Z5630,Z2282,Z2282⟩,⟨(R u126 Z3202 126),Z6664,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z666,(R Z4455 u117 117),Z666,Z666⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5223 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2502 u104 104),(R (R Z5779 u115 115) u117 117),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3471,(R Z6808 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7097 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z4907 u84 84) u93 93),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z1895 u38 38),Z5448,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2741 u61 61),Z6016,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4074,(R Z7416 u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5014 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,(R Z5560 u93 93),Z2160,Z2160⟩,⟨(R u121 Z2957 121),Z6360,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4347,Z7732,(R u76 Z575 76)⟩,⟨(R Z1388 u95 95),(R Z5129 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2316 u61 61),Z5664,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3321,(R Z6721 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),Z4504,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1714,(R Z5243 u117 117),Z1714,Z1714⟩,⟨Z2582,(R Z5803 u117 117),Z2582,Z2582⟩,⟨Z3519,(R (R Z6841 u28 28) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R Z7217 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z4932 u115 115),Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u104 104),Z5482,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6100,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4137 u84 84),(R (R Z7524 u28 28) u99 99),(R u71 Z368 71)⟩,⟨Z1195,Z5033,Z1195,Z1195⟩,⟨Z2206,(R (R Z5579 u93 93) u115 115),Z2206,Z2206⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6445,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4392 u93 93),(R Z7766 u28 28),(R u76 Z591 76)⟩,⟨(R u31 Z1448 31),(R Z5159 u84 84),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u62 Z2367 62),(R Z5690 u48 48),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z6746,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z791 76),(R Z4595 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1753,(R Z5278 u48 48),Z1753,Z1753⟩,⟨Z2619,(R Z5829 u115 115),Z2619,Z2619⟩,⟨Z3596,Z6871,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3862,Z7288,(R (R Z163 u8 8) u12 12)⟩,⟨Z1079,(R Z4966 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z5509 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6192,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z458,(R Z4180 u84 84),(R Z7594 u28 28),Z458⟩,⟨(R Z1233 u84 84),(R (R Z5068 u84 84) u115 115),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2250,Z5611,Z2250,Z2250⟩,⟨Z3117,Z6524,Z3117,Z3117⟩⟩,⟨⟨(R Z625 u15 15),(R Z4416 u93 93),Z7851,(R Z625 u15 15)⟩,⟨(R u31 Z1558 31),(R (R Z5184 u84 84) u115 115),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2434,Z5758,Z2434,Z2434⟩,⟨Z3417,Z6773,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4654 u48 48) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1819 40),Z5300,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2672,(R Z5858 u117 117),Z2672,Z2672⟩,⟨Z3644,(R Z6894 u99 99),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,Z6900,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4666 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1825 40),(R Z5308 u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2677,(R Z5869 u117 117),Z2677,Z2677⟩⟩,⟨⟨(R Z190 u84 84),Z3873,Z7306,(R Z190 u84 84)⟩,⟨Z1087,(R (R Z4972 u48 48) u93 93),Z1087,Z1087⟩,⟨(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48),(R Z5515 u93 93),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48)⟩,⟨Z2878,Z6232,Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4196,(R Z7614 u99 99),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u57 Z1251 57),(R Z5092 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2270,Z5617,Z2270,Z2270⟩,⟨(R Z3123 u122 122),(R Z6564 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z649 u93 93),Z4432,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u31 (R Z1574 u15 15) 31),Z5210,(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨(R Z2450 u127 127),Z5765,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3428,(R Z6786 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3722,Z6980,(R u65 Z23 65)⟩,⟨Z921,(R Z4704 u115 115),Z921,Z921⟩,⟨(R (R Z1865 u99 99) u104 104),Z5435,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R (R Z2715 u84 84) u115 115),Z5972,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩⟩,⟨⟨(R u102 Z289 102),Z3923,(R Z7360 u28 28),(R u102 Z289 102)⟩,⟨(R Z1124 u94 94),Z4992,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5544 u48 48) u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2930 u104 104),Z6304,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z4319,(R Z7696 u28 28),(R (R Z518 u12 12) u15 15)⟩,⟨Z1341,(R Z5115 u84 84),Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R Z5636 u48 48),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6704,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z680,Z4463,Z680,Z680⟩,⟨(R u1 Z1663 1),(R (R Z5230 u93 93) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z5786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,Z6815,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R Z7135 u28 28),(R u1 Z39 1)⟩,⟨Z976,(R Z4913 u84 84),Z976,Z976⟩,⟨(R Z1923 u117 117),Z5465,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2774 62),Z6032,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4100,(R Z7461 u99 99),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5019,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u122 122),(R (R Z5566 u48 48) u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2962 121),Z6396,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4356 u117 117),(R Z7746 u28 28),(R u76 Z580 76)⟩,⟨(R Z1393 u95 95),(R Z5135 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2325,Z5669,Z2325,Z2325⟩,⟨Z3327,Z6730,Z3327,Z3327⟩⟩,⟨⟨(R Z754 u95 95),(R Z4562 u48 48),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1734 u38 38),(R Z5253 u115 115),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2590,(R Z5812 u117 117),Z2590,Z2590⟩,⟨Z3528,(R Z6847 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7247,(R u65 Z71 65)⟩,⟨Z1044,Z4953,Z1044,Z1044⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5488 u48 48),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2829,Z6124,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),(R Z4154 u84 84),(R Z7571 u99 99),(R u1 Z398 1)⟩,⟨(R Z1206 u8 8),(R Z5039 u48 48),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2213,Z5589,Z2213,Z2213⟩,⟨(R u57 Z3034 57),(R Z6468 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4399 u93 93),Z7813,(R u76 Z596 76)⟩,⟨(R u31 Z1461 31),(R (R Z5168 u84 84) u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2386 126),(R (R Z5698 u115 115) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z6753,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z801 76),Z4614,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1758,Z5283,Z1758,Z1758⟩,⟨Z2632,(R (R Z5839 u48 48) u117 117),Z2632,Z2632⟩,⟨Z3613,Z6881,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z6922 u28 28),(R u1 Z9 1)⟩,⟨(R Z885 u26 26),(R Z4676 u115 115),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 Z1830 40),(R Z5421 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2681,Z5898,Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R Z7333 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,(R Z4976 u93 93),Z1098,Z1098⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u40 Z2897 40),Z6245,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u90 Z476 90),Z4204,Z7629,(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5099 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2275 76),(R Z5621 u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3192 62),Z6620,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z653,(R Z4443 u48 48),Z653,Z653⟩,⟨Z1620,(R Z5215 u48 48),Z1620,Z1620⟩,⟨Z2481,(R (R Z5770 u48 48) u117 117),Z2481,Z2481⟩,⟨Z3445,Z6791,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7000 u28 28),(R u65 Z27 65)⟩,⟨Z938,(R Z4715 u117 117),Z938,Z938⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5439 u117 117),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2722,Z5988,Z2722,Z2722⟩⟩,⟨⟨(R u102 Z293 102),Z3967,(R Z7377 u99 99),(R u102 Z293 102)⟩,⟨Z1129,Z4996,Z1129,Z1129⟩,⟨Z2136,(R Z5551 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z6328,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4334,(R Z7714 u99 99),(R u76 Z525 76)⟩,⟨(R u31 Z1358 31),(R (R Z5120 u48 48) u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2297,Z5641,Z2297,Z2297⟩,⟨(R u126 Z3303 126),Z6714,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨(R u65 Z1692 65),Z5235,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z5793,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z6829 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z7154 u99 99),(R u1 Z43 1)⟩,⟨Z983,(R Z4923 u93 93),Z983,Z983⟩,⟨(R u102 Z1959 102),Z5470,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 Z2787 62),Z6048,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4114,Z7489,(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5025 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2188 u122 122),(R (R Z5570 u48 48) u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6409 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),Z4364,(R (R Z7753 u28 28) u99 99),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),(R (R Z5150 u48 48) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z5677,Z2344,Z2344⟩,⟨Z3337,Z6735,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R Z4571 u115 115),(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨Z1741,Z5268,Z1741,Z1741⟩,⟨Z2602,(R (R Z5819 u48 48) u117 117),Z2602,Z2602⟩,⟨Z3545,Z6862,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7254 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z4958,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5492 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2834 63),Z6160,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4167 u84 84),Z7582,(R u65 Z418 65)⟩,⟨Z1223,(R Z5052 u117 117),Z1223,Z1223⟩,⟨Z2238,(R Z5593 u115 115),Z2238,Z2238⟩,⟨(R (R Z3069 u115 115) u127 127),Z6488,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z605,(R (R Z4404 u93 93) u115 115),(R Z7828 u99 99),Z605⟩,⟨(R u62 Z1510 62),(R (R (R Z5173 u48 48) u84 84) u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),(R Z5703 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6758,Z3385,Z3385⟩⟩,⟨⟨Z811,Z4627,Z811,Z811⟩,⟨Z1773,Z5289,Z1773,Z1773⟩,⟨Z2638,(R (R Z5844 u48 48) u115 115),Z2638,Z2638⟩,⟨Z3620,Z6886,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,Z6957,(R u1 Z15 1)⟩,⟨Z897,Z4684,Z897,Z897⟩,⟨(R u40 Z1836 40),(R Z5425 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2685,(R Z5926 u99 99),Z2685,Z2685⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7341,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,Z4982,Z1102,Z1102⟩,⟨(R u57 Z2097 57),(R (R Z5525 u48 48) u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2913,Z6264,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z481 76),(R Z4236 u115 115),(R Z7650 u28 28),(R u76 Z481 76)⟩,⟨(R u90 Z1316 90),(R (R Z5105 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2279,(R Z5627 u115 115),Z2279,Z2279⟩,⟨(R u126 Z3197 126),(R Z6644 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z663,(R Z4450 u115 115),Z663,Z663⟩,⟨Z1651,Z5219,Z1651,Z1651⟩,⟨Z2490,(R Z5775 u117 117),Z2490,Z2490⟩,⟨Z3456,Z6802,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7067,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z4724,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,Z5445,Z1888,Z1888⟩,⟨Z2735,(R Z6004 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4068 u93 93),Z7384,(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5000,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2154,(R Z5556 u93 93),Z2154,Z2154⟩,⟨(R u121 Z2954 121),Z6348,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z545,(R Z4342 u48 48),Z7727,Z545⟩,⟨Z1375,(R Z5124 u84 84),Z1375,Z1375⟩,⟨Z2308,(R Z5647 u117 117),Z2308,Z2308⟩,⟨Z3317,Z6718,Z3317,Z3317⟩⟩,⟨⟨(R Z703 u94 94),(R Z4496 u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5240 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z5799 u48 48),Z2560,Z2560⟩,⟨Z3510,Z6835,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R Z7192 u28 28),(R u65 Z63 65)⟩,⟨(R Z994 u28 28),Z4929,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5478,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u126 Z2813 126),(R Z6076 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4132 u84 84),(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨Z1189,Z5030,Z1189,Z1189⟩,⟨Z2198,(R Z5575 u93 93),Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z6428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4376 u93 93),(R Z7763 u28 28),(R u76 Z588 76)⟩,⟨(R u90 Z1433 90),(R Z5155 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R Z5687 u48 48),Z2348,Z2348⟩,⟨Z3353,Z6742,Z3353,Z3353⟩⟩,⟨⟨Z787,Z4583,Z787,Z787⟩,⟨(R u102 Z1749 102),(R Z5273 u117 117),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2611 u122 122),(R Z5824 u117 117),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3589,(R Z6867 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7274 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z4962 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5501 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2839 63),Z6180,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z436,(R (R Z4175 u84 84) u117 117),(R (R Z7590 u28 28) u99 99),Z436⟩,⟨(R Z1230 u84 84),(R Z5061 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2242,Z5608,Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6508 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4411 u93 93),(R Z7832 u99 99),(R Z620 u15 15)⟩,⟨(R u31 Z1554 31),(R (R Z5178 u84 84) u115 115),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2423 u15 15) u48 48),Z5755,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3412,Z6766,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z827 1),Z4640,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,(R Z5295 u48 48),Z1790,Z1790⟩,⟨Z2669,(R Z5854 u115 115),Z2669,Z2669⟩,⟨Z3637,Z6890,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z6972 u28 28),(R u65 Z19 65)⟩,⟨Z909,(R (R Z4696 u115 115) u117 117),Z909,Z909⟩,⟨Z1858,(R Z5429 u93 93),Z1858,Z1858⟩,⟨Z2706,Z5960,Z2706,Z2706⟩⟩,⟨⟨(R Z268 u8 8),Z3899,Z7349,(R Z268 u8 8)⟩,⟨Z1108,(R Z4986 u115 115),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z5529 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2926,Z6288,Z2926,Z2926⟩⟩,⟨⟨(R u90 Z486 90),Z4248,(R Z7691 u28 28),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5110 u84 84) u93 93) u115 115),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),(R Z5632 u48 48),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3207 126),Z6668,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z667,Z4458,Z667,Z667⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5225 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2503,(R Z5780 u115 115),Z2503,Z2503⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7100 u99 99),Z35⟩,⟨(R Z969 u115 115),(R Z4908 u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1897,(R Z5450 u117 117),Z1897,Z1897⟩,⟨(R Z2743 u61 61),Z6020,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4082,(R Z7437 u99 99),(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5015,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2161,(R (R Z5561 u93 93) u115 115),Z2161,Z2161⟩,⟨(R u121 Z2958 121),(R Z6364 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4348,(R (R Z7741 u28 28) u99 99),(R u76 Z576 76)⟩,⟨(R Z1389 u95 95),(R (R Z5131 u48 48) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2318 u61 61),(R Z5665 u48 48),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3322,(R Z6724 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),Z4506,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,Z5244,Z1720,Z1720⟩,⟨Z2583,Z5804,Z2583,Z2583⟩,⟨Z3521,(R Z6842 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R Z7220 u99 99),(R u65 Z67 65)⟩,⟨Z1027,(R Z4933 u117 117),Z1027,Z1027⟩,⟨(R u102 Z1975 102),(R Z5483 u115 115),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2825,Z6104,Z2825,Z2825⟩⟩,⟨⟨(R Z386 u104 104),(R Z4138 u84 84),(R Z7529 u28 28),(R Z386 u104 104)⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨Z2207,(R (R Z5581 u93 93) u117 117),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6448,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4393 u48 48) u93 93),(R Z7767 u28 28),(R u76 Z592 76)⟩,⟨(R u31 Z1449 31),(R (R Z5160 u84 84) u115 115),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u126 Z2377 126),(R Z5691 u48 48),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z6747,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z795 76),(R Z4596 u48 48),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1754,Z5279,Z1754,Z1754⟩,⟨Z2620,(R Z5832 u117 117),Z2620,Z2620⟩,⟨Z3606,Z6872,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3863,Z7289,(R Z164 u8 8)⟩,⟨Z1080,(R Z4967 u93 93),Z1080,Z1080⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5511 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z6208 u99 99),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4182 u84 84),(R Z7595 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1234 u84 84),(R Z5071 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2256,(R Z5612 u115 115),Z2256,Z2256⟩,⟨(R Z3118 u122 122),Z6532,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z629,Z4422,Z629,Z629⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5185 u84 84) u115 115),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2438,(R Z5761 u48 48),Z2438,Z2438⟩,⟨Z3422,Z6779,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4655 u48 48) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R (R Z5303 u115 115) u117 117),Z1820,Z1820⟩,⟨Z2673,Z5860,Z2673,Z2673⟩,⟨Z3645,Z6895,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z6907 u28 28),(R u1 Z5 1)⟩,⟨Z859,(R Z4667 u48 48),Z859,Z859⟩,⟨Z1827,Z5310,Z1827,Z1827⟩,⟨Z2678,Z5874,Z2678,Z2678⟩⟩,⟨⟨Z194,Z3874,Z7320,Z194⟩,⟨Z1088,(R Z4973 u93 93),Z1088,Z1088⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u48 48),(R (R Z5516 u93 93) u115 115),(R (R u40 (R Z2055 u8 8) 40) u48 48),(R (R u40 (R Z2055 u8 8) 40) u48 48)⟩,⟨(R u40 Z2884 40),Z6236,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4199 u93 93),(R Z7616 u99 99),(R u76 Z470 76)⟩,⟨(R u57 Z1253 57),(R Z5094 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2272 76),(R Z5618 u48 48),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6565 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4434,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z5766,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3430,Z6787,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3725,(R Z6982 u28 28),(R u65 Z24 65)⟩,⟨Z922,(R Z4711 u117 117),Z922,Z922⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5436 u48 48),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R Z2716 u84 84) u115 115),Z5976,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩⟩,⟨⟨Z290,Z3939,(R Z7361 u28 28),Z290⟩,⟨(R Z1126 u94 94),Z4993,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5545 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2937 57),Z6308,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4320,(R Z7705 u99 99),(R Z519 u15 15)⟩,⟨(R u31 Z1352 31),(R Z5117 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u76 Z2288 76),(R Z5638 u115 115),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6708,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4464,Z683,Z683⟩,⟨(R u1 Z1666 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z5789 u48 48),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z6816,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R Z7136 u28 28),(R u1 Z40 1)⟩,⟨Z977,(R (R Z4914 u48 48) u84 84),Z977,Z977⟩,⟨(R u102 Z1955 102),(R Z5466 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u62 Z2777 62),Z6036,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4103 u115 115),(R Z7472 u99 99),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z5021,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u122 122),(R (R (R Z5567 u48 48) u93 93) u115 115),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4359,(R (R Z7750 u28 28) u99 99),(R u76 Z581 76)⟩,⟨(R u90 Z1421 90),(R Z5136 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2332,(R Z5673 u48 48),Z2332,Z2332⟩,⟨Z3328,Z6731,Z3328,Z3328⟩⟩,⟨⟨Z758,(R Z4564 u48 48),Z758,Z758⟩,⟨(R Z1735 u38 38),(R Z5254 u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2596,Z5814,Z2596,Z2596⟩,⟨Z3530,(R Z6856 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7249 u28 28),Z88⟩,⟨Z1046,Z4954,Z1046,Z1046⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5489 u48 48) u115 115),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u63 Z2830 63),Z6128,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4160 u84 84),Z7577,(R u1 Z404 1)⟩,⟨(R Z1207 u8 8),(R Z5040 u48 48),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2222,Z5590,Z2222,Z2222⟩,⟨(R u121 Z3047 121),Z6472,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4400 u93 93),(R Z7820 u99 99),(R u76 Z597 76)⟩,⟨(R Z1472 u61 61),(R Z5169 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5699 u115 115),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3380,(R Z6754 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z802 76),(R Z4622 u48 48),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1762,(R Z5285 u48 48),Z1762,Z1762⟩,⟨Z2634,(R Z5840 u48 48),Z2634,Z2634⟩,⟨Z3616,Z6883,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z6925 u99 99),(R u1 Z12 1)⟩,⟨Z887,(R Z4679 u117 117),Z887,Z887⟩,⟨(R u40 Z1831 40),(R Z5422 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2682,Z5906,Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R Z7336 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1099,(R Z4977 u93 93),Z1099,Z1099⟩,⟨(R u57 Z2089 57),(R Z5522 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2900 u64 64),Z6248,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4206,(R Z7633 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5100 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2276,Z5622,Z2276,Z2276⟩,⟨(R u62 Z3193 62),Z6628,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z654,Z4446,Z654,Z654⟩,⟨(R (R Z1632 u28 28) u64 64),Z5216,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2484,(R Z5771 u48 48),Z2484,Z2484⟩,⟨Z3446,Z6792,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7018 u99 99),(R u65 Z28 65)⟩,⟨Z940,(R Z4716 u117 117),Z940,Z940⟩,⟨(R Z1870 u104 104),Z5440,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2723,(R Z5992 u28 28),Z2723,Z2723⟩⟩,⟨⟨Z294,(R Z4052 u84 84),(R Z7379 u99 99),Z294⟩,⟨(R u7 Z1132 7),(R Z4997 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,(R (R Z5552 u48 48) u93 93),Z2141,Z2141⟩,⟨(R u57 Z2946 57),Z6336,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4336,(R Z7715 u99 99),(R u76 Z526 76)⟩,⟨(R u31 Z1359 31),(R Z5121 u84 84),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2299,(R (R Z5643 u115 115) u117 117),Z2299,Z2299⟩,⟨(R u126 Z3304 126),Z6715,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4486 u48 48),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z5237,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R Z5796 u48 48),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,Z6831,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R Z7156 u99 99),(R u1 Z44 1)⟩,⟨Z986,Z4924,Z986,Z986⟩,⟨(R u102 Z1960 102),Z5471,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u62 Z2790 62),Z6052,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4115,(R Z7491 u28 28),(R u71 Z333 71)⟩,⟨(R Z1177 u95 95),Z5026,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2189,(R (R Z5572 u93 93) u115 115),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4371 u93 93),(R Z7755 u28 28),(R u76 Z585 76)⟩,⟨Z1427,(R (R Z5152 u84 84) u115 115),Z1427,Z1427⟩,⟨Z2345,(R Z5680 u48 48),Z2345,Z2345⟩,⟨Z3341,(R Z6738 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R Z4573 u117 117),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R u102 Z1743 102),Z5269,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2607 u122 122),(R Z5820 u48 48),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3547,(R Z6863 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7255 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4959 u48 48),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5495 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2836 63),Z6168,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4168 u84 84),Z7586,(R u65 Z422 65)⟩,⟨Z1224,Z5054,Z1224,Z1224⟩,⟨(R Z2239 u99 99),(R Z5594 u117 117),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3071,Z6492,Z3071,Z3071⟩⟩,⟨⟨Z606,(R (R Z4405 u93 93) u117 117),(R Z7829 u99 99),Z606⟩,⟨(R u62 Z1515 62),(R (R (R Z5174 u48 48) u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5705,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3386,Z6760,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5290,Z1782,Z1782⟩,⟨Z2666,(R (R Z5847 u48 48) u117 117),Z2666,Z2666⟩,⟨Z3632,Z6887,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z6959,(R u1 Z16 1)⟩,⟨(R u90 Z899 90),Z4687,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u40 Z1837 40),(R (R Z5426 u93 93) u115 115),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2686,Z5930,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7342,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4983,Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z5526 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2917,(R Z6268 u99 99),Z2917,Z2917⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4239 u117 117),(R Z7651 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1322 90),(R (R Z5107 u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2280,(R Z5628 u117 117),Z2280,Z2280⟩,⟨(R u126 Z3198 126),(R Z6652 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z664,(R Z4451 u115 115),Z664,Z664⟩,⟨Z1652,Z5220,Z1652,Z1652⟩,⟨Z2493,Z5776,Z2493,Z2493⟩,⟨Z3469,Z6806,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7088 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4904 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1893 u38 38),Z5446,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2738,Z6005,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4069,Z7392,(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5012,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,(R Z5557 u93 93),Z2157,Z2157⟩,⟨(R u121 Z2955 121),Z6352,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4343 u48 48),Z7728,(R u76 Z573 76)⟩,⟨Z1376,(R Z5125 u84 84),Z1376,Z1376⟩,⟨Z2310,(R Z5648 u117 117),Z2310,Z2310⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩,⟨⟨(R Z704 u94 94),(R Z4498 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1706 u99 99),Z5241,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2576,(R Z5800 u48 48),Z2576,Z2576⟩,⟨Z3512,Z6838,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R Z7195 u99 99),(R u65 Z64 65)⟩,⟨(R Z995 u28 28),(R Z4930 u48 48),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5479,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6080,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4135 u84 84) u93 93),(R Z7515 u99 99),(R u71 Z365 71)⟩,⟨Z1191,(R Z5031 u115 115),Z1191,Z1191⟩,⟨Z2200,(R (R (R Z5577 u93 93) u115 115) u117 117),Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z6436,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4384 u93 93),(R Z7764 u28 28),(R u76 Z589 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5157 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2354 62),(R (R Z5688 u48 48) u115 115),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,Z6744,Z3355,Z3355⟩⟩,⟨⟨Z788,Z4590,Z788,Z788⟩,⟨(R u102 Z1750 102),Z5274,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2612 u122 122),Z5825,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3591,(R Z6868 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7276 u99 99),Z141⟩,⟨Z1077,Z4963,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5503 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2842 63),Z6184,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z440,(R (R Z4176 u84 84) u117 117),(R Z7591 u28 28),Z440⟩,⟨(R Z1231 u84 84),(R Z5065 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2244,Z5609,Z2244,Z2244⟩,⟨(R (R Z3097 u28 28) u64 64),Z6512,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4412 u93 93),Z7838,(R Z621 u15 15)⟩,⟨(R u31 Z1555 31),(R Z5180 u84 84),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2428,(R Z5756 u115 115),Z2428,Z2428⟩,⟨Z3413,(R Z6769 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z828 1),Z4643,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R Z5296 u48 48),Z1791,Z1791⟩,⟨Z2670,(R Z5855 u115 115),Z2670,Z2670⟩,⟨Z3641,(R Z6891 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6974,(R u65 Z20 65)⟩,⟨(R u90 Z910 90),(R Z4699 u115 115),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1859,Z5431,Z1859,Z1859⟩,⟨Z2709,Z5961,Z2709,Z2709⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z3903 u84 84),(R Z7354 u28 28),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,(R Z4987 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z5530 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2927 u104 104),Z6292,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z493,(R Z4314 u93 93),(R Z7693 u28 28),Z493⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u76 Z2284 76),(R (R Z5633 u48 48) u115 115),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6672,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z676,Z4459,Z676,Z676⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5227 u93 93),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2504 u104 104),(R Z5781 u115 115),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3475,(R Z6811 u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R Z7118 u28 28),(R u1 Z36 1)⟩,⟨Z971,(R Z4909 u84 84),Z971,Z971⟩,⟨(R u102 Z1898 102),Z5451,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2744 u61 61),Z6024,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4086,(R (R Z7446 u28 28) u99 99),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5016 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R (R Z5562 u93 93) u117 117),Z2162,Z2162⟩,⟨(R u121 Z2959 121),(R Z6376 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4350 u115 115),(R Z7742 u28 28),(R u76 Z577 76)⟩,⟨(R Z1390 u95 95),(R Z5132 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2319 u61 61),Z5666,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3324,Z6727,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z742 71),Z4553,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5245,Z1726,Z1726⟩,⟨Z2584,(R (R Z5807 u115 115) u117 117),Z2584,Z2584⟩,⟨Z3522,(R Z6844 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7237,(R u65 Z68 65)⟩,⟨Z1032,Z4934,Z1032,Z1032⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5484 u117 117),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2826,Z6112,Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4140 u84 84),(R Z7548 u99 99),Z387⟩,⟨Z1200,(R Z5036 u48 48),Z1200,Z1200⟩,⟨Z2208,(R (R Z5582 u93 93) u117 117),Z2208,Z2208⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6452,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4394 u48 48) u93 93),(R Z7768 u28 28),(R u76 Z593 76)⟩,⟨(R u31 Z1450 31),(R (R Z5165 u48 48) u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u126 Z2380 126),(R Z5693 u115 115),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z6749,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z796 76),Z4600,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1755 102),(R Z5280 u115 115),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2623,(R Z5833 u117 117),Z2623,Z2623⟩,⟨Z3609,Z6878,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3864,Z7292,(R Z165 u12 12)⟩,⟨Z1081,(R Z4969 u93 93),Z1081,Z1081⟩,⟨(R u40 Z2036 40),(R Z5512 u93 93),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6212,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4183 u84 84),(R Z7596 u28 28),(R Z462 u12 12)⟩,⟨Z1235,(R (R Z5088 u84 84) u93 93),Z1235,Z1235⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5613 u117 117),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R Z3119 u122 122),(R Z6548 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z632,Z4423,Z632,Z632⟩,⟨(R u31 Z1564 31),(R Z5190 u84 84),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2440,Z5762,Z2440,Z2440⟩,⟨Z3424,Z6780,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4656 u48 48) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5304 u115 115),Z1822,Z1822⟩,⟨Z2674,(R (R Z5863 u115 115) u117 117),Z2674,Z2674⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z6919,(R u1 Z6 1)⟩,⟨Z864,(R Z4668 u48 48),Z864,Z864⟩,⟨Z1828,(R Z5418 u93 93),Z1828,Z1828⟩,⟨Z2679,Z5890,Z2679,Z2679⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R Z7322 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R (R Z4974 u93 93) u115 115),Z1089,Z1089⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48),(R (R Z5517 u93 93) u117 117),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48)⟩,⟨(R u40 Z2888 40),Z6240,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4200 u93 93),Z7622,(R u90 Z472 90)⟩,⟨(R u57 Z1254 57),(R (R Z5095 u48 48) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2273,Z5619,Z2273,Z2273⟩,⟨(R u62 Z3190 62),(R Z6568 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4438,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1608 31),Z5213,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2452 u127 127),(R Z5768 u48 48),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3441,Z6789,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,Z6990,(R u65 Z25 65)⟩,⟨Z924,(R Z4712 u117 117),Z924,Z924⟩,⟨(R (R Z1867 u99 99) u104 104),Z5437,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2717 u84 84) u115 115),Z5980,(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3947 u48 48),(R Z7370 u99 99),(R u102 Z291 102)⟩,⟨(R Z1127 u94 94),Z4994,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z6320,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4322,Z7708,(R u76 Z522 76)⟩,⟨(R u31 Z1353 31),(R Z5118 u84 84),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2289,(R Z5639 u117 117),Z2289,Z2289⟩,⟨(R u126 Z3301 126),Z6712,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z685,Z4474,Z685,Z685⟩,⟨(R u1 Z1668 1),(R Z5232 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2516 57),Z5790,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,Z6817,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7145 u99 99),(R u1 Z41 1)⟩,⟨Z980,(R Z4919 u84 84),Z980,Z980⟩,⟨(R u102 Z1956 102),Z5467,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u62 Z2781 62),Z6040,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4104 u115 115),Z7483,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5022 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),(R (R (R Z5568 u48 48) u93 93) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6404,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z582 76),Z4360,(R (R Z7751 u28 28) u99 99),(R u76 Z582 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5148 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2336,Z5674,Z2336,Z2336⟩,⟨Z3333,Z6733,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z4568,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u102 Z1739 102),Z5255,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2598,(R Z5817 u48 48),Z2598,Z2598⟩,⟨Z3531,Z6859,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R (R Z7250 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,Z4956,Z1047,Z1047⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5490 u48 48) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2832,(R Z6144 u99 99),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4162 u48 48) u84 84),(R Z7578 u28 28),(R u1 Z405 1)⟩,⟨Z1212,(R Z5043 u117 117),Z1212,Z1212⟩,⟨(R Z2236 u99 99),(R Z5591 u48 48),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3048 121),Z6480,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4402 u93 93) u115 115),(R Z7822 u99 99),(R u76 Z598 76)⟩,⟨(R u62 Z1504 62),(R Z5170 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),(R Z5700 u115 115),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z6756,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z803 76),(R Z4624 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1767,(R Z5287 u115 115),Z1767,Z1767⟩,⟨Z2635,(R Z5841 u48 48),Z2635,Z2635⟩,⟨Z3617,Z6884,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z6931,(R u1 Z13 1)⟩,⟨(R Z888 u26 26),(R Z4680 u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1833,(R Z5423 u93 93),Z1833,Z1833⟩,⟨Z2683,Z5910,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7337,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,Z4979,Z1100,Z1100⟩,⟨(R u57 Z2093 57),(R Z5523 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2909,Z6252,Z2909,Z2909⟩⟩,⟨⟨(R u76 Z479 76),(R Z4226 u48 48),Z7641,(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R Z5102 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2277 76),(R Z5625 u48 48),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6632 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z657,Z4447,Z657,Z657⟩,⟨Z1649,(R Z5217 u115 115),Z1649,Z1649⟩,⟨Z2486,(R Z5772 u48 48),Z2486,Z2486⟩,⟨Z3447,(R Z6796 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7058 u28 28),(R u65 Z29 65)⟩,⟨Z942,Z4722,Z942,Z942⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨Z2729,Z6000,Z2729,Z2729⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),Z4064,(R Z7381 u99 99),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨(R u7 Z1135 7),(R Z4998 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,(R Z5553 u93 93),Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z6340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4339,(R Z7716 u99 99),(R u76 Z529 76)⟩,⟨Z1361,(R (R Z5122 u84 84) u115 115),Z1361,Z1361⟩,⟨Z2304,(R Z5644 u115 115),Z2304,Z2304⟩,⟨(R u126 Z3305 126),Z6716,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4487 u48 48),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),Z5238,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R (R Z5797 u48 48) u115 115),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,(R Z6832 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,Z7168,(R u1 Z45 1)⟩,⟨Z989,Z4925,Z989,Z989⟩,⟨(R u102 Z1968 102),Z5473,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 Z2809 126),Z6056,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4116,(R Z7494 u99 99),(R u71 Z361 71)⟩,⟨Z1182,Z5027,Z1182,Z1182⟩,⟨Z2194,(R (R Z5573 u93 93) u117 117),Z2194,Z2194⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z586 76),(R Z4372 u93 93),(R Z7756 u28 28),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),(R (R Z5153 u84 84) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2346,Z5681,Z2346,Z2346⟩,⟨Z3351,Z6740,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),(R Z4575 u117 117),(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨(R u102 Z1744 102),(R Z5270 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2608 u122 122),(R Z5821 u48 48),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3548,(R Z6865 u99 99),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7265 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4960,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5499 u115 115) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2837,Z6172,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4171 u84 84) u115 115),Z7587,(R u65 Z424 65)⟩,⟨Z1228,(R (R Z5059 u84 84) u93 93),Z1228,Z1228⟩,⟨(R Z2240 u99 99),Z5595,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3092 u64 64),(R Z6493 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4407 u93 93) u117 117),(R Z7830 u99 99),Z609⟩,⟨(R u62 Z1516 62),(R (R Z5175 u48 48) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z5753,Z2401,Z2401⟩,⟨Z3388,Z6762,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R Z4631 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5292 u48 48),Z1787,Z1787⟩,⟨Z2667,(R (R Z5848 u48 48) u117 117),Z2667,Z2667⟩,⟨Z3633,Z6888,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R Z6961 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),Z4688,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1838,(R (R Z5427 u93 93) u117 117),Z1838,Z1838⟩,⟨Z2703,Z5942,Z2703,Z2703⟩⟩,⟨⟨Z247,Z3883,(R Z7343 u28 28),Z247⟩,⟨Z1105,(R Z4984 u48 48),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R (R Z5527 u93 93) u115 115),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2922,Z6272,Z2922,Z2922⟩⟩,⟨⟨(R u90 Z483 90),Z4243,(R Z7672 u99 99),(R u90 Z483 90)⟩,⟨(R u90 Z1328 90),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2281 76),Z5629,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3201 126),Z6660,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z665,(R Z4452 u115 115),Z665,Z665⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5222 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2501 u104 104),Z5777,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3470,Z6807,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z7095,(R u65 Z33 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4906 u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1894 u38 38),(R Z5447 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2740 u61 61),Z6008,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4071,(R Z7413 u28 28),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5013,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2159,(R (R Z5559 u48 48) u93 93),Z2159,Z2159⟩,⟨(R u121 Z2956 121),Z6356,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4344 u48 48),Z7729,(R u76 Z574 76)⟩,⟨Z1387,(R Z5128 u84 84),Z1387,Z1387⟩,⟨Z2313,Z5650,Z2313,Z2313⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),(R Z4500 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z5242 u115 115),Z1712,Z1712⟩,⟨Z2581,(R Z5802 u115 115),Z2581,Z2581⟩,⟨Z3517,(R Z6840 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R Z7208 u99 99),(R u65 Z65 65)⟩,⟨(R Z996 u28 28),Z4931,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5481 u48 48),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u126 Z2816 126),Z6092,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4136 u84 84) u93 93),Z7520,(R u71 Z366 71)⟩,⟨Z1193,(R Z5032 u117 117),Z1193,Z1193⟩,⟨Z2204,(R (R Z5578 u93 93) u115 115),Z2204,Z2204⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4388 u93 93),(R Z7765 u28 28),(R u76 Z590 76)⟩,⟨(R u76 Z1439 76),(R (R Z5158 u48 48) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),(R (R Z5689 u48 48) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,Z6745,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z790 76),(R Z4594 u48 48),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1752,Z5275,Z1752,Z1752⟩,⟨Z2616,(R (R Z5828 u115 115) u117 117),Z2616,Z2616⟩,⟨Z3595,Z6870,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3861,(R Z7277 u99 99),(R (R Z162 u8 8) u12 12)⟩,⟨Z1078,Z4964,Z1078,Z1078⟩,⟨(R u71 Z2019 71),(R Z5504 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),Z6188,(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z447,(R Z4178 u84 84),(R Z7593 u28 28),Z447⟩,⟨Z1232,(R (R Z5066 u48 48) u84 84),Z1232,Z1232⟩,⟨Z2245,(R Z5610 u48 48),Z2245,Z2245⟩,⟨Z3105,Z6520,Z3105,Z3105⟩⟩,⟨⟨(R Z623 u15 15),(R Z4415 u93 93),Z7850,(R Z623 u15 15)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5181 u84 84),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2432,(R Z5757 u117 117),Z2432,Z2432⟩,⟨Z3415,(R Z6772 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R Z4650 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5299 u117 117),Z1818,Z1818⟩,⟨Z2671,(R Z5857 u117 117),Z2671,Z2671⟩,⟨Z3642,Z6893,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z6976,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4700 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,Z5433,Z1860,Z1860⟩,⟨(R Z2713 u115 115),Z5964,(R Z2713 u115 115),(R Z2713 u115 115)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3914,(R (R Z7355 u28 28) u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z4988,Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R Z5542 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u104 104),Z6296,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4316 u93 93),(R Z7694 u28 28),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5112 u84 84) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2285,(R (R Z5634 u48 48) u117 117),Z2285,Z2285⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6692,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z677,Z4460,Z677,Z677⟩,⟨(R Z1658 u94 94),(R (R Z5228 u48 48) u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2505 u104 104),(R Z5783 u117 117),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3488,Z6812,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R (R Z7130 u28 28) u99 99),(R u1 Z37 1)⟩,⟨Z973,(R Z4911 u84 84),Z973,Z973⟩,⟨(R u102 Z1899 102),Z5452,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2745 u61 61),Z6028,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4090,(R Z7449 u28 28),(R u71 Z326 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5017 u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2177,(R Z5563 u93 93),Z2177,Z2177⟩,⟨(R u121 Z2960 121),Z6380,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4351 u115 115),(R Z7744 u28 28),(R u76 Z578 76)⟩,⟨Z1391,(R (R Z5133 u84 84) u115 115),Z1391,Z1391⟩,⟨(R Z2320 u61 61),(R Z5667 u115 115),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3325,Z6728,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4554,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1727,(R Z5251 u48 48),Z1727,Z1727⟩,⟨Z2585,(R Z5808 u115 115),Z2585,Z2585⟩,⟨Z3524,(R Z6845 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R Z7238 u28 28),(R u65 Z69 65)⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨Z1977,Z5485,Z1977,Z1977⟩,⟨(R u63 Z2827 63),Z6116,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4142 u84 84),Z7567,(R u1 Z389 1)⟩,⟨(R Z1203 u8 8),(R (R Z5037 u48 48) u115 115),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2209,(R Z5584 u93 93),Z2209,Z2209⟩,⟨(R u57 Z3032 57),(R Z6456 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4395 u48 48) u93 93),(R Z7799 u99 99),(R u76 Z594 76)⟩,⟨(R u31 Z1458 31),(R Z5166 u84 84),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5695,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3375,Z6750,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z797 76),(R Z4603 u115 115),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1756 102),(R Z5281 u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2626,Z5835,Z2626,Z2626⟩,⟨Z3610,Z6879,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3866,(R Z7297 u28 28),(R (R Z166 u8 8) u12 12)⟩,⟨Z1082,(R Z4970 u93 93),Z1082,Z1082⟩,⟨(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48),(R Z5513 u93 93),(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6224,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4184 u84 84),(R Z7605 u99 99),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),(R Z5089 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2267 u12 12) u48 48),Z5614,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R Z3120 u122 122),(R Z6560 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z646 u93 93),Z4424,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5208 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2448 u127 127),(R Z5763 u115 115),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3425,Z6782,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z4662 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1823 40),(R Z5305 u115 115),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2675,(R (R Z5864 u115 115) u117 117),Z2675,Z2675⟩,⟨Z3649,Z6898,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38174 ok38174)
