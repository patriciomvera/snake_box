import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 8486322023603420708908) (lf 12953329823) (lf 12953329823)) (node (lf 13893165251) (lf 1103512763341062206) (lf 13893165251) (lf 13893165251)) (node (lf 136355549880550) (lf 1044946177378304068) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 614411) (lf 864790088797028363) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 981883681927544884) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 1543675923) (lf 954848888546983964) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 8265123241897275113548) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564352151) (lf 8781370836397368541204) (lf 14564352151) (lf 14564352151)) (lf 3195157)) (node (node (lf 10671595675) (lf 819749693805658152) (lf 10671595675) (lf 10671595675)) (node (lf 12013887643) (lf 1103489670777962516) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195727) (lf 8191237162221244547104) (lf 123710025195727) (lf 123710025195727)) (lf 3408201))) (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 9150503889449974857772) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061658411016) (lf 1103500669920936016) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 62129856929895) (lf 1044949476315889738) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293049477) (lf 864791193073483830) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124898341) (lf 8486367065097252634678) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223439) (lf 5903624713299868942348) (lf 6510223439) (lf 6510223439)) (lf 16712130743)) (node (node (lf 10537312403) (lf 6715425576528734748700) (lf 10537312403) (lf 10537312403)) (node (lf 1466515) (lf 8855473099850629562452) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 8781541973183208931348) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 18143888187405) (lf 918834384642424872) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 134705744887830) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 7674728330355460833316) (lf 123710025179345) (lf 123710025179345)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 98965375057960) (lf 1409392645) (lf 1409392645)) (node (lf 3020234789) (lf 9150666019036560490540) (lf 3020234789) (lf 3020234789)) (node (lf 42336231399437) (lf 7305577260705321746440) (lf 42336231399437) (lf 42336231399437)) (lf 62129856716849)) (node (node (lf 1187975) (lf 1116998269764829248) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 9150566945342316298294) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360118928) (lf 1044917586317459468) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986864223)) (node (node (lf 10256632915856606773254) (lf 9150404801462079504412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309043) (lf 1103458883646619656) (lf 4228309043) (lf 4228309043)) (node (lf 52232909840411) (lf 8781442895090918227990) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 990879889489035404) (lf 1008918473160097832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953567392) (lf 1103478676735262756) (lf 12953567392) (lf 12953567392)) (node (lf 7181492323) (lf 1044946175365038118) (lf 7181492323) (lf 7181492323)) (lf 3490145))) (node (node (node (lf 1105927) (lf 136348770959400) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 8855301945472603127860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 1044925282630533128) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367650955440)) (node (node (lf 5435957257) (lf 1117012562409111563) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 9150539929242110165056) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 10805764233) (lf 8486457122796149047324) (lf 10805764233) (lf 10805764233)) (node (lf 3691421737) (lf 1103512759717183496) (lf 3691421737) (lf 3691421737)) (node (lf 14832853197) (lf 7453250302382673575962) (lf 14832853197) (lf 14832853197)) (lf 3178809)) (node (node (lf 10671579287) (lf 1117024657037197352) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1103489672254357546) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7674737344151785357360) (lf 131407277777063) (lf 131407277777063)) (lf 3506539)))) (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 7822284272944942678060) (lf 12953329821) (lf 12953329821)) (node (lf 5436399685) (lf 1103500669115629636) (lf 5436399685) (lf 5436399685)) (node (lf 16644964585) (lf 8191327254005001420868) (lf 16644964585) (lf 16644964585))) (node (node (lf 1663115) (lf 981883683873701940) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 1008905279691817012) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (lf 2040053)) (node (node (lf 10403094675) (lf 1116978477548240924) (lf 10403094675) (lf 10403094675)) (node (lf 131954281685136) (lf 8486511192379956658252) (lf 131954281685136) (lf 131954281685136)) (node (lf 14564253847) (lf 1044925283435839508) (lf 14564253847) (lf 14564253847)) (lf 3227927)) (node (node (lf 14698127515) (lf 94565113888808) (lf 14698127515) (lf 14698127515)) (node (lf 11946770586) (lf 1103503964429336596) (lf 11946770586) (lf 11946770586)) (node (lf 14967070927) (lf 1044943975939096608) (lf 14967070927) (lf 14967070927)) (lf 3195211))) (node (node (node (lf 1204363) (lf 85770966990876) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1103503968992739416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 1044953874765119568) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 981884783385329718) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 8043699250522946633782) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 6493920523659648335884) (lf 7584096337) (lf 7584096337)) (lf 2039929)) (node (node (lf 117110136283283) (lf 8043591149838238384156) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 9150666041026793046100) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967257) (lf 7305631311597431685142) (lf 8120967257) (lf 8120967257)) (lf 3244321)) (node (node (lf 10478020867438799962132) (lf 1035927976698888232) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105565935550622) (lf 1103492969715548186) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709890896033) (lf 8191291207615796346916) (lf 123709890896033) (lf 123709890896033)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 105557411561483) (lf 4630683653) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 8043600170231632674868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495237412451287052) (lf 7305586267904576503816) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 202317723467824)) (node (node (lf 1695883) (lf 1117004866834595916) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 1116992771199942710) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 7674566187574735667212) (lf 1728595) (lf 1728595)) (lf 210014640521278)) (node (node (lf 1252030385236402182) (lf 8265006121918684200988) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 34638307680295) (lf 1103469878763061256) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 7969876227838769135638) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457325)) (node (node (lf 4228128799) (lf 1008922871206674472) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1103500666968145956) (lf 4765294659) (lf 4765294659)) (node (lf 23891558468) (lf 7305703380186586021930) (lf 23891558468) (lf 23891558468)) (lf 3424613))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8265060178308352278580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 7969741112153366380552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899)) (node (node (lf 9731940489) (lf 1117015860944044043) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 8855419045659984740416) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 7969930265536739541004) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293449)) (node (node (lf 14563942549) (lf 8265123215508996046876) (lf 14563942549) (lf 14563942549)) (node (lf 8120623145) (lf 1103472078054785036) (lf 8120623145) (lf 8120623145)) (node (lf 15101304989) (lf 1044942876024799258) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 14966579351) (lf 7822230229749414133804) (lf 14966579351) (lf 14966579351)) (node (lf 5704884293) (lf 134705745051690) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 7674755358550294872112) (lf 127008828350631) (lf 127008828350631)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 864785693569187884) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436399625) (lf 1103492972668338246) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098538) (lf 7674755370644922777670) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 98965107064884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 9150620987438333214772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 7969930263337716285448) (lf 14966972619) (lf 14966972619)) (lf 991351)) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 9150666036628746534988) (lf 12282405043) (lf 12282405043)) (node (lf 16577716375) (lf 1044931880505704468) (lf 16577716375) (lf 16577716375)) (lf 3162395)) (node (node (lf 8043492070650799079562) (lf 918833285130780712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575901) (lf 1103472078725873686) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 1071984265401319456) (lf 53332690018385) (lf 53332690018385)) (lf 3375437))) (node (node (node (lf 1597587) (lf 819740903148535836) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 8855419034664868462636) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 1103512765488545886) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 1071984269159415896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 1116992772206690358) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068316684945203691532) (lf 8043735279319965663286) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132505178595533) (lf 7453151215494289850380) (lf 132505178595533) (lf 132505178595533)) (lf 136905708437736)) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 33538661720085) (lf 1117012562409242714) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950553) (lf 8781370837496880168982) (lf 16711950553) (lf 16711950553)) (lf 3195173)) (node (node (lf 88521223397525) (lf 918839882200645672) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592289) (lf 1103475377931894816) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714698912) (lf 7231916401692590342182) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 119855827861544) (lf 11074084997) (lf 11074084997)) (node (lf 98967590576290) (lf 8855256909476329340980) (lf 98967590576290) (lf 98967590576290)) (node (lf 114912724082829) (lf 6125039683181291503624) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809)) (node (node (lf 927828394321723526) (lf 116557293109332) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3288719403) (lf 8265060184905422045248) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 1044925282898968588) (lf 1745107) (lf 1745107)) (lf 3252619)) (node (node (lf 1237139) (lf 9150449837458353291292) (lf 1237139) (lf 1237139)) (node (lf 105015642742935) (lf 1103478674856214536) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8781541974282720559126) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 6375596059) (lf 119853881704488) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1103478676869480486) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1044953872214982698) (lf 1892455) (lf 1892455)) (lf 3359079))) (node (node (node (lf 1630343) (lf 94565113888779) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 8043735278220454035508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 7231916385199915925512) (lf 1695823) (lf 1695823)) (lf 1666396739890462770)) (node (node (lf 10805715081) (lf 136347495776267) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 9150593972437638709312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 8191048004439824875540) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 972865490509791368) (lf 8486511165991677591580) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8120705065) (lf 1103496267310956556) (lf 8120705065) (lf 8120705065)) (node (lf 8265136760400524181660) (lf 1044926383752790048) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522881)) (node (node (lf 53330676293661) (lf 810742498040643628) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924366530) (lf 1103496269726875696) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870068535266394310) (lf 7674737351848366751806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 8043699245025388494892) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973254153) (lf 1103512763877933126) (lf 5973254153) (lf 5973254153)) (node (lf 16175177901) (lf 1044953874094030918) (lf 16175177901) (lf 16175177901))) (node (node (lf 112709673787525) (lf 1116991671687872519) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 7527136373262611120182) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1044957168468213768) (lf 16040845519) (lf 16040845519)) (lf 974903)) (node (node (lf 1220629) (lf 8486276978811053899804) (lf 1220629) (lf 1220629)) (node (lf 1499315) (lf 1008922871877861460) (lf 1499315) (lf 1499315)) (node (lf 1108007568621060246) (lf 8191237155624174780436) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3375389)) (node (node (lf 33537319477275) (lf 98963160465448) (lf 33537319477275) (lf 33537319477275)) (node (lf 11658630518499183001628) (lf 1103489670912180246) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1585320401457315920) (lf 1044926384021225508) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125))) (node (node (node (lf 872488965) (lf 1116978478555529244) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 7231754255613330292744) (lf 981896882577490058) (lf 981896882577490058)) (lf 16108085454)) (node (node (lf 385055) (lf 1035933476472012864) (lf 385055) (lf 385055)) (node (lf 130304007577771) (lf 9150539923744552026166) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178579089) (lf 1044916486805815308) (lf 132505178579089) (lf 132505178579089)) (lf 2007277)) (node (node (lf 117110136348821) (lf 8264961085922410414108) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751380) (lf 9150666047623862812768) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885013) (lf 7305703369191469744150) (lf 16711885013) (lf 16711885013)) (lf 3260711)) (node (node (lf 88521223348365) (lf 105560230330408) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779502624) (lf 1103500666699710496) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 843875) (lf 1044939578295173158) (lf 843875) (lf 843875)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 131948911853579) (lf 13221601413) (lf 13221601413)) (node (lf 98967590576260) (lf 8043645206227906461748) (lf 98967590576260) (lf 98967590576260)) (node (lf 121510062301381) (lf 1044923083607244808) (lf 121510062301381) (lf 121510062301381)) (lf 132506789224625)) (node (node (lf 3288473613) (lf 1117009265149542484) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8265096213702441074752) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 7010555458514021908492) (lf 1794259) (lf 1794259)) (lf 3416479)) (node (node (lf 12282159251) (lf 918820093004709916) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 1103496267042521096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 990912328639266970) (lf 8781623039076013375510) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424565)) (node (node (lf 10805829787) (lf 1117015860944044072) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1103496269055787046) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 7969849220534656024624) (lf 128108608643271) (lf 128108608643271)) (lf 3359083))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 2751782949) (lf 8855392017465150701620) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 7674701293364533772296) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 14027071633) (lf 774704900767809564) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 9150666030031676768320) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 7305631310497920057364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687)) (node (node (lf 118757994430600) (lf 1035913683316555804) (lf 118757994430600) (lf 118757994430600)) (node (lf 1405189058732654632) (lf 1103512759985618956) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6376087631) (lf 1044931881311010848) (lf 6376087631) (lf 6376087631)) (lf 3227975)) (node (node (lf 10625756967207516225552) (lf 7527091331768779194412) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284410613892) (lf 1103490773108179006) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 7674737355146901635140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473779))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 819749697295401004) (lf 15100813471) (lf 15100813471)) (node (lf 15503777987) (lf 1103490773510832196) (lf 15503777987) (lf 15503777987)) (node (lf 16108036326) (lf 7969930296323065118788) (lf 16108036326) (lf 16108036326))) (node (node (lf 1155211) (lf 864790093830291508) (lf 1155211) (lf 1155211)) (node (lf 3288670245) (lf 8855419039062914973748) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 7969876220142187741192) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685164) (lf 8486484170782192386124) (lf 131954281685164) (lf 131954281685164)) (node (lf 14967054535) (lf 7231862348601457147924) (lf 14967054535) (lf 14967054535)) (lf 3227925)) (node (node (lf 120407194837147) (lf 864785690750451752) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752142506) (lf 1103490770289606676) (lf 12752142506) (lf 12752142506)) (node (lf 123710025195679) (lf 1044942876427452448) (lf 123710025195679) (lf 123710025195679)) (lf 3424585))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1103503968455868496) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1044953874362466378) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479093893) (lf 864791188308672523) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 864791191127326774) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 6051198665889813790732) (lf 6510223437) (lf 6510223437)) (lf 2023655)) (node (node (lf 12147925139) (lf 7084360458003596869660) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 9150621005030519259220) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 8191291198819703324692) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 33537319477269) (lf 954863182198259752) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953575583) (lf 1103469879971020826) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 8191237164420267802660) (lf 123710025179297) (lf 123710025179297)) (lf 3473749))) (node (node (node (lf 2483134469) (lf 100064618266664) (lf 2483134469) (lf 2483134469)) (node (lf 3557105701) (lf 7084369478396991160372) (lf 3557105701) (lf 3557105701)) (node (lf 44535388872717) (lf 7674512142180183867400) (lf 44535388872717) (lf 44535388872717)) (lf 202317723713616)) (node (node (lf 1302673) (lf 1116998268757737483) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 1008906379203444790) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966672) (lf 8781325796003048243212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7449862207)) (node (node (lf 1252017190627065862) (lf 7527136358968959959068) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4228309031) (lf 1103463281693196296) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154224275530) (lf 7969849206241004863510) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 1302559) (lf 112157300195368) (lf 1302559) (lf 1302559)) (node (lf 106115624206496) (lf 1103489671851704356) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 1044949473899970598) (lf 15504007363) (lf 15504007363)) (lf 3514795))) (node (node (node (lf 73735) (lf 810742499986800684) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 9150449850652492824628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 6494001586253917896712) (lf 121509793800333) (lf 121509793800333)) (lf 1085497268139327664)) (node (node (lf 3288604689) (lf 123154362876000) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 8265123235300205346880) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7969885229540465754124) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 14563942551) (lf 954848890023739420) (lf 14563942551) (lf 14563942551)) (node (lf 8120623157) (lf 1103463281961631756) (lf 8120623157) (lf 8120623157)) (node (lf 14832853149) (lf 7674611231267590848538) (lf 14832853149) (lf 14832853149)) (lf 3277113)) (node (node (lf 12819095707) (lf 6715425585324827770924) (lf 12819095707) (lf 12819095707)) (node (lf 5704884293) (lf 1103490771766001706) (lf 5704884293) (lf 5704884293)) (node (lf 135805324288199) (lf 7969885249331675054128) (lf 135805324288199) (lf 135805324288199)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 8043645201829859950636) (lf 15100813469) (lf 15100813469)) (node (lf 5973270597) (lf 1103503967650562116) (lf 5973270597) (lf 5973270597)) (node (lf 61030076801099) (lf 1044953873959813188) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 1008905281637974068) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 7969885227341442498568) (lf 14966989007) (lf 14966989007)) (lf 2007253)) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1008918473831350348) (lf 1466419) (lf 1466419)) (node (lf 16577667223) (lf 1044926382947483668) (lf 16577667223) (lf 16577667223)) (lf 3277079)) (node (node (lf 120407194820755) (lf 1116987273641295912) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465551409306) (lf 134705744871444) (lf 104465551409306) (lf 104465551409306)) (node (lf 14967070879) (lf 8781541979780278698016) (lf 14967070879) (lf 14967070879)) (lf 3244363))) (node (node (node (lf 1335435) (lf 774704907143184412) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 8265123224305089069100) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 134705745428568) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960551) (lf 8781623070961850581072) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 1008906381149601846) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538124849165) (lf 8265060179407863906358) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965201) (lf 7010429357724455305228) (lf 7583965201) (lf 7583965201)) (lf 8121147481)) (node (node (lf 10537312389) (lf 8264952078723155656732) (lf 10537312389) (lf 10537312389)) (node (lf 4094074917) (lf 1008926170412744794) (lf 4094074917) (lf 4094074917)) (node (lf 15101272277) (lf 7969714098252183502870) (lf 15101272277) (lf 15101272277)) (lf 3277089)) (node (node (lf 10478020867438799962124) (lf 100062672109608) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581121) (lf 1103500666297057306) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 1044949473765752868) (lf 123709622460577) (lf 123709622460577)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 105562444922920) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 8264961099116549947444) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920055308) (lf 1044917586049024008) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507192107185)) (node (node (lf 1302663) (lf 1117004865827602443) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 9150666024534118629430) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1044923083875680268) (lf 6107603027) (lf 6107603027)) (lf 210014103650366)) (node (node (lf 10256632915856606773254) (lf 8486367050803601473564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680279) (lf 1103472077786349576) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733439179) (lf 1044942875756363798) (lf 121510733439179) (lf 121510733439179)) (lf 3506477)) (node (node (lf 6375612447) (lf 116555346772008) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1103503965503078436) (lf 5033730115) (lf 5033730115)) (node (lf 23891558436) (lf 1044931881982099498) (lf 23891558436) (lf 23891558436)) (lf 3457381))) (node (node (node (lf 1122439) (lf 954857688062918700) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8486421107193269551156) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132620) (lf 1044926382142177288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811091)) (node (node (lf 10805715085) (lf 1117015862219309152) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 9150566950839874437184) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 1044953870201716748) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178765)) (node (node (lf 14563844233) (lf 981870487788011548) (lf 14563844233) (lf 14563844233)) (node (lf 4362510377) (lf 1103473177566429196) (lf 4362510377) (lf 4362510377)) (node (lf 14832804045) (lf 7231862355198526914592) (lf 14832804045) (lf 14832804045)) (lf 3309887)) (node (node (lf 14966841503) (lf 8043591158634331406380) (lf 14966841503) (lf 14966841503)) (node (lf 5704818693) (lf 1103512761998884906) (lf 5704818693) (lf 5704818693)) (node (lf 135805726941351) (lf 1044949474571059248) (lf 135805726941351) (lf 135805726941351)) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 8855301941074556616748) (lf 12953329809) (lf 12953329809)) (node (lf 5973270537) (lf 1103496271203270726) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545428901930) (lf 7969930297422576746566) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 98963160465419) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736874783047434250) (lf 1080962874132480052) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 8191291192222633558024) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 12013756563) (lf 7822194192156302082076) (lf 12013756563) (lf 12013756563)) (node (lf 1482931) (lf 981901274113589332) (lf 1482931) (lf 1482931)) (node (lf 16577519767) (lf 7231979442191768993812) (lf 16577519767) (lf 16577519767)) (lf 3195163)) (node (node (lf 1286173) (lf 954862082686615592) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1103473178237517846) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 6494001601647080685604) (lf 53332690018337) (lf 53332690018337)) (lf 3391821))) (node (node (node (lf 1597603) (lf 1008892087498440732) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 134706148212846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058063) (lf 1071984269562069086) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 1116992771199516683) (lf 253969) (lf 253969)) (node (lf 11068316686594672459788) (lf 8265096208204882935862) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353743) (lf 7674512144379207122956) (lf 132506252353743) (lf 132506252353743)) (lf 136905708437720)) (node (node (lf 14295408773) (lf 7084369465202851627036) (lf 14295408773) (lf 14295408773)) (node (lf 11363464594523139899412) (lf 9150666044325327929434) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1843417) (lf 1044925283570057238) (lf 1843417) (lf 1843417)) (lf 3162407)) (node (node (lf 88521223397517) (lf 954868679756480552) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 1103489671583268896) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 7674638259462424887334) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 123154362794024) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 9150404814656219037748) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 7305631303900850290696) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856721)) (node (node (lf 1187857) (lf 116555346771979) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 918839884214009920) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1044926382410612748) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 12282224791) (lf 7822338307344378200092) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 1103489669972656136) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867210) (lf 7969930271034297679894) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337)) (node (node (lf 4228112407) (lf 1117012562409111592) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1103486373450989606) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1044957170749915178) (lf 61029808136231) (lf 61029808136231)) (lf 3408231))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 1122313) (lf 1122313)) (node (lf 126456052375686) (lf 8265096207105371308084) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465227) (lf 7674638242969750470664) (lf 5436465227) (lf 5436465227)) (lf 2023669)) (node (node (lf 11879456905) (lf 1117024658043895920) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 9150620994035402981440) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 6051252713483388846100) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 118757994446996) (lf 1008892085552283676) (lf 118757994446996) (lf 118757994446996)) (node (lf 1405158271735988264) (lf 1103500665357533196) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1826911) (lf 7010555469509138186272) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10625612834976808796176) (lf 8855247897879028072492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 1103500667773452336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 7969885257028256448574) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 8265060173910305767468) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973352457) (lf 1103496271471706186) (lf 5973352457) (lf 5973352457)) (node (lf 15906480301) (lf 8781623065464292442182) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 1116991672695062580) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 7822284278442500816950) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1071984263790706696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986798647)) (node (node (lf 29139004465157) (lf 774704904928591900) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388643) (lf 8855446078252865290324) (lf 12282388643) (lf 12282388643)) (node (lf 1108004269683425430) (lf 8781532965983954173972) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3391773)) (node (node (lf 15944730714125) (lf 1080962874132037672) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1103490770423824406) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1044928583044513828) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539277))) (node (node (node (lf 1409359877) (lf 1116978477548142603) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1035922479409578028) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1044912088490803208) (lf 981897982089117834) (lf 981897982089117834)) (lf 131957436235982)) (node (node (lf 647215) (lf 105562176831552) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8265123229802647207990) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 8781316788803793485836) (lf 132506252353681) (lf 132506252353681)) (lf 2007261)) (node (node (lf 117110136283269) (lf 8486322014807327686684) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 1117019159479009382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950553) (lf 7674638250666331865110) (lf 16711950553) (lf 16711950553)) (lf 3309863)) (node (node (lf 990879889489084564) (lf 1080969471201902632) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 1103503965234642976) (lf 106115691323553) (lf 106115691323553)) (node (lf 876643) (lf 7305793449980110340134) (lf 876643) (lf 876643)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 136347495235591) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919587536)) (node (node (lf 5435957261) (lf 119855827992666) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8486457142587358347328) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 7305703363693911605260) (lf 1728707) (lf 1728707)) (lf 3449251)) (node (node (lf 10805764245) (lf 9150503880653881835548) (lf 10805764245) (lf 10805764245)) (node (lf 1107986125593821334) (lf 1103500665089097736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999919527894007962) (lf 1071984264730230806) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473717)) (node (node (lf 10805829783) (lf 126450951569448) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 1103500667102363686) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 1044939578966261808) (lf 128108608643239) (lf 128108608643239)) (lf 3391851))) (node (node (node (lf 106507) (lf 819754097288069172) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 9150539922645040398388) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 7969849198544423469064) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 14027202705) (lf 810733698323644444) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 8486457149184428113996) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 7674566191972782178324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 1269787) (lf 1116978477548781596) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 1103469879568367636) (lf 12819259563) (lf 12819259563)) (node (lf 6376087583) (lf 7969849211738563002400) (lf 6376087583) (lf 6376087583)) (lf 3260743)) (node (node (lf 10625756967207516209168) (lf 7822239236948668891180) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561924366468) (lf 1103496270666399806) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076870067985174806694) (lf 7969885260326791331908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 9150404810258172526636) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 1103492972534120516) (lf 15503843527) (lf 15503843527)) (node (lf 16644907238) (lf 8191291225207982391364) (lf 16644907238) (lf 16644907238))) (node (node (lf 1269899) (lf 918833285130780683) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 9150566944242804670516) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 8191237149027105013768) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 1812127763) (lf 85769020833820) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011216) (lf 981896876067078220) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967054487) (lf 7305649324896429572116) (lf 14967054487) (lf 14967054487)) (lf 3162391)) (node (node (lf 10537361555) (lf 954857684640038952) (lf 10537361555) (lf 10537361555)) (node (lf 12752142490) (lf 1103496267847827476) (lf 12752142490) (lf 12752142490)) (node (lf 15101321423) (lf 7674737335355692335136) (lf 15101321423) (lf 15101321423)) (lf 3457353))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 8486457131592242069548) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 134705745363024) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 1044957172897398858) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835717) (lf 918834388602028086) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898317) (lf 8855301946572114755638) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965261) (lf 6124985642184786214924) (lf 7583965261) (lf 7583965261)) (lf 16577781943)) (node (node (lf 14295408787) (lf 7527082315773431414812) (lf 14295408787) (lf 14295408787)) (node (lf 4094074931) (lf 1080980466318524500) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769429) (lf 1044949472692011028) (lf 66526963769429) (lf 66526963769429)) (lf 3178785)) (node (node (lf 33537319477261) (lf 981884780365135912) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115691372703) (lf 1103475377529241626) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 1044942876695887908) (lf 123710025113761) (lf 123710025113761)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 100059182333963) (lf 4630618117) (lf 4630618117)) (node (lf 3557138469) (lf 7527091336166825705524) (lf 3557138469) (lf 3557138469)) (node (lf 1495239061920104516) (lf 1044916486537379848) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 202317723713584)) (node (node (lf 1695889) (lf 1116998270033264704) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 9150593966940080570422) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 8781343810401557757964) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 210014640652382)) (node (node (lf 1252030385236402194) (lf 7822284264148849655836) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4228309015) (lf 1103464381204840456) (lf 4228309015) (lf 4228309015)) (node (lf 1558297154224275482) (lf 8191210135125922136086) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 2214846491) (lf 1080976068271767592) (lf 2214846491) (lf 2214846491)) (node (lf 12953452704) (lf 1103490771363348516) (lf 12953452704) (lf 12953452704)) (node (lf 15504007331) (lf 1044957170481479718) (lf 15504007331) (lf 15504007331)) (lf 3375461))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 7822338320538517733428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 7231871349203642138632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974947)) (node (node (lf 5436088337) (lf 123152416636939) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8486484164185122619456) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1044943974596919308) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 14563860617) (lf 8855392004271011168284) (lf 14563860617) (lf 14563860617)) (node (lf 4362526761) (lf 1103466580496564236) (lf 4362526761) (lf 4362526761)) (node (lf 15101305045) (lf 7674728324857902694426) (lf 15101305045) (lf 15101305045)) (lf 3309881)) (node (node (lf 14966579355) (lf 7084360466799689891884) (lf 14966579355) (lf 14966579355)) (node (lf 630853) (lf 1103496269324222506) (lf 630853) (lf 630853)) (node (lf 128108608413863) (lf 1044943977012838448) (lf 128108608413863) (lf 128108608413863)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 8265006130714777223212) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294601) (lf 134705745264708) (lf 4765294601) (lf 4765294601)) (node (lf 61030076604459) (lf 1044957172494745668) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42333143932933) (lf 1008905281906409524) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827026571307) (lf 9150593965840568942644) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040730831) (lf 1044943974328483848) (lf 16040730831) (lf 16040730831)) (lf 2007221)) (node (node (lf 14161191059) (lf 6715389547731715719196) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 9150593979034708475980) (lf 3691421747) (lf 3691421747)) (node (lf 14161600663) (lf 7010555462912068419604) (lf 14161600663) (lf 14161600663)) (lf 3293463)) (node (node (lf 14698143899) (lf 819754091852234792) (lf 14698143899) (lf 14698143899)) (node (lf 4362575925) (lf 1103466581167652886) (lf 4362575925) (lf 4362575925)) (node (lf 1008928926708908190) (lf 7969930276531855818784) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293515))) (node (node (node (lf 1597579) (lf 810733703893778460) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1103512765085892696) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 1044957173300052048) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 1008906381418037302) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316686594672508964) (lf 918834386655871030) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62128917192721) (lf 7231790286609372577804) (lf 62128917192721) (lf 62128917192721)) (lf 206716307161176)) (node (node (lf 12147990677) (lf 8486313007608072929308) (lf 12147990677) (lf 12147990677)) (node (lf 4094074901) (lf 8855446081551400173658) (lf 4094074901) (lf 4094074901)) (node (lf 16711885013) (lf 8191075027137100775446) (lf 16711885013) (lf 16711885013)) (lf 3293473)) (node (node (lf 10478020865789331144716) (lf 1080963973643681832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592317) (lf 134705744920602) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764496) (lf 1071984265669754916) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 112159246352424) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 8486322028001467220020) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082885) (lf 6125012661583527231496) (lf 114912724082885) (lf 114912724082885)) (lf 132507192074449)) (node (node (lf 1695879) (lf 1117004867103031372) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 7822338327135587500096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 7231862344203410636812) (lf 5704933443) (lf 5704933443)) (lf 3195139)) (node (node (lf 10671546515) (lf 864776897476165660) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 1103473177297993736) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 7674737329858134196246) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 2080595991) (lf 1080980466318344232) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 134705745002532) (lf 5033746499) (lf 5033746499)) (node (lf 195719646969892) (lf 1044942877098541098) (lf 195719646969892) (lf 195719646969892)) (lf 3506533))) (node (node (node (lf 1237127) (lf 954857688331354156) (lf 1237127) (lf 1237127)) (node (lf 100066766635142) (lf 918833287144243252) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854107422429315212) (lf 1044928581165465608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811059)) (node (node (lf 11879456909) (lf 131948912394251) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 8486511185782886891584) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 7305586274501646270484) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 14563942537) (lf 8855419025868775440412) (lf 14563942537) (lf 14563942537)) (node (lf 8120705077) (lf 1103489670241091596) (lf 8120705077) (lf 8120705077)) (node (lf 14832803997) (lf 1044925284241145888) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 8264952087519248678956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 1103489672657010736) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1044953872617635888) (lf 131407143297191) (lf 131407143297191)) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 9150449846254446313516) (lf 15100813457) (lf 15100813457)) (node (lf 5973352517) (lf 1103500669249847366) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 1044949476047454278) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 98965375500340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 1116991671688314932) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 1044949471886704648) (lf 14966972615) (lf 14966972615)) (lf 8121147447)) (node (node (lf 14161240211) (lf 8043555121041219354652) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8855419056655101018196) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621060294) (lf 7305793440084505690132) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3244315)) (node (node (lf 18143888236565) (lf 981883680853491752) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 1103475377260806166) (lf 4094074909) (lf 4094074909)) (node (lf 53332689952801) (lf 7231871364596804927524) (lf 53332689952801) (lf 53332689952801)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 85770967531548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 8486511174787770613804) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 5460866824533992112136) (lf 927853687049044106) (lf 927853687049044106)) (lf 16108085478)) (node (node (lf 385035) (lf 954868683179196480) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 8486457137089800208438) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 7969660049559096819724) (lf 132506252353741) (lf 132506252353741)) (lf 1121531563521933528)) (node (node (lf 14295670933) (lf 7527091322972686172188) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 9150621011627589025888) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040025) (lf 8191102048734865047574) (lf 2040025) (lf 2040025)) (lf 3211559)) (node (node (lf 121506840682651) (lf 981890277923356712) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362575905) (lf 1103490771094913056) (lf 4362575905) (lf 4362575905)) (node (lf 1013430876934635680) (lf 1044931881713664038) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293535))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 98967120789636) (lf 7527136372163099492404) (lf 98967120789636) (lf 98967120789636)) (node (lf 121509793849485) (lf 7674566185375712411656) (lf 121509793849485) (lf 121509793849485)) (lf 132507057856689)) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 9150503900445091135552) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 7453250294686092181516) (lf 14295916739) (lf 14295916739)) (lf 3293443)) (node (node (lf 1302679) (lf 8043699236229295472668) (lf 1302679) (lf 1302679)) (node (lf 855784546461073558) (lf 1103490769484300296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999920078253867162) (lf 1044949472826228758) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309873)) (node (node (lf 6375596055) (lf 123152416636968) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1103489671985922086) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1071984266072408106) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 1116987274648551468) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 8486457135990288580660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1044931879700398088) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 14026940553) (lf 1117024657037197323) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491191824) (lf 1080969471202246720) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 7010483405318030360596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535)) (node (node (lf 118757323341960) (lf 8855446047466539712540) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405189058732671028) (lf 1103503963892465676) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 6510338139) (lf 7305703374689027883040) (lf 6510338139) (lf 6510338139)) (lf 3162439)) (node (node (lf 10625756950164884652048) (lf 9150395803058917769260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112163408068740) (lf 1103503966308384816) (lf 112163408068740) (lf 112163408068740)) (node (lf 8781695141208057757862) (lf 7969930293024530235454) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8486421102795223040044) (lf 1335331) (lf 1335331)) (node (lf 1477229061658427460) (lf 1103500669518282826) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 131957301805228) (lf 1044957172628963398) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 112710479126669) (lf 1116991671687872523) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350187) (lf 8043645207327418089526) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 5534689831825006821388) (lf 1712209) (lf 1712209)) (lf 16712130791)) (node (node (lf 46732801187861) (lf 8855211860285916020764) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568620961942) (lf 7674737328758622568468) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3440925)) (node (node (lf 33537051025429) (lf 1116991671687872552) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592311) (lf 1103496267982045206) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457250336) (lf 1044931881579446308) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 2483101701) (lf 2483101701)) (node (lf 3557072931) (lf 9150620983040286703660) (lf 3557072931) (lf 3557072931)) (node (lf 1679437) (lf 6124985639985762959368) (lf 1679437) (lf 1679437)) (lf 16040902862)) (node (node (lf 81605370723245044590002182) (lf 105560230330379) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 981884781439172662) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670284) (lf 7305586270103599759372) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 819740901202378780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566636692) (lf 9150666050922397696102) (lf 134152566636692) (lf 134152566636692)) (node (lf 1794139) (lf 7969786155846221561878) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 990879889489084556) (lf 1116998268757737512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 134705744969760) (lf 106115624206496) (lf 106115624206496)) (node (lf 811075) (lf 1044942876830105638) (lf 811075) (lf 811075)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 8486367063997741006900) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919587504)) (node (node (lf 2214731785) (lf 119853881704459) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 954868681233039424) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 1044931879968833548) (lf 1728659) (lf 1728659)) (lf 3482023)) (node (node (lf 10134659209) (lf 8043735265026314502172) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220062870) (lf 1103503963624030216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 1044925283838492698) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 12819112095) (lf 1117019159478976552) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1103503965637296166) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 7305793455477668479024) (lf 135805726957799) (lf 135805726957799)) (lf 3441003))) (node (node (node (lf 221195) (lf 864790088797028359) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 8265123228703135580212) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 1044939576281907208) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 819740897712603164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 954875278302806092) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 8191075026037589147668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223)) (node (node (lf 10404098780955983101962) (lf 9150666010240467468316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259547) (lf 1103473178103300116) (lf 12819259547) (lf 12819259547)) (node (lf 12913153249393756454942) (lf 7674728328156437577760) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 10805829789) (lf 8043600165833586163756) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 1103500668712976446) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1044943978355015748) (lf 136905372803303) (lf 136905372803303)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 7527136367765052981292) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 1103496271069052996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 1044949475913236548) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1400971) (lf 954862086109429812) (lf 1400971) (lf 1400971)) (node (lf 2751766537) (lf 8486511179185817124916) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 1044942874816839688) (lf 14027448523) (lf 14027448523)) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 1080949679992406044) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863632) (lf 9150566957436944203852) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577667271) (lf 8191093040436098662420) (lf 16577667271) (lf 16577667271)) (lf 3211543)) (node (node (lf 120407060603027) (lf 1008900880973791272) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752076954) (lf 1103500665894404116) (lf 12752076954) (lf 12752076954)) (node (lf 15101321375) (lf 7969885240535582031904) (lf 15101321375) (lf 15101321375)) (lf 3490121))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 954857686116761644) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 1103512764549021776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 8191327260602071187536) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552966797) (lf 954863185621057590) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350181) (lf 9150449851752004452406) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 6272559594774731063308) (lf 62128917192781) (lf 62128917192781)) (lf 2023607)) (node (node (lf 99516339626131) (lf 7822230220953321111580) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 1117009263874359380) (lf 3557187605) (lf 3557187605)) (node (lf 8120901717) (lf 1071984264596013076) (lf 8120901717) (lf 8120901717)) (lf 3211553)) (node (node (lf 33537050976269) (lf 1008906378532012072) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292319) (lf 1103489671180615706) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961569) (lf 1044946175230820388) (lf 123709890961569) (lf 123709890961569)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 105562176487464) (lf 2483200005) (lf 2483200005)) (node (lf 3557072901) (lf 7822239241346715402292) (lf 3557072901) (lf 3557072901)) (node (lf 1495239061920104460) (lf 6051207670890045292552) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1657386792661942320)) (node (node (lf 1302667) (lf 112157300195339) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 9150620988537844842550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898653840) (lf 7305631306099873546252) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 210014640652350)) (node (node (lf 1252030384766599174) (lf 8043645193033766928412) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3691307031) (lf 1103466580228128776) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224209946) (lf 1044939577221431318) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326251)) (node (node (lf 2214846487) (lf 1117004865827602472) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1103496268921569316) (lf 1597507) (lf 1597507)) (node (lf 6644342821) (lf 1071984265803972646) (lf 6644342821) (lf 6644342821)) (lf 3391845))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 8043699249423435006004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8117504253868195217548) (lf 7674593206973476683784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974931)) (node (node (lf 5436219409) (lf 1117015861950873696) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 981890278997311552) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 8781541968785162420236) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 10805747849) (lf 9150539909450900865052) (lf 10805747849) (lf 10805747849)) (node (lf 8120705079) (lf 1103469879031496716) (lf 8120705079) (lf 8120705079)) (node (lf 15101305037) (lf 7969876230037792391194) (lf 15101305037) (lf 15101305037)) (lf 3309885)) (node (node (lf 12819095703) (lf 7527082324569524437036) (lf 12819095703) (lf 12819095703)) (node (lf 696389) (lf 1103500667370799146) (lf 696389) (lf 696389)) (node (lf 131407143526567) (lf 8781541988576371720240) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 8486367059599694495788) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973352519) (lf 1103512763743715396) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545429098570) (lf 1071984267817238596) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 98963160465415) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 1035926877456089140) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 1044946173351772168) (lf 13893198023) (lf 13893198023)) (lf 2023543)) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 1117004865827848268) (lf 3691405347) (lf 3691405347)) (node (lf 14966907031) (lf 7305703368091958116372) (lf 14966907031) (lf 14966907031)) (lf 3326231)) (node (node (lf 14698111123) (lf 864790088797028392) (lf 14698111123) (lf 14698111123)) (node (lf 4362575917) (lf 1103469879702585366) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1044949473497317408) (lf 1843297) (lf 1843297)) (lf 3342667))) (node (node (node (lf 1335443) (lf 810733704162213916) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 981879283881033772) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 134705745477726) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960495) (lf 1071984268622544976) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980976582794) (lf 100064618692662) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068316686594672508940) (lf 9150503894947532996662) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085573325) (lf 7305577262904345001996) (lf 123709085573325) (lf 123709085573325)) (lf 136905775456473)) (node (node (lf 14295474325) (lf 810733701947621404) (lf 14295474325) (lf 14295474325)) (node (lf 3557072917) (lf 9150621008329054142554) (lf 3557072917) (lf 3557072917)) (node (lf 1777877) (lf 1044923084546768918) (lf 1777877) (lf 1777877)) (lf 3178789)) (node (node (lf 10478020867438799912972) (lf 1116992771199516712) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592305) (lf 1103472079396962336) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 1044928583178731558) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 116557292929064) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 819754095341912116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301387) (lf 1044919785072312328) (lf 121510062301387) (lf 121510062301387)) (lf 132507192074417)) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 8043699256020504772672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 8191093036038052151308) (lf 5704933395) (lf 5704933395)) (lf 3227907)) (node (node (lf 12282159251) (lf 8855301932278463594524) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 1103475376321282056) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7969885235038023893014) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 4228112411) (lf 1117009263874179112) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1103512761596231716) (lf 13356277955) (lf 13356277955)) (node (lf 23891312676) (lf 8781541985277836836906) (lf 23891312676) (lf 23891312676)) (lf 3539301))) (node (node (node (lf 1368199) (lf 1035922479140667399) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 9150503893848021368884) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898083468) (lf 8781415865796572561416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987)) (node (node (lf 14026940557) (lf 136348502524010) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446953) (lf 1008911876761583680) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522401300) (lf 8781325800401094754324) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 87970997764232) (lf 9150566931048665137180) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120606761) (lf 1103490769752735756) (lf 8120606761) (lf 8120606761)) (node (lf 14832738461) (lf 8191102054232423186464) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 1318945) (lf 8486313016404165951532) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1103490772168654896) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 7453367415764194721854) (lf 135805189808295) (lf 135805189808295)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 7822338316140471222316) (lf 15101075617) (lf 15101075617)) (node (lf 5436383241) (lf 134705745281094) (lf 5436383241) (lf 5436383241)) (node (lf 16175177933) (lf 8781587036667273412678) (lf 16175177933) (lf 16175177933))) (node (node (lf 95117487743109) (lf 1080962874132037643) (lf 95117487743109) (lf 95117487743109)) (node (lf 94569476931722) (lf 9150666023434607001652) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 1044953869933281288) (lf 16040714439) (lf 16040714439)) (lf 974951)) (node (node (lf 7748434236364146507923) (lf 8264916049926136627228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9150566961834990714964) (lf 12148170899) (lf 12148170899)) (node (lf 999917878626533526) (lf 7674728321559367811092) (lf 999917878626533526) (lf 999917878626533526)) (lf 3277083)) (node (node (lf 18143888236557) (lf 1008905279020367912) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 1103486372377247766) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 7674593222366639472676) (lf 53332287299617) (lf 53332287299617)) (lf 3457357))) (node (node (node (lf 1089541) (lf 85769020735499) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 1008900881645305900) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 6124949611188743929864) (lf 981897982156300426) (lf 981897982156300426)) (lf 131957436235982)) (node (node (lf 385031) (lf 1008911876090232843) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 954863183674900534) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 8191020978444014092300) (lf 123709085556881) (lf 123709085556881)) (lf 3113020)) (node (node (lf 99516339626117) (lf 7822239228152575868956) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566751396) (lf 1117015860944126048) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272277) (lf 1044926383081701398) (lf 15101272277) (lf 15101272277)) (lf 3227943)) (node (node (lf 86322065875085) (lf 1008911876090232872) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362477601) (lf 1103496268653133856) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 8191210143922015158310) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 9329000488) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 7822284277342989189172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886871693) (lf 7969714090555602108424) (lf 130305886871693) (lf 130305886871693)) (lf 132507057660081)) (node (node (lf 2214731789) (lf 1117009263874179083) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8043735284817523802176) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1044928581433901068) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 1499287) (lf 8486421093999130017820) (lf 1499287) (lf 1499287)) (node (lf 1107989974220161190) (lf 1103492968507588616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920078253801626) (lf 8781587010278994346006) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413)) (node (node (lf 6375858207) (lf 1080987063388209192) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1103490771497566246) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 7674701315354766327856) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383))) (node (node (node (lf 79174032212100) (lf 1116987273641295883) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663461) (lf 954862084163272756) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (lf 2007251)) (node (node (lf 11879587985) (lf 1117024658312331376) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491159056) (lf 1116998268758081600) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406036) (lf 7231844334202947633172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303)) (node (node (lf 118757994446984) (lf 9150593952646429409308) (lf 118757994446984) (lf 118757994446984)) (node (lf 1405189058732671016) (lf 134705744805900) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6510338127) (lf 7969786161343779700768) (lf 6510338127) (lf 6510338127)) (lf 3211591)) (node (node (lf 10625756967207516225564) (lf 7084369473998944649260) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 116561454579844) (lf 134705745100848) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 8781623061066245931070) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 918828889097732140) (lf 2617548835) (lf 2617548835)) (node (lf 1477224662940811272) (lf 134705745313866) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1957999) (lf 8191291228506517274698) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8265006136212335362102) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465229) (lf 5682263784414951669772) (lf 5436465229) (lf 5436465229)) (lf 2040055)) (node (node (lf 10182836931262867980292) (lf 9150359765465805717532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466531) (lf 1035944469642133588) (lf 1466531) (lf 1466531)) (node (lf 1108007568218308758) (lf 7969885233938512265236) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3473693)) (node (node (lf 33537051025421) (lf 864791188308672552) (lf 33537051025421) (lf 33537051025421)) (node (lf 11732417495893667069982) (lf 1103500666028621846) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401054597152) (lf 1044939578160955428) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 98965106622504) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 1116987273641803820) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 7231790284410349322248) (lf 44535388921869) (lf 44535388921869)) (lf 1974385)) (node (node (lf 1187979) (lf 1116998268757737479) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8855419040162426601526) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 7969669056758351577100) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16376496348)) (node (node (lf 1237015) (lf 8855256896282189807644) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1117024657037197418) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 1044931880639922198) (lf 52232909905995) (lf 52232909905995)) (lf 3162411)) (node (node (lf 990878240020267148) (lf 954875276826345512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567408) (lf 1103473179177041956) (lf 12953567408) (lf 12953567408)) (node (lf 811043) (lf 1044943976341749798) (lf 811043) (lf 811043)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 136347495235595) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 864790091615698996) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 7674584199774221926408) (lf 121510062301325) (lf 121510062301325)) (lf 1085498367919390896)) (node (node (lf 3288473609) (lf 1117012563415990362) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 8855392024062220468288) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1044942875085275148) (lf 14698569923) (lf 14698569923)) (lf 3383707)) (node (node (lf 14563860629) (lf 8265096193911231774748) (lf 14563860629) (lf 14563860629)) (node (lf 4362526773) (lf 134705744773128) (lf 4362526773) (lf 4362526773)) (node (lf 14832853205) (lf 1044926383350136858) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 14966595743) (lf 136347495776296) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 134705745018918) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 1044942877501194288) (lf 131407277777095) (lf 131407277777095)) (lf 3457387))) (node (node (node (lf 352267) (lf 864790093561856052) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 8486484157588052852788) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 1204243) (lf 864776894657396764) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 9150539935839179931724) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564352199) (lf 1044923084412551188) (lf 14564352199) (lf 14564352199)) (lf 3178773)) (node (node (lf 10404368998033136959498) (lf 810742494416699432) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 1103486372243030036) (lf 12819194011) (lf 12819194011)) (node (lf 15101321435) (lf 7969876233336327274528) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 123705863954589) (lf 8264961094718503436332) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 134705745215550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355549880550) (lf 8781541999571487998020) (lf 136355549880550) (lf 136355549880550)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p35013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122c0684f539ea60252301c6590c053efe040814a9f7b0d340a0478981a203b407b81c08deb02f43c486f49f173e2c0fc4f399e7202f2782c2d91e093eee2ca81f89f7303ec7da4fb78eee1e2640687889f6b021c0684437811210da7d9c2fd01a13ec61a3814a9f5f14cc2da443b811210ea7d6c06f01a13ea60e7807d1f513eae1a68f169f5304141a6814a8c17182c7284fa7807202527d2c4b901a13e8e04480d09f4303ac06846fd8dfa02f2379c6f30179096612c82628feb204c3fa86709f3f037c78b4f9d8cb20c227cdc06304f600f403a4f998dca1d4a7cbc0dd04fe0b4c78b4f4787660bda78bc0631e8e1edc39d82610022001c78b4f4780c61ba43868f469e733ce413347698fc61da27cac65906093c7605e8f1d03f13c8e14c83008d9b005c05e8f230d991d163db87449f2708a4165477f8eda1dfa7a9cf5301793e4637a80bc9e4b02f4792817c9edf3dbc0f94f8f81860c027c6c6e50ddd0a3e03f828e9f173cf43944e6f80d6013c7374f898e8a1edc3784f878d2215d47534f61810603b415f8f609f0b08240dd4f83842e16d27c0c1ef07811b563a280170f6e1b527aacf550a3d3dfe263859a9efb20843d4c8130f51200e40288028df71bec05e479f90261e7a7bdc4970c713de625a865e9eef08240e0481d903e20747714f75820a052a7b9c48d01a13dc624c858c9e9b03a47a6473f90161cfa39bc7fd0e6d3dbe39486e58ffa1b920a1c06502853db60f5851e8ddb20343764f6b9e020bca728c6710d6e39443f94f699eca1b227b3cee31ecb1adc728881c9ec73a242e54815902a1ada7b0c05701513d2e03f806704463d2c14887351ebf20343a04f5d8912034279ccf390e6d3d6e10883c49eb3019c7a54f5787ca3a2a7aac1630a293d4e379880b0dd53d460b083c49e9f036415482f29e9b020c02680a88def1bdc05e47798ffa1de27a5c22304c53d261e683fe8e1300e406a8efe829701940a546d1817a1bdc3688709029301940a44f4780ea00140a04f4580a239b279bcf3701793d0e3768751901a1d427a0c0891e7f121c0684f3d8ffa1c2279dc0e3076e3c0a79cc7fd0ded3cde37d875585ea1b5e36b87549e6b18ac4f74f3380ca0cbc1b981410ec21c1640587049e37019478d4f3180ca00f406e8eff80ea02f477f86e0829702f437b86d10e12052a38bc7e30e2d3cbe10483c49e271fa432247339e261cca796c1cd02813cae1db82f09e53202c3994713901a1c4a793c0eb07891dd640587749e4b1c4c791c80d0de93c860f98f1f817a3c7677f87249e37041478cc0bd0dee1b4438481428e171c2c3f187389e2f050403a8f158e0a3c4e40586e08e0307cc08f8727101a1c02788c6971d513a0e0448e829e1f01940a04f0d9d560342397c72f04420cbc02382489e171b5c39d4f098c1e3c1e41087db90261f6a12cc73b017a1b5c37d425184a2007c12c4f0584460982781c2f11e0302f43a78eff90161bca77ec06f044e09b277dc8250fdf191436ec6dd0fdd3be634886c71c7f38fc35646df80a6397a36dc81d10461b7c36d87e90faa191413e85d69def03cc1824ef58d2214843564ef3842e0f12778c6a702ae0c6c1ac4ea78a5212a47534eef846208cc3434eab8ade3aaa776c5391d893bae34586be9dd3084c0684ee782ae0d6a772c6930d593b8e34886c89dc31ab436c88009dbf04b4768c68d1da1203e40786b69da30c4419c48118d6e167476888108d6714d43594edd8b363b6e3dd86d98db2204435b46b38d121a9c3594ed98d221ab276bce8500693b5634c86c89da716643cf8ed190261eea743c68b09a214bc2b6812f09ed1d6635b8e870eb13b3e24e865a9d9b1a2c189813506713b2e2b086be9d931a7c763c5351d8b1a2435947f78fee19c2761c4b90cbd1c7638e87a1900a1e82760c0f907893afe34485fd0d3a1ac275ec79d0f4f207c3d34ebb8f4e207c3ff4eb981ee0c0275bc2110b693ad633887ab100a1fda759c385070e0c7c14b4eb1900a1d62757c2ff01a13ab62b7809d041e06f2755c20d013a06f2754c6c50c86207440f87e89d4f1ab4752c599098f200c40287bc897b12f406284c69d47007401883f29d4308ac11483889d3f0e2474ec08704520a5a734c3d71cd13a6e044848f07ae10ea19bc68d066d3a66399880b0e9d3a5e2078c8c9d2b1dec2f1c7e30e15176620385d90bc61a1a749c313066d3a4604383889d1f077c2c64e8d8192033401a4e8b8b9e3a2635b87c91d0f201440a4e85845608b434345178d46145c038848f080d3a0e248843a9d03196c73fc49901a139f62b3846a8d6b1a7435a4e7b8aea16723d9c80b0f6539e62b3846e9cef0304065821a9ceb186c35f4e738b4a122c2624e7180d639be07980769cdb01ac03b4e6b8246092c01a4e698112123c219451d8a3a19f428b4e678b521afa732c5190a2e1a8c731c4891cc301c41e784069cbf01ac07a80769cbb122c2c64e5b8c36396633b8e578ade1afa72ac5431ca71adc3d38e51903e203a727c8010f8f204c3e34e4d8d6e1d243f888169c9719dc724c61b1c8f159c35f4e458d0a19f40f081e306b1390e21285489c8317b413a4e3f8ffe38f640f881c929f0e441cb8a12923b253c1c7891c89af135426b80349c770bb43244275845e09d271cc36706e226b271bc2ed055938d625284a91619) (ReplayFast.packedGroup 6 0x2b2229c45307a20fca86bc7a50ff1435634f8ec4a1a715d42cd50d18abe134c27b50cf90023b62866c3130711432e3cf87c70b9219ac27450c98f3e13a2841c0a72105431e1898338a18b1dcc3dd50c382ae4306353851ea17f0c4485650bd8d4e0d6285dc4d109f142e672682b0a16f1fcc85ac7d90c2942ce26884f6a1630c4419d50af874242b635390ab82ae0d62854c3e909d9429e34686bea14b14842d650a389d61e9440486ac8c27188c30950a18cf21afa84fc211078142762b19094a1371f443c850998f76166284bc6a702ae14bc28c509583121552849c5750a8d4246265908f8f5642363d084eaa1171c8c35b508990021ab2843c7d1101d421629284eb09d204641f09083838211bc0f7849d0b3d42062698552a0ff020403f8612a0fb19dc35f420f841e07fc068507b825e13da83cc11d035941de040807b20eb1294223507385f60f12838c2fb078541be2518446a0db0c4c1c1506b85f6197a834c08100f6418a833c08100fe4172832c8030fb9418e2538446a0c30e4482fc1f1035541762dd8614a0b7132c2a4471f8f2e1c7a3bec0670efa1de478586f7001a098a82cc08108fe1bca7d0c0831f41415e00e824ea0ab15842ac47678bae1f5c3b34ff183e63fc4048505380b202aa828c43708760f4473c500581f2401266cc2d705c63362827c1df01f23f02405c06510163a54787504d8082019406b90490282412e38286eaa0930684048504785aa0ecc1cf50458d1a0952821c2d50766410637d903f8ed60e7a81ec0d90882011440f503b8ad2070281cc04d015540de2c484d90aa540d630d846ca0670d14787503181223fc40fa502f81e640b60298e6ca0570ecc0e48750a053074c1a68f0ea04f13642ae857f0aa540962828178a04709441298315067113ce02e84f2a04315ac775501f8ada1afa1edc56f01590f661ed83d90d0d40761e983f2a0371224203501989a213d280bc7c90f56150a80ac21f1f361ccc1305013892e101a808c311066d011e08180469f3b03ec7ce500f8eb20cca806c06d03ce0342805c3471e1d402600d8e6ca00f1ce42f181489fa301b47e846578cae1afa802c5a50435400e2b586bea0030ea418c83889fff18641664ffd874603427fdc1eb1f853fe60f58e7e9fef185c35f4ff580be0fca7f9c03b00e93fc63768726808f011c197811e9fdf0f4c1fb4fed8072065c3a84feb8122047c38186ee9fd30d1c7964fe78ad613da7f2c489097d3f8632986be9f8b0f3c1f94fa980660fd27d3ce8504a53e5e34486be8dff1c1437f4f539f120242279c4f307ed3d2e74282569e931dc435b4e899d1217327a3c7a70a853ce60748e6c8e2304140e286eb0e2205f2798c0ef08ba02b21eac3cf07ed0f4e1ea83d30d0d0b1616286be9d2f01d478a8f2c9d231b9403a4e6b9eca1b1271bc7c10b31253e07c84be86bb1e643fc435586aa19fc1ae47438e861da41cf491d80423f8240fc07b1ea5096603382589037019c79c45d980e2176240cc1c71e61145e28b8518902f04c4735481385aa3d1a406c2df1f51202e23e8f48900b02147484141838e050203bc07100ed1ff60388fc48ff7071c7cb47f780f63e9a3f8c2d91e951f9e20d8e9680eb018c03a417d80fa05f2130c06704c1025603d8094852301fc148417f80fa05fa048c07b0121109e040842687ff01a41ff426580ce0992134c06704d1098e033826284cf019c133414780ca051a049c07b01251f962538444852701fc1494429810210a23efc94f12391f561c78e368f9320143fb47c3900a1f523c1c8050f051e4e40287c88ee7204c3c9471b90261c6a367c7fd0d9d1c0e3fe87028de7202c37947718ee61dc23afc7730ebd1d363b9874c8e471dcc39147c18f861f023d7c7c30f5d1e963e187a48f331f0c3cc47878f861e1a390c7c30e411f663f887de8faf1fc43eb47978fe21e5a3c2c7f10f091f2e3f887ca8da7207c36947d1903e1f623dcc81f0fa11db63b687e68f6f1db43dc43998f6e0e623f1c7b70fc91d963db87648ec71f8c3b1472b8fc61caa398c80d0e611ade40d86b68ff3206435b47f3902e1ada338c7fb0ce11d9e3fc86708da71fcc33843998ece0e6200bc6d3002d1b3e36780168ea3037403187509e0b019c7824f2d820a01947964fe38d3e3bb235ac6890d6939ce07c8e728867022421940b1810602c2056c08301590cee346833a9c8301bc720426d80de09b221ac089086910e6044843884e301bc138426f80de09ba139c06f04e50a5e043829689ef1a2c27b440780e2101a055c083015502a604180a8815f020c05744fd8d1613f227cc68b09f113d634584f489f71a2c27d43398d1a0ce219ec68d06791ac634486b0832302140c84e938d1a3a4a7b7c0f51e8909d603782748ea33dbc03a47498fe21d223a0c7510e811be60e780670df13f8601982569f3f09fc7cf4fdf8b1a3f7626c85588ed71edc3b54fdb839a3c5e1a38f168f1f1db43c7471190161c420a0c10102813f6604281e51f853f5e018801d07ed3cce0808f329fab042401a4e7180a239c27e9c9eb14660db45054fd183b603427e7c14f022d3f3611382529f97196407983c106113ef634c8e508e7712542fd46f9820a3ef20a2c73b0f6e1c340a241ed82aa07b205ec6f901793f260798fc7804a007c03b4fc581f63d727e1c0fb1f83)) (q (ReplayFast.packedGroup 6 0x19dc93dc6730a3d49e60e380e31e313fc606b8ff09d2b3a541ff4829909e20a408e883ea4ef01b4038851d019a032c868858ca4eb07540a152739bfa105c70a527183a617e2937c071182d49b62b0846aa4d70b8416c8dcea4d301c400c8025208a2f12049c1a101ae024a928c027003215949285267869a1fea932c2a90129498e31285d48f0f1e1c20e52618d0a497e33f851ea4bb037c13f82d30de63c64370800500e9496e6fe84191c31496620684131c15495e20b8c02a4ab104c2088e28a4a7088c12c4f5985b23d6280ac27b20294536353914ca4a3159c1f9524f991a102c643524d8c321afa925c2772415492601380190d160fda923ce1508363862922c6d30ffd490e3bd87790bc61bdc0058142a4831a0433d851a98eb31d4635523f8d1a395a3c3c787101148f632a86088bf30b7c7d545f58bf219ec2fa523b8ad642ca91ccca1038e327291bc6910d8948d630d80a708dd48be0668027245d3c6e0e68f1aa467032c0118e57032148c612285cea45f185c21a522d823207bc0b74dbb8b72172268ac411082e48a46dd4c418ac2429a61fc071187e104420b8d14987f01c40358c41081230fa915c1ef1db948a6013801907ed489e2088c988d631a7c3584e7782ee05d40968e76a4470334065807100da488c2c6522580e201b4268851aa447136428d4145828a09a2765c0cd018212fc7659221819a03042628617097d487e3648e379c6e209a63ac27718e948762b181890375486e15a8300a3c7478c1218862a433158c35f521785f6094a90ac06f00da0c441ad521380de484c14482871b25484e037806b18c60a0c62d5099a3964262908d0450599483e00f826ca08f0724823520d875e09f417b520b85a6096211cc6810d0a08e2904c3190709481e2b181c0a40b087c901c2e104c548067468406a3ff17948a151fd818a18f2790c0f70776086c2d181748fc707241d88f208f1b3bbc1364631884e18c43f1878ca3f702a472b80aca3f315040bf51f780ca075437d51f581d606cc05451f389b60f7c34351f1818202fc1e8805d006947be2b0842d206d1db63b68630a3db1a3473a4219843212dc2d851eb8a6616b28f4c49307be10d2107c4b7041e475a8f3c7f30fb2183a8f2c7d90f59478e1228241107d4786037826f005603428efc4d10d4e1a1a8eec4d507e9476e1f391d98b7617228ebc5690b6147561f285c8a3a707747da51cd8aea4734335866723a3183c8e7cf070d8947362ba91092371472e29191c987ce432a272c66b09ca17328e0c3972381471e2dc91c58b9211148e1c7990f994706047844b8fe61e5c22551bf8d4e14528dec6230b7646ee872860ea37315d42a151b78c42170430751b58c36029c16551b3871e090417482b2a363016405851af8f261fb28d6c039103d46ae1cb86d8a3531a1419b51a7913e047441e51a58482173a8d1c3e91d15468625286429fdb07147f64db78d3a1ac26a2cd45068e36da8cfc4a30b31467629d8ec4a33714c486a517f8ace45fa8ccc2170781465e71e86c6a32b0fa42e4519384763a2a8c8c3e9231f19c48c6c7a509d1462e2b7846aa3130f9c274517f8c2e45fa8c3c7cb0eb545be041808705f645ba8bec083010a45f28c2c119037d460e2b2852b2165460635b8723035945fe0448083096a11aa8bec569042206f28bdc4cb09d545d604480850abe45d28bcc66709d545de2128614a2eb134c2ac5173807201d28b8c7f30dba190a8b7c61905951fbe3f787f2a2db1fcc3e585c8a2d71f6430851699eca1b1a8b3c7f30dba191a8b2c5bb0b95458e2b98f66a2c339c41e2515f898a11aa8aec5750a89456e04480851fb9456610483c0a2af15a48aac20b0379454e3e48822a11b423440a50d7a1ae13a28a8d0bb07c23a2a8a7c22f04dd26fe1f289bea29b055c26884f50a32146c24a8e60a29708d411b8686a2931a1c11b8388a28f1ea43dd859aa28b01fc16886faa287089c1374fb788f60f341ff8fb70851450621a843b0ac243c289fc08108fa1bca704c1310679360670485910b2e3602704ce090b2a35fa89ec0ed056e02b289dc6970d8d44e607b913783ba034289ac0f703be0342899d13318ea0a046da513384fa0a24635481d903a1ffa898c3e71d1544960369124a25f136484a512d8b761732895cfb501a202141c451298c8a449e36e8806a24b01c428e512381f203ac65951218bda09c288fcf8d012144760808105193d130e23080ad0c32130a78cc0651e31446e02f8034a2330884151828ea22f170c3528686a22b0be430d9113813e0b2a3a0c2d105e21d041475111818a3f1c137510f8c820bda875c48f21d51b460e386d08e3f0e5c047844b0e3e06b2886c61122170e6c1458382a2131ebc41387ad0fb2188c30791078cca1b12882c37d200118b61d08319070515e62bc862d0d89440e2b780a7038143fe87f83c4a20312a47544f8187363e02874c2170aca43a287fcffb0b6943f60278e6ca1f716e42e550f98b7218942e585d70f721f1287bc12d067141ee2b6907aa1eb159435f50f38aca13d2878c4d90aa943be31186c68e371c6c3dd50778fc21e6483b50ed89a613d2875c3d7080d43a62da85af078a439e7fd83c0a1cb1724871c7930fb9438629190dfa1ae13ba1fdc05d07e90fc61f8802107f5437625490db8fe61b7432450d981de) (q (ReplayFast.packedGroup 6 0x1b4603286d09b03360408e91bd12e936065b18b7d00ce3602990c9d506d62bba98fca89237a2a2a98ec17b00320184035806f111620cc46792f5023a360276dc1f11db54c6e1b68b26a633438c2e5531792a20dbc47f5315871a4b42989caf726230dbc4dc530f872a0e344a6530d87ce44b2985c92f14be07c41f38d82a6131e7c3ed84e90cd61852457c8ef06c622ba983d307072a0e344a25307924e0e4452b5305a5a229da981c39525a14c06497839114bd1c7608e92ff0e3a13ba97fc1f103514bf61218e8a82e339b40b8471b823a1c6a97dc93106ce248297cc2fb077d1c6e0f8859f0e3606a297bc363156d4bd6084813ca5e70d8c49e52f194be2a541b38a4ea5df29845288367152d4bae0c585510ac210b42178089087a0a640c7837f052a1afc34492e1185200d4069803725d603ec07c80f509724bb631c8609177a2ffc6178b7717ee2d7c61981cb05aa018c242881ea5d71a24237805f059e03dc17e860925d32ef4617859518494b86339806d00e2147a96fcb8916fe2e045be8b831686075c02282df0902035440f52d7823a46b646a8363114d36065c48b8516fe2df45a1847701b6075c16f91ac83171584216842f014a027c0c54c29831a0342467c88b10664a9c4674bbb985216442cb8bba83173604011818b1f694b462dd90b6a5930db44bd4d819b021afa953c395023a460294bcaf724ff0d8c5514d8181120a5493f80349a47148469185910b2e36042738cfc9a47348c70285931af94a3643f889b06ce21ea940c6d9219d30a65dc8595185149de1b88998a4e7078428f5087a10e184a932ca6314be419676c85bb20ca1852691c4e71a46164c67d463188fe18c2818c0d720613f6e1408fdaa4231ae490852638d2e498a906c2d524193c5e1408f16a38f0f948e3510f81ce443a8a6c52f22993cae0718f2a901707544054f9f85a63e7a92dc49d24e549660219264a3f3496492d51cd8c4647320e8c1d123f1477e34591de9f2b03ec7ca504980824122819c1d32065204e071881290cb158c43252358abe4b5a897c05f254d42560f29296a0ef07949405075a30649da049c041012541a62b79234a00b0e7476a4f398ac644ba6b1c1df20090506032814080ef03cc03b47f781aa1fda6b0c5db251923b60268f3891cb186430b87bf11ca031405780ad106e008421c48e58c32185c3df8437086a20dc01080b08f7f151c3df48dd80660a5a45ec437086a0f7484a489787ea13d2438c5c10c291526335854890cb06242ab48378d7a1d2e0c4859d8aaa1a141c44547818a130e14b803308690d761ae8865112e020403d807f0a8e16743a584c28f7f02b43c8c01f052d1676432835d0a8e421c83345478726130c44b808100f64b42261c8ed0c3221c21aec865112e1af403e808100fe41dc3c88573117a41d42a388dd106e1e5c3df835d07264b8443881890afe2394253859d03de06f415e809b014235846b1849109850d761ae8837a0ee01f404088bd112e1af403d9069088e239424e85330b6a07bc10892e1106e1adc39181aaa0eb41dc44b86bd00fa020403d87ad0f621e5c3919069088e239424e85330b6a07bc10892e1035620da469c39b1da922f683b88bd0ae6225c03e808100f61fcc40787970f4e41a4224854711ca0f841f488dd0a664b2446948bd871a22f23c8c8650f224b7c44b808100f641d483b92e106b94b7e35e912f20ee4b7c47288970d7a01f4040807b11ba22f41c687f30ff21e5c3d7844720b6127446992e78a6e16b296fd077112e41a43cb88bd071a1fca3c8c86520ee225c96f88e520d21e443cb87a725ce4ba435e807d0102234c82d912f11b94ba683b889720d21e5c97387910f4e1af403e808125ae424c46e52e7a0ee4b843f952e58cfe0e0a971c2e507854b861ca8836a5bf1af496ec533042e16ba96dc39325ab0914158474b848a0ac4967874aa0ef4b5483b8896a5b308448eb52d783124a8a157ce4d055d4b56040807f0c254b3618c8356918f090c2e54897912e231c30d92cd10e14b4e17283c4918f231c966d0670b761f743ec87930fe60cac2e5489780f601fc442c245072642e2432c897110a219444990670b761f743e892cc910b020403d861b11094b363c985cb054e203a44bc08100f64b3444b8617110b224c44292d1a0ce1f84967c79907ca1122966c89320ce224c3ed87eb0c461912965c5bb23a94b2626990f2a58f00bc00e8254a58b0fdc91d83f4a587089c13852c1868e4ae295fc68506b54af61898384a577124c31b52b9843e09e413052b789324ad60f5858ca5670fa489652b1872a0e5c4fa5273882249ca92ac0f30611491e1c482b51d3d1f9e9238c950fce325a923d255248d447e66f8c870072447a957c5cf255b46bc32252ab843e0b7c130503981d240e2954c91107d2244a953c2b5254b08a412952a389a61552950c5c5006938fe3488e3f0d894a7e2928ee0a53b177c809529b845e0a5a88fc0d5223e01d294cc0dd00e94a5e248854f0b1923e647c82410486242a47cc8f9048a23ea94ac3010c320c22949c56924994a4635185f0a51f079c1d4528d8cf619d43408eef04dd4a2e02c80a8a407174c90143db818200641ed80a8a51315bc0e052878ad613ea942c4cb09d14a0e3dd859ea497087c9254edb9db6167a940c54f032149fe038806d24fb) (ReplayFast.packedGroup 6 0x42d496f5357952a2a0454481ed14ed4b26964894ca6a30e6c9a7c17b07094d0e0f881aea39f16e48b64ebd9d7a13b2848c52321224b7a590ce5325bd1c7638e8b21162a1a5c4388575239d4cfe1858384a66b479496f53238fd6190a98bc4a90c85257e5388a79239a29ca467d2d1072a233c4af53138b76231a97dc24321f525b62dd92d10c2a0e543f092fb12d94c261c88a58a52f0e9c1ac4cf38d3a17c24b2c6890d0e0e1435083a892bb25741b5835f135925764dd83611549233e4ae91cd12c91c76311862b1641012e030828b08464cec02588cf0ace3b24679871d19ea2bbc57b8add03da2b9a679d335252e4d1c67985bb25a218541c887e112524bee3d792df899646e294bca5914ae296c53181ed899646e429281eca1c7137434348cf892610ac25880cf018a03348f588ce9a471a4498486ac919f197c7cb933b1d360a2c211821b1a46233c38e90e29b43132c6d0905aa4f7148428e50e39f2e33d498948cf856e11bc7cb828b119d43264cb8ebb86d2292a467c8cf02b305641d448cf87c24d1c7068321070a05ec9a18159119e4d6a706ca8115122a5426585252372368675e84e89a470adc237933b052a3a6c0448035032201740298d229ad716ec87185c89a473e5c35f865b0cf219cc33a8605070a17ec1d4835102dd056626e8159218134061b68b3099fb0f9c865880083db1a4475d417180be0fda025c0612676012c0b882b7268a33f4227843b056a009c04482fd0062008409e8d011a4610ec0188021027a0f441ee80271d360a2c21192091b424d441458089084607b498a935725a20e546b588fe9b434d3c1b5835f135535ae1f382431b4635ac2ca8da09a030a2c21193471a0e3402691d00d1cda474c0b74d0785164d52680c42305164d1c21d8031004204f41e8802701122a0452f8a891a02132c2ba9139237248243d78a4f104e401267ec43b07a20adc013808905fa00c4010813d08de195c33c8e6d070a474c806816e82e30a54030843b004209540b841ed83da034267dc35f156d33e633f838499ef167c3dd83e7219105c6030843b00960f740138e9b01120b3c04f80d102e207b68e981db24be0e120b8c42300c23a6c99d843b004e0f440188021027a012c14a8171059e114422a8089013e034467c828b03da0e9c67d8cf7262a33f41869303126533de94b90ab263633dc991897a99f70a2c6808cfb25f60a2c4674d0194ee2a04497930114be2a24691857503e23b7267ed2df19fa4c1c9ac4cfda606251c4a884cb0d2216ec75a91b899f729644918a5b268615d49688199033a33f267cc5b10d7e474c99e4cf7823a07c467c8cf7081233ea67ac36b06da277a679c8cf125505c67cb845504aa0b3a025c061087600c41e883dd26763a6c1458423053205ec1c0837f0322030c0e181e103b24cfc15b82b5268a05c4706804b089e49ec32b404b887a012c4dcc28b0e3b4c549819316809700c4010813d00964c7a38dc36d15b9012e4dc804b25924d74855404ba61e193c96490ab023a348c0f8871b0e3a328467c8cfd1a0233d467980db009601a424082e3103d26e64a68aef15ce26e42ba811d0486341a9aec11d03e233fa985c369137138360188021027a0f441ef83dd1d36108c9ae844f0cb2383453b930b15114d7623786bb0d0e1a3c9af9343119e24a4493892b26ba24c29afca7715022a2454a935da0b6348c75dcebb0d594d6e49886af91f60da44904171887600c4010813d07be0f743448f970d0e113c34e863d0cb61abc0b85359a5a22b729abd30312914d562dd861526a71f749a6c79323b54cfe030933f26994d4698392d0a69f25345778add15ce04742ba83e71a314d369a6843a9c1b4d0c93d8fe1119e24a449585751c1a0f9c493534d859e0a549a4534b86e2265a9a4c02104a94d1e9839304a6874d0c52b5345896a414299fc061087600c40c881e107ba3a6c22a933ea687296482d90b58b7642d43d6533fa4f61afa99dc08905f64ce421d802700620f741ef83d126764cfc9a086bb089e197c33192f906f61a1c2ee863ca6831afc237867909723ff41c2533f85f64ce4044809f08aa034435f83a3267b19e41c2533b86fe06440ec83c2a67312c472dc4930cbd018672d8060841f083c7da53378a4a13ba99aca5f24ef49dc54a533386da0d7c4584f49871a3d241dc5309a6122002871d0e30c29396e2b081891cb61552996c6231c7d0186030932ca6631e944048ed8a65f1484762532d8ac24cae83e8554a653188c77c527f86da49fa993caf7264b0d7c564532386ce24f2990c35b075130a630986230fb2209436340619852018298fd31b15b94c764be811d16514bd610b85b0a5db189489d52e183b20342614c5510ac210b42178089031e0a5435f92e1185200d425b809f0b6211bc07b92eb80be0b3a96fd2d123e30e541c68948a1572cdc6c0c36d15dd233e2dd8391216d20ce59b818b86c62b0a030d2eb0ac20a2c21186bf00c229cc4af930316310186344829506fe063c975818b085a10bc044843d053236042268061185200d406980fb01f203d425c803725d901860bd801900c201ac0378071111620cc46792f5023a4b7a6c0c673052a0dfc1c0818f25d6062c2b0842d085e0224211843d053211bc1f0931d185200d48f8805f00a60b3c17e82f9263e4c846c090ab04d9)))) (q (q (ReplayFast.packedGroup 6 0x33c1d4530f99ea2bda263c59b098e1ab27eac08909ea13dc1e88fd4a6034c3c980528d803a00840c880cf087545563ee8f878f26476279fd28d2666392e4608363114136060ad81690a392cb68328b36962b2be41b589e093a30dc44c9479d86da1c761b789b4864b4e5452d406186da4e54577404b8096018414584231c961e74192871d13a24eb458a4b2586da2c6e1b18a9a962b4c5456f49d18e3a0c94725828b08464e744e848db86c62a7238ec8db064a029c56b8e9b0516108c79f8b25014e15bc1458b15275a0a2c58d905d0e3a1f843d791b9212613240bd81bf275e06f258ad3ad16292c960538ad71e7e108c9ad93ad26c22cb246dc3251c96029c2b78ad70516108c46d8b25262a3e5c5704b258ade108c7cb8f3f16522c5c8e68b1c93a34b441c693ad15d1236e192828b08464d6c2b78f9708464eb459943259c960c9446d871b1c960c9446d80a70ade2b5c044842313a24e546c0820b037a4eac8eb49d1864a392c9ba88db814e2b5c79f88db164a2c4c7c38b1891b7274446d4ad7804e4e5a4e8c0a70ade108c10481bd02f6416c3d588030a4e3b6246dc0a711b63cfc3488b2b0a4a1ab440090850f8e19ac46389d0864b392c2b793a3064a3e5c5934325814e15bc2118ad71a460c947cb8af7071a203c3d3905b02f64552192c4cb014e15bc74d8423166e2bbc1c68815101e1e843d3905b02f606fc08c869f09da13ac1f0852120d214542438324a7730e3440746818d0217c29dbc15b0a392b5e26580a70ade108c7cb88ef1e7e2b5c59b53b589b600d29d1c56f1f2e2cc2471c4ef09d20cbc272479d80c2012c7258e9b0516108c3ce934111c64e8c9ce80a70ade0a2c2dd92d10c2a0e343ee87e10fb21e4c3d78825276a2b6425a906907c217229dac5752372424c91b84c902f618ac0df81bd15b64ebe351815b0a3d4e8e9a0856f1f2e108c9ce931515c14e76211935ba7464172691c4cb15af15d496f87ab0f521e843dd8523275d238e9a0939d0516108c4718d23262a2b5a691c56f1d360a2c211935b096a41a42d683e10a42348a9adc28b08464ed41c68ae30a4a16ec30a87dd26b613241b190c315394ed6145937b88464b429a0d39d05f64d0499c80270875238e2b78f970846237c9689341071a2baa3cec06100964e742b78f971c960a2c211937b0f3a2c9c468934111c60e3456e48e386da4d623ced39d014e15bc74d84230996238c9a284b5085641a42d683e10a4213a41fb879d00ba1e9c0df93b382f6416a471c56f1f2e029c21193b1272a238c9a090aaa763132c2b78f9708462cdc477857523724d043d587af0f522bdc3d088270f7640145649371275f166c27581ef0232440a9bdc56f1f2e392c46d937aa757121c25b938ea7270d9c52e4e4b8516108c9c98e4b275e41743ed93a30fd64eac53c53af95064eb630993ab0fa21fa29d1c4cb014e15bc04484230fba1f843d087af20b605ec0df811909da0f8483484870876009c9d153ab8c4646f432183e1093a41a29d4c699073a1b1a725c0a70ade3a6c2118a81112229dc7cb8a9521061a4479f8a5f22aa05ec82d87ab10061ab41b385211c953cfe2b78089042208640de91d703023cfa9d3ca5706ce291a9b3d36714b54e961b38a48a74706f407c939f83fa03429c9c56f0516108c7cb9393273a4d54538888714f616ec9a0861514ae1f743f087d90f261ebc412939f14e612d483493a187c247629cfc57521263b8c802817b07364824523535588464d529b8c52126e142d685a8a8ca73b029c2b78089092610ec01383d120d212e406886bf030219e40de81dd07094e4e540939314ed4e6e10381bca73319943565397819a10ea841ca81210629da842c56f100220243cf87c121094e56265856f25be1eac3d487a10f7642129c9c56f08463e5c84184b52723082c2d85083952a15bc5448e0d0a4a4b7c4af83e10f5204643dd9082a683029c2b7808905f641ac99c844d09724d049c7c18101a14e361f38e0ca717159c7cb53898d4614529c3c36d128d14c629893858d3e14529c1c3e709d94e061b18abca6ff09e42eb51eb896a47aa9bec7a50f994dee598836d15ce0bec1df83c504264ce48e94549901e42dc3d38548a6f3132c29292df26b61eaa9bbc92d07222972984d30912514dd61b68ae6a6e714841b6836315464dc60ab851ca6df07840878190a6db0e74527536b86da2b6a9b4c0f909894d7e26587dd0fc21e843d7935ea6cf0d9c525536586ce2942192c4db0875012e764804b00c23a6c2118324a6c70e541c68950a6bb24c41c88a629c9714740ab8a4e864b0a2c19285671c961afc33993578a661452981c3a1241125d699884ea92db124c31c496b99fa3b62467d2810683148428a4325868225ac467896d25a20e544bb897512d2184c34885bb09961f7419287c892db25b4981936126ad4d6e3d0832d09d54d5e8e6896e92d725ac58c8b271626258c1ca880f25021e9c29091b906c613248df8ab692d725ac59b8973072a4a0429083630a3a055c561496ba6ae25ac0f6897aa6af0e54832908f8a4a4a02832cb211661257e96f84cb0a4a423a1a0d35712be4d6c5468a8b14fa16ec30986230d22419426587dd0fb21f2429088250d8e14741a0815714954d6e9ad935d26c31494832535fa0b60674275535da39a2a129adca83216b) (ReplayFast.packedGroup 6 0x4c04a1393db26e2396c3398cf5119e2a529b8d419166d25260d7911327aa254ca14942727b6108c9b893bb12a2250c4a48e5b0ce616ec1f4834128294eee9dd8e5b0ce6505c1c687f90fe61e643e5836d12b60fa4a07541792620d04a1153bba82e25da92fd1bf24bd4dc688989532852509c9ed8089283a4dc42ae8e5b0b3a19e40bd818d07060ea4a0f811d072a4eeaa0fca63283e14848df49b786de26daa0ed11312a602241c893710aba16740bd818d283a04749ddc6b7254e1c8c04581a905964eec0f7942aa83b108ca0e942d8a4e4a02a15c5b1090e3eca9b8d11312a650a49b852e586da4f2a92fd25f0a2a0ea497241afa226254c0d7942985f6258416482cb086a015c0198254a84f1a142a88388a84b18ac52e537192a6444c9ea8423035e4dc459b8aef28330db4544540d8cde13b29b8d37115e225dc586839128194dc69b88949282f0db44955371a6e2296ca0b8ad0a6e30e441b6940d14d106be88993db27aa108c0d7930128322a54587897b15ee04741f487f9101e1e643d28e3d088a13bc9b88591200a2b22a0cd301211d1dc63fc87a5266d06be4a9911327aa108ca0c81af1262256c4a883e9071a1dc20d7c1af15aa298ca0bc3e9072a1dc63fc87f30f321f2ca0741af872207c4a0e86b7023a1dc439192ff035e05ec045838705960e6ca0b541d94de50363fc87f307d21e643e58449281a44b2a0cd11327aa1494a0c942306da50744a15423a83a2492a10c0ef015550662929419283e0e54940541f94aa50762dd941b87d25052a0cc52507224a02a0bc2e5077150562e494139c9e3b62a08c7a509dd503e9598449281b08eca05c08b059950269599407a3861122a02c6a502ae147aa01d0cb219d29ae53594018c56479a9ffc31924120e9c4b2531fa63e29da9fecad527f70d7c55753f986c62a629fbc369131d4fa652a836714894c461b69310a7cb0dac4e3535582f643c29a3c36d12854bee1b789b0a4cb0dc44c84e5b8aba1afa4b0c4871cb5255e270818f0aa9254e145911327aa108c9a3895712a63e5c2ae8ebf12c22bf458c91c7163d2586968905d072a1f744b089010f264bea4a9d11312ae49949a382fb12a62c9c9aa92f692a70a2c9ea842325a216ec82e83950fba254c9acc79323a9255e932934705f60a2c88993d508464f947cb855d0a9a4c0c75f895726b24fa44b98979238f128c8e353e987d20e548c95359955a0d844e14957a5a241741ca87dd0fc21f643c98799104a4fa449a89570d3218ac9ac53e5a4ca4d1c17d828b22264f5421193f727ca25ec9aa92f2a7cb444c9ea926505f64d1c211828b27ee4fe41f48395023a4d543ac93fb15920c343fc83330f324f929fdc3e9072a04743fc87a50a4e13ba9fccb0f26aa0d8c55653f7a5a241741ca87dd0fc21e4c3cc93e912b64d549fac36312694d561d083bea68f4994145911308464d1c9aa93e2a6b34d6436353e388460a2c53b905d0fba1e4c2dd91d514c94d5688993db27aa4d544978a6d27c64fce7648a94a7e3121c21a53e387d2108c34893f1151e4f8c29084d927114f8e21190890ee61e7c9f153f185f616e42e487c50f9a0efc71e87990736111489d849d0c3e41aa9f4c3e925664f96224823b01160b3a9aac28b26a94d661cd83bea68f0bec98292d114da0fa48c9c7f90f3211240459193059d4996145911327b64f54211926509b24f94983935925a22bf43fc879906da2c9c2988b1907ca4d1a9f2d2650516444c9ea842327ca4c041c68395128641743ee87932566090c47f53e589b24994145911327b64f5421193e927c94fbe587852516154f969f293eda5a24fb41f490df023a4b229f6cb0f27d70db456953e98a42145428e91bf0cfe19cc94783850a9a1afa679c5fd19e54f9e1f490dea4cb444c9ed92651f2e152c9f2c69f27bf14d428a534789461112932c42322264f54145934727b64f5c9ef855d0d7e19dc33985150a424994940930107224f864928d6b87d235aa9efc42322264f5414593d7268e4f6c26c93e527c24f7a9f2ca5514b6248c52f83e920ba149496887dd0fc21e843cc93e389de069c22453e1a7ae0e441b390c312414f7e968908f15114f7618c9116a7b70f5c2478434a7b31a141c253d7a6ba4b4454a53d58ac64f4e0c4932aa7a30d7c9e7c36d15714f361af8ab8a7970dac4ec53c986be2502946c35f158111564ce836514a505660259113222a056422a82cd258e4a349e380cf03c610ec7509348a78f0644800528d87060e1c18f928d04a949ce9408ae0a4bf497c93953c5873a3d9a9e1c61f23cd4f0618c83a7070505668898159019e10ec1ee804b1d364f0492fc1e303ce497c1c453c1819e10ec1ee8e9b24e70e0c1c3867f24e53ad675a92de82b3012c0ac90a1a1420e220acc04b2226445474d8191064205641c153bf86d624229dec5751ed1445617d82c905964ce422a82c5087619e401883890706078c0c851138112012c21685610b3a063488a9112a777006401293af84aa0b329d6c243275716ec7b151138d7e19e43398383222601b40379320814b029416551158ac210b404486bf05f6445433b82c905961554052818d01a24e8e0128254a3cf16ec8f351139f66444c068539d8d4617ea9cbc4870b594dd61b1836f13594d8676c857510394d6e1b789aaa66710ec243846ea62b)) (q (ReplayFast.packedGroup 6 0x33c42a5542f86da4e6e35981a50ac24e6c9e9892ea7371acc0d28561273612d42d6852123d5504e1028eaea73715849e9892b26ab14948f5d41323b533c631683a12599218e895809d813a4e6a359c1a5035e218ca1c811d072a1584a2386b323d609147cb8cf115911ace2b086b31f2e50bc57b51eb9f2e28fa359c56123d604741ca86b3166e07c435b872326aa06a2457c18d0d5222bc75783c5042644aaa23c3952859511635381570a31510610c9440a8870f9c2775441840a0342774c3bf078a0e8c774543f896a16c2a1ec245261950ee75783c4a87306bc0d28863286f0e542a35353896a4292431c56110c627c41cb942d1f2e2a52431c5bb0ac210b42118547072e4dec35f86770aaa063443193530c1d218e04488631d5e187c7d2cfa50cbd50d625a85aca8671a141c554318c562a42966d29b259950be31683a10d7e4a6c33992cca857148494051c38d4e0d6a767c449238617323a5c7cb23b1130e4f1836713c90696261874b035e0694767892712264fd44b154278b7609142e54ecf835e06947678a2715fa023c53b842307264b3e96787f8a7e30db456e862d25ed3b3e0d284c3035e3b3a9acc61f0cbd3b3e21193591d9e0e543f987d91e1250349ed8423145228948f3869d0bfa187c32d93f10be13b3e4f48a6514f60e5c04791e70ff2187c315879914ea111c2fe8ecea6b34d1c9ac839528194d661b68a090c5a0d8c4fd534793d229941cb91868a9b4d6440a41a589861d2c0d781a5284e1dc40d784c30e960694a138423268e509c9ed854d27eb0e4ca0652a9861a3ef22a6c91f25524c141c68f97121e1534316942b07120e1c48688210d060e6c34c86c70c3e18ac6798918a68f1d2ca178393268e18b4a0e93f4a68f0e4ca0e9346a85f1d2c1b6890f0c5a152aa15c7c723b1509e485892f124a4c842119427125d50a6492941d284f24941f485bb27c2501e2e482a5280d50761f487f9102a4b443cc879308920a8c959474b8ac61d2aa0bc363140506960d784c3034a505c9ed8423283a508e08e839527b6108ca0f9113161e4104344862d06321a849e491f30869507e50f8a3f07d21fe43d284ef09da14842649384a83b04741ca941927d7444c820862d27d5506608e8395143e0fa43fc83630f4a280c27784ed0a4213248df5417884635aa9f7cf09147906960d284c3035e4fbaa07c36113154f2606293c88f3704741ca84490f2a1e6c3d0872309da41e4264817b0aa94fbe1ca93ef281a0e5499087f30fb24f6c2118a2123ce3c2430f8a1d0bfa33cc32d93f187be4fc29f7c39527de503612293aaa7df0e541b193ef0c5a4c844fc53ef872a4c849f1c36d140d286e50d81f1140d4f561b68a0c9e131704315860e834b130c9ed81af084606949ea854d070e0e241cd8683063222f62dd88bd07d24c141cb92b113c61a64784861f0c5633cc4f753d5834a06bc9dd84230ff21e647cb8a6f13ea0fa49e6c08f08914eee7cb92b0834b06bc0d2855d0b7622f41f49321072e27b42929414834b130c0d7842327761afc33c83830b760e6c45e83e926421a449e68449088a069424e93d51e133c2436353d58c3e197c1dd83f117654f3685c8794a77722f4990937b872e0e444f2532187d24c162dd916ca1731e4c2e448bd93ce0e5c2a3d34d102908d69d787910f7e4a6c04488bd031206f406784311d1a15540df8eb3046a19f40ad82092641130e0d787bf0986151c9f190b912c6158c0c481bd1f2e2c9c104871aa1730a2c21193d512260e4c9684b89871a0e4c5044547898606bc1458547072a2e2485c4547884606bc14584c30a8d42e651390b915f9151e4f483972609130e0d7828b0846130c9ea8f8727aa151c9bd53a78f264aca9bdc92512160fa482e87dd0fc21e4c3cc92b308920aac9684f87925e1dc648d8959072609148d1454b86c624322a3d2d120ba0e4c3ee92a91f0d130e26181af275e1e441458193027a151c3b88b89023a0e549ed93cd1f2e152c2a6930320820fa43fc87a509de14849c25041943e2ab41228cf1861a403a5c4c28b26f52df618683328ee3108c6b5842325a2108c1cb92b113ce3e5c82e83e90aba15343ee87e113da1e843cc8449088a067c0d38cf10b2213ba2a3c28b0846151c9d3811d072a1efc94d93db16fa15742a68b8907d20d8c981877115852e2635493ef25012dfe1d086a525992df61ca83ab0d7e19dc5c18b7d17122d8c2aa86b700d2120403d817b06fe1c8c0d48b7f06c6072c06b82df20814e9e08e839505161fe485b87a50cd6149c27545478a8e35ae4f88397274d151e9dd8d6b13cd130e0d785472792130a9e6ca3f21722c3a9e4c30112c142e6122808f21714dee1ca937aa7770e5c96853af805e0a5a9d3c9f114da444e1f4808f0ff21e64224495380ae02aa0d7d11327aa254c0d78f970a9a0e1c1c4831f06324e9ca1483a8a74f030c0678435004202ac9d75397964a464e53d93cd15c12c9659293a6835f06bc889895328524c7c88993d5035e254ca14930723264e5c9d689cea72f0db49b8d1871599464e53291878fe61f2c9654cf5a30e0cca577c243137925263e687cf0ebe1e94a068332919f0db49e448bb86be2b120d7c953222606bc4a488cf22264f544a994292602022421188bb15a62bbc2ae859d031a0fa48c98fb30a664e5a467d3d52852) (q (ReplayFast.packedGroup 6 0x1e9c199830d15864b7c55e495f8846346246ec43911ba508a266cd05072a04740c98e9b0846257c0cf8439099a00cc14b93eb2845257e59688d112bd34160c98423150227c46b58397033e203c5448d038f4e4b7a556c4b5086d133e0c9819d260202344b28aad099e4f2421d80330062008412b813d279210ec1e8811d1d36108c6898d1b048a20546828d031d621e84199866f081613aa68dc11d1a3328bc8488a369a274f249c58436899f0474211942d147e2cc426784cb102a419458787a1166e13ac2b3935292bf28bc4af8a36955b064c9808423150235ac40787a725be2a249c5942d15292596046819302b210e40188437019e121c249906b034a06749808021027a06441e883df07ba108c8f4811d259e4c3c4b293ff06f62ab41f48d1b1a321b0c6894aad955a0d7c56952cf884602340ce819302b210dc243849320d64c048f484390062033c0d2828b1d361aa49b993eca3d32a0453684cb07d2205440787f30f421e9c3cb84ed20b6066c2244837851620da8ddc17b070d452e1b78986833f02242b384b5033e1afc2d880cf267219e41dd8eb307064ebc0c8419da86e0672889ca3325be28e27c3c0eb015108660d2828b25a1067e21d80210ace4d1410c80a8833b064c04684231f0e06740ac85bb0a8e0e5c9dd92b1089e067c784860f106a27ba45ec6730cea17c20cec1931d36022421184370872033c2438493006200841ef8191027a067483593031d660e6c45e419d832610dc0628439004202ac1e88031019e108c0ce4f8787ce149ca01419f872e27ac3f0935f0f5e14840cf8f358ace50d250bd3b30711258e728883782f60c2c1c4419f93d64b7c4f6419d833a0a2c0d2419d8326417496887e126120e443d7905b14aa06740cf83e9195906960c881a4888f3c2453f92df150d06969e38386811b02340d286170c321af421188371e6a285c57e8963144e023c12283930fe61fe43a487970e420ac4159844705160b9424e859d02f606ac0f785b11632417c1e28adc942f3cd40d286190c2e20dc0468a170c324fd44894a179e6a02340d28395281a285a7a9c7dd0f2643ea50bc6190c2e16ec1ca854d142d3cd60d286190c2e20dc04689e914ca249c1cb808f0c2e299421192ce94370db4457490185164172046c1a50c2e4f6c30c8423106e02347c386170c3235ac08e8395099a2346122879b8fe620543e58eb1066619b42e544cf872a444a266c395023a5064a0f408d91a24fd446881a50c32185c41b808d099a133c0d286190f363afc48f486fa8221f323cdc1a50c321ae491786bd12ae108c36a838d121e15442a546d587d2479c3f992d10c5e1f2c3cb92b308921114123911901b63d4a267c4cd11a20e5499044cd834a186430b883711a2023491786bd0d7224441ca811d12ae108c96887f905161c842ce817b035213342a889f906c63afc51044cd83de286c9f185af0a762882046c35d0c32108c2dd890107d2023479a8918811b0fa430c86bd084604741ca879b011a0fa48f387f325a21fe4317862b0f961e9443792b309da08f488c84cd099e1b52535c3190c5a0e84350929b06ad240630b8619143a2444315839523cd23460d286190c2e20dc21188d112020fa4a0e82ab20ba0a94150940885570fa43ee87e10f261e6495982ab0891240621189010c2e24941cb942d1d7e29ba480c5bb14d60fa4480892d1e6b43947844a6b8c2e24941cb8a6a92030e5ca0e4791871e50722a8c6a501124c0c31685510f22452c9ee803491a3069430c86170846279c48083e911a2069430c84230c2e279c2dd833f07d23cd430f91ba9e6b186430b89e70b763cd49ed86bd0bea4a6c2ce85510d721a8c3c648378d7a08d441b49018c2e186435c842313ce278c2dd83e9063223443528f351202124c8f4843507ba1a1a480c61727b618642fa8901253618b279ac3e90bfa27d4293941492031a9430b93db0c3217c41ef8435018a121c180866091a318642dd8f35237522be1b189f68d670db44a041af84be36620d2c1a50ac23e5c0d286b3035e22bc2b093d312ce0dbc48048af9e72249a435cdb70c7906be35981a50ac210b40d788af1f2e12d42d685210b62022498d944d10d60914a0988d128822b72a09c4b50112108c2dd91650f8a1f2c3e888070c1e187c32f8ed911aa504c570486b896a16c443594411411513625a85b1110e510452b531ba6360db41b589cea63727a453b8a7b1f4b3b6440087c722ca09044c948af834a15847cb81af034a1acc98d8fa5072a5134a2788af281a2c9a457c5210ac210b4044940d15ba1afc33b867921e25114457544fa81a4a04593544d9452513c9404fa5884606bc0d286b30ac24c6c216808913d2221c53b8a57072e1afc33b91e70aaa187c0c68eaf1f494c6e98d944ca89f28a4511c52914454c6e98d8391281a0db4514544d872229cc53d944b8a524a02a24c319285f1a941ad539b9e12183c49688358c3e17f432d46b3906a1acc0d28561035e4e6c9e98f9712f54e6e2b093d30ac24e6c9fa8f97123d4e6e7cb893092e316ec2fe85cb12e21f143e88f08929b1fcc3e5930c906b1acc0d28561085a06bc044939b285e512425a85b127a620d41b69441129951262b093d312e6246ca23c52528730e4c940542fa85e4e6c35981a50ac206bc9e985610a8e0e4c48786bf0ce6) (ReplayFast.packedGroup 6 0x14c2266c6891372395c266844f1f2d133621185bb1252133432d849310d513362dd88f912e2172c3e28d03099924a64958929266a4e6a4dcce9b084610dc21c849300660f7c6798297051a16ec9fa883707d217243e287cd0fa21e647848445094628d241bca19143a1b1e26585c10c561a5c78488370fba20843e48d1b0d8d25560248689011a108c35f895f086e10e40678487092600c483589550ad2341c0d2495f8ade05624aace9b084610dc21c848709260f7c8358cf3051a16ec4aa932107d20e342e487c50f9a1f443cc8f09088a128c5764955888e245496f8b0915762b4248ad34d0f55111e5678abb16050a3614687c523b50a363d387d1088d067e3c892d9033d083e5e186be823f0f9c5e14049811a0a343c8819d0092083c08f4791890e2ab2107c20f0ace16c43c8820b10e34fd448f479186da082c0cf93f5121d13369fa8914841f108c21b8439019e25840198031052e0b9410784cd25b2256c6b5891e899b13342b491d70d7e07bc33c838307363d242bdd3f5142913364ad891f0f222542107c20f099a4b643168191070e0eec2a585b3072650aa266c4cd0a4216b42b481a4841f083c96c89551ad62452107c20f0ad216b4290928107263f4a107c955122a1e444a3411f80920a340ce808d0846047c2b384b50b6216b4290820f018a25842bd893104220c022bdc8710af5083e56b80890876414401080eb23f647d40548679071207fc10748719db2200435f87a90fb619e482d817b0e0724041c4457b841624a208fc049051a06740468423086e121c08f84e98416475a08fd42912150126146819d011a01245728423086e10e40678487092600c48358299023e2b8c26584e9071a2b544a8874b0ad24292274c7f910e24b4208fc11f099a14842d6856913720692266c4cb06531a449408ed910021e7c27583290b761fd208fc4cd0a4216b42b4938680930a340ce808d15ca108c21b8439019e121c249803120d6047c2b485ad0a4201245428a6f09961d2a024c04912bd047e0d2828b27c101262658ed910021e7c3d484eb09d2150c82d8103009215ec0be87150e06047a4afc9290b7615a4852895e95cb12d450bc04b02b241a405383d102e20b32438c28b0f5e416c0bd9001070d0d062118a17068221c45728af115762cd2572d2df0aea1ebc413896915e60e343fc487195d62aec59743418846285c1a093d507261fcc3ec8f0906da2bb241bc5c109961ea43ed87f520b620dc4384abb871a50021a0cb2d1fa60e4c3f9836d0fb20d0250bcabb142e4b7c2ba8ae50f5e2a444138968942f296c4f68a17150d2b9629292df0aea1ebc3d488270f7648dc771859b0762509255dca5913d629fc50bc38f28010c9e3fc8e510f4a0c9c27549698c561a5c36243419e122b92192c4cb21ad0a360ce808d08460c94146834112d216ec50b84cb0ce24b7c2a1905b222605ec1c9930323ce203c56286c1061a1b4a338c5bb0f5a1ebc3ec87f920ba0e4c145862d140a0c3434c8670942f4fd45194969884625a45338a1694fb0d8c4ff4a17a7ea452a4b4c423142e28ac4b48393283a2c042b786bf0ce633c41b18aba942f285c53e8b21872650b253ec9150ade1afc3398cf113fb0d8c4fe4a178a4a3b649fa8801143221f61f490ca8683108c1a08a85151a42d42dd84cb25be15d414587ab0f5e18b44138a531daa1a641cd8d050f910d0674d842310fa151c50b8a67125627b472c856f0d7e19cc1a0896294cf132c2dd869125be15d43d587ad0f5e1f243ec8827061641748858ee2942f29f44f5852512c716ec76c88010f8e1f6c2e582a120b921f6211843900660a5c31685bb0fc607b486447e394fa299c292941a8e970fa42bcc74b0f4613a2146c325033a0234211828d0af21f8c43e8a1515e222061c98b2090fb2cb49fa8a0c8fc7132c1c685bb23ce4b44407828b0f4e150c82d86c112c515e62bc93f5141515e61c6836d281a28ca146d091142e2794531888110fa296c34892df0aea14943d687af0f521f6441387bb20ba15e4771859b0b320a3407287e2942f285c4fa8a8d071e2c8250bc4cb0d22133c4f685bb071e42dc4078e5105161e9c1858a16a12329f45428a5913d61494847c38f250135ae1c9941c95df0e3c3fc44cfa5be15d43d78827099e1fe2192c08d064a0bec4b0843712cb056402591b4864b0674046832512ca2bbc6b593cb15e135ae046842302b2012c05382cd0476348c96f87ab0f264c32691caeb06d6274a577caef06da26da68dc39b1a0b0c2c1c14aef811a108c0ac80a7272a1e724b2c299084625945778af11a322c32577c29915c64b7c3d587af0f261fe41c68ad515de4aca571cb071a322baa4b2c2991a0a2b8c265836d12ca2b42571cb0115c634661c686d49a0b14942668b2da6f22c82266c5bb06da506c5674325811a108c2668159064a2a146918a8c864b02342118159014e23749ca934b0649237652c83711329133674d842308720f7446e8a6f150a132c85a84cd0516148492f48dd91ba29a453e84cb12cb149c26648dd8a4a16ec847895f09964b7c2ba84cd0f5e237452a495fa836299a46ec827099f0eb477144cd87d213a43d187cb0f2e1f64959844920ba08ec045828b059906764b2819d011a133c0c984231a0a04741ca84cd0d5229ac46e819f12be091440a880f1d62))))) (q (q (q (ReplayFast.packedGroup 6 0x108c4fa819d12d2248c4988a63151a20543fc93d703e21e4c39081a90356046415184fb07c244b24b4c93114c605ec4878a6f151a259604787f90e42417a4acc6a30d0d255638d804912b248d4030895492bf13d486883d107f521ae3fc808f0e421e6443549598e36012491a819d12ab205440187930abe134c77a93a109e9248e25a92e6921f239421a8033004e008429b8fd491cb121c973486b889206b441ac3e1023213ea38dc619009213a62af8eea875b0e343fc872125fe046429784f684330464868419f8abe134c02f805b09f505661d6828c811b4d447714049906a185c024821914ee02340cf86891cae05642748a6b156e0d844e544e995ba4f2421d83dd07be13a20cfc049043220d430b8a77011a2c4c2118b270e36289c1c9886b033e2c643fc87af212605ec98192f690d7012410c931e8e37012410c8b270092086453b808d106a259438d48358092086457e8835144e29dc046843907a20f7c1ee8021006610dc2498e9b04ae09144358b27124633cc55b8b1f04e2272c1f2895490d70864024883514ee023421c8033052e4fc241ac08d0092086421c83df07ba10dc249848714ee18648358add06da2c9c274c92319f5086641a821909d2012475f890e8433086430b84e90d12257c35f48358432185c27486891cae01240468423124e05644f4839711ca3e5c0cf844f10d620d48f348e58092086430b84e90d12395c493808d02b227a41cb8e9b08464f2421d83df11ca4f0c67948e5809213a410c86170d12395c493815913d20e5c53a8423280108662748049011a3a6c21184370872124c1ef8cf30432239421b8493090e1b5474d843907be33cc487c423121d255612f8d94921f243c78487dd0fb21e4c3f9839312e1243e9fa8a24851b18ac7848f0722750866046843709d2033c21c83dd07be248c1d48e9b006200cc0248219052e0e0c33f828c8433248c2498cf3019e1a2421186190d7e23944878569260e0862487c90f06be2b3456d91c715b1248e34483190d421a1a472ca6514ea3c241f2915490d729c453988e514e913a62748049011a21ac4aa896512b2023430b8965009225a44914971a62626124b4c3190c5a4c0c1d08297253600bc019843b019e064472b867306ad259630b8965267644524b2c61726812556435861709d20124046842314f625540cf89e914e614a44b1c9632501255630b82fb12c921ae2748049011a3a6c21184370872121c249803307be1b5414b862d10d6255436a8959a7ea28a24aac48709261b54211862d10d6248e1b189229253110c6674923a7ea27ea487cab515622acc472c5750d8d21ae36a8a71268e249c96c8a730aea1b1c53a88378d4607b236ac61920d513a6435808d0f22012436a883709d2159c2d685210c2e49cc1c98a17141113a63c8937109d24c1a41bc08d10d61e4402486d5071a243c41b80490fe623943e594271451243e1b686d491cb185c50b486b80921b54046886b11ca2b82485cea51db12396024888186de26ca435ce9b08460e341b68b17163a15d436387f9101e2c8c3d78e3d237240142649405157120de3f987cb2756476412189be8fc7274452b47718a420f94a0a46d5809229ec52b804913a11b1e7848f0712d119c61f38578899f46343e64447848a090c4c1428d87ba4f7a0ced37b12160e3c4914061871a0e541c9890e8093023402486190c2e10dc21c8033052e121c35e80610b62033c10b803104160692030c0490c32023430b843708720f7c2498e9b08460184679819d00960a341f48341146e471c51d434187260914745428d943e2c2c4408b04833b0234024861708720f7c21b84931d360184679861900660a5c01880cf08460a342dd819d14d60d046b5844709961b1c5008a35061a1a6475a44479456471c5164341a7ea20da0cec1a50326067436383411ad61b541c68a0e86831b1c41b8881161106762238d6b1a32282a030c08d0092185c30c8423033a133c0308e0d07d229b20cec423011a012430c88e50c2e10dc249843907a200840198257052e067406786b9068218b43b887e3099619c488992df0726507458647e3960e35ac51947718b761a443b884cb14ce29f41c9941d1ca20c34555477193fa0e4ca0e836315510d06019829707be0f7474d834127ba0ea41c182a58cfe07b613685fa833b06745468a6f13ea2a1485a857507d250741508da2833b16ec0ce87e314ce29a41f4941d0556417415082a5199906764f68a6713d50126764804880972a2453691c7151d01260ce804900960234435879112521e440f68955033e4b643b849558f2213a4980942c90d70674024886b009524a6274897a90d702343c881ed10d6159c9c8815890d71e4421b849320d613a49808959120a0fa497e41ed89d224ba025c049011a012c21184cf271a01860f68061166d07b60f68b21146d133e5178a811662511c5954061965a28fc1c99064809702340248ad70112133c4af89650096056435f82fb0cf20e240c08fb30962018483444cf886e121c249906b099d018604683d10876124c2118049033a21ac84180a71d3624a403093b0899f108c26789292156133c96f87af165a1fe41c68af69253340457344cf9502297c54a84cf151121ae964892e8a630fa486b44cd8a464622024c049033a023474d8955099a344c0cf843907ba) (ReplayFast.packedGroup 6 0x121c0c586d515122a0421c83d107be0f740248a5f0d2221ac2ba8f6913724db20c5c11b02b2086441a843907be10dc2498e9b0846062c025ca9519e6012a0c5c1590236086441a8439006610dc0108257018a02b44f88a89150229b41e883df07ba0124044818b0d2215d438d86bd09f613d429092811db20e5c3ff892f1c7a1b241cd89188e371a2c35f856d125e26640478241199d062e35489b925e1056610c883508720f7474d811b0092062c38d8159086e124c24386d508720f7c57b89b926491c6e41a818b043210dc249848708720f7c08d871b009121ae50793008e371b544dc927e8317086441a843907ba00840198437090e031474d811b009202b412b818b10d6056438d486b82b22cda38dcb31147e2c3c12283410aea24a46d4418b906a046c10c8439006610dc14b8031019e0124044886b0c5a062c50b81911d660e6c38d86911ed215d49c0486b906a08644384539871a0e4c508421980921a2c2af821909a615547fb890e8433012410c8539043201242af85518c2e3e5a10cc0490abe134c2aa817b246a046c3458423106a086435f86190aa224bc53689f1072e21aa2a8c68b0abe1afc30c92350aa21c6e1ca8393123515462af84d30aaa1a2c35f861902f648d4211871b0aa22c3c4bd886b147d15462af84d30d161afc917861927b6255c91a89550aa214848df92f28aa31b644008ee506c625e42a8893c92ab157c26985550d161afc30c93db02f6108c940852121a213d408c83e112aa1fe439087990352165c2224955a37e410210cc0490abe134c2aa817b246a046c9808955152a297c4978a890ff24a04390852104324bfa4aac11b009248d498088350abe134c2aa817b12aa25cc587897b15ee2cdc3fc872125fe0464868852109463b6a4b9d3db0abe134c4ab92810a42434427a805d07a210d4746829524bd2556024811b246a157c269855502f620d498084230e362554587897b15ee259451f4955823620d49ed93730092046c91a930125011c6e585897310d628da08dc11b00921c6c74d854b08720f740ac4837872628323b8c393048a1dc238dc049023620dc29cc5390e3520de024855f12a91e461228243130d056629693848237012408d8159054b15943c892e682b3046c41a843907be0f7401984370926056474d80490d16108c1528a85151a15d43638a9127ba20da152c049054a287c512c6190d16407a50fc11b106a10dc2498487054a1b5421c8031019e056421181a505164d8c96842a5823620d402482a5142f10e41ee83d1141d246675981b107810a9608d883502b2287c21c8031086e033c0c88033052e0f7c2498e9b0846246431682a5142d287e1ca8a1d8726247a50bc7f30fb24fd49f749efa59a0e0a4d4c38d072628524afc6a50b8a1a1a496c3a91d6522ee45d8af091cb015407680a8875b4a345754159823620d421c83d107ba10dc24383ad009205644d48a0f086e10e40198493090e1b5414b862d07be00c40678e9b0112108c0c88eb3054a0e6c14689ef125a2a1c53f83970aea3d9a0acc11b106a10dc02488e5075a046c41a843907a20f74024868b141e16ec21c83df07ba00c401984370926033c74d84230322257c9848159142e4dda0acc1590d8e15d452d487188720f441ee8031006610dc0248297141e21c250cc9ed071e296a152c2a512d30a5c1c443ad823601241d689689353159497a43ad8a9610e41e883dd141e152c21b848709261b5421c8033052e0f7c01880cf1d36064498183890cfe07b421183ad06c60dbc4d44969823620d421c83d107be0f7421b8493019e25a474d80490846283c01880330d1606441b683ad1296285e9ee83a919f207b2507c56d025e13ea500c5290b96274672786ac93730c648ef49698236108c0c983950b7620d421b8439019e00c44afc1a5051642da4aac6171dd5248e1cd838691cb15944724919887200cc21b8297006221c606781a4906b01242a5c68b0c2e400a08dc0490d16108c269855f246a15540bd86bf0c32185c2a5811b126229bc4fa92b110d5046e2a580490abe046c4ab93f50d16157c35f86190c2e28849178423106a1544a078a04906b0f942dd90e527dd1dc640a8eb10f260ccc41a85cc8a97152c024855f0d161afc30b86190b7621c44f387710e3521c6024855f0d161afc30b84230e3614844b1454b82360124345855f0d7e48bc30c8957246a108c43889190aa24fd42a54919875a248c48c43ad8c560eb419591e692470e4c12292d1075a0a2c3168363127521c608d8049072a1a2c2af86bf0c2e48bc30c8957084620543c9836310e215442dd91d527ea27e2438c68b0d7e0d8c1ca87f30fb23c2430c92d1051618b49fa8a008e37157c269895e8af714dc87443ad9ea63c2208dc049246a1c6c269855f0aaa25544b483ad10e215ec211855f246a134c2aa8923087a01840bd811b27ea28e208dc8150ff2479c96887930e420b7482f92ff0232046c27b84fb0a420f8476d912d01b6091488c8f8901290eb602492350e36134c2af855512aa25a403083ad12b6247c12288150f260f9489643ad8092134c2af92350aaa16ec38d895512d2108c1d68ad5137228521d6c04909a6157c91a8555121e16ec38d895512d2108c1d68a39161a26e6122808f07ca3b3a1d6c4d30abe15540bd83ac92e30d7c502496982f6)) (q (ReplayFast.packedGroup 6 0x24f451088210f4e187c315856f200a2c6451e86a3140a05ec18c8385071225a41d3929b046e02742fd8405155905f60fe8ec90b3a39640be830b063246348868d07101e1e9c58c817b099616ec57e8e510ade21ac49e86990c1a42ac529417d9d92167472c8d07101e1e9c0fe868f152a2bdc598835f16322b240bd817c8d1f3b242ce8e591a0e07f459788711d92167472c81fd1a0e203c3f987cb0f4e1a3c0bd8b19287a2a12347cec90b3a39640fe8a87071225a494d868e965f28dc76e824515092bf6683910d222a462456a468f8b76341c40787d107120a2c308861f0db220841c2839b046e255c2b7809d214a0e9c5568afd0aea3da4347866921564524a184afd95fa2cba8a4c4050bf542961c4828b070a341c35b874d1a3244340ee84cb0aea06f48a4808b25aa294a0fecec91cb206242b1892d071207f414589f5147e26a496884231fb924b62b181890d0a0c6484e915b0b1624b2596c169214907f67648e5903120e2494d81fd152a2bdc1af8ac9046b1a9c77341fd83120e244b4801f070a0e6c764859d1cb2341c40a87a10ac607f411a8b2d0ae6046443883e91ed2199c2764d079352341a438d3f514dd07f65438189070a25a42b1809d03fa0e9c8f78aac83fb2a1c2b181891a3207f443893d2a377185c23751b589b6170c4ac429d8c460a727bec57516323df476a459d9d9228a472c91b514f513ee2b181890d320c341c984fb1ed20a2c2b9859c9e0f188c6818f070c2146d69fa8b26917722ec54651af8d2a21ea8cbc8db06da4e9246dc8db14b125c650a897113e946369938a94a3134fec537510d875a2a124fdc3e91dba4434277487d90fa200214ec29d0db2203c9d587eb0fa2191414d909085570aaca038614854327ec1b189e8853b0a743f587c70fb645941509090a30b27a41b68a0896372c6c1b393cf148d2c6e58d8a56a2ab4554848516b848a0e4c9fc8edd24fd459e92286aca2bf0db44f44e4f8d5a393c8b2515d8c2e395a8acd37d22593d1e7a387c48fd3465c3f44e539ca6479a8a5c2ef255a459250cc393102920de41b8a188147028c94450838ac606242179082a2931b6441086991daa39441cd933ea27715cc7b450418a464102365d0911e0e1b2a883d1070c214466503839314a94456212941ca21b046411d833aa1d3199c2a250e5894e436a49ec5750db224f4410910692ab15d42dd86230d962554362501f85de191249ec5750db2203c41087a70fa21b2c58c8611054f0e6c49e429d8b76191414e82a726324242729c42305da0e3c35b874d0566022c3ea87f30f9644b430683e1203e394a862c623212142ae12284faa12316ec30842b1848a0ac48489164a14b056c28d5083a10628aa84cd14912d108d62b18189046a155a848c74d0f9d420e09580a3037d0abe1c782ed055d07f62b18189150e34640fe88710aae115e22b81bca0d7148c1f392848c9346bc324506587ce0c9282fc9f11faa27aa820c4a92131407e24e8466a00712a48e593229fab148c2bcc3e7099615e27e9c7f30b7645aa6d4c1891b513e2612f85d69ea7416c8f2860e9e1313b49be91d89deb43142224eeb87ce0e4c1924edda74e20526d0c23b1d251c0e21283e9250a36843d1817b0fb21c0a338c5230ce13b6e52b93f514113b4e9be85ce9d6b146428d84950b193a9606784be9ccb0a2c8364d6b8f4a35aa72cc31321ed394e176838f22cd38ee26d86869c6f20543d08d6a9c3f0f842324e0d8d220e3c76e83b11ed135ae6b584ea9b533a7c7494da39ca62cd26cac7a70a8935ae08c83389a370f8c25185231da64a1268cc3a90709344e15184489a0f0e3c5314d0587364562681c6230d321b12680c6d910421b2a67dc491086933e62b9886499e7201c3eb85d6999f4d94530471794ee29fc51d8a5f0a4a3d9c1d88edc82fb0c64353838925363b9a00bc17d0e2e005a59ac4cb0a892cb60dd81bf01d602b2595c4cb1c852c8e33390d69633132c8ae4b139352298c1c789f496172c2c1b393f6961726341b88a4296130c7c1c14b058a462b12581cab906c2273a580c36f06c6268a57ec40527392bb61b189a695cb056c7324ae38a522b6256dcadb151a148c53d4adb8a52149c5394ad78a4e2aca568cacf141f283c1af836113792b3e1b6836f06c6267a55dc0c710e122061b68880956b020c04480bf0192457a558ca2b07052ab601280d0955701b40358174950f0214015896894ff15d45404a6b8c461a647544a65952a1a44753413982720ce2494c4251251115622a8a62947727c41c78a5e946f10944354a35931e0e3c4bf4a2f81da0c12516c085010e0e1a515c31f064200d250fc085010606fa50bc4a91c75283e4d7836b154d2836999846c906f0e3441b49ef901e1e9c72149b987a210d24c3c623246d25e621291cc92e738dc36249578b8218ac886913a92ab199c1cd86110a8a24f614591ba9253128c70f4923891a131248dc3a122b124663128642921f22ec1b1836d153d21c60f58eb290d7203c3d387f30fb215d484991b902f619ac33386151ed20a2c4914835863227ba38dc3a10c5a1a9c96644fb902a1fcc758874906660ac40459184854b0e6c90442198d4a33c20c5c3a1078105660b483c08097012410c82a504323a6c08d8423106a10dc21c849307be0564025811b106a056410c84370926) (q (ReplayFast.packedGroup 6 0x28f6514829d164d28de2998016944f18cc32f4a1ba336005a500c241229526d600b82110ad225a41c481bd003e44f41e249a983022aea4b1cd95101d0ac61c4828b056121f630b8017031221f4012896892ab08ec122833714f5234e30b84b51cfa046c248905090fb15a40c493d307123ab42c085831f6921c6969864490cb0e3c83248338c46394a2dfca87002e06244b48ead004a0344216858110c916f67b293a88a630f9c8d244eb964e2bdc587838f0a610fae25b84af01a10d2e8f28e428273022c0e0409d8aea1a641ce8f68802f3b2409c83130632005c04e883315110276743834b27ea04e41a5809d002e0c6453e434b813a005c09c83190626432200bce87069604e418c8313013a005c29281cfa5ee29da00bc1390696027400b83192872505a00bc139013a0d2c34883130616064c449888f14ee21c45408a7f09963b6440087ff0f3e1ea43fa90cb1c7a13ac58c85bd0b7e0fac7718103039e005a438c13906260d2c53b809d1122225434281890ac615648418a6d0f7f21f476c44c3848a0e4c67a912c8697130c1a5813906321efc46944c39d0e0d2c09c831906262554261834b02720c4c33c830b12c627ac4f4857514ce4cb4212887092c716ec3488835132a264c2659166927b1a4441a899489873a1c09c84c3069624f40c48563063208240dd811912c6234a4c0c36f1301258e18582450726403a49ec13906960c64189893d13c60da44bf493d82720d2c18c8313127a2556292894d948e0da44c9493d82720d2c0c485630d0a1564211896289873a1c09c834b0632130c50d84c30f7e0d2a261c13906960c6418984c3027224b4189834b06320c2c8cb893d0a4a295c5238575071e4f1249ec5bb0d2215d47068a57099623761f3918e91a70dbc1b1898090d7188c88041399d0e04e241bc6a30d0e1c6e2e192a082fb0e6c9a78544827304e40be809d0e3620dc1b1891b15851c6e41b809d027205f49fa871b14f920de04e813902fa0c8c41b836d285a2b6209cce87027205f487b886b0412265c1b4818b149521ae87b817d106e29cca1681388f3b35ac577413982fa3b2409c8a8c89f7017c1fa82ad8066094a09cc139013905f61a5852902f907f608c82ac82fb05f427d834b03fa15d4a1c8e870f3a289a0fec17d09f60d2c1b7886b03fa0d8c38d898083fb15d41c9922b03f921ae1b7836d13061efe34887be83fb15d4348824507261b6435b886b1ece20843a6839b0d8a0ef430681fc8e2f3a1c53b417d869643dc38b852502fa3a1c4c98369215e291a38bc4fb069643dc38b85751d0e29dc3ceced90996023640087ff0f5238f404685448e2f13ec29e90f70f3a417c38b487193e645744f3479d9d0e1e72431c28b0fb642423cec17d069643dc34888350e361e744c648358482393a3cec36923d6264a38bce8713d105f6743817d21ee3b2456d417d89f614f41a590f702fa3a1c38b417d9d0e13ec1a590f70aea1e7470684c30d4e05f47b38ee3104e1f041da859a8f3b433c3478a5689f73a1c87b834b09f61e7411b883506c61c6c55e483589f61c6c1a5869121ee13ec3ce823713fa1efe2dd824514011e7611b8a710a4a08dc8f58a808ee72004347c7c723b5167634882451c9d150e76c88010ffe1f6c71e905d1dc6108c2b9855689f70d2c87b84490f3a2372224c18909b23ce42b189690ab2162c2c480250066218c21a434b9d0e0272156c3e109f908de543823685572bac1c78a32843326d41b389a482fb0e6c41a409d9d92027451c8e59151a09141c98b37129a167204ece591d92167404e817d13ea28fc2dd82190d0a19e418c8a05055628cc26583490f561f74411911312aa1094520915d14410aae76488790312158c84e85590ae62aec2c484231d6621e443a839b1daa03444108eab041a1dcc51081bd07d2022c22442199d9228fc1558a33099615d4156817b16321eac3d687af0fb2209c4ab8a3d069208645024349861a1a643e442ada6060e14502839b061a1a648a98ed485573b2443c8237831225a40c48033070a0e8c2b18f3909b216242ac8aad1d5610d20bec09d0b3a39640be83190cf20c2c3428ec9046e0e4c36c882105564fd45988ac90aea341476a42ab848a0e4c35b875f066604640c485631f0908de7648a9514a616ec34c8237150a132c2ba87c90f561f74411854312aa109454b915d14dd08de7648a950b7606242b1909d0ab22aec2c48423046e29bc1f482ab283908de44d889f1e1905f604e859d1cb23b240be8237152a2cc41c985750db2203c41087a7163205ec981838511a62b2211bcec90b7608dc316929b27ea4c0c0bd862d05162a1458c87ad0fb218445bf9430846f4fd42dd8ec914a62a1434c84cb0aea08dc0bd8b191efa1eac3d687af07361f243ec882707060d241a589571a061b14145929b15222a5c30f90b5084a29bc8ae867517262f74287939c846f15d41c2839b1daa20843cf906a83fb0b94156417d83124c0c1c2839b02fa2a54564824509f505f60c4838905160e141cd85630b7605f41c986d921564b444108669084633e4364417d83120e244b48563150e05f410481bd0f7e3f720bec1892606294c1c4828b070a0e8c2b18eab155a10b42ac88650cee15cc8ae8f07152d02762ce8e591d9207f40be89f5147e21e450a8a330aea26a451b86d9101e) (ReplayFast.packedGroup 6 0x46342dd8b13002e15a453e91930b7a09141d684cb102a0d245538833159516f65318a9714a6188c2de453992d214e41c448358d4617ca3b9ce9d20d91c0e00b85690d161afc10885b508b6406222bc28b08ad18760c48558811b3a1c046461587d616d22cec0170af315a435f4539804a3ed2261c5391475115e2118614888b030c1d44329a61e2a52193c2450486262a157c20b0b690a8625984bb225504e62dd860e811b0abc48d808d027239644b581ce846f33f4356408d8b76005c15781390ad20234342830b0cf20c4c18c86bf046e4574261832705421a4443184cb231e0fa44fc836313cd0a868ae85bb0652132c15084cb0b761a4441a918f07d22642194c93d072609141b18edd15510c9e18983190af227a41b78984846f005c2b482af011a19e435f831906260c2c34282110272187422b859d042208dc19442a187261a447284237899616ec34888dc811b0abc09c90f7046e111448d83270542218c046898113c502361b1836901190c9e11b85bb0af21dcc2658691106a02341c98326811b1c0c4c88691002e15a425a808d0d591dce3488835134a1a4441a8363132915e6348883513460d8c4c94445855e43dc11b8017042204e448d859d088a15e4432444592361674222829d16422942222c6950ee61ab2194c44506c60ca4541459d854222142ce8a46910b0d8c14e8a7890cb0ca45184445957e0ca699482ab07364b8a157c139055e0c4c18c8885088a16ec1578319062619e4185813906524574496886506da16ec43293e907d222bc4f589e309961a548c748af871e44548cb486590ca45ac457486594b2290c52a84cb0d2a4642194c2af06320c4c09c832906da21944fd89f290cb0db414e8cce86531114157831906260c2c09c892d0652236c26593f50b76290c34a9166888b04e4157831306322c92157c2af027227f4222886514d6299a432c68d22ba284c43283671dbe280a432ca13071e36a4432895494272b4c1f48da915ce4cc4942444595ba28dc56e83670889023630b84cb100202343cf8573250a046c70f49fd827247ac09c90f713fa457c09c836d1f4a04e24fed0f714ae16745044885910a0d9c1b68a4e910b49fc52f486393fa27aa194c8af13c90abe09c90f7055e0ca4431908f1109218e5308adf10c62bd4509839309961a442dd832686530abc09c90f7065227ec535d08f0a8528f6885909093f74ca41d782aa8653218c4fd84cb14ce0a7419489e4910b0db44f9454386da27c2157d0f70272005c2b48189070a0e2451e839b0516022c157888506da150c549488594c2221450942af94d64ca41b682af13e129ae9948a6794be14e49404a3786da29da519c36d14f127ee76d8adc92ab0d9c76f8abc90c72b9c57486231df23b641cd880110c60e0a432c4cb1c6d111676f8ab68557188c8948ed88273005c2b482ab0d0a0c2c33c8313063211144aa915d0d7e219409c84c313f628cc564836113bd28ce2dd8a3309960f9c51b918f048a1a645024a3395820d844e949fb94de2a545298a8507d216ec2658699231d130e2b481890ab248bc4fd4139802e08442b48a2911aa2c9c57f8a7b048a16ec4fd8b17084a0f942618ecf023204e24fdd17d042242742c185812875219633c915d06320c4c589892d232627ec99385bb10ca132c53392a9140921965198865160d27ee58989fa94cf091451b83e927f92556155844512a927ee5378a9513ea4454542495586320c4c185801714fa25544da89fb14ce28fc7758b3094cf005c53e85790f3927ee54a8579150926d65148b2714f62ae45948b17072616ec7de86230db2479c410853f1a05255600b8a7d06320c4c589919312aa41941d64955952a13ae54b829d13e9115e0c484570ab1112653c8a6b148d111600b867f23390aae00b8569150e112450d8a7d088a0aac51f88ef161e2cc41f484cb250a1e842758955136a299a4aaca3f0c3a429c40a839315290aae222844914360aac3818a2107ce28dc11d8245066e29ba155c4450892286c00b8a7d05562a1c2b488df13f625544dac4b309764e3c4da49558c3a429c4aa49fb8892286c2228a67055525565198b07150a0e4c432c2451db90aae00b8a7d05561c0c510886515a90aae1558a33160e205476e87a1048a27ec54244458892286c00b8a7d14522c9c57f8b17084a2ab424e83e5088a1e543c9895522592ab657f8b270ad22ab41088fae955b29f458b84250b762b841c783e50fe642dc3e587971a2644b253ec57f1e71112650d8449046e396453e8b27147e2cc47758a9494fb39642248237002e280453384b50af229f253fca41048a2a5a53ec79d166618b41f3862314e30a2c8aa4a67802e08442b48fae940328a49fa8a7a8f3b2ccc56086230f3a12748ed88d38f8e4c8a3ced2d90ae6340c347882088931124158879d147e2bdc4328b308f3b1124158879d002e185c91f88d314022c4c8324a37a2b24a12500c08b15d628cc542824507ce44b43e7874d2366274a3cec2b10892280422482b10f3a2c4c51b9065056211245428b33048a0bb431183e7255d28f68ab80168f3b1e74500c57914651e7651b8a0109961e72500cb330c4628044e94a378af22baa158c449002e28a45938ae1056212d414e8b28856328a41c78b27002e15a451b8a3d1652185c2da923f14f6234c04581b30561)))) (q (q (ReplayFast.packedGroup 6 0x3c045824ea984420a6c3a04ea580620fd272ec0f30789394e0e38f8b1e1d38ee0f48e5c9c6f08bc1364e2d84a23f3470fc31100b60ce2706c0fb1cd90056007801504b1189e31385770d8936a66d48a9906da29126d4c36706c629526cac15702ed35ee56b88af046933ce18b803502460ce256bc5c3080617da50dc3111427286c4d449879dc219947b14919a2a61b223dac68d14251e1e31188d322c90a3e976828f10491da609a833c8ecf27442e7474383ba2b5a36dc3a10bab0c64856453f84020e941de44ab8fae2092173c7870d590a3e31285b90f961f5c36e85c924c6102432142258c7e174431a85c10c461a44354836906e21b6c67990ef130e075c11286450fd61fb43ed87c320fe46dc30885d50bae11f416d806905020e7c3b480bd081612ac3038e2f1c1e1b7c64d42258d22188c2e086db21de261c0eb8cf306e20da417582e704fa175c3e987c30fb61fb48db8611123211f42c882250ece14fc2be903f0f6908961128743051d33ce2e086230d220aac356827d19e535de07384771e052cce2dd87cb0fb22ccc2e548718c461a441e0839b21de209436e88709ad7017c4fd400180fa00040028f249a6b2b1c579835f1521346e82784890a29346607a806b03d63f020a0c10f20ed024e049904b0281344e1ad88b09a0f157c9514d0580de01b418c835a99fb06249ec48c19d92230267cc06f00da0d5267ac3631151333e1aa839b10392f761a283431a692dfe09e8174966f08240bb4b2f8d4e1a7c597889b11620d8442e4b2f8d4e2cbc43d8369107d2cbe353836f06c6210a473c6a72429222e2b9881c90a7222c42948ab8abe154a445c88b1d92239a445c025165e0dbc1b4888b11560c444d44b33a12208ec14582c89663186417d865c965f0dbc1b4888b11561a9490a4b2585ca0efa590c5ed04dd2c5e7688254961f0e4497f4b0ba6c64d72583c69721f12c1616b910e8c3b0d1c7cf44eb814e13aa0cec5630c390186030819c81b3036492c4afd81ae41220c3c563030d2bd62af90ec8d431a848ce4aef83ba3c82574c1c9208511a6032924288cf11a435e846695cf1ce43738075000e098a571c07d1e352b7e0288ed695bb0be406843f380ba0fca56bc0f91ee52b4e0f8859a903b207476c4acf8aea3b52561c0cf0c712afe041808908d92af604280890ab12aee8fc8c96922b22bc48a4aad82ae5114554c685217903a607480ac875f0ebc6ec83b71af52a1e487936695071dbc1dc4a79808207247f845eb8bd61a1a535c2112075299e26584ec936f121c25f4703936e1c0a51fc0c1019a12fa51ec319046928ee3538e3a946f077468c4a33a7ca29ba518d2fb14a9286e11382348e3b1c7452c4a138622445a508c529132d283e35190e293f702244fd445583d60e120c3c18708a9280e7ef85569403030c75249fd805e415a4fdc3d1006927e6080814293e70bec167496192c210ea4f5c4b10cbd0a46306829093cf0f7421949b78a522b5a4dad223224926a61378234934b125420348ef81da23ba0c1c1830aa9236e33188db0cb926064e7852313b125c635288af0d0d25563068630927b0f3c18b4881a04a05ba3f1c8810fc524b670e92271c59245635390e2862f0c5418b8034915f0c6c45748efa3fa197a46ec0591e61142e51c85231451140628585010d0d236e24684be915f0c7401a4885891612fa43ec06724b912be251859e88c312bc230486595b60db430a44b7896e2bc2431c5bd15c120ce053918a8fab055c1aa479d825a0cf23b8cadb0c2a0db41af8703960a2ae230ac61515c2148c57846158a4e2b8a25bc543096d0ebe1d783b11aed16f64e7836b14f5150e575857515e1042e085810d0d0d14e6103939e89d715bc81a44b795aa2bac68d8ae0895f4b944db8af088c32a344cb837114b5026e04d81bc88ab13842aa42b1839e0ac2224c39d1ef90ac6507845483ff298c54b82ef1339073e5678b0a836306c448d808d0a4206c438181ff1cb20ac429381ce8563005c2b48521042216bc72c86a9135215cc2da84b5093a1c0c8be8527089246b41f542af8c463aa20ffc08d0a4206c438181ff1cb2286c5938a3f152a0f9c1a041ff802e15a40468521036208442d78a7d0b6a12d44d48573095e12dc3818e59143607fc1858679136a395c3ce8461099606f481d817b02320f9c75e854483ff005c53e8539140205ec3ce84cb122a15120d8c08d0a42005c2b481b1096a0aba0d8c08d0a4207fc158868b06322a1c00b85690361130e51e90ee8363460c26886a7213248940c081b10c290ac604681ff0d4e0ac42618a1109d63b7c2a144eb8a423b1451f44c3811a07fc15884c30a4e2b7476f8a368987023429081ff05621a9c2618ec5167d130e00b808d0a4207fc35382b11dbe130c2758319150e15a417685bd11de2a5412287f30e921f5414593c107060e6c7a481ef0c2916f6997808c89d714847628af6856307fc04682b109d6149c76f918489d7149c76f829d085728cc56f42b1856202340ff8edf0d4e4cbc5898546856302340ff86a70a420c6476282b0875b10ac73e41ff811a148400b8569075a185c25a915d0b6a16b433c81ff10fa34640d9846b085741442158e82875b3a1c72c83ad011a149c59243ad9cb2286c4b8918d0b76005c2b483ad09d616f418684d10ee116f614e8aca875b) (ReplayFast.packedGroup 6 0x430c2f28604a1f30fa48ec5097840e139c08c816f02ae1a2c34690f9148e1a4484b50f98d2a1ab440091c916012c0e5af8b0318493e3610384e71f1943b6282816e9f1b19e4344868d1d020f0485682b09a2705946154b978b2a072c0fc4a1f96920edc5a84207943e081c83b47899f1a1fda25bc68b0d121a3453d853322ae2a32103c78911b212dc34486b90d1a197c103889b172e0efc10982011ff2034424b8eb8972f12dc83f8a1e840f1e24103832f065a43b2103c32f065a4eac08e84b70f122364344897b0d72197c3448209040e0d7c57b4207840e19cc33c8689172e14e47e8806f1a252e5e3448677092e12648618ac8943f12dc35c86630f12139c5cb86890d1a287a3c4c4b709ce1ae43468789130e44ac87c86631856309453085330952296a89ec5731c7d44ae895863f20ee44f28abc4a923964a0a89ed12b06e2261c273868d185630942548533132d44ae1b88987096e1ae434690f90cc6266a87cc4b70f1241fa84bcfbd149d41fe33986790d121ae434682b10c0a182477385e10cbd3fce2088bc4930f139c196832f130d1e2625b86b90f12187c32f868909ce0eac3048c2b17ee30940b680e716be0a247f98f99160941de34486089d7319cc33b8f549d030e6c4454bd3882e2f523c4c4b7077e0e6c2738ef8896f139c25b8789172f30ac197816d184a2f345af8b938822105c87c8c169607104460b4789896e139c3c44a1f952e30ac61284a90a662a323c4cc2b01ee046435d86730cf21a2435c868d0cee14cc3c482b1215a3b9c0ee821b1d720c2432d806f143e3ecc740849721851e260b6853302c619e434583bb215a2c04581878904da0f9c00f803307ee3032581c68d131a292c6128b5f09520a1c5288b9317992af62068c088f132c0c5e98347172d1a3e0ee83bb075112de07b81ef09ce046435d86730cf21a2434586b90d1a19dc55e82b1215a3b9c1cd81dd00de3ae482f85330c0a118410d85e5143e1e2486184910b1215cc419881d065212dc2cd85bd0d1e1eea82fc6730d121a3433c82b11dce01bc856909720fe45aa55ec689157a193c3044abd877619e48568abc97270bec1284b03868a0d0c5c94abda0ca0eec344933d03b22af458180710c0a18242028eae960719d433986890bf6181255ec3bb0cf238dc1c144e782321484273915720be41fc55e815722552c06344868b0d1a2c045818a7a96031a2c580868b0d1a253275dc36f1d752af608c852120fe45ac1099077157944ae344868b0d1a2b6c895913c957b19cc33b85190a36125435d80d1157a3ad28b5d0770d121a34158821b02ae03c40ba507f8d7619cc344868d0cee287c10482070562055ca22851b092a41fa82fc52120bd459e07080df17e1457e7cc82f6a2bb14a44e4515b8202051a8accbc70cb22f028abc4e7042a085c29086790d121a3415890972159454e344868d0561139e290811909ce05e28a5c997048227b28a4c24312113c0e15f825089cf04642738f02a1570dbc4d14f038a4205cc35d86890d161a348558f0315b6055c89ec70322530d841b189ce89cf148408c86bb09ce23b40e0912b0b6a1b7c5d98c0d09ce148408c86bb0d121ae434688ed222a18240e0912b0b6a1b7c32c8bc322522db2896c1a111f144ae344868b0d1a2b6c08e85230a4e25da894c1a1059e23e288ac68d00a2095411482510d7223b473882caa2271964304510f83124c0a228c45101de121c2605101842216ba876c6890d1643b287ccc0d00be4222876d3ab164d43a65a590e7978a10445e350e38832106c60350d9843e0b4c13150cb8826300a85ec6e100e942d604f82cea15f101406850ab8d121a2c3468157272d429622e83f0a13b2d542078b58a1331a24345897b12de259c7a3895aa12f425c33c867720be51142c2912a9637149c58d50978d76080c0f585aea11f25dc08e8b1c9a3741dc82f86730cee346c0684a0d8d761a2c35c801b005a020c05f80c922b60fdc50684bea1131a2c1ea50838a1e05ca83fc53901a207947b450778ce619dc0ef81db0a31236608c86bb0d121a2c3468a1f234e2362832c6791009417e339867700da01c428d50578c92196a3c4c6bb0f113aae0738eaa9f13182441a469b8d363e22828c2e51665412e2fd878d069e1a1a824cefd04da08c419b410b821600d27d4d0cb211136d600f8fa8816301540584915922a00d2324c4992269173e14382890c92173a22ac1e508a9279e26c89e698eb36d463a8c609b6b36d413f827b1b3936d66cc82851b693126031806500d23122762cebd050a3b12821c4d10d4e055c28d503f8aea48da81ac55d0ad20642074c04d01d1403e02b90d89f83134484b4f47899616ec1f485c9084a3d1a7ded1db0a4e27427d2d1830aca14ac7cfc05d09e93e2e31186109f0b193c95d4f118c4a3c427b4c6bb03753d96113835104d91bf60e480e50df93cc67988279050636d2798cd9d04fa36625b3c5751c7a1e9c87486c496cb2d9c5d181a116c92d9e0cd819516cd3c0e78183c49e4b32b42058cae9e432674122898a9e0701b42da85af1e06439a786c2430482278a781c5b501ea402275ec03d1d793c0634590f49dd709fc5734edb805a0fd2767c5e104dd3b167cc82f09d7b0a1403a4eb38d7e116c32b80fb09813ab606180cf098126e624389b89d4b00747524eab85ae)) (q (ReplayFast.packedGroup 6 0x206480490970e5e00c400e868b18460fdc02286890c9e18148668beb0dc23e6c5e94beb8d1218142e88beb17a730042f28bd29803104492b4beb9e521c1413d9029240a3d64600837f17d5433620b8b989847206417d80ff0d1a4b1c804802300523ecc84b872f006200745ce90cd0dc2018c344868b07ee301c612864f0c0a309c2068c13091e12542f28c1b18462f640ea82e1227d433640c8031003a1a243458f9b008a2f641fb86050bca301c864c40d18251cbe344868d053202cc07080dd01aa2e145db8b7102c60adc5ce8be505620cfc7878705178e0a1c3975097804600a433986770ffa3f0c0a8851ea013206403982fb0d1a1a240a781749033007417e8e6d10313ffe33986790d121a3484b414f829e0ac240cc81916b2344e32c804490330bec00e9153029e00c433986790d121a2c7ff83f70c0a2d4c2048b550bca0d6a022cfff184a0114606881905f6454c345924907e212d45d64bff8d160b34864817097d3453c8a182cc975b19e433b90c3141a3fec8564819a01201147ff868b05f60a646068c2516be454c1f8908920fe1944031843d089a006c01b8b771866307c3fe80d508fe070c40f83a705c62ffa022cd131ffe30943288c33081a305c24482fb22a649bc20c8c2b0ce619e42848ba106b2011404182b7057e44e47fd8be9179a2ef4617807f05ba0a1c2428818808b344c5bb80d505f61a348a9833f1ffe30942068c17091249bc01f86730cf20bf430c8ba106b22eb41668bbb008a1ff25d6c2b51f6a2f340f182871d2e2eb2689cfff0cea19cc33c82fb0c3230945af91530ca2445447690090be20b3460b914f0816344a864c03300424842063c33f056101160e18ba102922ddc02283e120123ffc17e82990e0e1bb406383e5012a1fdc06b8b591692080c7f240c78e0e1bb406780c700e21aec30c8299087a11bc23680950fee0f5c06b8b49209e07648a050099ffe0bf430c8299222a23b4736804f059a006c0109008a12f0d6c158500991da19d43398c2516ee2e2c32887fd203605542f98ba11c6e139c19f8c2b209a05b45de4fff85fa12747ff841716be39b4027800117153ffe7ff88ed2012303483fc0592111402624e8b029fff186424e865b0d7619e4345868d05fa30341f88f8d08d60b3492484931f6a11540254f8d8d761a2c1f8805f08d63da61e883f69b3312742378b6d18064f6c3fb843f180935166cc828718d52f765ee8d449e070e240f1838293ff292c12289fe9407163450180d0888f111c4c74ee7882210246434ea980660fda420c36d1081256626889589c9b0474276482f97763932415c82f072a20aa417c82f072e219a72bc56122fe280a415c3931055393604180871ffd2eee00d802b04a92e460738ea8940703240638089010a280a4e8c0c7010e02144c383a9070d26a605f9008930f0c6440248d9810e0214866489989b2156a3fad0eb203611aa366c9d123b118be30d8e5686eb08240979102865b10b42c0855286030b3407680aa800300044c38001065e0cb4103830106ea0f14344868b22622b8225bc6890d1a18bc158437580020cbc10384b706ea2c0225bc001023a0cbc10384e702321aec34484b71f5e1fd41b089410d9a2b123facfaf0d761a2448489d90d9b07043668baf17922f1c2ca8bcb11da43b2366c68d1e0512de000832f040e0dd619f811902ae05bc07991151cda23b45d78bc71722014c5b48bc30886024a180c001040e046435d836b060212dc08e8375038218be0ab88ed02dd12de344868b0d1a16f21bac68912110c3e3458bed07aa2fba180c00107560cbc19686890d161a348989396832b39341594001840e139c08c86890d1a0c047d78a8d00020eac7c68ee680031a24346830109ce081c00089a914c60c3c0ca84b7152e41cc4ce89f504a209045d7430f8d161a243468a7b07ce046419f815706ea05bc3b080f30e0a39b48ad80531731065634586890d1a29ec1f38faf151a0b9408c81951262068c86e8a9720e626744fa82411d150656346868914a63da40bd83c107361a2c344868d14f648747be8a8480031a343448faf151a04644d48899113a1a2c53d889b11b230845dc817902e62eec072859501e6055c2878a53182a11d483f8a6307820e6c8068ff90922162461686990d9230745428821079a2a542658f7d0b7618bc3fa8103032a0714000830f0d9941fe5dc868d0d123ebc5468f8d876a3e327d7c6bb1f5d3e3634586890d1a29ec1f381f112620c9490e8a849dcf26a434586890d1a29ec1f38bb30562055c817816e93531a2434686b9078a298c4d48ee70a662a342548a9720fe198a773cbf3076e2ee2180c20706020f1408c86bb0d121ae434682b102ae05bc88a88ed20fe2f340e082cf16ee44b45de49a9976e0edc5f84301840e26a41d583670601344e689835a86030464344868b0d1a0ac43f1815702de03cc4768e6d0602014c1f3829917322ecc8268b6c9353081c27386bb0d121a347c685b1212e26a452d82b11dce4ba24d4c3c102321aec34689a9074a078c0dd88ed16ca1aba4d4c0f3078226a435d85b1225643224d4c06b0cf219dc8618e6d003e006c85789a8a1931aec2d8868d25d24322895c68d07363b9c895915726c243228abc99506d22922895c6bb0d121a2c34686770aa601243044ee78ce619e434486771dce) (q (ReplayFast.packedGroup 6 0x32b48178ca901ca2d863928b47876e07e2590c16519692bbe7e380c50066101c4dcc5e5197109262408249196d25563d98cb29037102c36f8cac8fef05b465a80f1205a102c65647b38822103c61a816d19691cfe9078e6c8e671024656471180fe494a37fc6ff068632ac388872f80fe01f4653837f193d1c4637982590dc2001c94c46ff84ce206c7948003217912de13b827f194630d42268f6f1965113613e8411186a0b842e9840f1e8a32d40788165194232741db8347160a3a64133432d889a26e2124c47b08ea32c465980891a31081e2268cac83eb185c32e41b782c232720d9cfab193905060f781c7038a327464f92890281060e5b186be829f104c2828cb4829b09e465141218d8632aa082c5d30792120c1ff40c7818e320c2088e02818f10242068c90812b141c27f8686809b2b844a8811d14c501260aa8174808f158c0c1404585f6454c33c8235008e0114024865916bd01260268049008a011c5a482fb22a6048417e8619018e09ac5e98094818f1a2c3468be90492417a04ac047008a013484e8b5a809b011c02282fb00922d248a986730cf205a40b18b4306b60d6403781dd029a0004339867902c60d6c03785ab09122eb2023c6890d1a0bec158804d0092011c04a816116f6139c5dc4095808e0254026806b0cea19cc33c82fd02e60d6c1ac81dd029a40b488887f70be219641038b8515de2e0a023c33f009a012433986790c3205b40b28b8f06b60d643d988ed175e2dec166837f17462d9479686ff008d0256339867905fa18644768e6d003e02540b2835b16422fa4689872e812b0cfc024809502c20cb43998bb8812b0bf417d804d20be05ca026c2fd21f90126344868d05f6031c0f7873f009a05bc17d8045009a1cfc5a28d1316b2454c024806f024219cc33c82fd0c320d6404a814f17d209bc082803308e2101a0a7c26b17a5025633986790e7e0bec022804d22a60d645a28d1316b20124037812105fa18645aa8475020a2fa4135809500b6411204ac04905f6011402691530c322d046898b5901ca1cfc5a2806f05322d2c166804312aa07ac0a6849116ae10fc1bf8095168e065c3884105838e0394345868d01060adc5f081b7169e064c5a3807f020a3cb40a58f3d05ba1ca45b081f51ff216545ae404d896e05ac17d86890d1a0ac402487b3096e1cfc689852100de07bc35d86730cf219dc17e861905320d641cd8e6d003e0134029826f17a6053c0d982cd038211bc1bf89550ae607ac0a684910ab22bbc5b2881d21312bbe2048b8092ab19dc86147f78c660e9c0a647b380a21bba39fcd13096e01140b2873182be00045a144b7896e1cc2399c6890d16055c38147318e620bf40f790fd02e51cc60f784b702ed1bbe346822704a9012602484b78d121a3417d815705610cb603686bb0b6a16bc25981e9029906ce5b78b9b209a2e0a0d2c021080d053e5b88b85209a2e72024c2fb1ffd01163468121008a053c15b868905fa0bec15881570d1a1a24158868b0492020c03986bb0ce619e433b835906b607747d681b315de086c0d28553065a10c402441b383ba06cc800424983722f820a7c04502421a2c34682fb029e2f8425b414f85f61a3434482b1067e053c1438045056e00f403982990326029c377852102ae05bc08c81b70e6608841248ba3171e3a5c0708bea84930a1c01e86890d164a64371873104920cac3d98b8d038a1cfa3d9c6890d16071c39fc75106da271c9f389ce8e672e945ca8bb101ba3a5a377c2fb0d1a1a2415880731b291bae0e38148893f12143794045829e00f4344868b0532011432c864f0c0a174424f8b71184e03543758bd90bca304c2068c0707e210f43fb86ef0dca1cfa375c0d50dd5127e34480450c0a193c0a780e108221ccc24f803d0e7f0a1c03a449f8822106c20b868b05321b8437187b30dda1fdc21e84a3093e10fc1f88c051812300c2478e6900e2140c0a6853d1816070c2be47338ba22de45b785e516d61bae13d8f9b0e6648120a7c6890c322554375814f093a011420b864f0e7e18120a7c9550dd60ad430c8bff0dd60ad44aa86bb0d12186431f80450c0a196432785d10e7e2dc45f2846f184e103416e814f1825012667d80488dd725545b480d500f6186416680630d761a2434582fd05ca0a6402286050cb2193c8ac8bcf082e104423c8bc3178a49a41f885e5087a11ac5df87f7091e0b843758fb503861bca4aac2bf12aa300420b907f178530064aa82bf1fe52f8602a813c88a70164345845292ab0afc172915900891cfe35d8299056a3e34603846f17c2303c20882dd180636642f293db0dd62f54602873f04460a4240cc05d0279053e9ed8c1b079611044aa414d8d1a0bf430c8fb31f6a020c5dd82cc8243048401786730cf2053408382fb0d1a1a24158835b04de0cfc0848819258e00c400e868b0c32344c5e990e7007a0a1c1fb814f082e43220a7cba71d2e2e62090c6730cf2053408382fb0d1a1a24158835902422064018801d004600a417e861901c2037406a814f17d7344c5db414f8d761a2c89c81dd02d2086c25985ad16e20fdc24884650155053640c80730cf219dc0a7814d022e07640b74bd396421cbe2f2865a829f1a3434482fb029e1a349638819212e00c400e872f178e1a2c1fb841717851cbe33c8677022e0bec07f868d258e) (ReplayFast.packedGroup 6 0x203206ec0dd19710ece29984c481bb037461a81b719420ddc6528b630df232a416980e307651be606780c30cb20c142628e491d590ece1bb8ca50df232dc24f8baf00fa002c64f81e103c6327465583b3069a1c2a37cc6f903d2327237cc1e5193e07ac6558377194a0d3437c870b8e16261224fc481093e32ba4c2c377194a037461a8f6f13092ebe06e8c351ede328c1bb8ca500ce070c05e86fb0bc63c2c5ff8baf19392ffe1bb8ca503ce32ac1a192b8975f037461a8f6f19460ddc652806703860ecc88e81e31e7632aa1d9c377194a070c80540dd86ee32941d98cab03ce078c64e8c9f01ba178c7f440dd99720ecc65581eb196e078c0ee8ca101ba2ebc657849f193e01f41bb8ca500ce070c3738f9b19462ffc05e449f890a11f465d849f19612ffe1bb8ca505b20b4c8004baf876632ac0f18c9f00fa077465080dd03d632dc0f38c9d223a32e41bb8ca50386120493a887d1e36178c65482d90dce329c7cd8f9519450ece65c8377194a070c06780c305be2ebc64e81e103d2076c64f8cb7194201f406e83b3195219641d88bff0e4a07e42c784c497ff0ddc6528067038644fc3798cb1090a120465d8caf093f0f5c94e43b3975e32740ed8ca101ba078464f807d03d232dc65c8377194a070c06780c304fe0ecc5ff81f90b1e13141bb8ca505be019c0e1863f0c9a204c65d849f0e9d2ffe5d78c9d03b6328406e81e1193e01f40f48cb706ee329416f806703861c9439586f315ce12042e88bff195d2ebe1bb8ca5069a0b7c0e19007175e3284804c0dd1e2d401e1bb8ca50e1a3c2c1408377194a0d3465c81c30bf24aac78280df194640066538ca91f2b0ad47ca4fff8ca213125ffc47d17fd3fce06780c309893f4607180df1e5732840db8c34980b00cc2034aef85a20a6c795471981be3af21c5ccad1cc632ba1bbcc05071632e47e88719197632741bb8aef1f73179413747198e32030c00f8e6d07170e2c7dc8c9c871732840ee8cab03be32dc1c587190d850e2e65081dd03b208c4117838a9fa3030c39f4c0583ce07a46558cb7180a1b0a1bbccaf0906030c8168cad067e10241bb8cb29f973ee46504c0582a630141394fc98dc21c148194fc788d21b4403f800f194e0ffc2e8914e9f770ad41824fb983de096609f816e800f0964379800721793e161a881b71f0a3f2c6594f85a05e32b47c285e51f5710246574f859f9209ba796c28719453a5607b8fd0972f03845cb4bcf882232ba3b2c3b71f751ce67308b8e8dd706dc65080e500d61bac2e885d3197632e417a8cb10eca03cc65482d3076e4ae479687388ecb124c04480d103c6327c03e8f1b05a63e1465446eb843e06dc65081c7200e0992223c39f036e32840e38377194a401c10f92032572099465d82d3091a2f3c654437781ea06dc65081c70dbe39b41bb8cac873f07cc65581b71942071c13c8283194a32a481780f30e7e39b46568249067e0dde00f83c904de174474a814883e7111c65981f3050632a41b9d02f0e6507ce03481b71942071c23a80e51e7632941a283b11e5a1bac3868f3d0ed61d943948b9506ee0dcc0fc81f3194e0cac2ca822f073e01f405e82e319761c66602826e873f06b438c8e3d073e0b8c91b46eb836e1bac6504f2d836e328407281c70bc61cac3b18f2d03e60dcc1ca91809e770d1410f827905be09844c7c7390e6e178c37b800b1e1d111e1a281b71942071c2238ca5043e09e416f900704c1111e07a81b719420ec41cd823b038e1cfc8588cb91f9632a41de82d519520a0c4c78849047601a42238245058e3cec8a784830bc232ea3fbc34519391b0e3618cba836f32e43fb80f1036e32945f080211cd906de0db8cab01e205b48168e6d196a32b40b08021193a4a740e98cbb082a2fa46594985a572328a3fbc7f7195d06de0db898497ff43ac6584baf83b2076c5d78c9e930b01ac07891d3194e3d14651816d205a39b4656801b227209e465482c7053642ec1f38984836f06dc65285e5222106de247848919661254238806b01e207747d58cbb036e2ffc65441b785c203c47a28cb1010232dc659827d01ce328c10f825b02c206dc64e82611e1647da7d5d29d092e00b406841b7994a0d1c0db414583a601941a6800d0dee052c39b801104d10036005800d02893e3603f82232496482c651827f1e8a30d274cc41b18693a5e64e83511955380e2078cb48443088416c827b04c536662088cb29a33104461a4d13994232463d9912299071c14611833f06a2309e0a48c9c984709d4602c5e1197130062818cb497ff40bc0b68cad17d7105465a4be985c22fa47b792c119452fa639c85e3068e05220a6c0f51e8a05325f0c5e52222101a5e9c0bf1cd92f3e2e8863b0c9e32e25d8c06b01e603425d7cf2d19392eb620884131966168465a4ba58de600341304ba383920b543794b9580fe0b6c37b4b8f882e32b25c6c2d305b232a47dc8ca696f703d40bc4b7987a6446a01bc06f16c63af403a8ca3006e089c01f803507a632b217ac06908e602040728409081e32b465a8053205e32a45b48b6b0de61c943a78b4709520edc17b82f504fa0a0c14c8ca51f9a328a5b5c1c702ca32725b2c08119721024656902f19522da43d98ca101ca11d403481cb0de62d925b4c2d105a60b5c6538ca5197608bc7674b658f6632842ca81cb0812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d40118029096e00540e38ca1209e255208ac117193e0454018801d004600a40178b6304da09bc4b885db197105160118029017a034c07080d1091632ca006c02f001a32940a2833f04d905160068ca5028a054464e81d5022e327c05a80ff0c7a052c03f837f194d18f6017863c828b0034652802f19561fdc0a2863d901617441374145995603fc0a88c9d0fee075405a814b03a21b0a006c145016e32bc31e8cbb0ba6054464e81d5016a03fc405800d029518f60a88c9d03aa02d407f863d1e32074608b8c9f006202040e88cb08493174c25b801483a3124c0c7843a839b075478b40158efa00541ff411784922d9465d8117194a054464e81cd016a00a405e863d03a22ec478b8c3483a32d9465d80b7195e124c24c848d03a109260a88c9d022e32941a38ca9022e329405b8caf02a232740118029017a2dac65589b908e211d412480d1224630d43fd8ca0937332a47e889b896d73f4408b8ca5137202dc6578151193a008c01480bd08e211d40688cb301ea448c61a926719412d9605b8caf022e32942e98151193a2d941a3880a96cb054464e8117194a0d1c5b2480b816e32bc0a88c9d01fe008c01480bd01a603840688cb30916121c65b880b1961045e0bd8151005e09b418e811696cb02dc65784831373054464e807d039a03fc05a814a828f1224659414582a20d1c64e40b7816e054464e8113137202dc19f8151193a00bc1388113868e329205bc0b7092a32dc0a88c9d08e207542448cb301c203fc05a848f1f7e32c205bc0bd022632cc0a280b7186905165b28ca91fa200c420385d1016a051c2f18eeb02892d960898cb3005202f43fe4113822632dc2818cb503c23a62577ccb7130b140c375411381c200c420385d109ba054464e80b501fe2d8c0ea8477029601f40068c9f194a044c2f5414782a2327407f81468fef05443fb480d892a123c65b8541196107460e88cb28f6f32ec38ac49909260742367c43b086a15842aa463d804600a405e80d301c203442468cb28bd717a42f78686816f008c01480f51eb902d605a802f04da00c40148023003a02d405b8cbb05ba329c51582e319560dfc1a8811789ba045a05bc0b7091a125c24c8493196632bc0e8ccb71962104440640b78052008c05a8031003a2d8c51584dd0c7a179c2f540b5804600a401780bd194a0b8416982d9197632a465380b5052e3ecc31c40b5994a0b8465d84931962125c65783cd093232dc01187b719660b6465382d319520b7c65580b7016a03fc018801d005228ac1bf8c9f03a21c549238ca3043e1b3c01e880d96ca30d23dbc2e1197602f42468b8c84672d8c1188233012a32d4019801f080e031420d8e6d18691c2e5b18411083632bc65c8cb51ac2025237cc06701c20a041a18f050e6e2e540e481d3194232740b186eb883632d203bc497017a2ec400d8076888f329410f8caf24061cf439b8f0b0efe120c17085d300ce06dc650810507fe32b40078053088e32dc0f48cb301c2103c37d8b6b1969111e0db8ca103961bdc0698e6c829b03ec05e806b13523dcc65d902f195a3dbc6518447194a087c0a687fd195d05360a692030e7a1dfc0824447817a01ac07d89a91ee632ec0f48cb7090a39b40108f6f19461cfc5f0833f1f0a32bc2238c9c8afb0eac07083bb1942072c78f8b96843b329c10e829185ba0a421bbc1b719420bd46588491011202f41bb8ca901e63eb43278ca50ba632ea1bbc5d106ee15f436fc283194515f68a1827d19490dde5b4863f036e32845b585d108ea03840348377194605948a183b7193a329417b83470ea61d3c39b8ba486ef2da431f85d1036e328417a8cb108ea0384034806b0afa0ddc65391fd1976174c8a78ca48afb124404480bd01a107a60f08caf036e328424580f503d232d45b585a1098a32e47b78659194632a414181b71942196465480e30c9a32ec16b84831ede328c31f80f500d201ac05e8fb5194e0dde03f829b1ed507a636f81e884cb2bbc7da8ca683d33c940f0c1b70a06420a0ecc3cf195a32cc2818bea828b26e465240dd836e328464e81c717d102f60e18377194a037465980e1028a30d40db8ca1017a32dc0f481eb03ca32746558c9f223a0b7c1a6807d0296128438540bd81ba32cc0a28c35036e32842ca847701c20ddc65280670386076464e81e703c232ac64f82df00fa02f439586f883b303746598477028a30d40db8ca101c207646578377194a09940f18cab05be0d3437585d121d632c404086d084cb0ddc6528145186a20341698ca91ce2328c10f8c9f01ba32cc0db8ca10b2a11dc0ec8caf03860d1c7f482790e1a1c3c78587b704ca17448758cb10a8215f2406cc9f00fa447406e8cb308ee03841bb8ca503863ec20a2c0dd196603840ec8caf06ee3294067841b082e32d46568cb91cc2140c2e885df0a1232dc65d8c9d093e0b840a28ae31956078c64f470b8762394a37cc3b103f11bae1bb8ca501ba32cc07080e585be0512070c0e101ca3caa0ecc0dd1966076468c41f38ba218ea0ecc1d9193a059406e8e031965076606e8cb303b23284072847503e632ac0f18c9f15c60ddc65282d3195207cc65580dd196611d42088c3506ee32947388ca304f20d1c37541f381ba32cc2088c3501863d140f98ca283b30374659847506ee32940db81d903ba30d464f8cab01c2) (ReplayFast.packedGroup 6 0x179405e8497028d03266548cb90192045465980e1194a17940d940e1802630d41408ca9019201c408280bd01c2328c0e28ca71eb21cd47af81cd03c23e8c65841e181c2328c0e28ca7195204147ac87351ebe07340648071197202f406888550bbe076665d860d10ad073611182d900fe04546598ca90192004c61a806308e2125424784970df232dc6588cbb19560a442be8f22838b04546598ca9002630d40d2d12f171d038608a8cb3195203240388105002630d405e80e10dc23ca41109205194e32ec24b8fb481c3004c61a80e11f3504566548cb90cb203242448b630349032665c8b630192045432c81a5860a060e26081211ce904560a18cb2819332bc65c8013186a032408a8f9d1b31045608a82fb028232cc0098c35081a32b422c84bd0aca0fc208accb9002630d418286591b31032665c8013186a032408a83050caa429c1438251194504560098c3503060b0479640c9995e004c61a8d99020a11c406680c9197202f408b86591f86121c65d8305196e32c414c8659022a32940d28ca31f2a329c30687f0822b0f341ff87770ef63d7c2f181c5067e07cc08a8c26838b09b471b821c834b0a64902821f0e6a3d7c30482911f2e0ae46534105802630d40828ca5034a32bc0dbc5d31976045c6cc41a5997217440d28cb30cb21224262919b0bfd06960098c35020a329407081a5092a125c65b8cbb05c2106c65a8509039a32720d2c013186a174439c414d8396075465081631939051e03880d1005a101a082c5d1197204143018cb2820b174405e91e1020a050e657814180263462082c1b3028d037614d82f280ef39b488881a4802732e406e8cb301c206dc6508141193a071c032807719522da40828cbb002632bc2ef929d21d607646588cb7227e16545b04013836e32840a08c9d01ba32cc070807719522da423a81c708d2050c93c86d100260cfc1ff85d104e6044a0a1c07719522da40a08c9d01ba32cc23a81b71942071c0708469081e32d40828cbb05ea32c4249800b001e050c1ff8f3d0ba218dc39483770eca32da082c077195203746598105195e380c65780dd19660dcc65284b707161132082c0dd196611e403b8ca916d203840db8ca1028232740e38065076e078465b859503f21cb439286d70de62c1403f800b04fa329c7298ca5067e38da03bc1b7194226a406e8cb301c2050464e81c700ca03cc03b8cbb08f239c47368ca3004205cc0828caf17c232941a382e1131e4ae2082c0dd1966050464e83fd06e60e7c223407781ba32cc0db8ca1017a01dc1de8caf05ea32c206ec0dd029a32a206ec105022e32ec0a080f51cda00845f080dc820b2da47e881171976050464e81b7194207a465b8485038e32bc72f801f00a611a46568105079232941ff85d11f8e0cfc13841419642050465980f503d232dc0e28f6f194606dc650806b017a164c2198489029a32a414181f90e5a1b5c1324433828232cc40d8cae83f33f445a341c5836e32840e581e9196d05060db8ca116c607e40e581c9038a32dc6558c9f0a1e144465782f5196212440a0854f08660df48f941f983f232a48178cad093e14245f5449f83f232a48178fab19590ef62498bb083f3127c0db80e1093a14d4657816503c232dc2d98477036e32845b183b703f21c945b482e502ae144c28683bd0de6019c3c68ca4877b01fc03e88b7194e327c1bf83bc8a6b103c590449f836e32842cb8b2086e706dc65082f519620ff41b98ca90e6601ac0068053205a27ec06282270dbe11366578cb9036e328417a8cb10112190416b806b08ea01a407080bd089a1b5c0b28c9d038e0edc37d885928762122226c1b708990e2e6578ca50716328c10f8715197610449018c350e6e06dc3a9844d99420edc582438b889a1eda178c1cb194107ce0ea81d71d2d06ce65c82331f71054664e81d30365051620984190715037606e8ca4822f045c654849d197205148918ca101ea30d4246864d02a232941788c9d03e60b4c14480631fa2409465b8535093e072c37f85d10bfd0bc61a387fa83e7051424e912316f50516654864d091a02f40a28aab01a2021c65381f302a232920f9c27d196a193424681f305e20edc65081b70c7907ce0f98f5885e309f41698fd10e6e1d4c178829b19463dbc31ecc350832104c6568caf03a30f3c94e41458c9a12342628ca90b4216ac65b8ca1093e072c0a88ca503e605120a8c5e10c6d05167e880bd00ce0b4c13e8f8d0dfe329c61a808700d6034208bccb90c9a12345b180fb022e05342ef8c35195e04842068eb31959048626085670989045e65c848d0c9a18ea08ac351024103fe07f840d195d03fe7dc8cb8816f03ec7b940b5801a00ac00d802d011232c465c847b195e177c900400d817a00a40118031016e32bc08b8c9f001a11c4240847b08ea32dc6588cb30a9e10cc1f59094801b045c64f8151193a02d407f8023005202f40068cb7022a32ec0e8849901a2051465991231fb2328493c8ca8828b003465b8115197607440a28151193a02d407f863d1942071c78c4115801a32dc0a28117193e02dc6578151193a02d407f8023005202f408a8ca91fb232cc3618ca1038e104461a8bb1092232c40408f188d87003465b8023022e327c08a8ca91fb232cc31ec0b70f6632ba08ac0b7195e045465285d3001a32dc0a28151193a)) (q (ReplayFast.packedGroup 6 0xc00a800f224500560048c9d00263f2a007c00f195e004c61a847715dd003e0048c9d000e004c23a91231f95002e003822704de1a9406080bf002630d40068b63069e0052001c007018202fc0098c35001a2d8c001800b194a003c008834f06a60a1c6518227002b02f407f8cac8023001c0098c3504e63bf46518285195232e407d85e5179e32ca007c00f0006002c652872f0012327400380d3002630d40318eff000a00f40a58ca3067e3bf2005c0030e5e002c007c007001232740e38ca12246075465b8013186a1ecc20d8c01195d002e0058ca900123274009887d1869002e0048c9d000e034c0098c3501ee32840e38f168007002464e800701a603140098c3500c632ac0e98003195203ec659800b194a0d3480a80111945002e0018ca9001e004c61a800701f632cc13682310e15000e0078013186a000c142827f01c2328c1138ca48007001c0698013186a002464e8cab03a6000c2fc8ca48007003c0098c35000600f405a40038012327465581d3002630d4031800701a63bfc0078cab0012327403f80030016329c00a8ca3045203847e480c881c3004c61a827f04da3292064c00701a6004c03a8c34802b32ac0098c350016002464e81d3000e034c1a28104801f32ac0078ca5002a0324656800d00fe329c11780811962001c0608d6b1946002c19f8009193a074c0698013186a038465481059e1e3c5475e40e18012001c00980f702dd03260038013186a032465480fb082e32ca064c01500160cfc0048c9d03a6001c064912319423c3c386876b208d032600984171869005619f8015000e034c0098c3500c632cc89180fb19422ba465440bd844e2de200ac013186a0c643854011802a1bdc0a587370022105c1348cad082217447308cae802b001c07d8cb3002630d403f81a5194d003e004825b06a90026003800901f632cc0098c35083632d42848bce8013003c6578509196a32a40048ca505a6004c61a827f000e034c20d8cb3002a051439585d115cd00560078caf0a1e32dc2848cb51952001c07c8ca10396164c0fc400f802630d46548009194a003c0a78cb6801f0b4c0098c3504fe001c240800f0396344a007c00701a6004c61a81b7002900260038013186a003c6578509196a106c004400f82ae32a400380d3002630d400786e11d7a02d677e8ca2801f055c65480b5196e003c16b82d11976308c653400f801e1744139400f89021dd400380d3002630d403183ff0822003c89182f10de502d6003801319224092004d12302f1001e05a8007196600246578013186a02f464e81d515dd02f60038cb3001232bc0098c350a121baa05ac105194e021c05a8009195e01c406480e1194a0b4c0098c351fa2018c05e81130dee0204658848f01a1044e0828ca7010e00246578071017a034439b8013186a018c0648fd1016a038465282d3001232bc2478cb101023e44389827f092a32dc89f874f000e32cc24b8cbb0c820bdc1d58105194e02f40898cab07520cfc1bf8261193e0044406817e822703240708ca505a63f440098c3500c60024657848f1962125465b913f0e9e001c6598497197619049064105800e32cc05a8009195e03240708ca505a6004c61a827f1fa2018c1118711228a17443a28417195a0f3c8759013196232ec3068292800f045c0048caf002630d406480e1194a09fc7e881130ba2398c656803f000e3a443c54007801232bc24481130ba2101c1e38105196232ec05e8071000e3ed4653860d197202d45b18427087a13047f28653022a32dc0e58e671941045628785a52471044e0828cb1197600246578489017a01c47da8ca70c1a0384652822301920b4c0098c3504fe3d6439a8f5f0525001e0828cb10102001c06480e1194a0b4c7e88105196202040098c3500c602d40048caf04fe17447318cad007e3bfa003c0b50192038465282d3002630d413f8fd100c6001a082c009195e122405a8071002630d406480e1194a3f4405e8fb5194e43ac2e8832d1f1a32b420c8cb50a12140c64e81d5196d02d608280b51965041608a8cb70192038465282d31fa2004c61a827f020a05446558009195e01c423c8473197632c40448ff8816b02f40048caf00e202d465d847f022502d608a8cb70192038465282d31fa2004c61a827f020a05446558009195e01c405a8ff8822b00246578071017a11dc23e8cb302273d046584105801232bc2878cb708ee121408a8cb2801304140098c35082632d40a18009193a14140b182f1196d002600480e1022500260708ca5028232cc0a68013186a032413f82d304ce3ca4370873d0efe3f4403a800907fd05362e981148287050c082c47b090232c40828cb68287050465980c901c232941698fd10492045608b8cba820b0504659848b002630d42068bad040e12fa070c06f0192004c61a80bd01c232cc7a08cb1022a32bc1448104822b0384659806f017a1224068802d1972179480d410581c232cc03780bd020a32dc2458fb501a2329c08b81d8820b038465980c9002630d42098117196a32ec0a682d7079a11ec0408fd1002630d403186f70ef20ffc16b8fd1002630d403190590dc217448a18ebd1945038665c80e10285037616880dc81c303247e88013186a018c2f291ff130a328c65b803d050a11dc0708cbb04660b5c13881f321d632c40408efe81c3) (q (ReplayFast.packedGroup 6 0x207a307ca3106da4992301c57f1e6917fe5979224895f0f8c2518421095e4cdc039922c8bf314a452545e3824a04cc01a41a9872a06a22ecc68b12b10dde07d83768b97186c62042b7856e28ba082c6a30209166e079873e8b3301447e645958a5e410a2bec6a315ad15de30c89f2839b157c84041b9837207322a6c4d11f4915160358ade8a6b0e5483c452d8636257a28bc0eb20a514468cb910c89c7134474388ab032112de24790eb09fe17ac2ec8834895b016c76b44598ace16d2213c54f1d05031e33e92be8027004c0638413081e102c64040138026109c20c84151911109e6fc841b18fd004e0098dfa879b0fa42928fa886a704d400842e7902a3b843c9866523a90926294919f0f761ef43e3880327324752052cec9152a109c54480a514be1a4412482e706a615d454085171dc10d4e7648a9506a6109c54483999efe3b621a9cec9152a029452f83530a223b2454a83531db2200412484271512029452f85751502145c36c4353814a297c2138a8903e224bc7648a950a4a1c5a0bfc62f002d02961738ec9152a1a442138a89079a2a4c76c87ff1c7a189c40487c10492029449783ab111e224c00b8f3905322a042ba903f0b32166c31484ad06a64a041cc86fa814b109c54483cd1526224444a84590c4a2a3c351817f14da138c54084d90ac247bc2968ec9096e43c42a98a950d8210bc356880110061f1c22389f1031a14d456e823b0b9616dc05286870d16472c53b40a58c360e040528a2a89c7109c5448575096f0f34549842715123b24532417f879a2a4c22c8625151e109c54484e30a5a05fc5408575096e4fca296c24927e5138e94093f288b30f347648a950d221ab440386dd084e2a2498b8a92879b0b9c7648a9525020b9c2138a8909c629dc22c8a6d079a074c54084a325f2109c544839b0742293c34c8575243d099630c82fb04ca27ca271d3f305ce25aa22cc427079a1a2c2b5862f08b10b9e2138a890a524fca0bfc6a309b2151428f85150ba214f41f28521084e2a24253843d05ce3edc3f2817f0f2a068c3d084ef0a5e29da173c63f084e12f42908df909c629dc2968a950d220b9a271c19309c63a8c40c8d1d0346058c6c24545887a145c52f8427079a13644488895080a4f6c44c8553031a1af456e83c5077e0dfc7d082ca8a6b47bc30d8add059e027c068451787563ce498042498ae61a4412444b79526109c54484a7121509262138a8904921ac454a8529096e297c288c367149e2074274c39b0ba912de12484b7084e2a247648a9509d20f3477044e99662050430f849d12e5092625b824927e613063548604849318fc2138a89111e224c2e885fd152a14a476c88090f82207471f82e3121609242cd876d0df912de54984b7151e1a8c2608a77084e2a247538eed15291306549842720822a2225bc427151212a478844a18ad243fc84f449f825e05e2246c53720f511be2b48eb688d315a48804427884e297c10b89990316293c1b493f2884f11a45278367084d11a6350927688b324bc1cb86bf0c3627c2151c2a321e511362dc854c888f0e5c40a44418a6e16ba21dc567287d10ce29387be884f466c54a40138026384a1e6c9f1072e005c497425780be3aa412b41a9823a06a21e4c3f107ee016473e432986524c444cc837114bd0ef697783bd154a0db456543bd86be0d8c57c439f873e2cf43158b3e873f188c3128b3a871701ec031870886ef12347ff43738d46146a03bc48901ea01ac70680770e7e006c3519139209e2aa428c4357822a33ca1a9c1cb03922072023c58b008d06561cb808f03290d3631188d323b10d2e3f48642865b415c33142f58ad613d2179c5ab129d0bc626991830a5615fc81383d1065a145c0ad85b2854716b457285ae853f10941a5860e85373b4480881311f990a4629183e711c509a61f390de84cf19f4340426584a2095430c8f9284c334246b68cd11a66369c6d5843f0125096e03786790469096632586be849314a42508577121508ce038893c845f110c2208de8826f0f8c4df4127826e049c38d422987ce26fa110c0eb015d087623785610876119a103c0df25320edc8af41f9850a40aa0f9c06304fe0b4c77f41e987d23c220f0ce291c16105c64b410d821a4ed20ecc21720e5074e30c84e8821304240c8405580aa50820e6c0eb038b015405541b787ca16ec8e241b3950e22ea0d2c575228e15120bfc4a31dea12ba0a9cd45050209e4630415188be3f820a7c02f003a094a0a6c4a70c85052e30b8e46828b31642ca8c98806f04dc01b414382a60c6494b41418c320bec331411787de4a1a08ace1f2021044e333908c81c3055c29980c904d6404407084db0806146a070c0ff01c104162e184030be103fe02d805102e9038601a8123162d03261888234817b186c16740b586224044768835700b63f3201bc24d067900562b285b48013002466e8cd10536335a009c0c7082e322a008c52f2165003e07780a8801b186c419400b965e26d2004c0091b960a8c6ce400985520a7c6cd400788ce186c74d856108dd000e0048c9d002609640018007002630d407b8ca905a60b546528cab001a0044142800b194500360039123002630d407b8ca9179e000c16a8cab05a2329c16b8cbb05a6329405c800701a602fc0098c35001a39041a78353006e320c3704003800e) (ReplayFast.packedGroup 6 0x3d4035822f226e2ab2117c003024a03d439f41f582da04940b0807701ea17b438685a503ea22120a4c003024a03d42028e6d003605240aa8fac8293000c09280f5080a17b438681730a6612fc30b81490b3619720a4c003080a049407a8e6d003601ac06885ef028504962f785ed0e1a19842cd806b01e61014736801b02860342085c7912295024e35e8f7725290026035816102ce05b485d8093010e0224163800910e621b41f386fe812700d406884dd03be1462032c08525c1000e092800301e649541828e6d0036013c032840502da01ac56e83a507810196035840515ba055c1008172800701ac0a4800301e20774736801b215d000e0a48125069e09ac2f485ef00a21c34032833b00050196027816b021639b435a868b0d760f1407a85b518562ef45fb83b70c29000e092814906a223b4034870d00a205cc00180f509120eca001c35102e617b41a7833f0bd2093c001806517ee35e46888d3f1bbe12dc1178092849f2f3425b826080cb0a0c1278065174235546ad8d4b096e110c32084671389093e1418cff1b221d94197899a80cb0194154828300f60edc0e3904d1a4a349c23c8eaa800733740018ccb19a233041db81c705063cca0a4c5d50249042e0278bd302150496092859b04da007c73680f1078904963868db720920ac2034c053079e01a40928275134a101c87580cf04e200bc1188ea909c60e22092c0690b36014c386805100d60f3c1fb85ef2112134429786b5258a04d40928eef006a021c04182c70012219c43c836310d101a60298e6d079e014c844806b017e0314457840704d617a4399405180a2089c3778e6d04da450c03486a5017e01ac392831107b20d5a05dce0b1c321024714406980a239b403491430bce089c13686ef04aa02fc03583110e6501a60358051044e1bbc1368e6d017e01a429087790e8902e630b865e80d302e40288e6d01ea034c738867d11da01a403280bb049e0b540b58ce31bc6361c70d807b038e0edc39e847902923cda16ac051044e2c5c136424f817601a40288e6d044e09b419f80f50cfa23b46708e131b0a05ac68e8149209902ee0288e6d228601ac05f822704da170c476867d01a603d419f86a50bb602e4127806901762c5c0b58e2b1b1a33a4241807b0da1093e377822709e2095205dc40908ea01a409f80b900a239b48a1806b017e089c13685c30bb61a9419f80d30cfa1bbc12a8b1706223b7c1ac816b0d0e35fc6b381c70ed901a6028822704da39c43bc877d00d601447369143017e089c13685c3017202ec3bd877900d2014473691430bb6089c13686a501ea034c05f867d11da1bbc65f8d591aa634ac03d84830c8205cc08583b7049e0d3c1e984091a91093e1ac8d43049e072414c8f36817739c405d8d3902ca378a05dc0bb02930a642cc40bb8172014473680f501a619f447680bb1a9e35446948cbd1a9a05ac3208ced15fa0edc3aa86f0817739c433e88ed1eca05740b283af1a3e338c6f98d87034229e205cc22704da0cfc738867d11da02e42cc829902920b8c05d8f6502ca37cc16a8de285c70b8c16b8ce71c36362c826816b1a410b8e6f18d7519b605ac38b41499ce202e40288e6d228601ac113826d0b3203d433e88ed0292089c377877505321a9412a86f307ba0b8c70b84151bfd0b8e16b876b082a37720a4c0b900a2089c1368e71162e057405dcd5105ae34e205cc59900d601447369143017e089c13685d105c602ec05c833f02921c3c3bf83ff078e0d5c12a42e39ce21ddc17182d70b2e1e2c7b281651bb11e2e028822704da39c43becd3d0ef705ac58b45978eee0b5c0288e6d053203d47388597081e34ea2cbc2d705c602e40288e6d01ea39c433e88ed1eca057466c8dd71ae634342cb8041034240c23bbc051044e09b4738877b0eee35023bdc051044e09b414c80b90cfa23b416a877d0eee1dec0288e6d01ea103c6ab477d82ca05ac6988cc319de01040d083b71fe11dee6ac8f651bed1de6028822704da1dde0ae8b168eeb1dd46f382dd1b911dd616882d71b9d1a1e343904a8edb01f47ba4687810a391434381088ed737e40328de119c238446c282d708fe071c81e47658c82363a3a2c6a70a36490434287328e7b384c3208de28e730ba41778a408e6b01fc03d808119a91cce51d891486b31a941ac472f8bc613e21acc31106b10f7604483dd06ad1a1e343872d89c2137c01a472b8e561cb4499836912a11cb61b2837112811cae47e890906ce23fa081c04102051c96028825487bb0f743da4717a09a343a38aca3315a9170e35282270be209542e183568e270da455242ed93c2262c17689bc860f03dc1dd830688c7118c82947118e220e341ca89428e2329541c889248e1b2f842f2803304dd1c2e0438e7e8e130f9c57d46ff9c1e37343068e008dfb072c0ea8d2e8df70d1c6a3410b80d6013c08546f989b2146237bc1e703b60f047c741038206066c7f544f186223b4434384f11fdd1bce02f822704aa01bc0438e3706223b445bc81291fdd1bae07d84c48dbf422c58746c38cfe1a0c2f946c188d64a2c23246b3a77e2542350c0d91e863d3a340c4d1002214bc2ca85e3079e13d233ec0f11e8910fe00d8eda81b7036c21f46538c4645c2325c019004601ac5bf463d8d662482313c0d522e510fe21f86268c6f1344879462788e6)))) (q (q (ReplayFast.packedGroup 6 0x214c00c80250016149406386910d5a20043cf88090f82201c3c2806d095e239c009923d109a047c08c917b1882214200cc34510a6009400981f500de01b403580230032030409e816f03de0eec1aa80710cce1a5401381fb10f501c6036806f06aa2cbc429852500e2131c2b9851f09b215d406540c1965e214c012852503ea01c4037806d00d608240b78119004e132428f8573103a0e6c1aa8198804f009429289748017002c012c0c710b9002e038806b004e0064012800b1d9a0d5c429852907ee2aea005c00b004b14cc429819b11ce031c08f85210336239c0638843049e009419b888b074900960cd868d002607d406680c100e201ac0138019004a094c27982fb030600aa0cdc521033606660cc8363018e210a0ccc0c7107d032e67a888880170d5c00540138026066429080cb093a031c0fa81f704b607bc10b8853068a167c3dd87bd0f3e200c42e8829109e45e435642e3823a510a12dc06d00d6008c00c816f068a04f20fbc1f504120f140fa419983ea01b40358b3703ee004c1ab819883ef032c036864a833348848108a3e819707d4009849d018e21740cc8853244228fc294902118820f14427885103de132c67b4013868a01c4035801303ea0484065419b80de01b41aa8e81067d047e035806d02de07bc0ba852110860d8c12d883e819707d4035806d02de08240f781f702ea1484429811f2452032c0cd825b86720e942b98398833701bc429811f00da2cbc0cd8573199e096c96b91af098d096e41883631059066e08f807100da0cfc28f84c903360d8c0fdd2d71061066e443887b0d2a1ab40cd8800802748a400941f783ea01b4035821702dd066677981f4823f07d408f8f2f1071047e46a807100d648a400981f5023e04860b483c4823f032c08e90c71135032e038806b187e347468b840d1885031e0fa807100d6031c0658853023e1af40cc83bf078a07dc09084a9094623cc464865f0ad615bc2b092b711aa48a441c801302d20e9461f8339023a226a0fbc0c7023e07d40cc83c503de1aec0658853093a28fc765856b11be2354265852319ed066e3cf84cc833306640cd865906b1066e08f80cb10a6031c038806f03ee128c464856b03360a0468a419b8196214c063811f03ee128c464856b11aa148c2b788390d7a158435d923303ea066417d83db00de01ac0fd8c69189a30dc0cd8197187a05a462841fb8196214c063811f03ee128c464856100da01ac13c81fb188e0d1c22188b083f707d40cc82fb0032009412941f783ea066417d806f00d6006401281f718ce09e41298c5e83ef01bc00c8025050e0a041298d968333032c42980c7019a030403784c511e612a40cc82810c12370a0ccc0c711e6032c42984a901820334262806b0c123252090c2e300de01ac6d9828118e5047e037806b023e44cc0fb83ff0c11047e037806b0032009408f90a7247a0ebc0a9411f818e01bc035889b03f60d840a988b1247a096a065c1f5023e032c10b83b28197031c08f88f3096e20e406680cb018201c40358023206a15949288567024223544648013094a0f8c2d382e321b635f40cc8d64823f031c25b883903ea0304038806b0032047c2ae856524a2159c46f88d5119202ac192887520e6169c2d48012864b0f8c0358397011e4704192841b1871047e0fa80c7004e00641ff835903ee48f417d8f01214e1afc46a83f723c6047a25bc1f5018e009c00c80250ad208441e283b320e621d41298359048248f478086bf11aa0fdc08f43b380de01ac00c80250c12054c1d98254818f031c23cc53306ad11d6302802a818f0d144298369018e229c1b7887b0e0601b476c8801100e20243cf87850f8212bc45284750ae615d489283a511520cdc19c856102d20eca23aced90ffe38f434881f5098e3e0477140c786de01c4037806d19f2032406390c307362b6c44543458a5e0d1483a4443819a032c2c6833e87ff006401281fb04c2094a1d9c1f5003200941d990a687bb09dc5a643b3878a0ebe1608252874b01c4036926085ab185c853425b84b61afa0fdc019274507de16a8281242502ce0fd80b303ed0b8e037806b05120b8a1acc1f500de01ac00c80252266485c0a9435783ea01b4035821702ed0d461f08af4869f029c05e4345826a17fa19fc07100de01b406390c083eb07d41a2834f0a420cfc1a8836706b20d5c45383131d26431c87b823b023220c41c881130ecd0d660fa835106ce0cfc1f388a706af14bc1a743519d920d3c29083451d26431c766823b023223541f38ed309dd0d3e1a288e700da01ac0bb834f068a032c011820b224a15fc0c883a925790d3e1a2806d00d639da1a2c06d00de3b2479f831923850cfe0378a3c85c709f463342d580d6484c13c827584fa3172130c619214d093e037806d045f0d141a18d36841b1bec6dc41f591821aa40fa88b9041a392c43f8e93218e3b3411d8119116a149c1f385b910de1732106c20d1a0907d6037806d03ea512445041f583ea2302106c8c10d4e22840fac369108d026e106809a829336bc1408c6c824b1a0c33f86850f1a17da03bc6090bed00ae0158069a4b63b9c646402b992a381c2068e14801315b427e40038006049407a90fd0006049407a84050bde17b4034870d00a205240b0816d00ee07d4015801b010600220fac003029210140b6812503ea) (ReplayFast.packedGroup 6 0x47bc1ac834f0476052a0f4c53310d9052e34a88751c9d02b61b3814b0fbe0f3442b869b015a205c0f488310eca10943b947df86ce0f3481388570d3602b4749823b0846052c40b93ab0ee720cc41887df07d246f2056c20b025a40ec19e8057015a11143b9414b86ce052c1e68857102e07a640a879306d2221a0a5c3cd10ae205c34d814b0a6620cc418887903d21d9243cc55d204e15fc9ed85af276e431a42bc367079a1a6c42b80611102018443d48578d360d9c743869510f221fc88c469b86ce215a2e0c5c10c561a6a443c9b321f226c2440c363102a295c52a879321f121e61b1942d14ad215e43c869510ae1ab41b4888090af1a5442b88009103149c4d948578f8e3ef442b41e98996431c08c81e890ff1aa458d80a090f321e41e6887b8de20f849824879879a1bc41f085651d0e205c345871106c6493453091bd084610948139196879b0d9c1e686a90c2a0f3429486a91d9a06ca43ac6a9036614949cb48738a2e05e2427d1f114b50f361e686951b42393a1e6c84f0d2a1aa40d99397079a36a2427c6951dc23a1c34a86ad10021f1c427419984160662436c20b08b12016097880510d30c7c2cc48678e4a16d242ecfbd272d0c7e18f829510b30e24246cf03021102861f286cc8013082c2b481c10142440c246853723ba002242bd2cb159921561c8838d125509862ae826090a73a0c025485187220e34490484fa5961c42088c111067121361c8838f1219211e00b8060908714dc23442058aba0812332c6170cc9127e29b849e823f149408f4025896a0092070c6a301c114e63538538907f018c77f41f381be07ca103c289040d07e601e81f8826f10f409b40e381c62e8a41cc0df1d89142e07c8d1a86db0db469a44eb9072142a26bca2d09ad115e060845709d520e62938a22906f24cc1cb89f6906728241cb8944906320c44a18397140d20c61c78391122120b630c8f0090531614068481986d2206240fca3507260e344c1481d971227a41c78a5690372a841c8893a90334dd45284817826a460a389ce390e2626ea406c21702f1202e1ca893e90074ddc1ca838d12951b0e342867f0f1a1b0a3ffc18d0ff6155c34284548ff706342ac47f78096155a3f8c24d1c111bee18986fb218d049633c81248fd3042474f47bf920a262404789c286db0db41b1939286db2a841b68a4c8b071bdc7b683c0840b08142c147bd840205da3dbc66b0b991c3632e83bf0e1a198a151c57f05451d163a282c8835b05ec0d647b58c3640822ffc68b0bfd1ece29781fa819b14dc06647958a6611a23c8c6191e060b2416586792526254a3c5c55d214d052e346812d02961e723bfc57b0be51df61d1847904260ffa2fac633080a17d23bdc3bf0782080412d477981d207023bbc05700b607023bac2170edb3bcc1e085af067e16d23b5c0c30609160e2c185b0897712ec259900c8ecb282c1cb89468eab33ec025474592a60b2a3a1c05302e9050659881410b2e4be239fc4b90962034239ec0c5019e086a399c5650d1604bc1058537001216d492688dd03811b3e2ad86cf066e1cbe019802104a51cb63489168808f1364023472582e605dc0278e5e8e1b165c1e240158a6e085c00a44fd818603142c643ef874e03421f6c6b90cc504ee09d870c83f715ac0fd84f709ea0fb42cc41fb8ad613540fd859907de13f238dc56124da154c04c85da8c6f153431b47179f3e13da32ec6bd0cb918de1fa8636833f134c0cf470f83d6034224fc20b093d1c360948034833f1a2c0cf8f4a8e170c4476886fb849e0cda37cc10d024615b226dc4db0ad90536311814c8de711e426b42a389a2159415146f18a5618da151d1830a560a8a377c57f0df11ad630b8c4088b312d422c414b8ad2082c81d92930296403c07488810b611a1e053856f03791286311807088d308448be84a108d11a062b391ec84ab0b2c742805704a9199617f8ec2878703ac1e1464b944a005a324c3e1023242ea320c7c50fa242422ffc4d10ad917be35e82ce8bd304d4768430985920b3407683088bcf0644084814f067902be07680ae8017002c3854065801601922f1c00b0e89176e005872c8b87002c39745a980163ba22cdc00b0d0112b600584ac8b33002c2f1459780161d0a250c00b09410cb6005832c81c3002c070410d801604322bdc00b0e3515b60058836824f002c0934539801635ea279c00b1ad502de00580b689e3002c4b844e38016280a26bc00b1561133e0058adc898f002c67944b780161922257c00b0a7111e60058ffc862f002c18b43eb80160faa150c00b0541110e00588ae87ff002ca1d43db801628aa1d9c00b23a50ebe0059134874b002c7da4399801615ea1acc00b1f650d5e0058fa086ab002c827434580163fe219fc00b1ff50c960058fd884b7002c757424f8016205a068c00b01a100d6005803483f7002c26b408da52602320fbcda122c907d611d93aa833742143564199825a440a0c1c28918c9047e1f483cd0cca199c26785c8819b12d42b38f82818f0eb407586c1018e02a2065c68d0295031e0108e828183186c05382cc80e31b74828864480df1484942406d99fa0672035c52f21a1009e1c88962804b185c73c402387da0bd200cc00b014e0d3c17e856f220606fc03284b1001a124419e804a80270d24411400b9d9211e41a280c7109e)) (q (ReplayFast.packedGroup 6 0x524067858905b1033e6c083390d0a19fc7aa40af82b2033c33082fb11b23a4c863805b015e101424784970802131c75086050bce196c81b40af8cc205648638e9306260a4c33082fb02b2431c749825920920eec1cd8471029202bc191849b0c3e193c74e82dd02be1f9a16ed27b0e6a0eac1bc425991b205648638e9300b6412476681490926048c7b4847503c71a8c2bd85fa82b3431c46c877b02b2198417f82fb11b203447668149015e0eac34683bb03d6078c9ed88990ae2429c12c83f10caa078428384ff0262048c3c6877f080e1cbc0a9865082b3198417f88d901a23b340a4877b03d6078c0ac889905b315c485383f10caa00aa0acc2fb11b20bfc06889e702b219fc0f581e30d9e10da149c0cf0b1208ce084924684471bbc11941598dee160c1d7851e8293198417f8fe5110a05241dd90c702b24eda0a4c66105fe12fc23884870cb20ddc442868d0ec23f9424e82fb015e41247498313218e17d408c8ecd0ae214f426c88991d3a205c0bd867b044614041e683e107e60f1c0a48c4905ba0a0414985850dfa0b641c58ccb2012330216cc2e105b23752149c90513121c7c4e141498ec215c429e814884471d842b8853d05fe12fc23884870cb20ddc4428fe505f602bc26d83f3078e0524031822305020b72111c06305ba088c14984131b12387467281cb07150a4e3a587bf19d5088e93582e1082638c20a4c2ff097e11c4243865906ee0bec05786ab029231b4635877304460a4c3a3878f0852323a355cc3b0d561efa330c3c504260efc0ee88d906261df48638e9302d2056c41487e9080a125c30286608fd3147424c85890daa1fa2414cfe5110a14723a5ce230e9637423fec0c506091d8632b84bc8b0f16d42d9858720690ace1cb808f05651c2611680948c071f9c7e281e089b7180c55d448186fe226201aca0f09b600d223bc48108ee3222368c6050da10d2e34c834a83c307843848419082a3252384cc870836381a382c705094612a44e2470593ae12944e0465d891213c22cbc3c50b2e0efa32dc6bd0cba196c50087fc8dff152c1fa4141828241ca37dc0bf06091bd664c82811b891b4625e802a8d3701741fb46518452360c6b48cdf1fda321a0a0d16f02810de634d8ef906f1052632b86510292113e22789b68d3731ac6368c591876312c16c80d7068e1b421bcc6fb0d360de400280390ec21c14496927519810b7639a8cd31b8a35c46e08daf1b8e03540e5860d08520b7437a43cd8dfe1aac63583cd190e323464d83e30e111bfe414828104521bfc6fe8e0f0ba6276a414cdbd081a36fa40dc2ad0055205e02d8fa68fbf035c78e477385b20b8463747098ba61c223b2c2f71f3201d23b1c9d52396272a156c2ad07ed0d6e76883111c5a057c1ad474b8c1a38c2395c4cb1e111c4e15a8e9c8e071224375414982921aaa37dc2811b7e10446e14149850205246e3860d1b811b9e14482870502364a34dc3790ec61b9c94c86270d351bbe02e805f06791aae6478c6d0c1a326a34dccc90822331a301d1f9249d16167198dd30c1a38921a5c623069513de1f3886f23b513d62518b1089e31bac9b483c488af1a342fd904b1dfa46a21e6cab71396097c58f422582ce4582101c6a70a66055c3774009825e0022089d1170af613c2023c04702262a8c1b889aa8227044c27b8da12755044e08984f70d1a080c02383cd0b0a13d4056845711b20c4c3f890c70df61c4c4cf812309b6089440d43cd808e0f3422b86031532199c355874a8c073ef41e64585833206c227bc2030d524e5c3488fbc8407044c40b804702263a1c101887a853b011c1e64113808e044c54f8371134d044e023829d022613dc1e6852527563b8411d8667067a046484644f7879a115c9aa8a9e88af1aa41c88e590e550f3654d83711345044e14e80c702250a76354829d272e21d48f5429d8d5206cc2948113053a4c14178c3e102950a760898047219e1f6c3e388470b7647648b283e10476115c101c85114860e5449941138406011c27b82f106e20a741e686a9275608ec19e81190e06011c7708113134513de7668202879b3b341e644f5909a20da1e6c2f1072224e449a811f126d0bc654f8a99023e2a6a14ece590407011c10182f110a21fcc3e5829c85e33a1c35481b31b52047c9cb429da59636a2101c0471532290c1018933072a461a101ca9f023e3a1c54d404786ce011c985419b8b9219ac276404786ce011a056c53308b245fc79a8203042a20a2023c0ad008e031c0cd86951f79066e1b489b2818f15ac1a94047808e031c3548363077a0a744f240c7815a1a5435480c706c6220c42e852f09a215ac27b87b305e20c7a0a5c52f09a20bd2063c6950d523a1c42e4047808e02b430b83cd029614cc2b38459096a180c0638f34829701840cd86950d5214bc268856b09ea0f840a543cd808e02b474381e9108e066a1a7ca59072a251a023c0ad0c2e1a5441780470a66116425a8f35040615cc2c283590cbe187c3628b331049011e1a780ad008e066c34a8fbd260d066e34a86a903350d3e05680470c2e14bc268856b09ea0f847808695069e4c12178c56b09a213d41f086950d520bc40a5c14b03650d3e427814b8a521b32023c6951d0e07a4023814a833706cc94f93968297029c30b86a903664e5c43a91970996066a023c82f008e) (q (ReplayFast.packedGroup 6 0x46641cd847910561cb20f3c1471d2612fc779821723320e6c1d183350a420ebc7b385730b5e16cc35d86590d860a820a3ce93097e466477982ff0736085c19a8521075e458c2d984b30e4a079c15081470d0a19fc9ab43359db20cd440044d586de0da45228433148d0cd619a92808047135401144f187221b7a061c0c30f21139605f871a898f183c38a43018602240a1d0c3a125f10cd68e48334897f00542b2868b07323bcc32b86fa8977096c1dfc479077d126e2ca85e5046911d629383e308e9125e9b58a748927124c1b888408927220c1b7884a891f134429785c2891b15948a644758db2200459186ac88e3149c98344578d522192214c7d51de209ba200c6230fdd0f6610b815707b214cc737817687e7134429786a702ae3ad21ecc2170a66055c0b943d3859e145c1e243c7948a0f1c52543cda156291a1e3c6910d5a449c0a6435b90320d6a1d7c52706690e3e75d8aed132d0de61c7836f06c60de21c7ca1106d217e21c5c36914890de629489a686b726b41b1899a866b0cd41ca839312250cd64f48397124d0c5e2948a8a862b14a453443098a520c0448b839312550c061cb839513d90bb63c4862683cb079406842e1a05a03c40b942dda29e0c22129c25305d90b6629790ba84a71ce457c873904a50b563209164855b2b5457b842515d50a4e1b28ac684b30fcc7fa833a84a70bac50a424f9ac60cb2119cb1d07d22c32057c0af162100b621285488037006c01683f7157d05262dc85d682771344011813b2475033e0678a15019e0522113c61f23a1088e1c18f030751087601c820683c73da473e414f8fe6437c86b87cb09c90316062863a824b0f9c09241498722247a05dc0bb0292381c2078dfc829310542058e148253188c594412186020b2208ac3e507ce2bfa067c397071e254205acdf518f610446f940af87d22ca204acdeb04fa370a003d0c7000e089474940079cb2001a015c52b0de20f4c31b4007800e3bcc00382171d26001c01582fb11b20f04299817902ee0cd402d84bb012900ae0038ef3000e466c749802b0c120934340868d056a0b0485390f50aba02d48638335015d02d6853868d1cce169c30140af800e14cc0bb936f071100ae0038ef3000e00ac299880c80573a4c003833500b600ac1dd830501f60256952814f0a66161c1c440778a561bc41e7863680574664003cec9000e0e8485f4007800e02bc30b82d500ee2364386860511b201dc01584050b5101de003802b015e0bec46c807721d6025419e83391ec2088c05a8466812b01dc00382fb015e00ac76688e51d26016c04a80b58e5e406a04ad0eb055a119a03bd0c7000e0bec46c802b080a096c37b80af0d1a239403b805b066a094c100870902ed01de20184050d46236430b868d066e1a1434182230f1a087432c83771069001e0158ecd000e01dc32e90c70c0e02d402d83d5012902d630388d9066e0c541118131098e100427880958242078203bc8d9218e00ac2028ecd00ee016c1ea84f1066a016c201868d049e1824129822d012a078203bc40304b1001e0158ecd015e1c0c05a8007067a0ce477e8f610d06088c23390eb1ef63e22003c0af1d9a00ac38180b5000e43ac7498f6100b601da05ac01b0106022403bc3d508cd001e0158ecd015e1a34351840508061bac12c8f6100b60cd403b8fef000d01de19a805b1ec21014375868d029e0ab42b6846709b23a6a015c0af0056185c6208077078a02d41df4077a18e3b3401580af11b201dc17d82ff1d26016c39792a5019e12c437940cf8c0a206a05ad0c70c2e360495b89eb1d1d00ae46c80770c0e3a4c05a805f049a00ac08a80ce816b02d486340cf878a39cc06741258d221d9a05ace931d9a236403b8607015e02d41fb824f0056136c0b483c5022b1ff437540b5a58608ec30380b5226604540928ed910021f1c8b28762824b149c8ae411593c2273c4ec839f200502d619a8607016a3fcc37591ef046502d639782b51ec2186c19a802b1ed249b4246924680ef1a8c05780770c2e310405a8339066e016c77e8115005e08b40f185f70c9e18cc2d440b58d461a1434180b5165a0804067833d1dfa3dc42fd40b5824a1a0c1e283c10c9e115a03bc6a3016a052419c805b022a08b41138076822b1a3419a86f8816b052419b40af9d9202d48088a1b015e12f405a90111da20454149812906221a3406485eb09fe1794301412986221a9c34683d909a204a474284ad240210fc30485eb285e14240f04293816a1a9c1888115015e12f43468ecd203a00ac0578608816b3b2405a415982b2147a12cc33702620c5a05ad0c704b20b740578ecd0526016c19a82d9024602d4346824b240200b41ec8401099e141c28987bc85b30fc436842938c0e0b6414942dd815e1a8c16e833d06723bf434186090be63dec09242dd9d9a02bc25e860907e20a4c16c805b066a048c16e80af097a1a34301809511b215ea16ec60900550b6619b8153062a09b205ac7fd0169096612c83390d1a02bc766867f0d0a1824149878d22650a4e25e83f104521c1470342599d9a02bc25e81310c120f140b4860282b3057c28a41498c12049205ac72f080d02be764866105f602bc35380b507761a9c808835b1b2902be0a48ecd02b202bc1e08259080a1004863816907e618140f0425982b2198405783c11d9a) (ReplayFast.packedGroup 6 0xae74385e90d4e01dc015819f062d044e34584d302264f74296859882271a2c26981170632044a070c565041604bc3bc849e8033006446c80191da24044125812300b60c443468a1b021a15b2060c4dd1f9d020e04380830595006636d80e10032124c0ab80c10a6603fc3f1852707ce30ac705811f0d36017401984030bc5047e170817481ff15342b2853904d6166a060c6a908c2006429480c10fc6472c86740c18d521184249868b09a23f042b9852d04921ecc2634069852a2c2200cc0e10032055c299849301fe01a430c80c10ad2082c43340c18056047c22c4069803214cc24980ff0d5201a474380c1069e1f8a034c019091a093c155869305ba3b9440087c700d10b7623891ce8557200ca168496849f0f9c983849708564a04312841522e1047e1278f3480d336ec4018ee080331aa41a88e8708c2047c3f1861b014e14940348ed9100242143e3879f0cd60f9c2e693370476046400c406986a23a1c08f80a70ade186c3f184930326038414c80c1014203fc15587f502e20f9c034911f190e0dc41b785cf14c1030630d80c108520b7418443518d520d8c1ad835086c7124c08f802b0a5e03fa1adc56b22990c5e7e08595092a14bc1f992b503be1f540288d9481c30c5c1ad901114362364070435b862e0ebc354849306c60d463f186911f7a0ca21a7c433098d0c5e18b8311066e092c768805b0d1a286c46c870b021a4f7218bc317069e1864354836306a213041ad86a90fc6115c1f386910d9a0ca207fc157014203fc2218a1286c7055c29785950c0a126c201831b0886123c2cc874286b70bec839853f04261cfc51380d086a30c5c1d0811e869f45bc24943178d52182208fc6a9098e118408f87e286130dec11a4301880a0342051c3f70d36028a155c16b02da440a102c00703cf008c3ca80231d0e0c040f3802306ea08141f382aa86030e3c102811f07150bc6743802283cf079c3ca802285570814178940283cf005c01140c5818a248a0dbc12b0145042e55e8c14814300cc9a44023808e001c1ad80a10a96079c290802302160d8c05281b7072e0da42b583ab062e14a41a790b3111a21a418041e782160d8c052835b0d22079c050410b81420d6c085852100460e5c2b581b709a242cc2948717115a0f6c402830882170d6c050854b07564a0408582ab06a10c261cb835b01420c240a5944b07c227fc745439781420d6c2b5868b002a1afc22d86f086b70d6c00383630d220e5c102435b800e1a441028fbd06a10bc61028525071d06de0238007014206dc8ba83990a960eac1ad8379078d079e17886cc836f06dc00381e6879b09f458341e787560d6c10281e7071e14941e3c2ab078e0292155ced9100e1b7440087db0d22393c31182ab218a190c1418b9083cf085c0f38871078f0d8c1a84205879a0d8c4a641b78142158434886170d6a1afc58081b7071e08141b183979f7a0292102c5251db2201c34880a106a2393c94f823b06560814786898c86a34d6c05241b783b206da1a7c623275610047e98b9122e10c562bf92dc836f158425a81b7042e3e0c30f85b10a4244f2173c4c91fcd096e2118900840b186c8b782fb0aee2ccc04f861f0daa2cc4258845f1fc211e433c907100ca0e120dbc4b5040a45fc2b386170cca197c360842d04b5042e4058a508143011c00380a0806300c40c840a18716011c050802b047606dc015823b0d22029472783790056042c5dd8398836f0e547ab410b89aa10cc4c940a18d5e0d8c1b788fc8057028408582e700564044388402b8216404405082e7036e4c0401592cb10aa1f3425185290f820ed42cf41b781420b9c015884f023e4c1c98084a3049206dc2b98423084a07341a7402b81420b9c08586a7063210cc983868b00550b9e18a82e70142183a173c10b20220b9c08580a106a23f042b984e91ecd0d4622b928085cf0b9c18ad01102150b9e0858077014220543c986a90fc643e4194407780ee16520a3c53d1cd1042e02380a18db60284749838a8143001c1738147071e0d6c08f84a701420dbc1b4894d014a0f1c4bc834d0a420d4452440a1828e042c259898d0d2a02941bc80a085cf3a4c1c5810b028e0e3c08f82e706de0da44a68921072e278c17d86190aee0f4c83942e7828e0e3c08584b311f625341cb897f25f2074c1cd899506f24d82085c14709fe404420f836f02160c54940410b85ce051c27f9011083e0dbc0858a8b0d52182425e84a521b60a0c6d542e78a520b9a085d44b083e0dbc27f9011028e0e840858475a756029220fc14709fe404420f944b0a0d107ea2585130532051c28b84ff20220eac4cb9281102a1e4c3d0847513921b643f588150f06275c35485950c1212f41fe870507ca468420f90db1b5618a441c451789fe0e84289c4ff028e4044a25810b27562752283ca6906de2702280c5b90f261f0c9bf90fa87170e2c1b78363134113fe0a3800706f24a0225fc11905b10f4e1e981b905b111d629283e9232a240c3358e4c828f051c1d7c3d91de5051e0a383af1d9a0d6c10b8015093a3b3437883e103ce0dbc1b1834d13550ebe00383af08ea0dbc259c39506c623f223ac94d08660e2a1d7c3af06de0d8c4d0847513450ebe4a6847507170e2c4c84335848a3d5a17fc9492461079e43880a4828f0764749814703ce18cc30f8ef305fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8541108c55081e315a110c4110826363210acd8518a6106c6c3420d845e08320ffc41b082637c20f4c1e7159502de05b84990b61078e7908241064e27d20f0c38b256224c20e7c2e51de506de31286991c7a1ee497683430291066e0f583a4832b14ec234418b94de0d8455741578006073a0a6c0030561050e0018205008d048e0f0901b09b5047e001836c822f16ec72190b90f55044e33c8388821b0e543f94105964a191a07fc00714a503362dd8e8880e3188403840c1848226ba054c56b01522762058c361158902a61a98a8d06c2000c56240a398ee103c63c4085946e0e12041c4990e75018618e80c080133d34110800880af1cfc23540198e7e46ea001c00311b20062028c623029a191446682e50c36020a00cc0030d1a00647689011049a092c086870b27ba286a012c9bd0722242200cc061000700647648003113e21841b5811f11890026058817880073b2400c8051010a015c001820b0ad2002453d83e70146298c054802507e2033415583b517664932066c5210b6a055c39240a994f60f9c54b81ff01521fac3e381228153191403bc6230149000e00c8ec900a202141d78b0b000629ec1f393050149000e02b82151d9200640428051075e2c2c4ce8609152e07fc16e8a910d4a03fc53d86d907ce0aac40a916d0fd614843d085b70cd61914276861f02ae04642f885f3020a000c0ba405780323b24028899d010a09444fa824100ae01dc5318b1305d20d4439980cc80ef0214105818a80af00647648051133a27d41208251010a24c4958805714c60ba40ca8a6f06a202a4066405780323b240288931256226744fa8241010a01dc02b80cda26229ea03bcec900a20064042899d13ea09041288a9705d60f641a74057819a01da028c085022615a41058ec901460064028873300ae0094263811507e200647648863010a0c24195924d0a66365488a8bc2804b1864399820b014e12d40db81e30049015e00c8ec90146044c04280510e66218c58980570612131a02bc085022607a4028c0850226082c76480a300321824129800910c6015c08a819b0656022c2998d9500a228f202bc0191d92028c089808504a600242b4820b014e440c0de811910c6062469184cb04920cac02b8ed309d9044e00c8ec901462c2c0a18113022e085630c8f010109045e00c8ec901462c2c58a8609022e050e1248862822f02147648117098e12941f2834d0651045e07f835a8227006476480a306221acc585814300323b240518311161602142b28537022d02a629b8617096a11640fd8f35042a0cb400f802f0c0a02a408983ac84a70c9c128825282870a6c43140a3875e0212045c11507e23692042c0851d92022c18d84610522006414183190d4e3a1c0a18a7b0652028c26390f90f8a1f4412d8a850aea3d1a051c73f001a41a4025849107a212bc0514283810a3b2400c808b14c626742308931161607c418c90ad07360ca49d586d905062a0a045c31b1d92021423082910032022c1948319065e38f43d387d10d4e42b40a1839b04b6348c2ba86c90cce46e42118425098e1cfc006425b8ac606241c4825b1fb90cbe3e291650656203a045c0851d920a4418d861908c2006458586b306320ca49d586b70476090c1978723137a13c49a181f102f6022c1c282cf07360b947a4431b9d92006418d899d13ea090400b83c686370214764801906224fd4194431193160dac50a408585223b2400c8085074226744fa824112360f1a042c91b05223b2400c83a101090a6e08e88d0810b02141c5832727561e6c1e6897a810b0e2c04242919d9200641488a97133a0c447438a7b05362a32188cec900320a4454686db161607fc86e8a9685372b6c14d429185220c6c7648019072e3a1c101832b06322c541f9818907120c4419443f39d920e3423080190a8641021cbcec907e6090c1cb43f39d0e3b2400c8249139d0e5e9d583288637246c148c6db06363b24230801916160e5c3f9881504861f2c3d0829086373b2436d8019162a2c2c18d84610f6a1b6426387eb029a0ca21e9c2430f350f3608e8b2685230a444e7431b9d920064128831b152e26744fa82eb04821b6c1a843c792624ac423a43978f3601342de836b023a24221c5d2b114390dd608e89ce86c728a408e891e86a30c0c1a7431b9d92006412883270636094e1818253069f18246ce431b80323b24193825119e21a943008635073e36b2042c3270f363a2c08c8084862f0e4c46843118516188c16a430987d2066a170c52305350b7634b86250a021fb4322828307990aae86b866b22d90a6e1f391cb09521e042e78420850f027c07e427587ce053a135c26b0dce09d462d426b850609e41438c62849f3f9c1fa84f884930f9c0cdce8b102a0cbc3c987a1033508d61f3823480af0f9c101400f80ae003a11ac8150f421fcc3e585c90cd61332101cae1071a29ea0fecaf9071a2a5a0cfc4a90f0d05ce71a84f5167102161f082d8803300640429303003223642494123a3b2029208fc0852605045e122834103fa1e6a015c5670ee9006636d80190056018614d80c88057006401587e3022e0184a164117822e1a441018533003200ac3f18157041605cc08c811f0e3a132c29390a2823f006401587e306e2207ca164117803200ac22b928112d62072015c02b06b61ecc18d826b0469) (ReplayFast.packedGroup 6 0x2f720bac08100fa01fc0788ec911c2047c46b905b0f5e209c09286db11662b3c1cd87b10e4601ec29a883b041205d483888f1221223d20bac87700fa0e4c6d1412580fe03c4764857511c1047e03f80f11d923b3444e88e100fa020484987a71d0e20ec1ca880e81e33b24474407f9d9201fa051c00706b901fe4788007014620ec2b188e900fa020400b8189221e026c459869900fe23d492687f70cf22ea422a849109c501fe0c4807d010201ec03f863f0c4603c461488cb0736029c036896d198903c6040807b00fe418c84d86128147028c003889c81470e5407888770d6e1d3405140f1872a047c07888d6823f01f403d92a681e3020403f81d311ea421c47840a380f601fc96d40998006081405186a90d22026412081b30a4a08da051c0990006081414e85270006008c3ce823b01320814092829c8133000c178406b8c2e3de202ac7b5005300a409a814c80930f3c1fd4029a3063a1c00184d10a5e01ac16c802902f2014c12783cf009213f481640498a2a4e2433f8339074a131c226811e80530b6429791831d0e1344014805301e20584127821b079e077c28e4029a3063a1c39e82d91b6a10fc035852f0052015400184d1009205d40c8858d1d2a0ebc12783cf0a2a19fc04240559d0e40e429783b500063a1c81c81b9038a015409a84c7065a0fec1e7844507c20e9429780a3042a0ec40238098865b14bc3788af508c213f4196857509460e2c71343b590e60b6212ac25505910ebe29784d100421c5c24786bd25d500c626b8031070d0eb67c982ce874b008c58543a185f618221cbc9bd121207c44ec406980d2005a1c7c05f049d02f61f883f700b202f21c5c38b08321054649438b9c0a106c642402980523a921b6c39526090dae3cc87e484b315942b3825886b70a14149418387ce060c63882811b61060e13e818286431a6c0b7402f83fe000c102811e805300bc01481fb1fad0c762ba8d00861f09d4764830e853709d414d899a84eb09d408c8135139a0c744eb8523000e26ec72c8907072209a213ac32113c20c744eb8007137639644838391067a0ce411d867f1dda2734291827486430c8400389ba86b3000c31e400f86d6003a10fc21f0ea90a76001829c8537000c4ae41e781f20a6a0abc1e702ad0d460018ad0869f0c9c54b432f80062c02196c0030a210cae03d87de8653000c3b8431da336278418e89bb0643000c71c431d9d92001c187c32713c10bae63e82811b710ac61318ec9151909de1f28cd123623692131c003071d06ce00182050365096e00183611595094e57c831d0646003c4f042399e8a3a4a110cc17081a3032060c0c11409087e0058852834738dc77e82c8803f000c4ef801f014906761b08a84831b18ac2e084ab2751062e4bd896f084a256a089c5650881034e0c589c6803f0d845644019845e294a007c36501fd002e00580190c2e003c2b0818901a5003e00c85610c2e429c005891d003e003c21380d38d7e19e474f400f801600642b08617214e24748108617001e05c4232401f8ac2185c853804b003d003e30b8171001e11b200cc5610c2e006406990a7009610bc21390a081a7006472b856101a6044c25c818d04b608842ab41138e7e034e30b856108d6002c00c81130d8203b432f8663033a1784069855304721392069c6170ac211ac23280590032002c08986c101da197c331819d0bc2094c0c785fd0ba2074407580d307c23d34853863f0ae61afc158839b21d223e40f181a30a9604f20d1c21f176e2e140d18f66843f087c187841116a1087e10f8bd708222d3210fc277043e0b4c13187370ea603745a7841117c50ac635f86790705096e0c694330ff5067630b846b11de1b02089c1890226167204cd30515ed007e83e85528033152c2b08617214e006400580990d7e19e499584550b7e10b42a8842f0cf2115433c8969003e021c39f83f723763e1c1ff814c8133153c35f868d0095006630b85610d7e021c30b85610cee1fec12d86770ac21fec00c84b109720e92044c6890d1a053200cc677033a002c2b086170d82119404c868b1d520a5a005c6170ac20cac00c87ff0b961afc417804501120b3c164809f00161cfc32f40898032185c2b086bf0b9620bc3ff832b0aa2022415d825a8113011433c882f0c2e0b2c1c1809f068a197c25883ef08f20ac200cc32b0c2e15842a7842d00321afc33c804508aa0e241d2809f09720ca200cc32b085e10b42a780890ac2185c190845507120e941ac809f059e006400e82ea86570cac2b085530cee3fda195c5cb00950ca630b82cb059e46ec14a84f281ff000c5298e5912823a4c11d8ac90b7603fc55383911ec503fe00180fe825b04b43ce820b0ad21ddc811426d800609b2193c1e70d520c7600183bc8637486c11142eb8dfe05c2174c00305d22acc17589c886130e4498242e985d22b62175c00706c229ca174cab306ca2722157c305078902c654680b113b10aae6e18e2f0ba6385214dc5a51109038e40980e30e9d0a4e15482ec85232e2c35f428389b212b212dc73f24d9079e00181e684a7415411c85da84934c7454b41ff93ba07fc1248af284971a642ba82ae83ff07fc0018ac706c22772124c003052507fe0038a90816b0f9c53340a3816a07fc05142238626088a120c003272d08be4a0811d15710886245870e842b)) (q (ReplayFast.packedGroup 6 0x1bd40a28509039611dc195404f9e623bdc0a94041803e00741a3834304f2003c1b4802b0532010479881531b3e34cc0b0815d01e635b419e816521aa013c4768d0919a20b340d080931261013e6848d6d056e334406b810306fe3572020c0410196010400f801d068e09f4001804f0116431c899815d1a7d013e020801f003a0d0c13e800f05d649546ed4041800e007c00e8347050209f40208d3f1ce2312a020c0411ea244ca020c6b100820eec15f82c1003e00ac00e825f05020da40ff8e7116be30ec62c804f24320022027c89f1262065c0d08c4f188a0df4087805b0bfe04f2020c01f003a0d0c10682eb02c20f0200ec00f003e0da4015804100e60a246a2913317be029410681011ae203dc0ed815b1f76342c027829905820afc35f8cd301aa040c6af810f036a019481a86b1003a41b48f782b1069e24c406981a721c9013e02080731a8a0944003804e820302940f783c1009d0296358804f000e01041cd8289001e007c015834f0d32029487786231df5013e02080731a8a44cc0078303056a007c1b483650056000c358822314c50106020804f01971ac40a6404f808231ac00f8003009e31ac0ae90c6809f083422282388083001c635801f06ca00ac4768cd3009e43540b2816d02d634dc6b88d0b038e040406b81a100821c02027cc6b009e084c72e404f98d623b4669801f005600241b48f451cda04940278d71240e342c0d08930808f007c1b481ff001e00ac16e834e801f011c0038ec9008e003c09a8769018e00a4047c4fb05b1003e0238ec9003e0da41b28ae107ce023c0658261001e132c86381191e122bda065c0471d92007c1b4836515c21854863811909ee2bda047c0471d92007c1b4836515c20f9c50a85310f9a1c843d2808f0c2a13bc08c90c6811f007c1b28ec906d22854023812d019e254418990c71d26032c08c8131254a2b541c4808f0359022e222831a808f007c015836906ca011c7648a62808f011c0458ec90c09022e00f802b00120da40018ebf0116028412881d320e60bec77e8a7b02e219f40c1408b9d7e007c1b4814103c60024023800b01a60f940458ef30546157432a83f1041d050600182fb0c3215dc0d188ed04d5022e01580a5003e0da40f189f522ca1e4c00b84471261011e00f802b06d2011c75f814d028209440f180090016034c04582a30c9601ec13b4047800609cc023412582a63cc400f83bb02c20832023c01f00560da41b280470282094476481e3035e07fa023c6b114c500ae1b7802a803f04948cd80470006007c0c8c15714a5011e0018323000e064402380fe8323466c092cec9024a007e1b7801e824b026407f402b9d92007e191800306a206441b0800306a2007c5028323024a2ae401582fb05c2047a015c36100060d440ce8209005506761e2835083230644058401f80060d841c9801e83230d840018795005700ac4a0412586c2000c0928e87128104961b0800300570e5400fd3ad159100260d990d5024a0d841b4800912623a1c86a8469056229ec0c8800e801306cc86a812506d20d8444f81930012007c91d81fb02960f8418f81e103c63a2a00fc00903664354092836906c2227c015812506c206cc86a819d056100260928369036643540698361037229ec1f18193003e085c1f8919907360024839834f094a0d2c052400980f6002412881e3199906e60d990d5024a0da41b0889f0732007e09283690366435406983610562128c00781930d32007c0f08575277a3e04408401f89460d8400f88270f8239ec0f79073069e092c052401f86d20d84567839b25f20d3c125801e824b06cc86a81c5024a4354001815701fe090c0ef81e905c22ae47438941072a06e43248e8a83bf435400180ff03be25047438209157241cc1f383411409077e86a80ff0006090c0c9839503be04648a8822e83bf03fc1ca83d301fd07160d990d502ae000c07f879512820e5412181c5230600640dc41c582ae435400180ff0f2a25041ca81190373055c3cd80fe83673b240d983610a6604941b7800f000614bc55c84cb0ce22b220d9c533056214bc0cec00f02ae29ec0c8cfd50149049600182631589003e0c88369001e001c76481248323000c0c88ec915810646001800f06de001c524400f8006064454e83711d92003a0c8c19106d20d947638aea83230da41b2869f15d503160c89133033a17440a0830f1de61ac44ec84a90c4a370c0628dc6833b000c0c89133033a1ac44d7419da26605041878343051d0646003913302823bcc00183c503de0de41318693061e1ab440487c10952167a0c2c157135d05d61ba899c824b000c0ce8ac081a7000c069411f869e096c187410987ce0902030c48b03c900c60c28060803b064400e803081e325f4311897a814747948bb40818b821f4c3eb87db104a255a03fc007005101ee5378931011e27d203cc00300fe01ec03c8371108901fe03c836700f501f61c690b680f701ec001820500f101ee03c800311460da4424407980f23b24461800f10bd01e603f919b014623c403f90670fc201e478088d680f301e441d807f00fa020403d87210f5e14d482d889d0f16238203cc07f0ad2084403c85330ed901fe03f80f11d920494040807d11c2047c46b905b0f5e209c36d88b3159e0e6c0ba889d1cb20c4c83692bd218e38dc9b7810908aa) (q (ReplayFast.packedGroup 6 0x8e34686890012000c345803b0ea2064c011407580020014017906502aa1cfa020c10720ca01141e281630a15001600080450ce619dc28c927d091200142998a0d0b52041a007c0df0ec900160178001007a19cc33b851924fa01d42448045001e00145f6400f8d1602641f8400581be00240018b9903aa18745ea8111181e0b5c242800f000a010204cc02f000212e433986770a3249f42998a0d09121a24345868d079e1a6c0b7814d040212ea03ac489008a1a2c5fa8009013210f403a8c0b20fe0f3c0b88b7505262f2a03ac68d001201145fa80df0c7e1a24345803f00ea30bc374864d0dae30c416b82f70756042204cc0450d160fc417980d9181500f63398677007a026428c40d9878a03ea04cc03d16ba000493e853309122d140ea86890d161a345068099169205a44a78b43087a27e438386ed01b22d4c08480f90402034206cc04516a21a2c83f83cf02e22d0406c8b4a813301145a8868b03de0edc1e2816f00ce0f9c0718b52807b2d7400086bb0d121a3401e8b5b09ce2d0c023815b169216bc2c98460807b01140af8163078a00f2011c023009900f634686890d1609040228a1f16861aec299809907ce01345a990a50381000601e80e700022d143988b5a8003011401783ed0d72197c0738101007a043c610815f00022e12087c045005e0fb435c865f01ce040401e86730cee104420b810f03a205640008b82821f302428480f282032e7493e81d1219903ce6018c0708222d4a073c13f005e011435c865f07da1a2493e85df0c0900f633986770a4200f409f851880e70114073403d807a01ca073d16701ce2d42039c02f16b201cc2738b8480e7011435c865f07da19cc33b90e303a2056201ec6bb0a4216b420d8b5d168a00f42738b43008f01140ad83c4807b1644039402f8d1200bc01e810f008e182461240478d1218245c9403d8d1200f43048b5e807b1a2401780470c123094079803c81ef03dc0808b4b04fe2efa080c28507b903de0228b51178209ec5e8405d864e29fa023c02f0d121824581403d979a011434486b90d1a0b3c07a402f805e1a2401e860916be2f34615805d01ed00f601780450d761a2434586b90202043c031860917ee2f345de828501be00f40928221181a08a409b804700364a642e88489008a2fdc37086e31e521bb486c80d917be2ddc2f680ef08a230cc0688c1f05ae070c82c4047891201145fb8503080e43ac2848c2f0066307c37e826f08fa011c5ef4125808a2fdc142868b07e2117421e829316ed04462f68c05224104060b18100821f41dc5af410181f239cc2d584c5091249f207bc0450d1610642098c0317de0fc422e8285087a0a4c5b740c582522c9a02ec6bb0d7203dc844805d09ce0a4202fc05f008a1a2c35c868d04a2028482283f908ba0eb2017c68d04a22eec02286750ce61a24001814d1dfa040430480c50be600ba083c6890d161a340844101808a165a07dc6890d161a3412083e9098d03de20c8c0c81e741fc079408983c62f22039c6890d1a1182022c045065e0f9c0398b5f205e3032039c08901ee0eec197868900121a340ab83e7133a1a2c1d0810f1316078c7d783931302053a022c32f0d120024346815707ce267404480f70776000c345810707fa01cc0008faf0162260427787a30f961e14918841d131612a4022830e80e704040838403080a0cbc1f380f701120eec03990650d1603ec087900d06423032083c0f720ca022408086bb0cea041c087833f25224b741bb410f8d12444a083c32f0d120024346815707ce2674044807300022c0c1d0898b03c60e4c17f40f7a0ca02241e0820101ee040418080890782002408086890d1a3ae425b88bd0742055c4c589df27ea2672080c689028607fc08082e50012000c344868d023e06140db86251e25040e344860482030114344868d04a218145e680f582ae078a079c4171819038e02e83d481ab1a2c20b8411180600041e8869b1705034e189906d07120e6c0bd8f7c8147028c58c40bd8aea02f2065c7dd017f132c1a440bd89962462015c6250d2e20548b486d922e239ac3e187eb03ae052432282df0055029631187dd1046130a032c52700c902560b880bc801f0754007409385fa42d2045c0f920e501e641286dd203d019e00489b280cb14a4174405b80f2038a023c07903e5010603c883e805701e46bb401f80f2492a00ec07910f9003e03c8f188013002400e8003209100260078009003a09b42e282310bb1003e0238fe3001300ac00780091d920d3a004c0410012007c027c55d0629007e01582b11d92007c1b4802b00b5010600f802b06d20d9453180410056003c00f8365009d010634e919d0081016e1708a7a809f298416e8a5c8083003c00f83650056298452b82e1056100760078ec90c12003c00f801d04fa0d0c020804f00b60bac7388dda80b7003c00e801f0082013c1a3827d00b644cc69f815d00ca04444fe406580b6003c020804f22663d1402d801d226603d404a80bf04fa007c1a38d3f17ee003c020804f04be0da40b286b11bda07fc20786a30afa3794286854480b7003c00e801f0082013c1a3825f05020da4181876b0ffa1bec1838305176203b407d8b5f189630ec02d810702be43540ff86a30afa001c141800880b700741408c9518b2007c1a38c4b04ba019c1b2902502f2) (ReplayFast.packedGroup 6 0x4c720c3c1430559060e0a18232819f050c0674173828605ca057c143015d04560a1811482ff050c1cf404d828601320bec143162505e60a18b0a82ef050c41e4171828623aa0b6c14311ed05ae0a188be82d3050c578416582862be20b1c14315fd05860a18aae82bf050c510415b828629ba0acc14315a9055e0a18b1082ab050c5864153828624220a8c14312b5053e0a189768293050c4be41458286298a0a0c14314f504fe0a18aa6827b050c55c413782862762098c14310b504be0a18a28825b050c5204129828628e2093c143142904960a18b388223050c562410f82862812085c143159504260a18950820f050c4e34103828627d2080c143131503f60a1893081f7050c4ce40f9828626f207bc143135d03ce0a1894081df050c4e740eb8286259a074c1431651039e3d38e3d02fa3b52027c04f0035039640a8eb101c7091419940df828600244ef407780ee0d3a05bcac3016e18e2059c187003502462a9801a80874524498404195962b244bc8aae8073210c01d8039001208a201cc84300760fc40ca82110ad2163c14c8193075601943048d83016600fc39487270dca1bb40208a6b19be035c0488043007236941128c86808323b402082c3190e369438c8dde81bb1e541a840d981b2082c81d8179036203a206cc0d914fa006a06cc469025e090408c88150f4202d206ace550c1639aa053c617007d02662979018811b159c01f400180020952044c00123e501e60008e5a806b000401a4075800246d2039c00101190196000929280c700040bf4061800239d202fc0010ad9016e000815080b300042bc405780024932023c0010f190116000865680830004162403f80021afa01ec561003500ee000862e806701e49d4401b9d92006a018c619014e15bc18c898700ae06041d383848037006c00182050012000c10c801a805f15ec093803080470004724401f87d21edc854401d801209d200dc00913a5003e0018222800b0fa474440018d1a1a2402280011de60532000c689000a0004346804502da0f140a640058012000402286890d161ae434688ed222a055c16789810111000600080050a1e007a002c01b000a003c2098419083600bc00e84b51825007e00d8005001e1484000802f003e16940bb401f808a1ae41f6865f03a2438a00dc0050d161a2403280091301003e002802f0d121a2c346801b001e2d1400f84b509ce2d0c0238328803f003c5a2800500021a2c1f88b530816143c5aa400f801e006e002802f008a1ae41f6865f16b2103c20a8b5503a22d4a007c13f000a14840bb80010d761a2c35c81e70036142a002c001008a00145ad803316aa003c5a9840916b21684506810706aa0f12007c00516b6000400785051689003e002800f0d1218145af400f800a007c004800e803f174434583f1008a2d44000802f0d721a3422e805908a60fb432f8b5907ee2d5c24c85e100e611cc0508b4d1696007c0e181c706ae2d22007c68b07e210f4002868d001e02840b8400f968201145a8802f0c7e1ae45a582cf0d420b4c1688b4d25362d3a002c001008a1a2c0078495004600cc5f98c0907e241fc1e78e61087a2dcc0b8800505262f22019c5030001008e0078001008a008c2818bf28047003c20b8033000200bc06f8023096a140c615864d185a0b5c2878b9f007643ac84a85e517563f6c5ed403b8002003c20b8033005e008c2818c2b0a1e2e7c3268c2d05ae12e421e80df0d1230741e5860508fe000424a802f0c7e17442f2863117b618340728be703362ff2019c0010a063082011c03f0002003c017863f03ce140c6158bb90c9a008c616400f800200bc31f80450d16003c1f88221003a105c01f840d18262fbc0f3864d176a3064011c2d7040d007634583f100460884000802f0c7e01140798bed03ce1684442864d176603bc6078b6d05ae0872007c01d006601142068bef005e088420b8c130c9a306416b863f001201142068bef007e003c1d581068067008c110868b0d721aec00d8001005e01140798bed180612e406f864d181e141416b848317322b8c0308ba6803b10f4022868b0d1a00ec60a8bef003a11745b7803305da0a641548257178900ce0228bef050a017c5e2401d808a2fbc06f868b0d721aec00d8001005e0fb432f8c130a0a2e6c01e846b1822016423983f700663b3c5eb827f24e200745fc81c7068a03ac5da403d81aa304a01dc68b0d721aec00d8001005e0114208803b007a12d42d1806b00820f2460d803308f6018c02d8bc680c71a34050405b976e01145f8916700c60004017863f050a1c6402d86e917f61b5c1a280dd050e0a5c5f24041976e01145f880010d160f44229869b02e22dc407e8b85178e0d140d081f917f500f63458411007610f400080450a0a00f45f88b9d0082306c1e8845302e22dc41ad8bc6808310440228bf1005e1ae432f83ed08f6040c2f0804117b2070c00e404180021264017800b0b1900f6000848b005e19e400584550b1900ee000802f0ce619dc61084b50a36002c71d4023821610648654005850a03dc2f28bcc8003001402280011de6011c1e2820902c60024344868b0d1a055c484898102ea2e1a000c68b000200f4002804100ea0fc4011816302b630242738b80804701145f68c0b0d761a24345868d1766072c1db80231702057c2d783291811)))) (q (q (ReplayFast.packedGroup 6 0x4007813101be16ec08987ab0f5a1ebc3ec87f922ee0a2c836838300163a1c18c8197017e04fa098c0df001e16ec08987ad0f4e1f649dc91771cca002a089c42521262cac74382e880fb0e1c95e828b00fa002a083c06d01fa006a037c62300dd040e1c4838703d64412061c0c302b103f60c4818f09c503ee0ab815504960582076c15702b20bbc08340cd9d0e058a03dc2e50516188c32287eb0fb64312034c11b0146071a015c069001200e40a9830f02620a640d083ab00560e5400380fa80d3001c0d0804501ea43ec3e7875f001203d408080fb07260ccc1868068808b0334022800723360024039c17502a5011608c804514d608442b4807a808b04641088045078a08442b481bb064a11bc2908072808b15a410885b1008a3d6a066c119230501ee1e2803f01da0b0c15740778c46055a037c34f03360e5401c814880d7033406f402780ee002c0ca88150f42009c035807b02b607bc08983e50282112c24e85b10b6601bc03c4077804e002c081806b02b603f40ca86b70fe61e5c39186d9104201ec0d5817b0006064480283e5279a108c2a08079038d01ae013800b032a01dc1a7843b03de1b643b78821000606441ce93a90772187c172806a80ef002c31f8195101e38f403b93a9036d009e1d5800b0206065407e82b103e207340e891ab101e13c43dd87a7023200240e9829b03aa15d48698b19004e1484173814083ab00f4025806d0121074e07e800b03a6040a0e8c0fd0562002c081819512ca056a0e6c17b039a074401e806d003507460e882b083a70ac48d587eb142d0746005810301fa46ac4108575200a06da0e6c00b020603f415881f1235606543f987970f7605ec0ad807b039a128c73d41cd856201b40e1842320dd072e29e84388037155400d41c78aae006a0e2c5590035070e2ad801a838310c400d41b98b02006a0c7c589003506262c5801a830b15fc00d4143831e006a08dc189003502f626f801a8163138400d40a38ac6006a043c55f003501e62ae801a80db136400d406980060612018c0030161002e018800b069d00c6034806d0036186c06f8031011a0ac2036c06d02b61584030406d887a01a60dc815a80b701e400d405981be00c62ba800303221a64435400b81be00040a285bb006205e407e86d90fe61eec3ec80590516002c00d917702b602b43da82b103e22b6c869400b800200c40bc80df0fe61f2c0a2800b010e050c87c814080b300040bc87f90e421b64410881501fa16ec0a28619001e0e1c1c1817b06160c640c88699073a40143e485730236016400d81cd001601e402d82b10476502c8304059a77a132c158882d028100c600081450c32003c02c82b102860504034806d003600c41c3838302f60c6422481908063003c034806d003600040a2861900b2050c0a082b101be16ec145803103221a641ce80bd1efa0c2c9a74031801e01a4036801b0002051430c80590286050415880df0b764824018817b0146056a034c00f0c32016403480df0b76108c10f804b07be0f5c2b990950d8e0e1490481a10cfe06440f68699044d06e625283e5069a037a0dbc003032106c67c5910b21dd068e001816083171d640c3c15b061a0e54071416f8012054a0a6c35f06b104ee00380090361030e1af816081734c1406f409f919e042204ac15b048a057a049c0010051016e26381791dba0902007c0c300b60004007405b80b61c4c74980c280b7016c049800106fe0a2c30c800307524c540f58a01013e006c04a8136813f341c04f409581be14f42ba84371252021e004810680b7024c000837f012a0e6c30c86870016006c0a6800303460ea4947844503d604dc2ba87f11cda016c0d880f71a5a0d1c6b7405b810e0a2c06f800b003615d4365861f052a18647ea813b0d9220843e3916504760b3c63a805b017104ee34c813d0a5e04ea09bc009026d0536005801b00021ed40bc88150f4211848358240818700040a640938126030c30c8059105a01e40118095000204540c382cb207205bc18c83a882df0e2442c936f02dd061e04980c30c320a2c1bd80df05424d648aa40c38126186403c882d00b2008c00080c30516045406f91d90f8a1f4482e818b0612061a04fc0df0cbe187c08a9154812700040a68093074e0bf4000831b1d2502560ee80938002022e00183a880030bec77982fb1e5e06dc00382fb0c32024c08a803f0ae2022c32f86630c3e18142ee84d901be29c4000408ba5f2024c0db8619007e15c417d808b0e8a221422784808127027c0db800705f6186404a802101420994049846300ad027e8b782fb0c3200fc0dc845f013e197c33186050c660efa0dcc619007e158400382fb0aee02840dc896108cd06e617d8619059612e425892f9076641ca0dbc1d903a60bec30c92f90372197c33186050bbe4adc0db41b985f63b0417d86190a9622147f288db0c0a06de268852f2711050e3da83ab0051010e0a18042836b050c847404182860102062c143018906ce0a1831080f7050c03d401982860062078c14301e105d60a18174823f050c08f41b182860e5a060c143018106be0a1825281ff050c07f40b1828602c20c5c143031506b60a1822e834f050c12441a1828607fa054c143015101460a18050833b050c1b1419b828607f20cbc143040506560a181e0804b050c01241938286) (q (ReplayFast.packedGroup 6 0x1d5c36985bb01bd0016002800902010016191819500220914020866d061a001409e4041848a011419181950022007c19980eb0eb61d240e782b28063000c0138323032a004402080310092014c19a812e80a70c8c0ca83e9234609140ce90e10251007e1f4833312921d743d2801e80930c8c0ca804902be062c0a84031804e0044001802900820c8c0ca80a7007a014c01891290996148c846405386460d8403940418646065400c810f14323ac4020403786be0132014c029004e000c00881930646065440a8eb100b900a60018027005206cc0088027064600a40ca803700322342020c06500c500de1918195102a3ac4008830d06be013407140298052010401b80de805301040138323032a0044097810f061a1a64029804f0051014e09784cb0ff2205472887a51d62299c2e383328083010406f404982c604740a84041804e004402281b5064600640ca86230db21a643f59169073612a40824037804e0c8c0ca86d91042203c3e88037007f19b41858669036100de0138323032a0392014c4eb04d1009e0138e9301be00a406781f48053001c013c1950022050407a83e700d500467f180271d0e004411d80370052031c0bc8014806f001c297801109a2028401b838f05b100de008800701422eec7f1802700021824005852f1d0e000c0998599045a08ac2ec822502460f8401f80de804f004401380c7026a023a013cfe3002208ec02a8015a756037a008c769006e004424e8015004d00fe98291d9072a1e4c1ed80f3029200be34c80a4804f3f8c013801102e600bc74387690016052c05483e10952037c1b68148805f1da401b8027002212747f1801502e600fc017814b07c20d0201fc2b109520d3a01bcfe3006e3a1c01f4037804e00447f183e10de2052c0b940279fc613443b4852f004e00dc1f083e505ea131a01bc769004e00dc0208fe31d0e05e474540378ed23f8c743802702f200dc01440419fc63a1c0bc804100920252020ce8702960f847f1803f82f202e2013c76900823f8c000803e80233a4c7f180271d0e00440bc803782960f8405c4011804e3f8c008814b07c2117422d8053000200da029c08d0ad62ad43d9803f052a0b32013c011004e12f4020cfe3012600dc1f083e502b6057c25f8316804f3f8c00180530052015402081910d32038401340419fc600a437883e101ba131c0d991c10081014e378843f07310046008856b00c200442b58353007f3f8c0a583e1006f015405c401180223f8c743803705b2046409a8053032a00fa029cfe30126182201fc03f00930f9405c403f812a1e6c0ad40379fc63a1c1f0803700fe001c06780b8806f0f8474380371fc60154049800b072a037c1a68148806f0f847f180b880233f8c00184d1006e021c743852f002202641a98e29007e01241f0843f07a236d470a8091082606240c78c9502ba059c1b981a100a605e48e7405383420ffc1388635055500de01b81470a5e385471480bb08260f441fa8053192900de7498e211b563f8c0018037012a00a4049801501f6037a01bcfe3084a037a013c145006e44ec0134065821e08fc07b40638666002418680f680bb015402e834f16fa042a02ac017032901060a681088073002407b4031864600c200bc00d0072005a01fc4d10e2e225a01cc7951cb200340be853301b100de0c8839d028900d61f4815880371e5400d402f825212a4096401b802e003601a801b007200340c0808a801b006c01c8055006a046c0bd801b00ca00e4017838301be0a2c2dd803f008200340cc80370fc21f6c3d787eb1c8603b40ab80770c8900362dd8035023606040bd801b00722744032800b032e0e34037829f1ea60564211800c8083006c0328039006a046c01f80df030205ec4e889ef0b7642dc7e9842300ee00361f5800c807f037c265806701d2031486287db0fd6407c077402f805e006a01dc34902c100d600d820b006900de308917700ed00d600d8569037a006c01a802f862600ba01ac01b07120aec19b802f81ba002a00dc063005e028c08d801b0136041a00dc02f0146046c4e8803f006a0e1c1c282bd0d0a06f40e2801b092212ba01ac02f0146046c1cd8035052a0af41bd81bd037e02140ee803b00d207147ef80bd016200da01dc0df08460a340d086a5011233ec21a80b3006f04ac74640358146046c1c486850206006a017c0630076037c0178001001e4af4904800b1d0e00d421280c2806b4af40058387051648242dd807d20ba04fc0658066805f037c2dd8063008200ec0b6812502ae15d421286c7034202fc085930306320e241458295216e066c01b802f006902fe0ab84250aea16ec34c81130cde0c2c8dc83850f5e0e6c4138ace8083018c01d80df0c4601040aa84250272479c3ee8e870f261e840c182e92566299c11d811906620cf4005404181be188c2dd857512f23a1c0b184cb00820a2c78386cb054a0582020c5750c7e0e1c1c4839b06160c6448c8699008100ee05f817b00763a1c0aa818305d2132c08b80de817f02fc0bd8003019a002c06f85bb00c6037c2ba80410d320c3408989791a0620843d48e87166a058a089c157084a405c2658e8701d1033600180bf02f600ec2ba80df008204c441087a9166a044c06641318aea4014681800702c902fe0bd8001007602fc0aa815903460e747be80cc817f) (ReplayFast.packedGroup 5 0xdec1e140338042003c74980010032009c06f8685001a0be426781c100621af4090807b023d00c607e8090805b36b41ca8042804f00f403040258702071200cc00f00023a4c00c812500160034007800102920e5440a87a1002203a40d383e70a4613ba00cc00f0016037c00680190c46054c021931305aa1e4c14580a50c5a1a6407940198b76188c007800d072a043440a86d91fa61f643d08821051606c431683830d320e6c00881ad006e04f2007c0270032009401681370062003c95e814302f641b414a828b0626037c516800d00da00cc08c84f1006a03e4189805f034209bc0648081027d00ce19d824d00be068431580331fa500c600792bd028601b400681530212003c18980df006200d61268336806328b4006805f034217540c680f2805b00640368027003200940088461001a002c007802d02120d7c2ea80f2805b00340bc87f90f821adc391800b005a00d456981f10ae600c4120403582f220543d082e300cd00c602581a902f6070a016c5230481009603c80568033000c00c817b01be009c007803520da0a2c01c8025005a0564007906d051600b40b0809d02aa20b408a9304804b00e4013800f006a41b41458313003205ec06f85bb001a009401d804907220e740c6804102a206844168057084a01d40188259039637ba024c15922ee1f843d78b2b0022019a01cc035003205ec013800d015a00e401d804102d2004403384cb0c2a04ec0d2404187220e740a78f7d002203aa01dc0f3072204fa01cc035064603fc01380ad01be00442a38067013a0ba201ac01902f6037c013800d001605e40088035015a243c2ba8da3048100d62dd8815006a132c120403593de00ea00cc011004e003400792bd2412002c0bc88150f42006405a8240806705e419d802984760b52013c011035e037c00680030052188c0128027072200cc0794027801a05e418980df004e1e4c0fb4029800606bc06f85bb001a0a643f9880f102a1adc3e587d90dba38f475887a10e46188c7c591e7051600d4005809f118e00a401f811d0666091c11e803707360e1c0bd82db03524a9c0e483b101ae05ac3a080db0c8d00de8b48667270500d618981b10d3200e2018c02f072200d4033402f81d60fa40a84029a7a2019a013c165005e04fa00cc0370031007e003800501be01140118057001a0044005853325ba3e0c0c2849d0e5602bc1f48151072a194a002c017005200c40568003004e0c8c0ca8011000a030c0208019027a03041f4801f0cda3a22020c30d06be0c8c0ca8127009a019c122801e800b00c4001802706460044022804f000a05840af816302a2061c18684cb0d32))) (q (ReplayFast.packedGroup 4 0x5e002800302161adc3af801702da006411d801d069e069c5be401f8042003c0748567003d00860ab80df264203a2007c00f0009004e001800d029e037c006800f000203c4010828b002203ac07985bb004615d426580d31a06004c02c402381be00340bb80190476067a010c00d01e61a640bb90c50fb22094362857500520066007801907460f04100800e8033003c00c80211de6003c00080790056016c26782b9037218b41c1868f0b6202dc24484870c12099c0484021801e000403c802b00461a1433f8683063200842678047037202444b693db0bf50086779800e80333a4c005800f0002003401780190d7a05fc016811e803300340078e930016006418c8021004e1a0c000803307b619fc3428047004a00bc35e85ef0592025c1c080d10106070a017c00d001e0004749800b003219fc341802706321a140238025006600bc018403381be1a0c33f868500020be4023802500621af408f84a1021a05ba016c0df034218d430080711b5a0434021402581be108c4b693db0bf605fc300802d23cd0086019802100321a14749800f001a00d4013802f01a202ac0e08025058d00be00780df001600bc79382c6805f1a140078001001a0a2c1c081c508464b4482e8011072a1f840a4814f02a200bc1b540358d7a00f42f781210156) (q (ReplayFast.packedGroup 3 0xc1ca8005000200340094003800a000c00686b7102a1d7c3d08009002e0ba40b88111061a0ccc11d80190996299c2e3834880131adc3af87f30fb21b6441087eb002a001400080df007e00340098051003208ec199811d001203ba00ac6d910421fcc3ec880f0aea037c0008623063a2d9c1539106801b003400a839502dd005600186d91042003c0008009233203dc1cd86990029005e006800f008a06d200ad0ef01bd0036006832300aa005406e8245025e0c8c02a82350251000600b800f0002001200bc00f002e00741a783950036052200bc0e9003e0494407800302161a6400b85750996039c18580d501bd) (ReplayFast.packedGroup 0 0x3b240088005001e0004003800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35013 : (runProg 6 (evenMask 217) (s35013,get4 s35013 0) p35013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h50 h52 h54 h63 h64 h76 h84 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),Z5217,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u107 Z1802 107),Z6598,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7806 u52 52),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4263,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z978 28),(R Z5393 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),(R Z4911 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5725,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2219 107),Z7081,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3413⟩,⟨⟨(R u93 Z628 93),(R Z5058 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1490 93),Z6138,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2429,Z7465,Z2429,Z2429⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6674,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2826,(R Z7835 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z290,Z4318,Z290,Z290⟩,⟨Z1081,Z5438,Z1081,Z1081⟩,⟨(R u36 Z2035 36),Z6886,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z467 76),Z4937,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5780,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2242,Z7157,Z2242,Z2242⟩,Z3456⟩,⟨⟨Z663,(R Z5091 u84 84),Z663,Z663⟩,⟨(R u93 Z1580 93),(R Z6226 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2485,Z7541,Z2485,Z2485⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4128 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u50 Z877 50),Z5310,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1931,Z6741,Z1931,Z1931⟩,Z2888⟩,⟨⟨(R u71 Z319 71),Z4462,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,Z5486,Z1115,Z1115⟩,⟨(R Z2079 u100 100),(R Z6915 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z514 u12 12),Z4964,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1342 28),Z5954,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2310,Z7247,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R Z704 u94 94),(R Z5141 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6358,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z7621 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4184 u84 84),Z88,Z88⟩,⟨Z938,Z5349,Z938,Z938⟩,⟨Z1966,(R Z6804 u52 52),Z1966,Z1966⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z341 7),Z4643,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5615,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z7017,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨(R u76 Z577 76),Z5016,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1396 28),Z6026,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2382 126),Z7337,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3581⟩,⟨⟨(R u71 Z742 71),(R Z5190 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z6462,Z1712,Z1712⟩,⟨Z2646,Z7713,Z2646,Z2646⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),Z5237,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1819 36),Z6614,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7812,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4282,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z987 28),(R Z5399 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z418 65),(R Z4919 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5733,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u107 Z2224 107),(R Z7093 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3425⟩,⟨⟨(R u93 Z635 93),(R (R Z5069 u84 84) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6158,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2438 107),(R Z7472 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4050 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z6690,Z1897,Z1897⟩,⟨(R u63 Z2834 63),(R Z7844 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z294,Z4338,Z294,Z294⟩,⟨Z1088,Z5456,Z1088,Z1088⟩,⟨(R u36 Z2047 36),Z6890,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3071⟩,⟨⟨Z476,Z4944,Z476,Z476⟩,⟨Z1294,Z5786,Z1294,Z1294⟩,⟨(R u36 Z2259 36),Z7195,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3471⟩,⟨⟨(R Z675 u46 46),(R Z5097 u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6270,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2495,Z7558,Z2495,Z2495⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4139 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z885,Z5319,Z885,Z885⟩,⟨(R (R Z1949 u46 46) u54 54),Z6757,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z326 71),Z4546,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z5504 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6941,Z2083,Z2083⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4984,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1352,Z5970,Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),Z7268,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R u7 Z713 7),(R Z5150 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z6386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7636,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5366,Z943,Z943⟩,⟨Z1973,Z6814,Z1973,Z1973⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),Z4667,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,Z5629,Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),Z7027,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R u76 Z585 76),Z5029,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1403 28),Z6046,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2390 126),(R Z7375 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨(R u71 Z749 71),Z5198,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u50 Z1729 50),(R Z6486 u52 52),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2655,Z7718,Z2655,Z2655⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,(R Z5243 u117 117),Z800,Z800⟩,⟨(R u36 Z1825 36),Z6630,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7818,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4298 u117 117),Z268,Z268⟩,⟨Z1046,Z5410,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6874,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5750,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2234 107),(R Z7126 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3441⟩,⟨⟨Z647,(R Z5077 u84 84),Z647,Z647⟩,⟨(R u62 Z1516 62),Z6178,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2459,(R Z7488 u52 52),Z2459,Z2459⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5289,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z6706,Z1908,Z1908⟩,⟨Z2848,(R Z7851 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z298,Z4362,Z298,Z298⟩,⟨(R Z1101 u54 54),Z5465,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2059,Z6895,Z2059,Z2059⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u76 Z480 76),Z4950,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1305,(R Z5833 u117 117),Z1305,Z1305⟩,⟨(R u107 Z2274 107),Z7201,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3489⟩,⟨⟨Z679,(R Z5116 u84 84),Z679,Z679⟩,⟨(R u28 Z1612 28),Z6302,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2504 u128 128),Z7580,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4158 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u114 114),Z5324,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1954,Z6780,Z1954,Z1954⟩,Z2914⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4574 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1132 7),Z5601,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6957 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3322⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4989,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1384,Z5986,Z1384,Z1384⟩,⟨Z2339,Z7277,Z2339,Z2339⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R Z5168 u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7683 u52 52),Z2613,Z2613⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4239 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),Z5374,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z6831,Z1977,Z1977⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z365 71),(R Z4715 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,Z5636,Z1203,Z1203⟩,⟨Z2171,Z7065,Z2171,Z2171⟩,Z3378⟩,⟨⟨(R u76 Z594 76),Z5037,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1412 28),Z6082,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2396,(R Z7421 u52 52),Z2396,Z2396⟩,Z3619⟩,⟨⟨Z774,(R Z5204 u117 117),Z774,Z774⟩,⟨(R (R Z1759 u100 100) u114 114),Z6514,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2660,Z7777,Z2660,Z2660⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z804,Z5260,Z804,Z804⟩,⟨(R u36 Z1833 36),Z6650,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2813 126),(R Z7828 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z286,Z4305,Z286,Z286⟩,⟨Z1076,Z5432,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z6881 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z440,Z4932,Z440,Z440⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5770 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2238 107),Z7149,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3451⟩,⟨⟨Z655,(R (R Z5084 u84 84) u117 117),Z655,Z655⟩,⟨(R Z1521 u29 29),Z6202,(R Z1521 u29 29),(R Z1521 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7499 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z5296,Z859,Z859⟩,⟨(R Z1922 u117 117),Z6723,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z314 7),Z4450,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1106,Z5471,Z1106,Z1106⟩,⟨Z2072,(R Z6899 u52 52),Z2072,Z2072⟩,(R u126 Z3204 126)⟩,⟨⟨Z485,Z4959,Z485,Z485⟩,⟨(R (R Z1337 u92 92) u94 94),Z5850,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),Z7241,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3503⟩,⟨⟨Z689,(R (R Z5123 u84 84) u117 117),Z689,Z689⟩,⟨(R Z1630 u64 64),Z6334,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7603 u52 52),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4179 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u114 114),Z5344,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1961,(R Z6791 u52 52),Z1961,Z1961⟩,Z2923⟩,⟨⟨(R u7 Z337 7),Z4584,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5610,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6983,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3331⟩,⟨⟨(R u107 Z535 107),(R Z5008 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1390 u92 92),Z6010,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2346 u125 125),Z7289,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3566⟩,⟨⟨(R u71 Z733 71),(R Z5176 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z6430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,Z7701,Z2642,Z2642⟩,Z3801⟩⟩,⟨⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R u28 Z972 28),Z5379,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1987 7),Z6851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z369 71),(R Z4904 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5650,Z1222,Z1222⟩,⟨Z2186,Z7075,Z2186,Z2186⟩,Z3386⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5047 u117 117),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6098,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2415 63),(R Z7442 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3645⟩,⟨⟨(R Z783 u12 12),Z5211,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1763 u114 114),Z6574,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2664,Z7798,Z2664,Z2664⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R Z5218 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u107 Z1805 107),Z6602,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7808,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4264,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z981 28),Z5394,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z6859,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5727,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u107 Z2220 107),Z7087,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3415⟩,⟨⟨Z629,(R Z5060 u84 84),Z629,Z629⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6142,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2431,(R Z7466 u52 52),Z2431,Z2431⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5270,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6678,Z1871,Z1871⟩,⟨(R u63 Z2827 63),(R Z7838 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z291,Z4319,Z291,Z291⟩,⟨Z1082,(R Z5439 u117 117),Z1082,Z1082⟩,⟨(R u36 Z2041 36),Z6887,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u76 Z469 76),Z4939,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z5781,Z1288,Z1288⟩,⟨(R u36 Z2253 36),Z7164,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3458⟩,⟨⟨Z664,(R Z5092 u84 84),Z664,Z664⟩,⟨(R u93 Z1582 93),Z6234,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2487,Z7543,Z2487,Z2487⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4130 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u50 Z879 50),Z5314,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1937,Z6743,Z1937,Z1937⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4463,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R Z5490 u117 117),Z1118,Z1118⟩,⟨Z2080,Z6916,Z2080,Z2080⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4980,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u28 Z1346 28),Z5958,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7261,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨Z705,(R (R Z5144 u84 84) u117 117),Z705,Z705⟩,⟨(R (R Z1656 u94 94) u128 128),Z6370,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z7625 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4190,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z5350,Z940,Z940⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4658 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5625,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7018,Z2136,Z2136⟩,Z3352⟩,⟨⟨(R u76 Z579 76),(R Z5017 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1398 28),Z6030,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2384 126),Z7338,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3585⟩,⟨⟨(R u71 Z745 71),Z5193,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1723 36),Z6466,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2647,Z7714,Z2647,Z2647⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z797 76),Z5239,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1820 36),Z6618,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2731,(R Z7813 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z247,Z4286,Z247,Z247⟩,⟨Z1023,Z5400,Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6865,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5734 u117 117),Z1235,Z1235⟩,⟨(R u107 Z2225 107),(R Z7105 u52 52),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3427⟩,⟨⟨Z638,(R Z5071 u84 84),Z638,Z638⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6162 u52 52),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2440 107),Z7473,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5285,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z6694 u52 52),Z1898,Z1898⟩,⟨(R u63 Z2836 63),Z7845,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z295,Z4342,Z295,Z295⟩,⟨Z1093,Z5457,Z1093,Z1093⟩,⟨(R u36 Z2049 36),Z6892,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u76 Z477 76),Z4945,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1299 28),(R Z5819 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 Z2269 107),Z7198,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3472⟩,⟨⟨(R Z676 u46 46),(R (R Z5098 u84 84) u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1606,Z6278,Z1606,Z1606⟩,⟨Z2498,(R Z7559 u52 52),Z2498,Z2498⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4140 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,Z5320,Z895,Z895⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6762 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2908⟩,⟨⟨(R u71 Z327 71),Z4547,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),Z5506,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6944 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4986,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨Z2326,(R Z7270 u52 52),Z2326,Z2326⟩,Z3533⟩,⟨⟨(R u7 Z714 7),(R (R Z5153 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6390,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z7641 u52 52),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4214,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5368,Z958,Z958⟩,⟨Z1974,(R Z6816 u52 52),Z1974,Z1974⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),Z4668,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,Z5630,Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7032 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R u76 Z587 76),(R Z5032 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1405 28),Z6050,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2391 126),Z7403,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),Z5200,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u50 Z1732 50),Z6490,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2657,(R Z7725 u52 52),Z2657,Z2657⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z5244,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1827 36),Z6634,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7823,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4299 u117 117),Z269,Z269⟩,⟨(R Z1049 u29 29),(R Z5412 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2019 71),Z6875,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4927,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5764 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 Z2235 107),Z7137,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3443⟩,⟨⟨Z652,(R Z5078 u84 84),Z652,Z652⟩,⟨(R u62 Z1518 62),Z6182,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2461,Z7490,Z2461,Z2461⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z6710 u52 52),Z1919,Z1919⟩,⟨Z2857,(R Z7852 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),Z4363,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u54 54),Z5466,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2064,Z6896,Z2064,Z2064⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u76 Z481 76),Z4953,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1313 u58 58),Z5835,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7213 u52 52),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3498⟩,⟨⟨Z680,(R Z5117 u84 84),Z680,Z680⟩,⟨Z1614,Z6318,Z1614,Z1614⟩,⟨(R Z2505 u128 128),Z7583,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z5325,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1957,Z6786,Z1957,Z1957⟩,Z2916⟩,⟨⟨Z334,(R Z4575 u117 117),Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5604 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z6969 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨(R u76 Z525 76),Z5002,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z5998,Z1385,Z1385⟩,⟨(R Z2342 u125 125),Z7283,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R Z5170 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7685 u52 52),Z2632,Z2632⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),Z141,Z141⟩,⟨(R (R Z968 u84 84) u87 87),Z5375,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),Z6834,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z366 71),Z4722,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z5645,Z1205,Z1205⟩,⟨Z2177,Z7068,Z2177,Z2177⟩,Z3382⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5038 u117 117),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6086,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2401,Z7435,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R Z779 u12 12),Z5205,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1760 u100 100),Z6518,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2661,Z7778,Z2661,Z2661⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,Z5261,Z808,Z808⟩,⟨(R u36 Z1836 36),Z6654,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2818 126),Z7829,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,Z4306,Z287,Z287⟩,⟨Z1077,Z5433,Z1077,Z1077⟩,⟨Z2024,(R Z6883 u52 52),Z2024,Z2024⟩,(R u57 Z3033 57)⟩,⟨⟨Z457,(R Z4933 u117 117),Z457,Z457⟩,⟨(R u121 Z1276 121),Z5771,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2239 107),Z7151,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3452⟩,⟨⟨Z657,(R Z5085 u84 84),Z657,Z657⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7510 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5303 u117 117),Z864,Z864⟩,⟨(R Z1923 u117 117),(R Z6729 u52 52),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R u7 Z316 7),(R Z4454 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5481,Z1108,Z1108⟩,⟨Z2076,Z6900,Z2076,Z2076⟩,(R u126 Z3205 126)⟩,⟨⟨Z486,Z4961,Z486,Z486⟩,⟨(R Z1339 u94 94),(R Z5864 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2287 76),Z7243,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505⟩,⟨⟨(R Z701 u94 94),(R Z5124 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,Z6338,Z1640,Z1640⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7605,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4181 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5345,Z917,Z917⟩,⟨Z1962,Z6793,Z1962,Z1962⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4634 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6985,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3333⟩,⟨⟨(R u76 Z573 76),Z5010,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1391 u92 92),Z6014,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2347 u125 125),(R Z7292 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3568⟩,⟨⟨(R u71 Z736 71),(R (R Z5183 u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z6434,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z7703 u52 52),Z2643,Z2643⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4254,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z5380,Z973,Z973⟩,⟨(R u7 Z1990 7),Z6852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R Z4905 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5712,Z1223,Z1223⟩,⟨Z2187,Z7077,Z2187,Z2187⟩,Z3388⟩,⟨⟨Z599,(R Z5052 u117 117),Z599,Z599⟩,⟨(R u93 Z1484 93),Z6110,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 Z2417 63),Z7457,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3647⟩,⟨⟨(R Z784 u12 12),Z5212,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6582,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2665,Z7799,Z2665,Z2665⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z5220,Z794,Z794⟩,⟨(R u107 Z1808 107),Z6606,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7809,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4271,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z5395,Z982,Z982⟩,⟨(R u7 Z1997 7),Z6860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4917 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5728 u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u107 Z2222 107),Z7088,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3422⟩,⟨⟨(R u93 Z631 93),(R Z5063 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6150,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z7469,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),Z5272,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,(R Z6682 u52 52),Z1879,Z1879⟩,⟨(R u63 Z2830 63),(R Z7840 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z292,Z4326,Z292,Z292⟩,⟨Z1084,Z5440,Z1084,Z1084⟩,⟨(R u36 Z2042 36),Z6888,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z470 76),Z4941,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1289 28),(R Z5783 u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2254,(R Z7165 u52 52),Z2254,Z2254⟩,Z3469⟩,⟨⟨Z666,(R Z5094 u84 84),Z666,Z666⟩,⟨Z1585,Z6246,Z1585,Z1585⟩,⟨Z2489,(R Z7544 u52 52),Z2489,Z2489⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4131 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u50 Z882 50),Z5316,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6746 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4464,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5492,Z1121,Z1121⟩,⟨(R Z2081 u100 100),Z6931,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z516 u12 12) u43 43),Z4981,(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R u28 Z1347 28),Z5962,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7262,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R Z5145 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6374,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z7630 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z5363,Z941,Z941⟩,⟨Z1971,Z6810,Z1971,Z1971⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),(R Z4659 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5627,Z1182,Z1182⟩,⟨Z2145,(R Z7020 u52 52),Z2145,Z2145⟩,Z3353⟩,⟨⟨(R u76 Z581 76),Z5018,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1399 28),Z6038,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2386 126),Z7372,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3586⟩,⟨⟨(R u71 Z746 71),Z5195,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6474,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2649,(R Z7716 u52 52),Z2649,Z2649⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,Z5240,Z798,Z798⟩,⟨(R u36 Z1822 36),(R Z6622 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2735,(R Z7815 u52 52),Z2735,Z2735⟩⟩,⟨⟨Z265,Z4288,Z265,Z265⟩,⟨Z1027,Z5401,Z1027,Z1027⟩,⟨(R u71 Z2013 71),(R Z6867 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4922,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5736,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2230 107),Z7119,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3428⟩,⟨⟨(R u93 Z641 93),(R Z5073 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 Z1513 62),Z6170,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2451 u127 127),Z7479,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z6698,Z1899,Z1899⟩,⟨(R u63 Z2839 63),(R Z7846 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z296,Z4344,Z296,Z296⟩,⟨(R Z1098 u54 54),(R Z5460 u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2050,Z6893,Z2050,Z2050⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z478 76),Z4947,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1300 28),Z5820,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u107 Z2271 107),Z7199,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3473⟩,⟨⟨(R Z677 u46 46),(R Z5099 u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1607 28),(R Z6286 u52 52),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2501 u128 128),(R Z7566 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5322,Z907,Z907⟩,⟨Z1951,Z6766,Z1951,Z1951⟩,Z2910⟩,⟨⟨(R u71 Z329 71),Z4548,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5598,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),Z6951,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3319⟩,⟨⟨(R u76 Z520 76),(R Z4987 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨Z2330,Z7273,Z2330,Z2330⟩,Z3534⟩,⟨⟨(R u7 Z716 7),(R Z5154 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z6394 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z7665 u52 52),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4216,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5369 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1975,(R Z6827 u52 52),Z1975,Z1975⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),(R Z4711 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z5633,Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),Z7046,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u76 Z590 76),Z5033,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1407 28),Z6070,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2393 126),(R Z7409 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨Z754,Z5201,Z754,Z754⟩,⟨Z1743,Z6502,Z1743,Z1743⟩,⟨Z2658,(R Z7728 u52 52),Z2658,Z2658⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z802 76),Z5245,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1829 36),Z6638,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7825 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4300 u117 117),Z270,Z270⟩,⟨(R u93 Z1054 93),(R Z5413 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2021 71),(R Z6876 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z4929,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5765,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2236 107),Z7145,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3445⟩,⟨⟨Z653,(R Z5080 u84 84),Z653,Z653⟩,⟨(R u62 Z1519 62),Z6186,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2463,Z7493,Z2463,Z2463⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4106 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z5293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z6713,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z309 7),Z4430,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z5468,Z1103,Z1103⟩,⟨Z2070,Z6897,Z2070,Z2070⟩,(R Z3121 u92 92)⟩,⟨⟨(R u76 Z482 76),Z4955,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1322,Z5845,Z1322,Z1322⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7224,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3500⟩,⟨⟨Z682,(R Z5119 u84 84),Z682,Z682⟩,⟨(R u28 Z1618 28),Z6322,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2506 u128 128),(R Z7586 u52 52),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z5341,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1959,Z6788,Z1959,Z1959⟩,Z2917⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5606,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5004,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1388 u92 92),Z6002,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2344 u125 125),(R Z7285 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R Z5174 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6418,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z7687 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4246,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z969 u87 87),Z5377,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1984 7),(R Z6837 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z367 71),Z4723,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1206,(R Z5647 u117 117),Z1206,Z1206⟩,⟨Z2183,Z7073,Z2183,Z2183⟩,Z3384⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5039,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z6090,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u63 Z2404 63),Z7437,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3642⟩,⟨⟨(R Z780 u12 12),Z5206,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6522,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2662,Z7787,Z2662,Z2662⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5263,Z811,Z811⟩,⟨(R (R u36 Z1839 36) u52 52),Z6658,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z7830 u52 52),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨Z288,Z4307,Z288,Z288⟩,⟨Z1078,Z5435,Z1078,Z1078⟩,⟨Z2030,Z6884,Z2030,Z2030⟩,(R u121 Z3046 121)⟩,⟨⟨Z459,Z4934,Z459,Z459⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2240 107),Z7153,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3454⟩,⟨⟨Z658,(R Z5086 u84 84),Z658,Z658⟩,⟨(R u63 Z1560 63),Z6214,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7520 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u50 Z873 50),Z5305,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1924,Z6735,Z1924,Z1924⟩,(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z317 7),(R Z4455 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,(R Z5484 u117 117),Z1112,Z1112⟩,⟨(R Z2077 u100 100),Z6910,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,(R Z4962 u117 117),Z491,Z491⟩,⟨(R (R Z1340 u92 92) u94 94),Z5866,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2295,Z7244,Z2295,Z2295⟩,Z3506⟩,⟨⟨(R Z702 u94 94),(R Z5125 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z6342 u52 52),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z7610 u52 52),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z5347,Z922,Z922⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4635 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5613 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6990 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3335⟩,⟨⟨(R u76 Z574 76),Z5013,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1392 u92 92),Z6018,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2377 126),(R Z7318 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨(R u71 Z739 71),(R Z5185 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z6438,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,Z7705,Z2644,Z2644⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4261,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),Z5390,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),(R Z6854 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z386,(R Z4906 u84 84),Z386,Z386⟩,⟨Z1224,(R Z5713 u117 117),Z1224,Z1224⟩,⟨Z2188,Z7079,Z2188,Z2188⟩,Z3390⟩,⟨⟨(R Z620 u29 29),Z5054,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1485 93),Z6118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2423 u43 43),Z7463,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩,⟨⟨(R u76 Z785 76),Z5214,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,Z6586,Z1765,Z1765⟩,⟨Z2697,(R Z7801 u52 52),Z2697,Z2697⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z5236,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1814 u100 100),Z6610,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7810 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4274,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z984 28),Z5398,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2007 71),(R Z6861 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4918 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u87 87),Z5730,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u107 Z2223 107),Z7092,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3424⟩,⟨⟨Z632,(R Z5066 u84 84),Z632,Z632⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6154,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2434 107),Z7470,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5273 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z6686,Z1894,Z1894⟩,⟨(R u63 Z2833 63),Z7843,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z293,Z4330,Z293,Z293⟩,⟨Z1087,Z5441,Z1087,Z1087⟩,⟨Z2044,Z6889,Z2044,Z2044⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨(R u28 Z1291 28),(R Z5784 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2256 36),(R Z7172 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3470⟩,⟨⟨Z669,(R Z5095 u84 84),Z669,Z669⟩,⟨(R u93 Z1591 93),Z6262,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2493,(R Z7555 u52 52),Z2493,Z2493⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u50 Z884 50),Z5317,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6750,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4539 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z5501,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u100 100),Z6939,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4983,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u28 Z1349 28),Z5966,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7263 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3525⟩,⟨⟨(R u7 Z710 7),(R Z5146 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6382,Z1659,Z1659⟩,⟨(R u50 Z2570 50),(R Z7632 u52 52),(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5365,Z942,Z942⟩,⟨Z1972,Z6813,Z1972,Z1972⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),Z4666,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1189,(R Z5628 u117 117),Z1189,Z1189⟩,⟨Z2151,Z7021,Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u76 Z583 76),Z5019,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1401 28),Z6042,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2388 126),Z7373,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3603⟩,⟨⟨(R u71 Z748 71),Z5197,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6478,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2652,Z7717,Z2652,Z2652⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,Z5242,Z799,Z799⟩,⟨(R u36 Z1823 36),Z6626,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7817 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z4297 u117 117),Z267,Z267⟩,⟨(R Z1044 u29 29),(R Z5408 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R Z6872 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z5748 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2233 107),Z7121,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3430⟩,⟨⟨(R u93 Z644 93),(R Z5075 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 Z1515 62),Z6174,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,(R Z7481 u52 52),Z2454,Z2454⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5288 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z6702 u52 52),Z1902,Z1902⟩,⟨(R u63 Z2840 63),(R Z7848 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z297,(R Z4354 u117 117),Z297,Z297⟩,⟨(R Z1100 u54 54),Z5462,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,Z3105⟩,⟨⟨(R u76 Z479 76),(R Z4948 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1302 28),Z5830,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7200 u52 52),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3488⟩,⟨⟨(R Z678 u46 46),(R Z5100 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1611 28),Z6294,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2503 u128 128),(R Z7576 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z911 u84 84),(R Z5323 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1952,(R Z6777 u52 52),Z1952,Z1952⟩,Z2911⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z5600,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),Z6956,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3321⟩,⟨⟨(R u76 Z522 76),Z4988,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,Z5982,Z1378,Z1378⟩,⟨Z2336,Z7274,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R Z5155 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z7672,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4233,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),Z5371,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1976,Z6828,Z1976,Z1976⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),(R Z4714 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1200,(R Z5634 u117 117),Z1200,Z1200⟩,⟨(R (R Z2162 u46 46) u58 58),Z7052,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5034,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1409 28),Z6074,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2394 126),Z7420,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3615⟩,⟨⟨Z758,Z5203,Z758,Z758⟩,⟨Z1756,Z6506,Z1756,Z1756⟩,⟨Z2659,Z7770,Z2659,Z2659⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z803 76),Z5258,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1831 36),(R Z6646 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2812 126),Z7826,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z285,Z4303,Z285,Z285⟩,⟨(R (R Z1072 u87 87) u117 117),Z5415,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2022 71),(R Z6879 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z436,Z4930,Z436,Z436⟩,⟨(R u121 Z1271 121),Z5766,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2237 107),Z7147,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3446⟩,⟨⟨Z654,(R Z5081 u84 84),Z654,Z654⟩,⟨(R u62 Z1520 62),Z6198,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2472,Z7496,Z2472,Z2472⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4107 u117 117),Z35,Z35⟩,⟨(R u65 Z856 65),(R Z5294 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z6718,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z2874 u87 87) u117 117)⟩,⟨⟨(R u7 Z312 7),Z4443,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,(R Z5469 u117 117),Z1105,Z1105⟩,⟨Z2071,Z6898,Z2071,Z2071⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z483,Z4956,Z483,Z483⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5848 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2281 76),(R Z7225 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3501⟩,⟨⟨Z683,(R Z5120 u84 84),Z683,Z683⟩,⟨(R u28 Z1623 28),Z6330,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2507,Z7602,Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4176 u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u114 114),Z5342,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1960,Z6789,Z1960,Z1960⟩,Z2920⟩,⟨⟨(R u7 Z336 7),Z4583,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5609,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z6980 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5007,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1389 u92 92),Z6006,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2345 u125 125),Z7286,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R Z5175 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6422,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z7700,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4247,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z971,(R Z5378 u117 117),Z971,Z971⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z368 71),Z4724,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1207,(R Z5648 u117 117),Z1207,Z1207⟩,⟨Z2185,Z7074,Z2185,Z2185⟩,Z3385⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5040,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z6094 u52 52),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u63 Z2409 63),Z7440,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3644⟩,⟨⟨(R Z781 u12 12),Z5209,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6526 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2663,Z7793,Z2663,Z2663⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5264 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z6666 u52 52),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨Z2825,Z7834,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4308,Z289,Z289⟩,⟨Z1079,Z5436,Z1079,Z1079⟩,⟨(R u36 Z2031 36),Z6885,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z461 u12 12),Z4935,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5779 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2241 107),Z7154,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3455⟩,⟨⟨Z660,(R Z5089 u84 84),Z660,Z660⟩,⟨(R Z1574 u29 29),Z6218,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7537 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4126 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z875,(R Z5308 u117 117),Z875,Z875⟩,⟨Z1928,Z6740,Z1928,Z1928⟩,Z2878⟩,⟨⟨(R u71 Z318 71),Z4461,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5485,Z1114,Z1114⟩,⟨(R Z2078 u100 100),Z6913,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z493,Z4963,Z493,Z493⟩,⟨Z1341,(R Z5869 u117 117),Z1341,Z1341⟩,⟨Z2306,(R Z7246 u52 52),Z2306,Z2306⟩,Z3517⟩,⟨⟨(R Z703 u94 94),(R Z5138 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6350,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z7616 u52 52),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4183 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z5348 u117 117),Z926,Z926⟩,⟨Z1965,Z6801,Z1965,Z1965⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z340 7),Z4642,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5614,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z7014 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩,⟨⟨(R u76 Z576 76),Z5014,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1395 28),(R Z6022 u52 52),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2380 126),(R Z7330 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R u71 Z740 71),(R (R Z5188 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R Z6442 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R Z7710 u52 52),Z2645,Z2645⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4262,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z5392,Z976,Z976⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,(R Z4908 u84 84),Z387,Z387⟩,⟨Z1228,Z5715,Z1228,Z1228⟩,⟨(R u107 Z2217 107),(R Z7080 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3412⟩,⟨⟨(R Z625 u29 29),(R Z5057 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),Z6134,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2428 107),Z7464,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651⟩,⟨⟨Z788,Z5215,Z788,Z788⟩,⟨(R Z1791 u43 43),(R Z6594 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7802,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35013 ok35013)
