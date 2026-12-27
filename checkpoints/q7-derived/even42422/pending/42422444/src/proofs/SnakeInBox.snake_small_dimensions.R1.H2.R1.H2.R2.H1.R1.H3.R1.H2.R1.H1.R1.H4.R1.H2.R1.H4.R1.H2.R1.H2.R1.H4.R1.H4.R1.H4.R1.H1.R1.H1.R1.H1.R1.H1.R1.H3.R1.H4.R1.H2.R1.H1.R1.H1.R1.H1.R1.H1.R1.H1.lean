import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37777 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 7453250302382673575962) (lf 90117)) (node (lf 3422871587) (lf 136351656640566) (lf 3422871587) (lf 3422871587)) (node (lf 12175328519692063694858) (lf 8043681241621995257920) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023651) (lf 137999715794980) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 123156845395979) (lf 8560262117887677497380) (lf 1269899)) (node (lf 11068532859376786292772) (lf 1053936877918650412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9002984002601856041108) (lf 8486529211176512684116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 1130522266477199422) (lf 3252619) (lf 3252619))) (node (node (lf 46731190509573) (lf 1117021358502264843) (lf 13557497930) (lf 46731190509573)) (node (lf 11437512784544503578646) (lf 116553870164020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025179297) (lf 1130531058946473992) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 7969849198544423469064) (lf 3309863) (lf 3309863))) (node (node (lf 981870491076804746) (lf 7822320292945868685340) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288670369) (lf 954863182332723254) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 1103489670912180246) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 7969687075554907602964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 118757591285786) (lf 1204363)) (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1053947873035206720) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 134701315129382) (lf 2007269) (lf 2007269))) (node (node (lf 11611119757) (lf 109955995090955) (lf 7969903258232626429990) (lf 11611119757)) (node (lf 846771849111306380) (lf 1053936877918699564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 136904298930389) (lf 1026943874973335642) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 16443621486) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044238822162438) (lf 6715389547731715719196) (lf 8191237178713918963774) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 109956934729780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 16845471756) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 828743704692031500) (lf 3391797) (lf 3391797))) (node (node (lf 103914654638235) (lf 1053928081825906716) (lf 103914654638235) (lf 103914654638235)) (node (lf 46734143692867) (lf 1117015865104990262) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076801067) (lf 1103475377529241626) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506533) (lf 909828289731313684) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 12349341728) (lf 4630814725)) (node (lf 1324114368157466630) (lf 126458065109076) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5839167571) (lf 8043735289215570313288) (lf 5839167571) (lf 5839167571)) (node (lf 136356019617974) (lf 1130525563669954602) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695903) (lf 900825487650652224) (lf 118758665027626) (lf 1695903)) (node (lf 20401618993) (lf 8043735273822407524396) (lf 20401618993) (lf 20401618993)) (node (lf 12765570287955625001034) (lf 138002266234954) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277077) (lf 5682227753418909384712) (lf 3277077) (lf 3277077))) (node (node (lf 14564139159) (lf 981870486713958428) (lf 7969903274725300846660) (lf 14564139159)) (node (lf 1414162721943142426) (lf 123159932780596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 107598678076773038304280644) (lf 1130496974890811412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162431) (lf 87970325725196) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 11543199788) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 123158724673594) (lf 15369674949) (lf 15369674949)) (node (lf 7315693613) (lf 1130534358689366042) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 87970996813846) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 15436144742) (lf 7969759141945038684196) (lf 1237127)) (node (lf 129204227498147) (lf 16644833400) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132995624981) (lf 1117015866312949832) (lf 51132995624981) (lf 51132995624981)) (node (lf 958557) (lf 134703731900490) (lf 958557) (lf 958557))) (node (node (lf 5570224147) (lf 116554004594699) (lf 118759067680816) (lf 5570224147)) (node (lf 12282388643) (lf 1117015864433901612) (lf 12282388643) (lf 12282388643)) (node (lf 6241820701) (lf 134702523547656) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 87970057289736) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320413320) (lf 954848888547131420) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105565935485086) (lf 1035927976698921014) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808365607) (lf 1130531059751780372) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 9395896332) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454623) (lf 704564) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098593321028) (lf 123159932780602) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1949872) (lf 1130522264463933472) (lf 1949872) (lf 1949872)) (node (lf 3391869) (lf 10066984982) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 85765799510027) (lf 855785094605422618) (lf 286739)) (node (lf 11476967587) (lf 704570) (lf 11476967587) (lf 11476967587)) (node (lf 15772246211) (lf 8633977051981774651456) (lf 15772246211) (lf 15772246211)) (node (lf 2056403) (lf 1103509463061299236) (lf 2056403) (lf 2056403))) (node (node (lf 9887652997285959254020) (lf 3892740107) (lf 7453277330577507614758) (lf 9887652997285959254020)) (node (lf 97318390292645) (lf 7822239236948668891180) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 123159932780630) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 134703328395332) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 10469457948) (lf 15570763880) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 125351036928052) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958062240) (lf 1130488178260787212) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260715) (lf 118756383326216) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 8412616103305648078876) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194036617376) (lf 8486457137089800208438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712016103) (lf 134700241387542) (lf 16712016103) (lf 16712016103)) (node (lf 3178845) (lf 87970862596116) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597587) (lf 11543863340) (lf 972862187813601306) (lf 1597587)) (node (lf 10773348927598900822020) (lf 116561655005256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879407095882) (lf 8486484164185122619456) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 8121147495) (lf 1130525563401519142) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 9060401210) (lf 8191327237512327004198) (lf 1187979)) (node (lf 12819243183) (lf 864785692227010604) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 8634103167064992415834) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 1130522267282505802) (lf 3260685) (lf 3260685))) (node (node (lf 12282159251) (lf 7822194192156302082076) (lf 122058542137406) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1117002666804314164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 1103500665357533196) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 6051225687487578062860) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638221) (lf 8486484144393913319452) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042021381) (lf 900825483422728250) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355938164705535475754) (lf 138001058578458) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3457383) (lf 111060607123476) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 704519) (lf 7969849211738563002400) (lf 13221568645)) (node (lf 127005875364007) (lf 1835094) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839151171) (lf 9150539933640156676168) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988264583272) (lf 16845766704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715085) (lf 123158187737099) (lf 8191327239711350259754) (lf 10805715085)) (node (lf 106114751766673) (lf 8634031084182186917932) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287405265141786) (lf 1130484879457419272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 7969624018563054534664) (lf 3277079) (lf 3277079))) (node (node (lf 12416360585) (lf 819740897981153308) (lf 14898937936) (lf 12416360585)) (node (lf 105565801250972) (lf 125359358771252) (lf 105565801250972) (lf 105565801250972)) (node (lf 107598678076771388835266596) (lf 1130507970007253012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 7453232280287582666764) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 11543429164) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 116554004594746) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960527) (lf 1103475377931894816) (lf 7449960527) (lf 7449960527)) (node (lf 3539315) (lf 7453232285785140805654) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1188989884648439812) (lf 15704612970) (lf 909828290805055524) (lf 1188989884648439812)) (node (lf 1053936882281627786) (lf 128658296356966) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51132995510293) (lf 9150639012831959007304) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 134704671424600) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 15033491542) (lf 8191327243009885143088) (lf 10403094675)) (node (lf 1387172460461703204) (lf 100059450884148) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376087639) (lf 1103489669972656136) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 91268592222216) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 1035913683047759900) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 7822284278442500816950) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 1130488178931875862) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8191264172823892541452) (lf 3342673) (lf 3342673))) (node (node (lf 106113677893777) (lf 15435874356) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107668906121) (lf 1117012562409111610) (lf 128107668906121) (lf 128107668906121)) (node (lf 974931) (lf 1103473179177041956) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 909809593470238742) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 999900282681540634) (lf 1106053)) (node (lf 12013854883) (lf 15435874362) (lf 12013854883) (lf 12013854883)) (node (lf 13624713357) (lf 1008922877649125440) (lf 13624713357) (lf 13624713357)) (node (lf 1728691) (lf 1130496976098770982) (lf 1728691) (lf 1728691))) (node (node (lf 1206988891270258692) (lf 119852807651339) (lf 1071957877524906022) (lf 1206988891270258692)) (node (lf 103915460059277) (lf 8633895976193365557292) (lf 103915460059277) (lf 103915460059277)) (node (lf 12618104419557713788950) (lf 126458870415446) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 16845979722) (lf 3514795) (lf 3514795))) (node (node (lf 10537312389) (lf 10469687324) (lf 999910180299456586) (lf 10537312389)) (node (lf 135802505339063) (lf 105558888153140) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181475939) (lf 1103475376589717516) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 8191264170624869285896) (lf 3440941) (lf 3440941))) (node (node (lf 18143888187405) (lf 1008922875233206300) (lf 18143888187405) (lf 18143888187405)) (node (lf 11880144581317376901187) (lf 1026920777310191670) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 136904835899593) (lf 1103512760656707606) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277151) (lf 7969732111551181389844) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 91270202834976) (lf 872488965)) (node (lf 125355869642914) (lf 125357748158536) (lf 125355869642914) (lf 125355869642914)) (node (lf 130856783569098) (lf 1035951072483262528) (lf 130856783569098) (lf 130856783569098)) (node (lf 974935) (lf 1130500274902138922) (lf 974935) (lf 974935))) (node (node (lf 1695889) (lf 15032860679) (lf 855785095679164458) (lf 1695889)) (node (lf 16040452267) (lf 8486367059599694495788) (lf 16040452267) (lf 16040452267)) (node (lf 16711885001) (lf 1053967672163516516) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 138003608223824) (lf 3211535) (lf 3211535))) (node (node (lf 10134659209) (lf 8412490002516081475612) (lf 972881979022901310) (lf 10134659209)) (node (lf 16711688377) (lf 1026937269984591924) (lf 16711688377) (lf 16711688377)) (node (lf 57731139264581) (lf 1103466581033435156) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473719) (lf 84671790792716) (lf 3473719) (lf 3473719))) (node (node (lf 846764701413228684) (lf 1035951070067343388) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14295802051) (lf 123158187737146) (lf 14295802051) (lf 14295802051)) (node (lf 131407411765419) (lf 16845586458) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457387) (lf 127553281785876) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 1835015) (lf 10738073632) (lf 11074183301)) (node (lf 1400875) (lf 16643981398) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1117002666804428872) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 1130525564072607792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 954873081225707592) (lf 12349472816) (lf 11879587985)) (node (lf 864788446912544912) (lf 1008926174841880620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 1130488177992351752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 7453151213295266594824) (lf 3195163) (lf 3195163))) (node (node (lf 14563942537) (lf 8043600157037493141532) (lf 130856380121176) (lf 14563942537)) (node (lf 4362592311) (lf 1117019159478976564) (lf 4362592311) (lf 4362592311)) (node (lf 128108474179749) (lf 1103492969312894996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 855785093665898508) (lf 3440961) (lf 3440961))) (node (node (lf 19327623196) (lf 126455380754476) (lf 19327623196) (lf 19327623196)) (node (lf 44535120437257) (lf 1035944469373550650) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 138001058627616) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 972878684648833046) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13490069641) (lf 94561490010123) (lf 7969849213937586257956) (lf 13490069641)) (node (lf 26941055131661) (lf 94561892728876) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 1035944469373567060) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 210014640652350) (lf 138004280049768) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161207443) (lf 123159932780555) (lf 909831590682116158) (lf 14161207443)) (node (lf 1499191) (lf 100061329932340) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 1130514566271811592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 7969759126551875895304) (lf 3178789) (lf 3178789))) (node (node (lf 10404369013426299748362) (lf 7822284264148849655836) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115691421881) (lf 8412580088802280210486) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071984270166999206) (lf 1103473178237517846) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473749) (lf 8560262104693537964044) (lf 3473749) (lf 3473749))) (node (node (lf 15100813457) (lf 105565330604086) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874296242312) (lf 136354475212858) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 679987) (lf 1103478676735262756) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 828750302701420570) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 981870486713761803) (lf 8191210137324945391642) (lf 1597573)) (node (lf 8338730055520019054755) (lf 116561118134336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1605772) (lf 9150539929242110165056) (lf 1605772) (lf 1605772)) (node (lf 958565) (lf 16845684774) (lf 958565) (lf 958565))) (node (node (lf 11611021453) (lf 100059450884107) (lf 7453367402570055188518) (lf 11611021453)) (node (lf 103915460010125) (lf 954857684640153644) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 1053967664244621398) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 16443490398) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 1044957171689521246) (lf 954848892909928580)) (node (lf 105015642742935) (lf 1035933474257109044) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024035) (lf 138001058463756) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 8560262102494514708488) (lf 3244337) (lf 3244337))) (node (node (lf 10478164980977407000588) (lf 981870486714236956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161633475) (lf 9150566945342316298294) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084363) (lf 1103472078994309146) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 7453250299084138692628) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 7969759139746015428640) (lf 1409392645)) (node (lf 125355869642884) (lf 14227783764) (lf 125355869642884) (lf 125355869642884)) (node (lf 22549241934) (lf 9150611986836148224064) (lf 22549241934) (lf 22549241934)) (node (lf 7986667575) (lf 16845717546) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 128649974464519) (lf 1071957877793341482) (lf 1302663)) (node (lf 1450033) (lf 8043681230626878980140) (lf 1450033) (lf 1450033)) (node (lf 52233044189259) (lf 9150639028225121796196) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 1103509466550960216) (lf 3326223) (lf 3326223))) (node (node (lf 12416458903) (lf 85765799706652) (lf 118760409858116) (lf 12416458903)) (node (lf 32439015923739) (lf 15033090100) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930430971973) (lf 1130493676355878932) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440955) (lf 8781343810401557757964) (lf 3440955) (lf 3440955))) (node (node (lf 10805829783) (lf 9150611967044938924060) (lf 10805829783) (lf 10805829783)) (node (lf 15369576645) (lf 1116998268757737530) (lf 15369576645) (lf 15369576645)) (node (lf 1126030764498567338) (lf 137999044706330) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3309935) (lf 8781559987581718446100) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 15301927012) (lf 8191264183819008819232) (lf 73735)) (node (lf 10994736881380184383498) (lf 136354072559706) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 981901281160872082) (lf 9150566955237920948296) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521802424) (lf 134703329247300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812111379) (lf 1117002666804314119) (lf 7969849220534656024624) (lf 1812111379)) (node (lf 3557187603) (lf 9150566939844758159404) (lf 3557187603) (lf 3557187603)) (node (lf 1126020317460381850) (lf 1130494775062216712) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375389) (lf 7453160220494521352200) (lf 3375389) (lf 3375389))) (node (node (lf 972865490509791368) (lf 8633895967397272535068) (lf 8560262138778398425162) (lf 972865490509791368)) (node (lf 106115691372703) (lf 100061329965110) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099005867796758692) (lf 1103500665894404116) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178821) (lf 104463000387596) (lf 3178821) (lf 3178821))) (node (node (lf 106113677910173) (lf 475188) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333810761) (lf 15033090106) (lf 57730333810761) (lf 57730333810761)) (node (lf 1076488969238724782) (lf 16845635616) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539321) (lf 7453340372176197894166) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 118758262374436) (lf 221195)) (node (lf 59926403964941) (lf 981879282806980652) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 8412697198885266473044) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 1103492972131467326) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 136354475212807) (lf 1044939579503476798) (lf 1220629)) (node (lf 65425170161703) (lf 1035927976698888244) (lf 65425170161703) (lf 65425170161703)) (node (lf 123160269373598) (lf 1130522262853320712) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162407) (lf 909828288926007304) (lf 3162407) (lf 3162407))) (node (node (lf 120407194820755) (lf 8412580074508629049372) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691323553) (lf 900819986804178998) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 1130500273559961622) (lf 1908841) (lf 1908841)) (node (lf 3408215) (lf 6125012668180596998164) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 15033876534) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1117019159478976570) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 16443015204) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 90170288537626) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 7969759136447480545306) (lf 155653)) (node (lf 3422904355) (lf 12885426234) (lf 3422904355) (lf 3422904355)) (node (lf 14698537163) (lf 1008916280579260480) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 1103500666968145956) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1053936877918584839) (lf 8781623046772594769956) (lf 1400971)) (node (lf 11068532859376786292748) (lf 1116987273641361452) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1098995421161226388) (lf 8634103163766457532500) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 1507408) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 5771837492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101313240) (lf 1103512759717183496) (lf 15101313240) (lf 15101313240)) (node (lf 3162411) (lf 107761266884616) (lf 3162411) (lf 3162411))) (node (node (lf 981871590588432522) (lf 900805693153017884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194305118384) (lf 8043735279319965663286) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257893) (lf 16442900502) (lf 15638257893) (lf 15638257893)) (node (lf 3440987) (lf 6051252713483388846100) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 1116978477548142603) (lf 909811792493494298) (lf 1335435)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989323) (lf 1116998268757917760) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 137999850012710) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 116553870163975) (lf 8191264187117543702566) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 1116987273641410604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101272277) (lf 1035951074228093018) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 16846274670) (lf 3178765) (lf 3178765))) (node (node (lf 1252047979033059334) (lf 774704901707366428) (lf 111063425695806) (lf 1252047979033059334)) (node (lf 9076653869361651925142) (lf 981894675969933364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 909804098395127820) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 81373255860236) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 1116978477548617756) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 8486529194683838267446) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076604459) (lf 1130496975293464602) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 972878684514615316) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 13422362635) (lf 909828290536620064) (lf 9463472261)) (node (lf 1324114369164140550) (lf 128657088397396) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 6107603027) (lf 1008922878185996360) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 1130534359763107882) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 954868679756480523) (lf 909820588586516522) (lf 1695919)) (node (lf 106114751783085) (lf 1008922876306948140) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955625000986) (lf 1103458883646619656) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 5903588682303826657288) (lf 3162391) (lf 3162391))) (node (node (lf 10805747849) (lf 123155771719708) (lf 8781623064364780814404) (lf 10805747849)) (node (lf 12953559213) (lf 1026940568519524404) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280612) (lf 1103478675661520916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211583) (lf 7453205258689818394636) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1026930672914726970) (lf 14295801989) (lf 14295801989)) (node (lf 1639370194860933164) (lf 1103472079396962336) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3424627) (lf 7453205264187376533526) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 15435874315) (lf 7969786163542802956324) (lf 1368199)) (node (lf 783720904639398026) (lf 126459138850916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 46734814781461) (lf 9150611991234194735176) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 138002266783818) (lf 893021) (lf 893021))) (node (node (lf 3422773267) (lf 1026937269984591883) (lf 909823887121399856) (lf 3422773267)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 1567303803656110108) (lf 138001058430984) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3522845) (lf 7453205256490795139080) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 981870486714007580) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1053942375476838454) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012188368994) (lf 1103512760522489876) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3440975) (lf 118756651761676) (lf 3440975) (lf 3440975))) (node (node (lf 10805813393) (lf 14630469684) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906181) (lf 1026940568519524410) (lf 128107668906181) (lf 128107668906181)) (node (lf 15973810352) (lf 1130525562998865952) (lf 15973810352) (lf 15973810352)) (node (lf 3416479) (lf 118757322850326) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 12349292570) (lf 548883)) (node (lf 12013838499) (lf 14630469690) (lf 12013838499) (lf 12013838499)) (node (lf 15772377291) (lf 9150485886046581620800) (lf 15772377291) (lf 15772377291)) (node (lf 2056371) (lf 1103512761596231716) (lf 2056371) (lf 2056371))) (node (node (lf 1206980094170578948) (lf 105557411659787) (lf 909828290939273254) (lf 1206980094170578948)) (node (lf 103915728511147) (lf 819749695953223724) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232641470487) (lf 1026940568519524438) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 1103500669115629636) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 105563585773596) (lf 15973417070) (lf 10537312403)) (node (lf 101717107957911) (lf 136347495383092) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101264032) (lf 1130491476795719692) (lf 15101264032) (lf 15101264032)) (node (lf 3309867) (lf 122054918258696) (lf 3309867) (lf 3309867))) (node (node (lf 51129505521691) (lf 8633977032190565351452) (lf 51129505521691) (lf 51129505521691)) (node (lf 869298094524989600) (lf 8634031089679745056822) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257865) (lf 1103500666028621846) (lf 15638257865) (lf 15638257865)) (node (lf 3293533) (lf 7453205263087864905748) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1597603) (lf 1105972) (lf 8781623041275036631066) (lf 1597603)) (node (lf 125905692565667) (lf 13422477384) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 8634058116775067467840) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 1103512761730449446) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 5771837451) (lf 8781623047872106397734) (lf 1187975)) (node (lf 16040468655) (lf 8043645201829859950636) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 9150612001129799385178) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 1130525565817438282) (lf 3293453) (lf 3293453))) (node (node (lf 12282224791) (lf 774704903586414620) (lf 127556100358206) (lf 12282224791)) (node (lf 12953526455) (lf 116554004594740) (lf 12953526455) (lf 12953526455)) (node (lf 15772442787) (lf 1130525561656688652) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 6125012663782550487052) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 8634058096983858167836) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953868501719538221060) (lf 954868679756480570) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13355938164705535279146) (lf 1103486372645683226) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539303) (lf 9932767252) (lf 3539303) (lf 3539303)))) (node (node (node (lf 10000375941) (lf 1106006) (lf 8191210140623480274976) (lf 10000375941)) (node (lf 819750800901554310) (lf 15301640278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839151123) (lf 123158724788296) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583256) (lf 1130514568956166192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 1026926274868150279) (lf 8560262121186212380714) (lf 11879456909)) (node (lf 12953460909) (lf 9150539918246993887276) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 1103464381204840456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 5682263782215928414216) (lf 3293463) (lf 3293463))) (node (node (lf 14563844233) (lf 7084369465202851627036) (lf 15570108496) (lf 14563844233)) (node (lf 1564735) (lf 126458870415412) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304034852) (lf 1103489670777962516) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 119858310889516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 981901273039798330) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 1130496975696117792) (lf 7449927759) (lf 7449927759)) (node (lf 3252619) (lf 7453250300183650320406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989884648439812) (lf 16644104312) (lf 972878685588357156) (lf 1188989884648439812)) (node (lf 1053937981793255562) (lf 136354877866086) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974726248130400632900) (lf 981901273039814740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16779215036) (lf 134705074077790) (lf 16779215036) (lf 16779215036))) (node (node (lf 12013707411) (lf 15033090059) (lf 8560262124484747264048) (lf 12013707411)) (node (lf 1387172460461703188) (lf 864791188308672564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6376087631) (lf 16442785800) (lf 6376087631) (lf 6376087631)) (node (lf 3277089) (lf 7453232278088559411208) (lf 3277089) (lf 3277089))) (node (node (lf 10404224881745549475850) (lf 1053928081825677340) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926223028272) (lf 864791189785149494) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1103469879702585366) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 8781559983183671934988) (lf 3375445) (lf 3375445))) (node (node (lf 123705863938193) (lf 15704342580) (lf 123705863938193) (lf 123705863938193)) (node (lf 127557845983428) (lf 125359358771258) (lf 127557845983428) (lf 127557845983428)) (node (lf 974899) (lf 1130494776941264932) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 8781623039076013375510) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 85767678558219) (lf 1071957876719599642) (lf 1138821)) (node (lf 15235080355) (lf 15704342586) (lf 15235080355) (lf 15235080355)) (node (lf 1654980) (lf 8412670166292385923136) (lf 1654980) (lf 1654980)) (node (lf 9224480056518695862450) (lf 1130500274633703462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940485) (lf 125351036878855) (lf 7453340380972290916390) (lf 9731940485)) (node (lf 103915728511141) (lf 9150404810258172526636) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104422856248672278) (lf 128657893703766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 2007120) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 119857237147676) (lf 999917876880851032) (lf 14295474325)) (node (lf 101717107859607) (lf 981890277923356724) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806339) (lf 1130496974353940492) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 8781559980984648679432) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521685) (lf 8412670146501176623132) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624713411) (lf 1116992771199778870) (lf 13624713411) (lf 13624713411)) (node (lf 16712016073) (lf 1130534358420930582) (lf 16712016073) (lf 16712016073)) (node (lf 3318163) (lf 91269397528596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 475143) (lf 7453232291282698944544) (lf 1409359877)) (node (lf 1026915284114751620) (lf 126457259802696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184723389923400) (lf 1053965470992777280) (lf 184723389923400) (lf 184723389923400)) (node (lf 974903) (lf 138001058709546) (lf 974903) (lf 974903))) (node (node (lf 1302667) (lf 15032860683) (lf 909828291207708714) (lf 1302667)) (node (lf 12819226791) (lf 8633941012189639344172) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 1117018066946818148) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 134705744511056) (lf 3244303) (lf 3244303))) (node (node (lf 12416376981) (lf 8633850931400998748188) (lf 8191327250706466537534) (lf 12416376981)) (node (lf 136352328261814) (lf 1035944469373550644) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731139264549) (lf 1130488178797658132) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522871) (lf 7453178237092054122508) (lf 3522871) (lf 3522871))) (node (node (lf 846763051944411276) (lf 1053965468576858140) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369543875) (lf 1026926274868150330) (lf 15369543875) (lf 15369543875)) (node (lf 129207851638955) (lf 909811794976522266) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539307) (lf 909808493958610964) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 1835143) (lf 118757993938976) (lf 13221666949)) (node (lf 58827831877675) (lf 15034171482) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 1008926176720928840) (lf 14295916691) (lf 14295916691)) (node (lf 136904835801273) (lf 1130534360165761072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 792721505079361672) (lf 109960223178824) (lf 909828291610361904) (lf 792721505079361672)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 1130491476527284232) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244315) (lf 666607517010395144) (lf 3244315) (lf 3244315))) (node (node (lf 14564139169) (lf 1008906382558543900) (lf 127558247841886) (lf 14564139169)) (node (lf 4228341815) (lf 864791188308705334) (lf 4228341815) (lf 4228341815)) (node (lf 1099005867797004484) (lf 1130514567077117972) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522881) (lf 12349177868) (lf 3522881) (lf 3522881))) (node (node (lf 158333969637404) (lf 128654404042796) (lf 158333969637404) (lf 158333969637404)) (node (lf 57730333745221) (lf 1053958868151468090) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 1103486373048336416) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900799099506311300) (lf 819749693805658123) (lf 8191210142822503530532) (lf 900799099506311300)) (node (lf 59926672416811) (lf 864785690750517292) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400518164) (lf 1053958868151484500) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 210014640521278) (lf 138004682702958) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013756563) (lf 1117012562409111563) (lf 104465953325118) (lf 12013756563)) (node (lf 34638307680295) (lf 981884780365135924) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195679) (lf 134699301863432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 96766150443016) (lf 3195173) (lf 3195173))) (node (node (lf 87421711769747) (lf 864776896133988380) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691421873) (lf 8486367065097252634678) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108013067185963174) (lf 1130494776001740822) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 8781623033578455236620) (lf 3490133) (lf 3490133))) (node (node (lf 15101075617) (lf 109963377180726) (lf 15101075617) (lf 15101075617)) (node (lf 127557845983368) (lf 1053967664244621370) (lf 127557845983368) (lf 127557845983368)) (node (lf 13651122103079349665842) (lf 134702523777060) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3441023) (lf 87971265249306) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 123155771523079) (lf 107762474844186) (lf 1204359)) (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 981890277923536960) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 909818392046288934) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 864791188308672523) (lf 11140726822) (lf 95118293049477)) (node (lf 846773498580123812) (lf 981879282807029804) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526426882121) (lf 1117018059967332438) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 16846143582) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 128653330300956) (lf 1071978769453793374) (lf 1237015)) (node (lf 135802505322663) (lf 1053947873035026484) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 1130507969470382092) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 8781623031379431981064) (lf 3260721) (lf 3260721))) (node (node (lf 10478164982626875768844) (lf 123155771998236) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235375299) (lf 1026943872557416502) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084331) (lf 1130493676758532122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 7969759133148945661972) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 96767761055776) (lf 2483134469)) (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 184723389923400) (lf 8634112159970596012096) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712130791) (lf 1130514568553513002) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 128649974464523) (lf 7453340383171314171946) (lf 1433735)) (node (lf 167130062790700) (lf 1008916279237083180) (lf 167130062790700) (lf 167130062790700)) (node (lf 52233044189211) (lf 137999716098084) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178773) (lf 1103512765085892696) (lf 3178773) (lf 3178773))) (node (node (lf 14563942551) (lf 864776894657495068) (lf 122058944790596) (lf 14563942551)) (node (lf 1414164371814629418) (lf 125351037157428) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 59930430971941) (lf 1103473178103300116) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473723) (lf 6051252709085342334988) (lf 3473723) (lf 3473723))) (node (node (lf 12819112095) (lf 9150638988642703196188) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 954873077803057210) (lf 13490495621) (lf 13490495621)) (node (lf 1126029114627145898) (lf 1103500666297057306) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3342703) (lf 972858889278717972) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 15301640203) (lf 8191327234213792120864) (lf 188423)) (node (lf 10994736881380117200906) (lf 15302656100) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 1026943873765376072) (lf 1744981) (lf 1744981)) (node (lf 1121530463204868280) (lf 2007224) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5570207763) (lf 1117002667811340360) (lf 107763951239216) (lf 5570207763)) (node (lf 3959873587) (lf 1026943871886327852) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 1103475376321282056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 5903651732698609958920) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320429716) (lf 9150404801462079504412) (lf 1071975465952673872) (lf 972878685320429716)) (node (lf 864796144030826654) (lf 981884780365168694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 1103503964429336596) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7453340366678639755276) (lf 3227973) (lf 3227973))) (node (node (lf 123705863954589) (lf 12885426228) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852041) (lf 125351037157434) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927409) (lf 1103492970118201376) (lf 16040927409) (lf 16040927409)) (node (lf 3187075) (lf 7969849206241004863510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 900814492534374444) (lf 909817290051633188) (lf 352267)) (node (lf 26941055082509) (lf 123156845461548) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1026943874570682452) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 1130514569895690302) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 136354475212811) (lf 1071961177267748926) (lf 29139004465171)) (node (lf 65424633159703) (lf 1116992771199516724) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008928926708908190) (lf 1103503963624030216) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 972878683709308936) (lf 3211559) (lf 3211559))) (node (node (lf 711654513434574986) (lf 8486367050803601473564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115557171377) (lf 1008916279908171830) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 138001058545686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 828747003763834900) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 125356540198966) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1117021358502264890) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 16845668388) (lf 2007251) (lf 2007251)) (node (lf 1105931) (lf 7453223280784909303834) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 286725) (lf 85765396856843) (lf 7453277323980437848090) (lf 286725)) (node (lf 6644129827) (lf 13422362682) (lf 6644129827) (lf 6644129827)) (node (lf 15772278987) (lf 8412616123096857378880) (lf 15772278987) (lf 15772278987)) (node (lf 2023603) (lf 1103503965503078436) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 1116987273641295879) (lf 7453250308979743342630) (lf 1663115)) (node (lf 11068532857727317475340) (lf 819749694074175532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070629994644) (lf 8634112170965712289876) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3285391) (lf 16443277380) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122309) (lf 10469408796) (lf 14497022040) (lf 46732801122309)) (node (lf 11437512784544503480342) (lf 119852807700532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709958062240) (lf 1130534357481406472) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195179) (lf 111059801817096) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 869299194305118368) (lf 1008922876978036790) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835916005) (lf 16845553686) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 6125039689778361270292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 11543085063) (lf 7969903251635556663322) (lf 1597579)) (node (lf 10773132750418740527108) (lf 128655746220096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449731147) (lf 1008926176184057920) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1103500667102363686) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 116553870163979) (lf 8560199068592405823526) (lf 647179)) (node (lf 11879702699) (lf 7379562415175108132908) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026697) (lf 1053965472737607770) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 111058526797898) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044238822162438) (lf 7084324429206577840156) (lf 12751339582) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 123158724673588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717))) (node (node (lf 103914386186381) (lf 1008926173768138780) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042021443) (lf 8634103147273783115830) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830516477995) (lf 1130500273828397082) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 7453340371076686266388) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 972878685319921696) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 136353669906516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5704933443) (lf 8412670170690432434248) (lf 5704933443) (lf 5704933443)) (node (lf 66528440295513) (lf 1130507971886301232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7600842271574581133446) (lf 105558888153099) (lf 8191264189316566958122) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 8412670155297269645356) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955624935450) (lf 1130480481410842632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211543) (lf 76974940848136) (lf 3211543) (lf 3211543))) (node (node (lf 12416458901) (lf 1035913683047710748) (lf 130855440597066) (lf 12416458901)) (node (lf 12953559197) (lf 1035947767908483124) (lf 12953559197) (lf 12953559197)) (node (lf 107598382910851810972958756) (lf 134702523645972) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244351) (lf 7969714092754625363980) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 109962706092076) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 1053952271081603130) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 1130493677161185312) (lf 1957999) (lf 1957999)) (node (lf 3473779) (lf 90170020102166) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122313) (lf 15436177510) (lf 855785095276511268) (lf 1122313)) (node (lf 8633859947400709554314) (lf 128658162139236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076869) (lf 8634112164368642523208) (lf 51133264076869) (lf 51133264076869)) (node (lf 208914994790492) (lf 16443179088) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 5570256915) (lf 1117009263874179083) (lf 8191264192615101841456) (lf 5570256915)) (node (lf 100067571941522) (lf 8634112148975479734316) (lf 100067571941522) (lf 100067571941522)) (node (lf 1826911) (lf 1103486371437723656) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 90169080578056) (lf 3178785) (lf 3178785))) (node (node (lf 50029725442067) (lf 123155771768860) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015575691422) (lf 1116992771199549494) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400238713586335782) (lf 1130534358286712852) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3178833) (lf 122055186694156) (lf 3178833) (lf 3178833))) (node (node (lf 12953329821) (lf 1835060) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 1035947767908483130) (lf 119310502109321) (lf 119310502109321)) (node (lf 1900720) (lf 1103509462792863776) (lf 1900720) (lf 1900720)) (node (lf 3441021) (lf 122055857782806) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 954848888546885639) (lf 909828290133966874) (lf 548899)) (node (lf 15235063971) (lf 1835066) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 954868679890862144) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 1130534359360454692) (lf 1859795) (lf 1859795))) (node (node (lf 1206988890263601156) (lf 116553870114827) (lf 972878685722574886) (lf 1206988890263601156)) (node (lf 97318390292621) (lf 1008906383632285740) (lf 97318390292621) (lf 97318390292621)) (node (lf 65427317907479) (lf 1053962166686400598) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 1103509465208782916) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 109961632350236) (lf 111063023091786) (lf 14295408787)) (node (lf 105015777091751) (lf 900825483422728244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 1103472078054785036) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 127552476479496) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 1130525562327777302) (lf 16712016101) (lf 16712016101)) (node (lf 3342685) (lf 90169885884436) (lf 3342685) (lf 3342685)))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 90170691190816) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 119860189937736) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1130534359494672422) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 119852807700491) (lf 7453277332776530870314) (lf 1302673)) (node (lf 11745452199) (lf 1008911881190506540) (lf 11745452199) (lf 11745452199)) (node (lf 15101272265) (lf 9150639022727563657306) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 1130534361910591562) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 8043555121041219354652) (lf 909831583702794302) (lf 819742003734659206)) (node (lf 136902151184567) (lf 981901273039798324) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 828747003226963980) (lf 3408183) (lf 3408183))) (node (node (lf 720662262378037388) (lf 9150566931048665137180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490495683) (lf 105558888153146) (lf 13490495683) (lf 13490495683)) (node (lf 13355929156955920744490) (lf 1130507970409906202) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391851) (lf 118757188632596) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 1138774) (lf 107762877497376) (lf 11074117765)) (node (lf 1035923583015338118) (lf 15435874390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107586627) (lf 1026930672914841672) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988130267224) (lf 1103500667773452336) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805715081) (lf 1026926277485690944) (lf 8781623050071129653290) (lf 10805715081)) (node (lf 11879686289) (lf 123156845740076) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 1130485978969063432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 5903624711100845686792) (lf 3326231) (lf 3326231))) (node (node (lf 14564139157) (lf 7822239228152575868956) (lf 122060286967896) (lf 14564139157)) (node (lf 35738356244535) (lf 136354475212852) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425541) (lf 16442884116) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 7969759128750899150860) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 15033794604) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 123159530078266) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493627318350) (lf 1130500274231050272) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3375481) (lf 7453277321781414592534) (lf 3375481) (lf 3375481)))) (node (node (node (lf 145140366778374) (lf 16643981323) (lf 104464611000356) (lf 145140366778374)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 123159530094676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449862207) (lf 138003608961118) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161191059) (lf 128649974693895) (lf 8781623053369664536624) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 900819985864507444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376054863) (lf 16845438984) (lf 6376054863) (lf 6376054863)) (node (lf 3293473) (lf 93467615510536) (lf 3293473) (lf 3293473))) (node (node (lf 10404368996933625331722) (lf 1116978477548388380) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 175926223028256) (lf 8043645207327418089526) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 1130491477466808342) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 972854491232206860) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454621) (lf 16643981364) (lf 123708011454621) (lf 123708011454621)) (node (lf 118760746287240) (lf 126458870415418) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 1103475378200330276) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 6051252716781923729434) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 85771235803164) (lf 7453340374375221149722) (lf 1204357)) (node (lf 12013887651) (lf 16643981370) (lf 12013887651) (lf 12013887651)) (node (lf 1654924) (lf 8486457142587358347328) (lf 1654924) (lf 1654924)) (node (lf 2007157) (lf 138001058676774) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 125351036878859) (lf 7969849215037097885734) (lf 95118293082253)) (node (lf 97318390243469) (lf 864785690750566444) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 136354475212886) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 2056272) (lf 3383707) (lf 3383707))) (node (node (lf 14295408773) (lf 15033663516) (lf 1044953873154637912) (lf 14295408773)) (node (lf 135802102669479) (lf 123158187737140) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 1103478675124649996) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 1044909887320621064) (lf 3178801) (lf 3178801))) (node (node (lf 10477894764999764770828) (lf 8486457122796149047324) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 1008926175512969270) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129425608) (lf 1103469879971020826) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342687) (lf 7453232284685629177876) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 475147) (lf 93469226123296) (lf 2483101701)) (node (lf 125355399856260) (lf 128656283091016) (lf 125355399856260) (lf 125355399856260)) (node (lf 184723389923400) (lf 1117015865776078912) (lf 184723389923400) (lf 184723389923400)) (node (lf 7986798679) (lf 1130507971483648042) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 15033524282) (lf 972878685991010346) (lf 1433739)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1117019166458445926) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 138004682096720) (lf 3260687) (lf 3260687))) (node (node (lf 14563860629) (lf 9150359765465805717532) (lf 8560262132181328658494) (lf 14563860629)) (node (lf 34638576115755) (lf 1117009263874179124) (lf 34638576115755) (lf 34638576115755)) (node (lf 59930162520133) (lf 1130491477332590612) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 7969687071156861091852) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413179532) (lf 1117015863360159772) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125908377182403) (lf 1035933474257109050) (lf 125908377182403) (lf 125908377182403)) (node (lf 1126030764498763978) (lf 1103492969715548186) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3342701) (lf 7969903248337021779988) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221798021) (lf 1835019) (lf 127554087092256) (lf 13221798021)) (node (lf 10994520700901422022666) (lf 125358956118106) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698569923) (lf 8412697192288196706376) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933528) (lf 134702926594110) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1204243) (lf 981894678989979720) (lf 972878686393663536) (lf 1204243)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868826) (lf 1103472077786349576) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 7969660047360073564168) (lf 3277083) (lf 3277083))) (node (node (lf 14564139145) (lf 8412535038512355262492) (lf 972888576092667978) (lf 14564139145)) (node (lf 1432179870104240182) (lf 900819985864540214) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1099005867797004452) (lf 134700107169812) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 19327877153) (lf 136350985551916) (lf 19327877153) (lf 19327877153)) (node (lf 48933166948361) (lf 1117009263874179130) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 1130507970812559392) (lf 16040911055) (lf 16040911055)) (node (lf 3473785) (lf 1071957876451164182) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1138699) (lf 94561892663303) (lf 111061680865316) (lf 1138699)) (node (lf 24741897609229) (lf 954857684640104492) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1117009263874195540) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014103650366) (lf 16443228222) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161240211) (lf 125359358771211) (lf 972881985465417790) (lf 14161240211)) (node (lf 30239992635415) (lf 123157516566580) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269373646) (lf 137997836746760) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227941) (lf 855785093397463048) (lf 3227941) (lf 3227941))) (node (node (lf 120407194837147) (lf 8043645193033766928412) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 8633941017687197483062) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365787996326) (lf 1103475377260806166) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539285) (lf 7453160227091591118868) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454609) (lf 116560447045686) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044953874296242312) (lf 1117018059967332410) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023669) (lf 138001058660388) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 7453205266386399789082) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335431) (lf 1026906483658555403) (lf 111061009776666) (lf 1335431)) (node (lf 55528894275619) (lf 119859653066816) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 123158187917376) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 1103492970520854566) (lf 958517) (lf 958517))) (node (node (lf 10537246853) (lf 900819990092513334) (lf 118758396592166) (lf 10537246853)) (node (lf 792728653582860428) (lf 123156845510700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865737) (lf 1117019159478976598) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 16443572328) (lf 3260681) (lf 3260681))) (node (node (lf 1252030384766599174) (lf 136349911810076) (lf 1071984267011932264) (lf 1252030384766599174)) (node (lf 135801968320663) (lf 1116998268757737524) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772459235) (lf 1103489670241091596) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 6051198665889813790732) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 1026906483659030556) (lf 88521223397525) (lf 88521223397525)) (node (lf 1017928978064244931) (lf 1035951071812173878) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 59930565173323) (lf 1103473178505953306) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424613) (lf 7453277320681902964756) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 12886040640) (lf 7453277327278972731424) (lf 2483200005)) (node (lf 56628540137507) (lf 15034122324) (lf 56628540137507) (lf 56628540137507)) (node (lf 22549241928) (lf 9150620994035402981440) (lf 22549241928) (lf 22549241928)) (node (lf 16712130743) (lf 138000118448170) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 128652189450298) (lf 7969849217236121141290) (lf 1695879)) (node (lf 20401496108) (lf 8412616112101741101100) (lf 20401496108) (lf 20401496108)) (node (lf 52232909905947) (lf 138001460928574) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 1130534363252768862) (lf 3195157) (lf 3195157))) (node (node (lf 12416376969) (lf 954848888547082268) (lf 127556503011396) (lf 12416376969)) (node (lf 1414164371814629402) (lf 126450683002932) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139018789) (lf 1130494775867523092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 6125039685380314759180) (lf 3506491) (lf 3506491))) (node (node (lf 14966595743) (lf 11543150636) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 109956934729786) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742821) (lf 1130525562596212762) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 84672461881366) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 15301959780) (lf 7453232293481722200100) (lf 319495)) (node (lf 96218878664867) (lf 15436873830) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933972369429) (lf 1035951073020133448) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056427) (lf 2056376) (lf 2056427) (lf 2056427))) (node (node (lf 1812127763) (lf 1117002666804314123) (lf 111062486171696) (lf 1812127763)) (node (lf 3959840803) (lf 1035951071141085228) (lf 3959840803) (lf 3959840803)) (node (lf 6241869909) (lf 1130496974085505032) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 84671522357256) (lf 3440925) (lf 3440925))) (node (node (lf 972878684649324680) (lf 864776894657544220) (lf 8560289168072744091736) (lf 972878684649324680)) (node (lf 105565935550638) (lf 123157516599350) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731273482279) (lf 1130525562193559572) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457353) (lf 107761535320076) (lf 3457353) (lf 3457353))) (node (node (lf 12953329823) (lf 13422362676) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 128649974693946) (lf 57729796874249) (lf 57729796874249)) (node (lf 1949928) (lf 1130514567882424352) (lf 1949928) (lf 1949928)) (node (lf 3219847) (lf 8191210135125922136086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 614411) (lf 94563771711499) (lf 7969903257133114802212) (lf 614411)) (node (lf 59926672416805) (lf 1026915279751774252) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098997070630109380) (lf 1035951073825439828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 138001460625470) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509587) (lf 136354475368568) (lf 13154844740) (lf 46731190509587)) (node (lf 11437260579116744491030) (lf 105557411708980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269275294) (lf 1130525561388253192) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 104462731952136) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 8633941003393546321948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171361) (lf 8486403093894271664182) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498697) (lf 1103486372377247766) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 84672327663636) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 7822320312737077985344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 909817292534661156) (lf 2007219) (lf 2007219)) (node (lf 9328607239) (lf 91269800181786) (lf 9328607239) (lf 9328607239)))))) (node (node (node (node (node (lf 548869) (lf 819740897712504839) (lf 7969786158045244817434) (lf 548869)) (node (lf 11208532131) (lf 14227767354) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 8486403099391829803072) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 1130525563267301412) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 7969759143044550311974) (lf 1155085)) (node (lf 11068532859376786243596) (lf 7379517379178834346028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106587159) (lf 9150639019429028773972) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 16845930564) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 100066027552796) (lf 14899675230) (lf 10182836931262867980292)) (node (lf 105015777091763) (lf 15032860724) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101313184) (lf 1130484879725854732) (lf 15101313184) (lf 15101313184)) (node (lf 3244331) (lf 9127460872) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236565) (lf 1008916278163341340) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305052832) (lf 8412670160794827784246) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108608659657) (lf 1130514567211335702) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539291) (lf 828750302298767380) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 11543085067) (lf 8191264180520473935898) (lf 1335443)) (node (lf 10773348923200854310916) (lf 136352327729216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449862223) (lf 8412697187890150195264) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 1130522264866586662) (lf 991351) (lf 991351))) (node (node (lf 148439304323078) (lf 5771837447) (lf 8781559997477323096102) (lf 148439304323078)) (node (lf 11879702695) (lf 7822284272944942678060) (lf 11879702695) (lf 11879702695)) (node (lf 14564368585) (lf 1117015867520909402) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 138002265931850) (lf 3244301) (lf 3244301))) (node (node (lf 10671546515) (lf 7379472334386467536924) (lf 118760007204926) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 1026930672914726964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 137998105182220) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7453160222693544607756) (lf 3506485) (lf 3506485))) (node (node (lf 88521223348365) (lf 8412697168098940895260) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 9150620988537844842550) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164705535475786) (lf 134702523695130) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408231) (lf 107762072190996) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 7453340377673756033056) (lf 11074084997)) (node (lf 127005875298467) (lf 14630469718) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 8634031099575349706824) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 16443113520) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 123158187737095) (lf 8781559999676346351658) (lf 9731940489)) (node (lf 12953460911) (lf 8486457131592242069548) (lf 12953460911) (lf 12953460911)) (node (lf 12765561280206010400794) (lf 1103463281693196296) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 7453115184498247565320) (lf 3227927) (lf 3227927))) (node (node (lf 14563942549) (lf 1116978477548339228) (lf 14496235600) (lf 14563942549)) (node (lf 12684992669) (lf 1117012562409111604) (lf 12684992669) (lf 12684992669)) (node (lf 107598678058756990325784612) (lf 1103486372243030036) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 7969732107153134878732) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1117002666804314170) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960551) (lf 1130494776672829472) (lf 7449960551) (lf 7449960551)) (node (lf 3506547) (lf 7453223278585886048278) (lf 3506547) (lf 3506547)))) (node (node (node (lf 145136138895364) (lf 15704342539) (lf 12349374500) (lf 145136138895364)) (node (lf 1053937981860438154) (lf 136354743648356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933972254741) (lf 9150620998433449492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 16845832272) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 119855827861590) (lf 8781560002974881234992) (lf 10134659219)) (node (lf 29140480991253) (lf 9150638997438796218412) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909938767) (lf 1130507969201946632) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211553) (lf 7453223270889304653832) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 1026906483658801180) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 1103466581167652886) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244369) (lf 130851279847436) (lf 3244369) (lf 3244369))) (node (node (lf 15100813469) (lf 15301640244) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 1053962166686400570) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 1130534359092019232) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 127553416003606) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 972878684917268506) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 15301640250) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 8043735284817523802176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 1103475378334548006) (lf 1859763) (lf 1859763))) (node (node (lf 1206988891270258698) (lf 9060401204) (lf 999900283486847014) (lf 1206988891270258698)) (node (lf 95119232770189) (lf 8412535047308448284716) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856315822162) (lf 125359358771286) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3449251) (lf 16443326538) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 116558702215196) (lf 972888582535184458) (lf 117108525670547)) (node (lf 105015777091735) (lf 954868679756480564) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 909801896888844296) (lf 3391789) (lf 3391789))) (node (node (lf 51129237069845) (lf 954848888681562140) (lf 51129237069845) (lf 51129237069845)) (node (lf 5033730115) (lf 123157516828726) (lf 5033730115) (lf 5033730115)) (node (lf 15638241481) (lf 1103509462121775126) (lf 15638241481) (lf 15638241481)) (node (lf 3244383) (lf 7453223277486374420500) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 7453223284083444187168) (lf 1089541)) (node (lf 94569074278532) (lf 15034024008) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1026943873228505152) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 1103478677137915946) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 119856096297018) (lf 7969786166841337839658) (lf 1433745)) (node (lf 12819226795) (lf 8412580083304722071596) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 1035953273654001764) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 134704670638160) (lf 3162383) (lf 3162383))) (node (node (lf 10805764245) (lf 1008900885000323100) (lf 8781560010671462629438) (lf 10805764245)) (node (lf 16711622839) (lf 123159530078260) (lf 16711622839) (lf 16711622839)) (node (lf 59930430972003) (lf 1103464382010146836) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424567) (lf 7010456379322219577356) (lf 3424567) (lf 3424567))) (node (node (lf 846764701413228692) (lf 1026943870812586012) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 117111478853827) (lf 981890277923356730) (lf 117111478853827) (lf 117111478853827)) (node (lf 13355938164155175485482) (lf 1103489671180615706) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441003) (lf 122055723565076) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 14630469643) (lf 111061412429856) (lf 13221601413)) (node (lf 1035927981531652230) (lf 15704342614) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 1053952271081717832) (lf 14698586323) (lf 14698586323)) (node (lf 136905775456441) (lf 1130522265537675312) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456905) (lf 1035933476740448320) (lf 855785096081817648) (lf 11879456905)) (node (lf 12953460881) (lf 1116987273641639980) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 1103466580228128776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 81372987424776) (lf 3162395) (lf 3162395))) (node (node (lf 12416458889) (lf 819740899860201500) (lf 127557845188696) (lf 12416458889)) (node (lf 4362592315) (lf 1117018059967332404) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 16845537300) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 7969786150348663422988) (lf 3408193) (lf 3408193))) (node (node (lf 158333969637404) (lf 125355869110316) (lf 158333969637404) (lf 158333969637404)) (node (lf 57729796874309) (lf 1026937269984591930) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943847) (lf 134702523744288) (lf 16040943847) (lf 16040943847)) (node (lf 3408249) (lf 909828289865531414) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490004101) (lf 16644137080) (lf 7453340379872779288612) (lf 13490004101)) (node (lf 26941055131685) (lf 819749693805723692) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974708232082422267924) (lf 1026937269984608340) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640652382) (lf 134705745166440) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10403111059) (lf 136347495612427) (lf 12752191550) (lf 10403111059)) (node (lf 1387172460461588500) (lf 954863182198259764) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1576312102422495310) (lf 1103492968507588616) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3326241) (lf 7453250292487068925960) (lf 3326241) (lf 3326241))) (node (node (lf 10404369013426366930954) (lf 7379562406379015110684) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 175926222913568) (lf 1008911881861595190) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365787996386) (lf 1103472078725873686) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424597) (lf 8191327223218675843084) (lf 3424597) (lf 3424597))) (node (node (lf 12953329809) (lf 12214288438) (lf 12953329809) (lf 12953329809)) (node (lf 127556839309448) (lf 128657893703738) (lf 127556839309448) (lf 127556839309448)) (node (lf 811059) (lf 1130496975964553252) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 981870486713761799) (lf 7969849208440028119066) (lf 1335429)) (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (node (lf 13557596300) (lf 8634031095177303195712) (lf 13557596300) (lf 13557596300)) (node (lf 991349) (lf 1130507971215212582) (lf 991349) (lf 991349))) (node (node (lf 10537279629) (lf 136347495333899) (lf 107763280150566) (lf 10537279629)) (node (lf 103915728511117) (lf 900814488306401324) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603593) (lf 1035953265466703958) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 16443441240) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 125354795368476) (lf 1071975470918910040) (lf 117108525670533)) (node (lf 135802102669463) (lf 1026926274868150324) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913024067) (lf 1130500272888872972) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 8191327221019652587528) (lf 3211569) (lf 3211569))) (node (node (lf 10478164982626875817996) (lf 9150539909450900865052) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235326147) (lf 8412697182392592056374) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 1130491477735243802) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7969741118750436147220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 7453250305681208459296) (lf 4630585349)) (node (lf 1026915284114751620) (lf 136352864600136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184723389923400) (lf 8634103152771341254720) (lf 184723389923400) (lf 184723389923400)) (node (lf 7986798647) (lf 16443064362) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 125351036928011) (lf 999900283755282474) (lf 1695883)) (node (lf 16040583343) (lf 7822320301741961707564) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189267) (lf 1117021365481701482) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293455) (lf 1103503968992739416) (lf 3293455) (lf 3293455))) (node (node (lf 10805764233) (lf 819740897712701468) (lf 13153992772) (lf 10805764233)) (node (lf 34638576050203) (lf 119852807929908) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162520101) (lf 1103472078591655956) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391803) (lf 8191048000041778364428) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 8634103132980131954716) (lf 10805829787) (lf 10805829787)) (node (lf 14295834821) (lf 1053947873035026490) (lf 14295834821) (lf 14295834821)) (node (lf 1126030764498763946) (lf 1130514567479771162) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3285391) (lf 8191264177221939052564) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 15301640199) (lf 909815091028377632) (lf 1105927)) (node (lf 10994736873683535806474) (lf 128657491050586) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569875) (lf 8634058121173113978952) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933496) (lf 138001461477438) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1543675923) (lf 123158725189704) (lf 7453340386469849055280) (lf 1543675923)) (node (lf 3959857203) (lf 8634058105779951190060) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331803290) (lf 1130493675550572552) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293467) (lf 82472499068936) (lf 3293467) (lf 3293467))) (node (node (lf 828750302433935496) (lf 8486322014807327686684) (lf 1044946171204337738) (lf 828750302433935496)) (node (lf 106115691372719) (lf 954863182198292534) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099004218327990436) (lf 137998642053140) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457347) (lf 1071957875780075532) (lf 3457347) (lf 3457347))) (node (node (lf 10805829789) (lf 12214255668) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 119852807929914) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 16442982432) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 104463671476246) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 94561892663307) (lf 11006509092) (lf 106507)) (node (lf 59926403964965) (lf 94563771777068) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530389) (lf 1008926177526235220) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720439936224313406) (lf 16845881406) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7748434236364146507923) (lf 128657893703691) (lf 999903583229689918) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1026920777309929524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 1103500665089097736) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 12349145096) (lf 3309861) (lf 3309861))) (node (node (lf 120407060603027) (lf 1008911880116764700) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 7822320307239519846454) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846502) (lf 1130496975025029142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 6051225691885624573972) (lf 3359063) (lf 3359063))) (node (node (lf 8265006124671624773776) (lf 119858981978166) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 1053968763756265530) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1103489671851704356) (lf 2056437) (lf 2056437)) (node (lf 3506559) (lf 7969714100451206758426) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 1053928081825431563) (lf 10335420442) (lf 1597575)) (node (lf 29140078338053) (lf 15033958464) (lf 29140078338053) (lf 29140078338053)) (node (lf 6376005711) (lf 1026926274868330560) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 1130514568285077542) (lf 2040053) (lf 2040053))) (node (node (lf 11610988677) (lf 105557411708939) (lf 909818389563260966) (lf 11610988677)) (node (lf 846773498580123788) (lf 1035922479140782124) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709622493385) (lf 1117021358502264918) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 16846225512) (lf 3293449) (lf 3293449))) (node (node (lf 1252047976952643590) (lf 774704901304713244) (lf 107764890763326) (lf 1252047976952643590)) (node (lf 7010591510958326464662) (lf 954873077803057204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 16442818572) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 6124985642184786214924) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 1035913683047989276) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1053965470321688630) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 1130494776270176282) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 12349243412) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 13422362631) (lf 855785095008075808) (lf 4630683653)) (node (lf 1324087979878400006) (lf 125358553464916) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1728595) (lf 9150639008433912496192) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1103500667370799146) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 136347495383051) (lf 111062083518506) (lf 1433759)) (node (lf 167130062790700) (lf 9150485875051465343020) (lf 167130062790700) (lf 167130062790700)) (node (lf 52232909840411) (lf 138001863581764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925))) (node (node (lf 14563860617) (lf 85767678754844) (lf 909834882237677636) (lf 14563860617)) (node (lf 1414164371814563866) (lf 136347495612468) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 59930162274341) (lf 1103475377126588436) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522875) (lf 828750301761896460) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 981894675969933370) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742765) (lf 1130531060154433562) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7453178242589612261398) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 15435874311) (lf 93469494558756) (lf 1122439)) (node (lf 129204361732267) (lf 15705309290) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995625029) (lf 1053965471529648200) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056411) (lf 111063023394890) (lf 2056411) (lf 2056411))) (node (node (lf 3422740499) (lf 116557292945492) (lf 11811815472) (lf 3422740499)) (node (lf 3959840787) (lf 1053965469650599980) (lf 3959840787) (lf 3959840787)) (node (lf 6241869853) (lf 1130500272620437512) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 7453178234893030866952) (lf 3473693) (lf 3473693))) (node (node (lf 972878685320429704) (lf 900805692213379100) (lf 8781695132953935151192) (lf 972878685320429704)) (node (lf 105565935550622) (lf 1026920777309962294) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029942616103) (lf 1103509461987557396) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 111060070252556) (lf 3195211) (lf 3195211))) (node (node (lf 15100813471) (lf 14227767348) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745161) (lf 136347495612474) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973810352) (lf 1103500666699710496) (lf 15973810352) (lf 15973810352)) (node (lf 3375485) (lf 107762206408726) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155211) (lf 981879282806915079) (lf 8191327236412815376420) (lf 1155211)) (node (lf 59926403915789) (lf 1035922479140732972) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070630109332) (lf 1117015867118256212) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 1103500668712976446) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122323) (lf 1117018059967332363) (lf 107764488208452) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 109955995090996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610177917086) (lf 1103509461182251016) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 7453340364479616499720) (lf 3260711) (lf 3260711))) (node (node (lf 981871590655615114) (lf 9150449837458353291292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115557105825) (lf 9150485880549023481910) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755017) (lf 1130507970141470742) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 7453178241490100633620) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 12175328513094792527882) (lf 900825484362317888) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056439) (lf 134701180911652) (lf 2056439) (lf 2056439)) (node (lf 10469212167) (lf 7453232287984164061210) (lf 10469212167) (lf 10469212167)))))))
set_option maxRecDepth 524288 in
private def p37777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc641b083671af6016c91a52fd8ad24bee15c85e4a44f341c32f81c9244e39b297cc1c5061e0d92916c0c7257d48a607492509a0f0ae42f082b724b6199c97c81c10392341c0d7814d0a0a2732683c903018202b40598d071a6648b497d81892452378a97dd2291b7948b69148d2a9a6702b4059922c9a0f197c32e8d0701460064027840f0825341e97d8d331a0e061c6844d338322062469952fb9a6a365c0c68d0aa5c7187497152f986ca0cac1b052f785721782971c2d725c54bd608e80dd01ae34ca979c05d0d6a1bfc05385cb04894bc612b92e9814e49bc38246818fb61c0a33dc05d014e1acc34086fd0d5e19ec38a92e8a507020c157865d04ce09ac13681f925054ba697492388e3b1c7491c52ef8f961bf26f7c27b04e237ba976c6e925d71f2c34d52db80ba4b6a974c2f106ba4b9e1b382c0a5cb1a0495252e385d2477419e52e18fde1cd296fc0c106c94b7630e82e923f6192294fc705253e0af296dc03300cd4b6630585ff0376496c1928364a5af1f743525233a4660af296ac2f12471460e2f9866523061efa34ac6950ce54b4e2a192438be6490c3cc52d1809a028a967c07b00ba07fc95592cd84ae1bec965c7dd0e091c7638e86fca59307b41c552c780ba4aaa962c1892587029c04592c18d5e1f6c35152bf80fe010c05152bd826206ba95dc667008601140d952b9884a3a42346c0a70d1a1ae295bc6b3014d4ad60e2836106ce48cc16052b38cf61abc05352b18d120af2957c05d1c314ab60fc826aa55707fc12052a98cbe13fa953c02704d548de0409236a54b1b1c08e52a380ce000c08e52a181120aec352929f8fba1c5a94ed299014d1a1634280a6a5371f2c36352998d8e1c763e586b28d0b1a1435a46898d121c7294bc07900f6368a94ac04d045d4a4e03f81a724594a463ed86c2a51f016c92b528d80b600d4918c067014e48c434b528b8566018c186824aa5131edc36a52198cce02b40649218a50f0d9c0e7528586ea0c341ae46858d0a1b2408e528380ba029c91a86b306ce1a041ae86fd05e208fa940c2f106b9491e92386f8a4ff067c930527d8fb61be2929d2530d8549ee3ee86d0a4f3199c32e9275853e0a8c04182af24e949de1519275841209aa939c42b09fd49c605391f70d5d49be3ee86b0a4db06ec154926b86f20d8290dc667243549a61b080c524cf0d9c20d9265839e029c931d2310dc9498632f922f810205fa696d22f031201fc696525f86ca0aa41c5522b8c1617fc0308063064a48aa92ec0ad05a1496e0dd837706c1496606e924f83fe493a92bc0a724ab1abc929c67b0dca0742928c1c12419493e02e811d047e493636487b70dfd492e08e806724931b0c923c7db0d2d491637386bd8fba1af2921c7ef0f7d490632e8239810608e28cfc085233d48fe3448700a47b1fc43d6c7e30f5948ee38080a70d121ada91bc65f246d08e61578266846308c400b8238a47307fc11f523781de060a91ac2bb2467029c38a92318fb61aba917c185030e06246b28d2d245b012c051522b817202ec1b252298cbe489e4e584e91391489605680af06c9488e03182b32443081c125521d80be487290fc4e50a0d4876333807302aa0544056921b815e033c90cc38b06c1485e3138671242b45c43235213803200ac11752118ce21a563f68695241f1f7c33245538772154a906c65f241702040c151758c4e45d21afc5790bb90d761af80bf06b9482632e82b70bb2481e06083608e67188c1db847c8d271a4c39951dda3ba1cd2109c2110426184a902c61f06621962348c6910fad480e1a292018c4619aa8ffc097083147f63138672a3af475c39a51fb8f9e1c863f187208d1f1f44347875106d547e615c836aa3ef19ec3b28436a3eb18d424751f38c3e0cbc32c51e5839247941b051f18c7a187c1968658a3ab187c8ea51efa34200b28f6c6950e9947ae3198672a3d30db418091e78e9a1cae3f7872aa3cb030c27e51e3896247428f0c5930bb91c8e391836d0d1e1d428efc7ed23bb1fbc38f51db85d6468e33291a30e45192e30b864a8f871f0c2f9476f8fa61dba8ecc7ef0efd475e3f787cca3ab162432a51d381a20b428e8c61f0b2619528e7c1ed0a154736347872f0601472e247876b0eef1fbc3bb51c98fa61c8a8e3c2cf058e03128e2c5db0ca9470e30385f9230d47061578262a37f0ab413251bd8782104a3acc3ab001e1d643ed8678a377102c20951b98c42154a8dbc63306a20bfa8dac61b092e110423551b39e1246ac78351b18df246be3ed87148e831f6c3a051ad868619aa8d5c3d91e1946a63db86c8a34f02dc05e802ca34b19943ce91a38fa61f928d0c20b041a184a8cfc42b081d46762ee85e50556466e21780c4a33303b422c5197837a13da8cac41d0871196e30f865aa32702fc0fb519180be033c039518f80be0f9c03944f999e212fc67e44f589f2030427a518d8cca0dac3f087e30e9d462e1a3866aa31318242fd9187868a19aa8c2c4c10cca1dfc8c1c7ef0fbd46061588266a2ff083c131517d8c2e19242a1917b8f9e1e6e3f1879aa2f318242fd866aa2ef185c31385730aee15e42e291758c9245ce33891718f9a45be3f787eca2db03d40be516b8c2e18b4325516988a2114c016516785b60d3419d5165888e13028b1cc1d0936300a8b0cb8f09362dea323c6170c8d) (ReplayFast.packedGroup 6 0x4f1e19b83549bd74f1c70c42bb84da01649c3828f1c2637ac01a82bb00ce4f269758718a77f37146cf8079273e02fc059865d0312073c9df86eb066e1edc70886a904ce09b40188088a77f037403c93c302d54e7e1b3939f05e20d749df93c785ee39da8f6c0bf016619740fc81ff23d94f1602c806ca7871b443ee86e703a14efe1b3939f05e20d741a88e16a73f492c70c539d8ab61762952ce4326ea3832910c7b70dd607426e2d39d26f64efc91092871b89488603d8e389b8b48849d080591b8a029c359939f0f96000c952539fa74206dc9bd8dcb038238d491080ad017e02cc02c865f0d5e1acc3ed87cb0d461b94363811d273e03541b38369030238c40c282d1278609b40444dc5a4424e8402c8dc500061a126e2d221274202cc02c865f1b8a060406a8684a7831ad40534dc59b8a06140db8059014e1abc9e187db27821b9413881d11b9937160c280591b8a029c9e1d221274206dc02c86af0d661f6c3e586e50d8e047406b81d11a164bf469a4dc5830a4dec0db8059010e4f041368275014e1abc3ed86e51b8a081c9ab822ea78301649608088a77f070c74d522183863a6c910939ca77b0da491a539da73a3862910d28724414eee01a8066a7731a5c9dbc05900cd4ed61b482c0a44348849bd82f1036e070406080bf017202cc02c865f0cba092c013802b0302103c0c28ddd1cf638ec03d80a70d5e1f6c3728351039d488617880bf01724ed49108dfaa76b01f494693a0a767030405f865d0ad217629ced39d27414ebe05f80b30cba48e411f92ada55a372a925c05925461e4c380823f00120014925539da73a070c05f80b300b219749d792a30f261c0491c823f255a3902951c0590d3e1b2c95153b1884e3a8a9d7d3af273a48dc0e0860b0bfe08ec19481b7038613a42838b8ea75f4e7491b81c10c1617fc11d83290cbe27da9d6c65f069e2d6a9d5c18503a14ea63368e42a74f1edc3a3539f8166016432f811d039e03549cf539da73a4e82931c0a724c607529d2c6af0fb61c5416053a386ce09b416853a1a46e36129cec2f727394e7e0c28180a73b070473b539b8846029a943c41f1d29371605680bf0cce0a846e2928705a14e661549304a72f037403d833705ee05ac9b49395a5361b4a8d7d1af176d49be00780a724de19f29c9c7930e154e46187931ea71f0aac2ec538da71a37029bac20926e94e3619b8e428e9301e43a4475b8f961d6a9c5c231046a4e26104829ea70f01fc32e828d04cd1d261aa816b0e921e4c36b52c1a582029a9c2c04d051e4e0e104822ea7031f749bfc6b1014d4df615585dca5eb197c97a811d010203540c0537b81064cc29bcd33306dd4dde06582d09a3306140c493371a314dd632e8083051209a29b9c185039d4bb697681cea6e30b2c14f528b840e4a2a9b7c33702d54db602c808900d24dae97586a6a6d3037408e5367866e09529b0c0d126c14d960319324a6c707041548360a6c306dc906801b004e48dc040860b0bfe49b419482a7049a4d6c062535f81420a829aec07b04a94c7630b931ca6b717542ee417f8102199c32f82a705a202b4065817f26b3483407481b4a6af0204333865f002a01440268181030606dc0da5355869e0daa998c65d26614d4e38287dd0dce07529a8c0f9092a05629a7c7f1269b1f8c39b534b80b2073c08e9349a5361ba29a3c7b70e114cf632f933c8d5b1da43a586aca68b1c2c9a1c7930d554d06210843aa67f032c14a82d0a67b142c27a533b827a334299cc26d057d4cde03f80cb052a4b4299ac1f30a154cce3e887508d1b1a343b45331841e0ab4135532f854e092a996c649265719943e787e30fc14ca600a8043036a0602993c667028605241c246918d221dca992c2a724414c8e0f3850aa6430d9498dc2a926354c7e1ba835ca63b189c324531b856e178298cc0810cbe060c0bf8667004e0054074822f052a06d298bc7f10f031f8c3c05313a5361c1a984c5c50bbd489e2748e8290d319749138a1310d228941a781cd06da4c243a74869a44e4c4c4348dad06ee36a2434d2270cbe197443481b703ca05fa989d31302361974509860b0bfe0d2c1a989ff06560c8a3e8c7d30fa14c5635b80a69aff36b491b8d7ea627489c98881390cba489c434865f1ad206dc0bf865d03ce297a913c65d1426199c913834b069e0d4c51289ff06560e12988cd7b261f48dc6d452278cba284c32f8a57149e18c427486730fe21f8c39b92268edb1f8c3b653098fc61cdc984530d8c3a0b5c17553098cba489c50951ed84d638d28d7c3670cba47b498447038e0646bc15d52cd83fe4b3491c530b80ba197491c823f255a368a8f6c3530cba0d3c5ba473586d647b439a530986a22d8a983c2d705d14c0e040865d26054c160e08364a60709a41338027017e4832980c1b724fd4bfe2bd917ca46f06fc91b52fd8102197c07481a303014ad616d835306794a4e0649292a44f0cf416b89eaa4371fbc3f691fc9a0f185c16b833d0e6a1fbc3e686489053368c2d18db689d713ac97b4825815a033490d44f989f23342275d241244e17fc30582b706ca341c97e8325246e4a5c33382b906c20e2c1b3922b0cbe27044e58829104a4bfc06281e903ea4ad448184fb09d6059c6de52ff883648d297ec2b7244e341c91592410cba4bf42ec824d0836009c928929706ca)) (q (ReplayFast.packedGroup 6 0x12fc0008e7b26de0d846c680dd249e49b499885071169493e000836505e217942b4924f1c3d4cc68e383752455486625f842d1d2137ee25f80792432000432e8e7b1d4e38ec1b0841f01064cc41338e1f05964a0c7254dc58696000432f865d1b8a09449e78085085a103c2ec802b003e00641c980c50832032404c80cb0bca160c1198dfb1bb24f2c72453df9a4a0a7c9d4c27127514f3e25f8e90a767000c0344dc5897e371290cc2f91c7147b674d91ed24320adc73b52198cba4864042865f085a103c1c984190032007c01582f923da00042ec80c50132032c2f28583046638e497cce771bf6392492dc26f09d548668f684bf243205a40b380011b1a39ec15b836506c20bc41b3934b1bba496c73152199d3601848f68e77056e00041b092f9097e197c32e936f010a10b420780c507260b3c90c8418a6df39ec15b92f91cc547b625f83371b8b38e474882f981061974158826b0056197c216840e82cb4f8475640019b8a36c46e2800126f64a5c02c816505f206e40dd81bd27c6029c35887dd0da236f66c28e391cee037419b817085f30be49b793b31b7a4f3c00082f9039247b46e2937b252e016405386b10fba1c1471a53cfa7ce00029d9c00105f207249bd8e3926de39dc19b93b285f30be400091ed27c605946e2937b252e016405393e90d621f7438286d1252e4f3c0b78e3927a70cdc73b53cf8d1a38d673b8337279d1a369e98e3485f300049f18dc526f64a5c02c868d27bd05960b281bb037a39dc17c93e4a7c319b47554d8d9b1a12fc6c353c38cda3a6a17ccdc500024dec94b816500b206f49f180a70d5e1f6c3b282f882cb05949f0936f838e07246e2800126f64a5c6ec93c326dd4f9e9bd8e38a6df361471c8e7701ba4dba9f0c16727c24ecc6decdbd1d453ad620e8eb4a76747b46e2800126f64a5c02c93b31d3e38e474a83dd279e1c1c3e593e6a7c305940e393e0801b002c00653cf830a37640c381891a9e348499b8d33279e37ea9f0c18523da3714000937b252e37646c281891a424cdc9468dfa82cb05949f093e31b8a00049bd92971bb24a3c6c241659d363714000937b252e4f8c02c93e1014e1acc3e586c702ca361427493daa7d34a1472e53e78d3601b29f0c00127c64f829f2c6f91d354f8e9438e9aa7c34dec0e28dc5252e016405386af0fb61d949ef8e9b0df239da9efc00105f34ecc74f82f91d294f4e9e98e42a7bb372c0c38d40a79f07f49e753db80b2047a9ecc58304694f5612782d105e20d9c1aa482990d220a46e0476785e2092a35cc43b1d610ffe35c80a687f74bac3b3400d8b460ffa005c337001600340b883fb04b54f4e3368e40a3db47b42f052b9a5723a8a9e5c059006a019c34d87cb0e320af49da826f1c6947b68f68000a7530da419b8a94a3db4ecc2f240018002386217cc3dd087500069d481b91bb2000417c8059057647b29d2c0a706d24e928f6c0bf0cba02cc7248369255607e40ff826b1c710aee060865d017e176430385ff05751bfe19b8be08003030405f865d05f217642ad93a9038a1bfc00080591afe47b47418079250e48ea17ccea30dfe3a6c9d481c50cda39da179c2f905e6460a9d7c55b24754ea60008d84a61710740534dbd88423a5237fc001038e361235bc5d90577176c2b940018c1617fc08d82bb1c324f4c37f834b05ee0ca400086b726160bdc1a5811b1b8a072c6de80dd05ee030405f80b300b219749e583372686090c11f855b03f2176413593a8a687197c38087930d960494274939f03c22e526dfc2f7249536f61a58dc5039639b47288381273e4d0c5a946b7857638649e986ff05ee046c30585ff06960ca400080590d6e36f49858dbf1d794c2e17b93af000136fe03c8dbf1c820cdc4f74dbf818202fc059865f0cba09ac133802b04da103c91a84251d5536f602c82f70d6e1be63368ea28d6f030405f865d0bb2156c035d1b1048500066e280bf016636f498587010df21e4c3ed86b70d3e1c543368dc100020b046d240019b8a01642ed8db91b7e107c1ee80a7000201aa9e5c65f27962d6a37fc6ff1ced48ee91d8240a557030405f865d0bb2156c12091b1a3620b0237fc0bf02360aec9ed93d527a638646e292d91b2e4aac37f52ad85964902955cdc51b2e01e406080bf0166016432e8dd106ea37349ec8de70bb2156c16087190f961bf412092ab25594f666e68427250619ec6e553d38576046c6e280bf27a64f646d692d91b2d4f6e0de81c91ba94f669e983670dfe39da9ebc7e30f8217ca37fce190576046c05f92d906ba0bc402c86fea7ab3a0c96c8de2a7a7386408d860b0bfe0d2c17b832927a14d0e03c80bf0166016432e833702ce39041358267270e07e41368d2b047e00c404493430e014f461a789eea75f0bdc02c81bd0dff4da436487b70dfe4eba9e7c26d04a94f363e586c726d136f66de81bd1b2d4f2e2748b58a77f0d445ac53ad86a24eb29cfc65f16da0d4c5d74df589d22eb268cc6c30fb61b940ea42bb85764e7c70c8d1903aa1bac3db871b0582392268cd24b05e2072498f8e6d1a3237d46f593bb8d361f2c37481d49a3337146d4807900b2346492a9287014d37ae02c93ba857737ac92582ba9a7b0b2c1c342bb9bd637149cf80bf00b2367c70b80dd26d24efc9a586c71a1e06140c387cb1a7a1d1469982bb1c22) (q (ReplayFast.packedGroup 6 0xda40e74cbf997e364a6dfce4b1c62168c7294cbb99761bfc2f04cbb8dfe32ec6e88d4f998248dc70c8dbf1b09350632f80810002060c0748d4125b6384265dc00100b2197c05b80bd0186106c66092370306009c06a80e91d2236146a7807d014e1abc35987db0f961a5c36392db023a1d9c70c46ff9cee1bfc000865f0cba3a7c65d937b054e2f949728085249d32ee37f8e9f0002197c6608be509fe0a949e1865f010200040c180d5246e01647218ebd197601ec9d8929c97cb199c32f8be4a5cb001c41452a79aee4d2c6e54e9f883602f405b800100b2197c74f937b198248dc0c1802701aa38e46c2807b014e4cbc35982f125c93a7e20d80c3016e000402c865f0cba330491b8183004e03541358e391c32361403d8e5d85ee1a1265dc0591b2632ec7164cc1800e36c265fc5a31aed32ee17b811c8dff39dc37f92850d6e001c000806327ea471c6d880d1059a05fa37fc007083602f405b82ab0002016432f86ff1b6201ec91b8183014e361406a86b30f961b1c08e8cbb05ee38625f2c08124c2060c00d80e917ca031265dc0070002016432f8db1246e060c6c2802701aa0474178932e97cb032c06881b48dff001c000865f0cba36c437f8e388e3b001c000865f0cba36dc71d86ffa54e060a2a2c369175d0be69d6939e85e70be49f04007800e3a52072c0591981001e003842127d24f92005c33705ee2d6a003c0070bc2000400582b706ca03941868e5c81cb001c7248001056e0d94178807900b2386494180a70e3a38e2005c00705e601e402c80e526f6002c6e840e59cee3a7c2e2800705e601e402c865f0cba029c35786b10fb61f7434b86d10e0a17942bc938d066e2f9c37f817107a2002407280e304aa09cc13793af17ca145431785630f4a1e9c3f787e30f321f042a285f317c632ec2a88cbea75f4ebc70c538d80f2016474f80a70d661f2c37e938d1c72197415885d90ab64f2a9c6c2f300f2016432e80b70186386473b80a70d5e1acc3ed87cb0e2a1bf491982c104da4eb413382f1247238e274fc0071c91374632e93ee8dff0bcc03c80592765001e00080070dfe3a543afc41b083a4fac74846ff9ba21d7c37f80010cbe13fc74d46ff80f2016405386af0fb61d9474f8e770ebe001c153937b00c60bcc0b180010cbe1bfc06880c5115e19b49c646ff89ca19b437f528580fe021420a475f800e0a9c000875f06ca4a14178831900f2016405386b30f961b1c9b48d7aa803197c5f0475f9cee001c9bd875f05e6197c32e8ea30cda38e419b8be70b463a6c2158e908ebf001c9bd82f300f20164005c42d1cee38e474880a70d621f7436887050ebe002a003c001000e3a5420d92a927c94ffe30b9174800f001c6e8cdd100020aa41b0836727fd374600082a906c20dd49368dd0a7ff01e402c9262a7e7197c32e8507254b32942e38ca28017002c1fe40079d2a001c20d84211a431adc7514007a54a000432f800709fd100604182a50189001e952807900b2029c35887dd0ebe1abc3ed86a30856030c05b82f30cba4fcc748840107fa168c0038d20a54b4a9473b53e5883e3a6a952d2a50d6e4f929d9d3b302e14ff616680c4a54b39dc179805927ca106c06180b700f219742168e91014e1abc35887db0fba1a8c36887050ebe0ff4003800b1a4338e490c82671a4209b40464d0f9c22486468746ff8a0e0bcc32f86ff25494a6690c8414a3ef029c94c811e80d7000402c865d056e0d841b285d906ce0bc42ad8e4900d63862179c2f30cbe00048fb84fea7f70c641b253f98cbe197497cc085081d47de179842f0bc2000406191f725f14fde2d18b62a7eb018c15380c4801b1b44382875f00194fbe15a93eea3ef197c179800124e647da9f5c0850cbe1974927c40f0726007c153924f018947de17980010cbe47dc20d84fea7770da45db46b78c0e17fc32e86b680db4eec03651f7a3ee01e402c80a70d621f7436887050ebe4fac0068e909d3f3a542ed843b07ba3a7a9d7c059275d4fce2178ea2801b01e400653ef8bb24e1e2b485e48d6f0aac35b51f785e647dc32f800124e547de1799387257238e48fb82f300f2016405380010cbe4fbc041865d04ce09b435787db0e2a0af472453f1800a019a9f7c0c309fd4fb613581f9247547de041807900b2029c32e82a52432099c13686af0fb61a8c03c91f6a7d70bcc9f4d3871d454a9635787db0d2e37ac95253e19d224f3e20e8e94a797016432e8e191c72020c158826b03f209029c3c65f00024cc29b7c65f266310bc27f42f385e63a6a35cc0a70d5e1f6c3b286b8a4330a949c346f984b600240b542f385e6486437c8e770552178290cc2f30bc2486400092f99cee0d841ba8e5ca49f032c20c521985e61be28fbcd2123db00c404651b1865204e41904e878272398a6fdc2a70bc13716975870685e70bcc74d4cc1a36248e245ac41d24e10bce45a82b71cee22d415a82ab018602d425d84bd097e47b403c865f0cba3714179840f07263a5403c8059083e029c74386af07a247da179c05919823a9c7258e1f083e07fc053923b0d5e1ac435987db0fba1f2c38a87050dfa0af412d823f0b7e14541794dc5916a0ac471c48b59b8a000432f865d1bf648642ec88b5010a103c015801f00320e4c06284190132032c2f2858304664be245ac65d243217648f68dc51bf6) (ReplayFast.packedGroup 6 0x2f82005c0070c1617fc32e800d017e03042ec855b0016387c71d8d0f037206f41948d87024a3aaa687ce3b03fe01747258ddd16a70da4955400b8cba003406080bf0bb202b405c80070c1617fc5a981b9037a0ca420a8d0f1b96002a687c1bd0372156c7088e411aee017425f80dd05ee4eb49a1824296a7197400680c1017e176405680b9000e199c30585ff070e37340e38329082a343c19b8dcb0002336466f8cd3199a0da417b8b529beb010c6c64dcd8cce001c1c382550a8a372e0218dc18bca36362c58072801b001c000800d19e236346dfc14f1cc536e620f80a69b1b38ec19b8e4b0cce197c1c38ddd06d24cc46aec65f175e37d47554d2b9c76392c33393de9a2f199c0a783829a17000466f8d8d1ca120a609e83288a8b199c14f81b10a8a0cdc4148d0b097e378c9d48d2a9a17197c5d78a9b06d209c468548298cbe373468b8e51031212fc4b145458cbe38c46898dcb1c8206241b484bf12e90956000865f19ba337c66984f9066e1512006c007001a0954414814f1c2920a612a8e11066e001c70986670cbe0e1c6e38369175e12fc9988e2884ab001c006882926de017420a8db9066e07fc6c68eb1083a033403c80a70d621f74368870504aa09b495f9293030a357406c816a9b7339046c6c4bf029e35a6333860b0bfe0c841c182f89053001c00686670cbe0e1c20a9331018e017403c8829066e07fc6cd86b10fba1b44382825504da4afc6b4818502de05ac06e8d8c9b374c2c9cd8eb09ad3031c3338d09a57a4afa414c5070cbe38c46e58e410d1b0da425f8c24801b01e40008cd919ea337466f805d083a0cdc0ff80a70d621f74368870504aa09b4138826f198a335c03f804d001a4a4c0648cc9014603640c2816a801b0cdc32f93310d19001e32e8007016602fc0068dad1b6e367c03e805d1ad220a46e093752432099c2128d9b1a1209b46df4d699b3e01746db807d018202fc059865d0bb236e42ad841d27da36dc6dc841d017e030432e85d90ab601f46cf8da303fe01740008cd1014e1acc6d487cb0dfa04f412282f71ad138e610c802c9c0f0004673814f1cad379e2d191ae9a9f01749cb4701a7a227c2092c2f701ba017432f833703fe2d6c12284e9024a1c02687c1bd015a02e4000865f19ba010c27a80730d8312b4285468d8a0e0004360400d9cee3a4400380c10d6e17fc95c92af00f2182c3468329082a021c90c8ea31bce353c0068d0e9bcf197471c833727ed1bfe1f384128d1b001c06086b725724abc03c86670c1617fc0dc81c71bce1bfc3469375027a0c841c282f9097e381c6f192191a5600ec9624de7800234143368cfc800f4a640034dbf80763306960808c824b1e4c3658124881f12fc6c682f71c51001e73b8e911c72001c414860b0bfe103c1949297198135964a4835112b9330619b92b9255e33046a7800d1c59353e17b8d84998319745b18be58b463a8a003cdb1081e38e430585ff06524a5c73b80070d6e0cdc5f28d4f19823a426a7c2f903e65002660c4bf1d352f96957850728023a4420d84bf1b1a38a406e8e5c8017182c2ff83290002197c66c8ccd19ce13e4005440f9c72103c4148be51981350632f865d0a0e3292696c8b9001933063b381371cee197c6608ead0cda394a660c65f09fe1bfe9e186ff1d792f963b381370ece2f9409e8e6297cb103c94b8e390ece39dc19b92af0836003420d80b11c5a379c0ff80a70d621f74368870504aa09b4696816b01b204c46b2400da70200323b3c00119d9103e35b840f00021d9c09b8cd08ecf10bc20780011d0e1d9c09b8cfc8ecf103c71c8137097e10bc000865f19ce0cdc5f0813b0a05103e20786b68dff0cdc28384bf2801103e957841b252e029c35787db0eca38e420786ff087236e238ec4bf1cd91bfe20d92af014e1ac43ee87050da210bc05882ab05a209b49e98255001207fc0b88e1f097e38a2207c42f0a0e00043338385267600042078001066e04f4360c4f92801103e09e8ce680d71edc3604007885e1ada000c00700023a7c00087671981000600380850002197c32e8cc1030600a420780c308364a0a003c6ff00d600041598365061a0d8403180590cce197c6a0808124c2060c06a8767071607a4062841b000e029c03d807d0e39001e37f800105660d9417880590d661f2c363811d0dfe00041598365061a001c98847678cbe0204000818301aa009c93081850dfe0acc1b2831905e20d841b3937b00c601649368be5254e02c420d807b24d2029c3b38d6c9a831bfc035800105660d9418680071b5119ee9b1939906ea0c92035c67b000e21a403585c91d4501ae33d841b0dfe353c035467b9d6a1bfc94182af0cf601ec03e8e3a8cf7001c4348d4f0dfe3ad494182af056e36fc7518059014e1abc3ed86971a82168c33d8e1ea507197c0408001030603540139261030a48dc37f80590cba0d841b292d904d60d9c17892a700f6029c35786b30fb61f2c37286c7039e04746b64eb59a9e001c6d28db71b3e3ad4927c41d1b713ad60038db700fa1bfc0008059014e4a0c35992e51b461f2c15b86fd25aa0d926a7c6ff000e000430585ff05520d841b28375261e0c9237fc6ff1ced32ee2178dd08ecf016435987cb0d8e1d9c08e46ff8dfe32ec6a78e9f8bc210b46e84e5389fe3aaa721c4251d69386613682bc9b27)))) (q (q (ReplayFast.packedGroup 6 0x1bfe91b8667036a361402d929d25e9002e003800b02cb06dc93f8414824b0004671400b800e002c73d800119ce167c02f80cf00e60f2c03e9237081e22d473e400b800e48dc30585ff06521d9c2cf80cf00be058c43480810cce197c32e80730796002c9819219054a09ac1368027030206d49938149024a398a005c0070ece002c0b286ff0c0e182c10c85dd00be033c2cf8073246e0204303860907d20f9c0ad839d01d200b22cfc0450b3d1bfe3b380cf008e17748c784128b3f0204333865f265105963b3814902ca033c02f87c082cb199c0da92610386058c43492370102199c32f81b5030203540b2840f00fa32fc72180a70d661f2c363811d05ee38442d18e2c80174a64005412580fa167a005c2ab000e48dc30585ff06521d9c067805f0cce0494005838505a20a8497e804302b61a3603985f787ca104a005c7670bee17fc0aa800b238a0cca005c767029248dc20783670016387c6ee8d871aa60bdc122c0d71a320472005c7670c0e182c10c80cf0556002c03d805f246e103c20a804300e60f2c20983ad0d6e4f3c8d380d5048a3612092c125000d167e17c840f07f235ec05382450d5e000c3ed8cc10eca10dc693440f80b601746b94245814e1abc35987db0f961d943638437023a0bdc711412585764c62005d2371c7638446bb8e3d00fa017417b841d014e1acc3e586c70dfa047402e865d01aa0024906824501824e72003cdb1000e395c003859f0015001e092840f0016001c30585ff0dfe1d1c0a7813706461f7c3468e728fbf0ad4031860b0bfe0c8c9c3824e8e8f002c37f840f1a2d1bfe0928337081e001c32f85e11416000465d84f8881f002c30585ff081e04943b38137029e0c8c73986ff0d1b1a3473146ff80161d9c0a78e63000e018c005937b024a1d9c30585ff0cce1d1c37f82a1026e03440a78323265e07e43ef46ff81a20a9c031860b0bfe0b443f68381002e1bfc9974747829e1d1a3f6c38101a20a9c031860b0bfe04dc19181dd265e093c0118d8d26b64fd2207c00b0002103c00385db0016034415380630c1617fc0928767082a01fc09b814f06464cbc12781f90fbe0be49ad80c5037a1c723efc00b029e001c9bd92970cbe07cc0f284f5257e09b49b3870b0f261b5c38e8dbc837306e4062474780c6182c2ff93250dff04dc1914125800e002c000937b19ba053c719400b9cee199c0058387000e4dec03180010cba04946788e4b1bba38ec6958369066e010c0638bb71aba32ec75685c7176a36342ef4545840e08d2092c00b024a178212ac0ad016213fa092c0070016199c1c3812526f6018c6e880b1085e151402186ff0bc904969bd800119be095465d812480171d1c003800b0002339c0678063082a1f062ee80430dff1bfc03947479d22001c9bd929700161f049f383370bba1d1c32e92b9014e2f9445c4747866e033c15380630d621ad43ee87b70e0a1d1c3ef82d104da09649b381f903fa09346c680470b4638323efc337019e0a9c031836705964f1c9ea82f11b1a005c99747c1a6f6000432e8d0519ba10942d183371a59002e73b8e91000e0a9c005937b252e1d9c06787c105a24f9c19b87ed04da4f3c05386b10fba1c149b3800503fa33043ef8e01052a349a3f6c42f00b61ff46c281c727e91f7e9e780a70d5e1f6c3b291948f83001c9e7937b252e002c217876706ce4f9c19b88331bb2033c03180a70d5e1ac435a87db0fba1edc37287050e8e4f1c178932f00464fd471a81ce801739dc003937b001638ec19b8eab0cbe141c5f084e917b11e26974825a8017141c32f8e9b097e294a003c007001636a4000814f19a1001e0058db7000e36946cb8dad1b3e493c03e805d2749024604191808017002c70380908b3f00040a78ce68123002c0038e7b0bc2385c048859e8e6f0ac42ec45a580be011c0394091885e39146ea8e1700ba0004673805f00f2197473e930b0d5e1f6c35192a9017e02b42ec85e51bea363468d802f008e062404882f31bdd167e6ea807900ba3a0c21180a70d6a1edc3c886af0fb61e2425f85c5197a197c2838d4117c213bc31886710fda1fc43f787e30fbe1cdc3e0859f06760b5c5a0459f8b3e169419c86650be6062c22084e28d1b197419b8de685e7020c333865d24ee099a005c00700161782092c0010cba341466e8cd30b460cdc9dd400b8002049400582f3081f36fc678400b8cce001c32e800b01060ac4133826b04120a8c09280c903f2007430585ff018206e42ec83290ab6372c0de81b90002336427c8cfd199a01749d6824101ba0bdc9a142f38cce001c32e800b01060ac4133826b04120a8c09280c9003a01e417980c5085e4abc68582b10cba020c133826d2465049600582b10cba020c133826d000e01e40928e1f1c96377402e836905e648d2092c0070cba002c04182b104d607e400e8017024a02b406085d9081e37040008cd919a601745a9440f803a005c0008dc119bd0496333865d01060ac4133826b04120a8c0fc801d04da01e400082f3024a10bc06280c71a1e337a092c667070e01e432f81251a1e141c957840f1b8e1a34714440f80f2366c35987cb0dfa199c1c3860b0bfe35a419482f9081e08fa6b4c0791b361abc3ed87151b9a12fc09e8d689b9b4ed46f14d0f80023364669805d2779049632f8e51097e141c006cc25069e) (q (ReplayFast.packedGroup 6 0x1ec04381cd01921ae438387050f961f7434d86c70d621b2405390a30836047c2239197098214043bf90a1213e1fbc1ed86d900d200cc0cd46c980b2139a35cc07b00fe096c12c81fd04da4b4482e44e78e0e1c143e587dd0d8e1ac4273811e8d4b0cdc03d86d50f6e1c2412d825903f207f4136929520b919ee02c833726d21b0c3ed869700b201ec95187930e164fc412d443388660aec17b8fbf1f9a3b647e58079066e07fc12d87070e0a1f2c3ee869b0e2e19ec9da8fc28cf7051496d8f74886710cc76f924b1f7d0e76352867b05760e7484490851dd63ffc7a4807b066e00c413882590e161e4c35580890312063481986b5828a3e521cec2f7073a3efa33dc67b0d4a01e42199089210a3bac7e48f49066e01641388259279a1c1a219c05d00f210cc19b81ff04b61c1c3e586fd24711ace0de84fe886710cc7e544e789ce029a352d09321ae405485d8f5b00f207fc138868da53e095a33dcfff200a3ccc800805d00ee09c496645f7881e096a2cfc1bd09f910ce9258eee881f4d1c36a439d80f20bdc7e68fcb1e4e0cdc0ff8271253e096a17cc05d278e48e437e87cb0e890aee845818385ee3f3a005c0070c1617fc00592370cf5002e003800b06ba4ab40058183000e0aa41b281c924da0aec75193f30c0e09162ff85768307091443480070552002c0c142bb800e0aa415d8364848b001c005931f1b52002c003926d048a4c7c154836503920d7471985070596197ca00825315a1091600382a903070d940e4931f0e39002e00382a90c1617fc0058325038a0d8495681830016105406780070bfe182c192922b24da199c68480cf00fe010c30586070c120a540398219025200b41d6839c83070494005d299000e0aa41ba8361015a02e405993910c16181c304800b082a010c99f80730292086407b802d075a104a005c00b000e0aa41ba8361039202b49c8840f00fa000466c8cfd19ba108c0ff82d104da4bc2005d299001505963ed86ce8017001c154837506c249b43b381c90182002c2d18d208017199c32f8da31c8212fc0aa81490a0a06bc9ee89a4800f001c0b2800b024a001c2cf805f001648dc0c180ad00e6105497e85f702b5060e003859f00be002c91b80810cce197c930818301d206d40ad80c70d19002e0058007000209140a78cf100fa06dc930819d030a49fc91b800119be33346628cc900b600e417c80890d4a1f74358930b19e90be6000826d04e24c0c66e4245800e058c00082451afe339c73d805b029201f46a480d702aa3a0417c81c31d061d7c35942f9800e058c6bf8dd51cf6016c17c9260848b199c0058387000e48dc000824519e2392c6ee8d8702920da40aa8ea90866070c755850509123072219cea9246e361c6a980d700b637749308185039e1ba43e586c7023e122499e8eaa848b002c1228667070e001c219814902aa1ae402d86ff017e070c3af86b51a6a37846f180d709121b2235ac5050e8e0da435a475f88463a6a35ac05b00fa020432f86b50302061493247479c9e39442448c1d069e2f6235ac05b00c6009c06a824b05e21ad408e46ff800e002c33384330d72016c040865f24c2060c0da80d5018e1d7c37f87c10d93047c35ac6c90f6e1ad43a347c19bc2122499e8de28ebf018c20d80c5056a390a37fc00724c2061435c805b00fa1bfc1b492648dff002c72446b9a742001a219c07d246e000466f8ccd19a6016c1b48433038633f421192628867000491b8ccd00b601f432f9261030a073c37587b70d6a029c20d842309fe33f2122c007246e058c000840f048a35fc6738e7b029201f46a480d702aa3a04219926103863a0c94386b3891247da219cdd5081e0be60c28e7d00fa49549854245800e48dc207800b00020be46788e1f1c9637746c3814905ee0da41228d5285f3001c91b860b0bfe0ca4333800b070e0be40b18869081e01f41fc86b9086602b43af80a68867001c00592370c1617fc1948667070e0be40b1886907f210cc0a481550b3e017c03983cb246e103c03e86b90e8e1abc35987db0f961d94363875f03861f040c286ff01ae10d46ab47c1a46e103c040865f03024bd406a82f7023e389c2448e288ebf48dc20780810cbe49840c1818501aa1bfa3a3c07d014d1bfe35786b30fb61f2c37286c7023a0bdc7098d931b8d1ae691b8d6d274a35e2219c2f902c621a41fc807d246e103c04080010cbe336466f8ccd19a60bdc1b480a70d5e1acc3ed87cb0dca1b1c0bf8cc901d24dcc0c0417f81ae0472005c00b054e018c00380810002197c0bf81b701a2060c0138015265e09349b08d8d19d905fe73b800b26f6018c00392370cce182c2ff8433070a0c8c0bf9325265e0a843b38017019601cc1e58e6302c621a417c807d07f24e8402d92711ccd10ce003800b00c610cc9978027241a070c91b816310d21d9c00b80ad02aa0524040865f0302141c35c8d871d523aac2448b8f06a62f6235cc07d0cce06d491b806300e60f2c0c293e31b0a016c9f380a10d72016c03e850724ae37842448bd904a62b32219c00b000e48dc1788767029210cc6c38d5300b6035c08e86c90f6e1ad491b8d8700b64dec71d807b1d4e029c20f875f03863aaa219c767000e167c0058063019e0cac0a4807307960bc491b93cf00fa05fc37f8d850142016c9e792f50d861f6c3b284331d29) (ReplayFast.packedGroup 6 0x1a22a3c6190a8d152630c854882d701e40b5423f80ba08fa046c0770119095e03d825682db01e40b6408980ee02220b7c07902dd090602e824084870174121411f80b6047a090c05b0241048e02d812287fb01f41fe408b80ee022a047c077011d0bb630e82ec85d7187417542ef8c3a0bba237c61b08dd11ce30d847288e3186c238446d8c3611b2174c61d05d1096e03d825a8c93185c324464d8c2e1932235c61b08d5096603d82588a9718642a545418c3215022a1c6190a851e763e987c28ef71f4c3bd472f8fa61cba3cbc7d30f391d563f187be8e1f1f8c38746db8fc61b6a33fc7cb0cfd1bd63e586f48d7f1f2c35f46798fb619e23a9c7550ea51cfe3aa873e8e531d5439446e38eaa1b8a3c2c7970f091df63cb877c8ee71e5c3b946e18f2e1b821c8c7bd07211ea63de87b08f4b1ef43d4475d8f7a1d723cfc7bd0f3d1d5e3f787568e971fbc3d245c38e96170a345c74b0d151ede3a587ba8f2b1d2c3ca47698e961da23c9c7930f711bde3c986f68f231edc3c846eb8f6e1baa33ec7dd0cf91bce3ee86f28ccb1fac33247c58fd219923dfc7e10cc91ed63f386648f1b1f9433245f38f9217ca3c5c7c70be51d8e3e285f28eaf1efc2f945c38f6a170a271c78b09c51a2e3c684e288531d8c21443918eae0e42007c68b001d1a1e343800e8d071a0c007467f8cfe003a33ec67d001d19e633c800e80cf01640334d0180b200cc0c3806699fb017491c4cf981ba047602d811c99eb018c9974cf18c3a4c1a676c083237d339e04191c08aab18842aa424b80c6092a2dbc65d0b6d0936031824c849f018c127426b810609aa131c08304c50996041826484cf020c1334ce3810645fa134c08304d1195630f865488ff188c23f44d58cbe13522ddc65d0b75135e32f84d689b3197c26c44d38cbe134a096c0610259028e03f80a28ab318842ac45578c42155a242c62309091206311848088fb188c23e44838c46120a2dcc65d0b7116d632e85b480e7017c03946578c3e195a32cc61f0cb1337e040916c82fb02040be417b810205ea0c0c0810301136e32f84da80170fdc0054cdd8c76475266cc0472321335e0008cfc99a7000467c4cd1800233c2666c00119bd33260008cdc998b000466c4cbf8002335a65ec001199932ee0008cc897cb00046624bd9800233425a9c00119cd22e60008d00916b017c20d80c5056e1b468538421213d029e05386d1212622d4823901511723bfc5a98fa5026643c25a9c1870d4a4b6a45cc13d21e122d609c90f080cf4bb4033483384da08ba34dc7070f961a6c96d47c19da20634763470b80f63d247ca827101b2063412c840f02d51b4605386d1200a42248568079066e07fc12d870b0f261b5c8698139207a1c140998f9c8e0b01e406c818702d51b4636880a70e0a40048428eef0e8e40dc1b487c10ffb3e6409990b280db0f6c03647df8a5200b23e0c18725da4b6a3a3c13921651c4e3de87128e0b1b4405387470ffa1c1476f8ff50fda3dfc38bc13320191c160ff807b066e1f7c12d87050fba1c5c3e08133276a410a3fecfff20660cdc1b4877f1f2a04cc84547eda5b61a6c3e5871927691f7e0ff80d90bee061c82747c1a76a3e2a3bfc1870aa6073a3a3c07b0da2029c3a381ff027204bc3bf87cb0e0e096c19b900c8eff1a6c77c8765a5b63e823afc34305351d1e05387458272422a38ec2990cd51b4605386c30da21c0e09e90b28da304dc36846ff8dfe06240c38f248dff3d0c0c68f8a8da31b4437cc13d20191b460ff86d10bee036436ac13d02623e82368c13d0262410c0c38fa08bef01ec19b85f702d51b0e09e908a8aa701ec37586e70f6e1f7438486d10df1029e05386c32126435c80a90bb00f207fc36490470aa63d6c138818904ae1c2c3c986ab011200e4369cfa50d1b05248784553a1e2405436480790d1a010c0638e7904da09bc95f906f0b4a05240d78345066608bc11885210b22154a346c1ff0d191b260a790f08d871b0c8029089215a1b547e646c38d621b0c36490011f963d2c369903706d206243579349039d1b2603d81ff0d923efc793833704e2096c38587930d561b5c7e7814f1f860624044800302d51b260ff807b0d921b547998ff504e20da437ec70304ad1b2636486d583fe01ec19b825b0d8f1c1c3e586c70d5d1b0e8428fff1f923d2403d833701ba09c412c870b0f261b5c0b58189031a40cc0a18f948d630afc35890011f96031c35786c30fb61b9438a86d3206e0da40e7818526724afa369c14f21651ac63588fbf05ee07fc3648ff506d21b543e586d320191b5603d80c70dd21c1c0e78257030a09b495f46d380ba1b1c0bf86cf82923dfa364c14f20191ac60ff807b066e096c38387050f961f7436386e70d5e3f3c0a78fc306d2073c0c381491ee91abe02e82f726d10afe7ff8fc900b6421419b80c70d5e061495f86b904da1c1c38287cb0fba1b1c38b93690576053c8198369057d1abe7e480dd00b60cdc03d816b0da61b443e587dd0d8e1b9c9b482bb029e364c81940a7814e448a352c69b0f9610ce37481d0846f00ac0148237073b46f408c419b9b72107c35787db02e31d9421c40a7873a10cc84490851dd63ffc7e4807b066e0374352817102d6029c8198369030e3e549a9804b00f6096c12c81f903fa09b4117905c814f137c0c284b500b2))) (q (ReplayFast.packedGroup 6 0x194372c205014e1b9405780ad018e1bb41b246fd830a0462372c0a7040a0ce4372814919de33440258d0704da1c0c05146e58dfa031c76881870dc91bf60e681ff0dfa3b440c38d2b1dce01346bd825704da028c0d783450dda0d726a0c1d10dd21afc977867f258e145c6a04d7f823e4e540b64d7ba4421c226bcc1c909ed1bf603f81cd03fe1bf409e8d7904ae09b41378d2d1f8e4a0492c4d7980be017403d8d778e124b2c375937f1a1f343c0c381d09a1f106c7d9841f08423edc7dc81c91a1d1b9605680af0dda0d6c1b386e5039d1bb6178830f24b23b62372c0ad015e1bb43728cc18d124b9c6ae4339840a07fc19c8cc11aa63d0a6b9d3b700623d526aec1ff24fa08fc685c2f106b5330619c8d0b040a07fc6ae81451eaa09c40188cc09abb0ce468582051aba054c6b482711ebd35a60ff82570e0e4bac6b44d5d83fe3d547d0827125b6371412b43398672413a69ac16b081e096a19ccd0b040a0ce405347659a4e19aa19cc1ff1a6a0ce4949814704da095c38392eb278a443c1ed910c867334d419c923f0d3e1d9219ccd351aba013438b80c903fe08fc9638637067135b61ed9340867307fc02e807b1cbe3e8406c92db00661a5c34c86790d021af428b825704b609b419c80a3030a35060838d41021134d66ae804d06ee05140a98d35247e1a7c6b44d358e2e03240dd81ff00ba01ec11f92c705e218dc6b486970d321a0435e825704b609b419c80a306b6061415b8d6d01b200cc08386790212187467885171a6935b67dc92b308423eca6b4d2db278a3ed41ed8fb29abb1c5c83a4d578aa2104a34dc1ff00ba01ec34d826f1f1e37f406c92db00661a5c34c927d0d0219e435e823f258e096c28b8107021218dc19c8d4199e234d62228d058eae1c7a34dc1ff1a0a095c34d8f8e9a1708140ff8d0b1aae3d0c771827104ae4e4c3558d351e861bfc6a08f8a9aaf3c140a781ff1eaa354e13887049a9300e40c680889a8300e40444d358292410a685c20503fe342c77180c70e0a09b4137902f1a5b169411883b9082534ae0ff826f0e091bf603d83670dfa09b49168d1b868a06ba685c2051a16346a693c04d01920a64690c1a90145346e0648d0704da09bc773804d014606a46778cd10cd5346615b83629a17342c0a7826d245a06a47308e630cd5345e1dc91c32371343e15b80c49a170814683c1ff0e091f0e2a883c88d6b1df43c546a981ba1a9c354929b0dd604740e782f106ce0d6a102c6b52066029c3e18eeb21160d2c3fe8f9502663f240a690a1040a09b4137905d1a0e4edc9e2803707be42648528d098aa208c2683c6a10ed2427c3eec3db0879081670d87dd040a1a5c3f093c4840b0374948868127b6096412b8639090e0ce410282ff0d2617ca682c1fd006a330612b88b59b8a4eda3fec1870fdf00cc3f6c6a5276d1f0e35a9033014e1f0c7a482710312422c0a48f9500721fae04492210d511fa6044934504ad1f0e819807f018e422c03d813d02923f247ca805b030e495c45a81c92146107c84f46b58d6a3d2413883271dd600c48458139028a054c7e48f95214203740c680890f861a9c35f929b0212125c08f47e785e20c3c67c8fc88fcb19943f1c75306d91f861ed909e872f0e5c1ca86128fbb4a8c67c93932352095c34e8005276d1dfe9db8747a49233e235ad08b064e3bac05387170d6a417402680c91c3e38741a581391f921d1c0c2871d01451d1e01980d9276e1a5c34c92910d7a047408f810705aa18e4174874585fe1d0e395871e8e2f09bc0fe8705a53e095a193c14f211508de37a8706814f029c11b8327200a42b486b81ff066e0bc4382825a8cf7063433d470b807609ec3ee4327864e42fa361c69925ae022a193c23703fe0c9c05382f10d863ccc13882570e0e4bbc67e46c383fe1b0c382c70725de08fa361c25b04ae0cdc1388f5a864f08dc05382f1064e435c80290ad066e07fc12d87070e124a6c94490d30d8640f43828f9d19f204cc7e64703835619aa361c2f121ae40148698139215a0cdc0ff825b0e0e4a6c67c8fcc864f0c9c11b80a705e21b0c80090bb1dde1c0c81b8369249634043fe8fca8e071d1c178924b1f951b0e11b8327014e1b0c89181ff05e233f437d92cb04b60cdc76f8ff50fda492c7bf87171f7d1b0e0ff82f1000e03243818e7919fa1bec965825704da09bc361906e8e070bc400380c903fe33f437d92cb04b6095c19b826d04de36d47fd86c3809a1ac60518355835219aa193c237064e0d5486b903d200a42b419b81ff04b61c2494487051f3a05248694355864e08dc1aa87030df207fc098813d1f42410c87881870cf703642fb4355846e029c17886b11fb242ec92c9014864f029c0a78137063f0c7c3028326846f029c1788fff212642148448337046e3d24385827104b21c249d393c706d240cc15fc145211508de7ff9093210a0cdc84480a705e201fc15f8eeb0cf63f2403086c320660da41aa877f0e863e54965804b01ce096c12c81f9001207f4136802d0e9241740c282368d873ffc33d87451f910afe84990890d860afa036c05900d908de00c82368fbb01dc95047db80ee33023e9c05d24751f2e3168d068f9301ec9b347c7883e10ea3e1c07726d91efe2bc91b28f7b017c6c647bb80ee47b227cc00109f11ee6028822e8f630f6c8d5406980b2) (q (ReplayFast.packedGroup 6 0x6e221ac10703fe10d47ad833704b61c1c94d86af026e3c9a21ac1ff245a09b412b8707253604dc0a790f10d5e3f3a12cc185020e07fc0368259086a3bfc7718337030e096c768870725361abc76c81331df110d60ff8435057f0afc7ad4435830a0b149164327a25a415c35781871fd204c47d942bf8dfe0cdc098825b0d8e3c9a15dc185245a028c771804b030e3b4212cc1ff00ba01b4155807b05760afc1938eff04b23c4a193c2ab245a010c136807304ae0f2c3868769086a10848a242bba25a3c3c19b8137029e0c7c15d87e8857f01ec7ad8f6b04b30cdc2108788820f01b412c87e10552041c0368fff064e3bac35c8f4904b21b9481987e1057e0aa401882d104da1faa3f0c37521151b9603683270d723d2412c8fff0dca3baa3a0c50f0a911b9615f81bb06f20344154803105a209b404486a725360d6c3f3908a857f06240c69033057e3e5212cc3271dd61ae47a48031210a3ffc849825902ca1b46351808a84b33ffc84283271dd61ae47a4803100da06240c690331f2a096403481470fc2428212cc189206603440c68f9521260cdc02c80790d2e1a043a092b304b209b436882d106ce0e049e3812f05751b4615586d08d7301b41938eeb1ffe387c70e86b920661b943f68035006641747ca8703266d20ce0e4835a800b059434b93b7000600142fb4165866e059434088330012096a372c0cb030a061c7ca804b01460a5c70f8e1d0cd51ae684586e5064e3bac03686b9034e3e5401993b91ffe03641c09085252205944199093055206ec3f3835a90670cdc0b546e5830a422c35cc06d1ffe421419386b921260de40dd82a91dd64cdc82e803502723f24685877e8d733bac99b905d006a032c19b88b50d711b3e97593b68d530a5c33543279ffe01b436783272066422c7a48189019e4214372909306ea0aa4168826d0292055409e8f9521423f2406c80391a5a022485181c90d511b9637281491f291b960c680d9066e19ec0b581f903fa1b5c82e9393008e20cc12c46cf80da3ffc84283272066422c36786e521251fa62dc8b628e0b072417d423783fa095c11b82268ddb174406246e586ea033c15482d104da01fc99f8149027a41740fe8fc900b6033c02f80791aee095a367c337008605247ca80d9030e34d40fc81fd20ba0a5411746c381ce04b219cc1d101164b5c37342fb856e466a102c51d0b7501b6880806d21b9029e353808a80db01b410280a705f6400479981ff04e2095c38392eb06723b7c341c031276d0ce68008f3303fe1b3c0c8803906710bee17d86831e9600c40c486c3276d1a6e16b833a8d0707fc7af80310d050bee17d90be811f095c9c986ab011d0bee0ff82fb0dda1a6c7638ed9007204cc768469b82921a6c01c86e48ddb0bec0ff86831d8e1b9609e8f2685f707fc17d86e51d8e09c40c48d7b04ad1b960a481ff0d3600e47af469b9aa63c9217dc1ff0d063b1c0a482fa8d07062419c42fba4b20bec17a80dd03fe01e40e6805d0dfe34d419c8d231e4a34ac6a0433984e21fa2053c20500da029c8008f3303fe354a053c20500da029c19c8f4b206e053c777868302723f2a341c031276e1a5c1bb81bb00f201743bf92b305e2430c2108d19218d08167ff8205210901b603690dc8abb00ac11a442985d21c843a7836a873b047c8d4868280db01b485f420d815e041e056836080db041c0648cef03fe1bb4053834b0d3601b46d98edf073a3dfc38b87051ff609b43dc820d0b7627ac9718a12873b02b405781ff06964b6c34b869d24fa1a046ae86eb047e095c12d836704e60b6c19e92e1241e064c0e9406d820e032434d80ad015e33bc05386e50e2e3634099814d1a0e09b41ce8d5700da33049db93c5006e0f6c8a08d0920f901b605680af22b2366c6cb806c873b341c136804b0e2e3a9483d8fe922aa037492582fb05ea10a48ab87b90462009c2a8839d227e061401b87ec8853017403d83df278a1a5c948927d25664f6c9638489090e157c2ae879d085136366c68fa89b2f0d9c6c293c49b1b02b40578d0125b60d9c6c2cd5d0d2d35a617883329aaf02b405783dd278a330634b8cc10d3d1a6e19c8ff4820f33bc0ff86ed014e0d2c6b4869b1dbe408c0838f7f0096053481283db0e0a4f14136869d01461bac9d5469b9ad233bc3728d570096013434d4d579b0a0534683826d014606146c68d971aae08c26cfc3fb0879365e6cb8d9b0d4a4f126cdc3dd07b645626cbd15722aa1a941ef93c49b1b1c5c83d907d0d4a0f6c9e24d8583fe1a6c382826d082634242f24d6999de07fc37680a706960ce476f8ff50e2e051409c81531ff63dfc7df8d69009a00cc96d80d704da1a5c34c80a30d021af40c28d84820f07fc01992db0e2e1a5c34c8ffb24fa1a0435e804d047e4b1c12b825b0c6e09b497182db01460cf40c28739020e1cbc06b83008d371c5c34d81871f1d361e30f866a9b0b096c97181069a5b12240e89349023d1aee08f92910d7533be1028ffe8ddb031c02f807f014e1bb4844900521c6017403c8cef029e052481e8d2d1f3933be20f8cef03924392677c41b0842031415b90e68ddb031c02f807f014e1bb484290012186017403c8cef029e052481b8f991a5b061c92b4cef883e33bc0e490c499df106c21080c5056e431a376c6ed1ffe07fc38280c704da09bc6968ffa8ddb) (ReplayFast.packedGroup 6 0xb541a883009abb1f3c6854d578782155a6a9c0e902f5352639c91c92619346e24c8d1b08d9350628e85b49a6b07b41c24d2d8816134a695c5210059348e2e285dc9a371dcc3ebc7d70c951e0e3c18d0f8ede11b2685c6270c95342615783609a0f1f3c3254cef873e150266fc11709053306290851f005922d622784d290670b149fe46c989ba1b223fed33306d91fb60f581db01891fae25185028fd3073428347e7822611fa0ccc10303311f8624c86e48fbf05340d747c18a3a15523c4d32b0c8d1d9616585e08e130b5c1a046ff894a474237cc07d00f61b42372d32b0c951b563e8864a8da314442d646c98886131a363c2af26091ae600a822e8d5f1e943b146aba5f20e4c20c46a38072016c355817f25221a8a355c19101111a3631082348cf7148c2da45f7837e03bc0bd44cd899a337a273c4ad0a1110de06784358092463a1bdc2f70239067607481b7033a05ea12cc17b245e03d426941cf8d2e01a20d3c03500d1060e29587de820f0dfc335408b852e06ac916406d855203441bc82d0800b07ec6f59247047d000e85f810700da000c002808b03063ccc01893b70d2e40340ff868104ae09b4154837524ba35720c1c08b201a0aa41ba933f1ff60aa403d805d1bd61a5c9598d5d04b20724813408b834e073c0c1808a8673468c176408b9ae61a6496b8f550116410a0e7c1a703060aa41bc81bb1aba1a5c6b9418383fe060c12b826d05520dd49c882d1015a35741ad869705e24edc92c80311e4d069e0d383390d2e07fc340825704da1a74375927d000233f417884352086073c3fe8fa0839f0aa4065804b014606140e7836706f60d6a21ac3390d2e07fc340825704da032c154837505a10dee69981ab030a19ac0e88dda867337ac1548001067241a414a933f06e619ac310823086730aa41ba933f20e9069e1548379037636140008deb276e0ce401990690eca4cdc0d38d50867337ac1bc82a9276e00cc99f81451f1d0016002901c864f064419c42bf86f619aa0b2c3db025f01a4047c6a10ed210ea045c0310115001603681070006023c0ff80050306096c19b8f5b00624edc34c92d702ca3e9409790470117062404541838e0e4bac9db80311ebd001603681070006448c0ff8337000a096c0c28707266e4bac6f5907482cb0634045408f83fe05947ec8337000a096c0c2870725d637ac9db8fc70062023a0b2d24b05ee448a047d3371e4d000e083806d0006023c76f82bf019e0aa40ff807b00ba0594168826d04ae1c1c965929b26fe096481381c903063dfc1ad82f102fd096620f902282cb0dd4806408f811e02b406782a906c20dd477c408f9e0a059412c81ff011e440215dc51d2371023e04382a906ea052416886ff04da023a12cc14f06f20aa40ff814305a209b412b93930d5635247d0416584b20aec0b293911ea905960e2805f055207fc03d805d00fe04f4062841b2086059498a93c1030a4e4c37581cf2746095a15dc1ff00ba0aec7938f55055201ec1ba82d104da095c383929b19f20bc40a486ff086e20cc7b442bb864e0aec7e7904300fe017c154807b086a072488886c7251d10d603d805d018a106c95b929b19f20bc4273904285770c9c15481ff00ba061415d816504da072412b8707253610d47e744e7818a499c1ad443581ba047c82191110912061c887814b1f410c9e021807f00be0aa40ff807b00ba0dd40a482d100e609b412b870925960c9c375937f030a106c06281c9086a10dc0e88fc2886f1c2494480dd09ce05b221ac07f00be343c82c43278e1a1da41e5807f00be01ec6bb9057086e059420f81c920b1096609b8259029e3f3a12cc1bb06f20aa40ff835b05e233e436282d1259609b412b416580be01ec03f922d018a09b420d92f08007041c0ff806d02ca033c06580d11dbe3bfc7718ec7066e06240018d3482cb041c0b290151dbe0afc17b825900ba05fc365923f19f90afe37c8fbe84b33dfc0c1c1492019059608381ff0306096415f83271dfe17dc001c16500061b42193c3270d1a411c7d2803906710c9e0ff867b1a9e10d215fc08703fe062437f8ee3208e0cdc12d870725361abc0988fc284b307fc15f82591dfe19ec6a783268aa70aac16842598d9207fc33d8d4f04b10afe04381ff031a0afc77f87c1066e096c383929b0d5e04bc76c42bf8d9207fc19b825b0e0e4a6c3578259826e050c7ba41838306096415f8eff1dc60cdc2a981d0857f041c0ff82bf020e01b435c868d0d7207fc02e90470daa35ec12b826d245a346c16846d5808601cc1e5807b055644bc89686d3884249c235cc1ff0bee353c06c84358daa3dd40a48fce84b3060c08381ff04b23bfc2fb8d4f01b20c9e76c812f1da109660c1810703fe096415fcf5b0bee353c06c8f2702623c9212cc183020e053c21a81a721e207fc2fb80d91f41060e08381ff00f6017412c86b903063bfc763833700fe096c38392cb25364dfc357841b1db2018406281c71e22107c787418383fe0afc0c281ff00f60174916826d04ae4b2c9bf8183208e061c369418380be01fc20d80c503fe0614916826d04ae1c1c977929b0d5e060c0e383270262107c7db818720b11b1e20f910c83073f0c0c38f7519fa05240c146b984b2061408381ff00f6017421a8eff1d8e0cdc03f825b0e0e4b2c94d937f0d5e106c76c81b980c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f420e8170a08f160c05e80bb08323ea42f090470aae14742ec50478022007438e822e9f5b46e47d3c60d09053b4e1e090f083ab3e9c02f8ef703aa3e9c871805f208e3b4a7d3cfa707a23eb4881814d1f5543fe13d808c9f4f075487e8fad029a3e9a878c51b2371439e3a9836a9f5302ec05582bf0d520b4237ec153036907560ea86fd1f56107c02b8fa902e143960fd823e9f5301dc03e8f2308223ea237ec6fd21c705347d650dd84a6459a86bc6910c99434e39482ee8dfb3eb437e847b1f3d1bf67d68f9f2206051c02f8ef70dfa410285fc62b0c953eb60ea84e5217e3eb442981450a11431e324903da3f60baa7d6d03d1f5a0f6c7d550bfa17e44141ed910287bf431c89c83df2279431e1ea83d7229d430e74983d11d0942860ff87d283ab075442990a1218e434c1ed90c32205434e8619104a18f428442981d5218642fa862ce292639430e0a2850aa17f017c77b50bb82f63b72859ce5f1ddd42b600f80110c4618841e44171a56605c2853d25b1991002e0058cd0a143429c85081d49d63137475850a783aa42b41e890a6a15b214c0ea90ad0a0242cc0a684a32176440c37ec0110796006c1ee91090f86419c6f5869d0dd61bf40e850bba06e43fa788cf11261942ce0a69040a15b053488346a58d4a37aa853c14d2205429678490a3a2720f448a350a180be053477b509f8bd60baa84ec7cf21331c84777502580c64274812909a9f2741e41ed9076997732ec1ed83dd229d32ee8a383df22950756429805f1d9e3eac1ee8fb107b63eb48238d4d1f5e018c7c98cbb0796007c00885011f12128c3e183c91f1a19ac296803503f637ac34c869d0de61bac11381d103aa09b40c283670691424e323908b8eae1f32844c6910c8d421628885bd0a8541f628d8554a0f7143c2a045758e420bba2b8c5750c0215c23e1c01f00221f0a7f9c5510eb53cc67988ff3031a3d02798c191030e3cc283acfa10c991fee3fd92b2a0df189c3374f1d881616d276dc34f23f93b3605c801b24150d8e1b883629d971f3c761c72105d13b0678e864c9d7f3b047668ebf03123b2a760cec11d86063476d4ec18322061c7605069844217042a5505da06e3bda82cc2d10bc9415e22091f4a09f0d0c165838aa08f40f4821c3d11f4d40f602f8ecea06f0f4487e50338c7a0cb432b502f888211aa214c2d50851409e2c983f2a04b018c02f83db1dd123a646b849711d1408e77c82e8a0134f2415e500586960ca2800c3451fff197c3354ffb86a247ac7fac36b1fd31d4c3fc4fd9868e02841514de7868e379a7e7cea926191d8628d85728eb7004400e82348d6b18d435a91f487fb1834308821887570ff41d5875b0ec13f3615993fa9f9702c405785d89f93084c1254fc780b64c527e1c0c9033e028a7dfc39b0c253ee60d18d529aff03740c38d7e9f6f031c0394fb58fda141a7d9c7b50f52169a7d2c3f70b4d3e863e7879b0a813e7625287329f333be41754f958bde0bb27c7c3a71f1714442a04ead8bd217ac75644638bda118c2a44f878816105a2c3c51b0b0d3dfe1a380a1053d3dee1a8836c9eeb128c6d64edf8c3a3b7a7a1c08501063d0a2c3c58723713dae042808109ad3da631d86569e9712bc32c4f4983e60e2a3c5c78b1e8b1dcc2354f438c0216ea799c5c50ce135763aa8d5c9e4f173c2ef4f258eaa1f3c3264f219f0e3dec0c48f209e3b1f3c390930c9e270bac788c7290fb2192a787c49f08f93bfe2a18ef98f3e1c92743c3431d0d3bbe16a82ea9d7b0d1403f80811d793bae8e48cf09dcf3e0c0c48f1c9dc7185c1a991749dbf468c6784ed98c4219aa768c7cf0e4233c2763c5110a853af60f681b09d6b094c2d44eb1888611b2753c08501023a9a756c46d1d570bac754c7290ee93a9e22784d89d4b004c011822e9d3f13948f54e9b8f521cea74ac7a90b513a461508013004608d2743c07f01064dc2729ce5320113a063168e809d0747343f94e5f8e52397a740c3010c961a4c3ec4e7d85ae476a73dc03100d239e69b587ba9cef07941c24e738c5a0b6c1a691e89ccf1e743f94d0f9a1e1e32730cdb508d5397e3ec86489cbb06347a24e539ea2062481f4e51855a083c1264e4fa4920472725c2a71c81392610a82170c25391603d93149c83081c126467980ba07ec33c4e3d81a20e041684e3581ba384a719c62f0ce138c60688e2d837a0312144c2a5051208241314e29a4361f32713d17b0c91388e28885489c3f185c995916a860b4c5c26142fd85fa17ac182435b85520d6a70ec2a905a1386e20e8e129c2f0acc1254e1581e6482a709c05b23ed05ae0b59395023d38462a882349c1b01540164e078c7e184a700c1bf01de04b26fed29d024537d68e487509bdf0d4c8b591710ce5379e05081b49bc70aa41b24de1a2de19ba6eec50f0a851e663a587989bb7143c9694dd9895e14126eac63d0b1a195a6e8c60d2371373622787329b97113c23e4dc7894236b26e2c47d0c1219aa6e0c7970f5d36fe30f918a9b7b181c3354db98caa18042aa4db785aa1ca41744db58ee61f126d9c1cd0a0936b6227847e8df316f437c4da98c2e1d52264c4e90991369622784829b470d3c19f4d9b8cba19aa6cbc58f2371363605084189aef189c28e840b09a635dc2da4d85889e0f042414d7b81a2140c0de919c9aef1714272866e9ae7) (ReplayFast.packedGroup 6 0x4d3c338501b88da3ff62f882ea9ff30ac42f04ff3866639a26f7c6331bdd3f8e0e3812c8fdf15ec3f74f0581a23c1272ec62b1cb90bee03f82fa9f1f16f47c74dd983ce37620b5c0dd02d5132622384c89057070c4154e238b7a388a7e6c1c51f993f161a891ea9a33072468c417f80b605fa6d8c0791b613f0632f81810052197491780c125f20704003480180be1d9a2b3c56710013ede0218fb6899b070c2664ce3855a338a7dec07900f61c227d4c42f056203127d0c22105093e4e3e886489ec307b42834f41840e092a79ac6030cb13c66153824e9e2b009c00a82349a4303246904f05870207da776c60f0ae53b7630883249d9b492403446c38d8605826bcc42f1af13b1602881189cbb1264220849083ab075472e8ff6997718fc28d856e8f7f32ec3df47b199763c543d88f1885f7017c06382fa9c6b49340914e1b80ba3ff270cc44f09a938460e18d528fb710843ed4ced8c260e5c673c527005923a631392150cdd239e1078cec915303d4268920a908b494c67c482b8856133c27d48218a5210242da480f9206245c1108904900318042fc86070c1a084c37dc2a7049908a60fd823f04521bcc37d47fb809e028a3f7c6290a1e3e8432447d785aa460a3e9c50f0af61bd684586488d4f1a9c37a82268def1374221846a8d9f19bc8b8864a8d7f07ec3e946bd8d1e1932120d23f04810c9e14582d0807300e419346b1845e155a20ec69d276d0dee22c861283ab06440c38f34817b1d4405cc7d12639029e669866a81131bdc1134057a23644442d190b6803f022400f8057206e440a02bc089003e015c88483dd2205015e00f80890022007402b86971bd638448334057803e029c05c910310a61404883841f00ae1fea05cc1d500c2007c02f80f902b9007e053808903aa02e435f801f21c20f6c86f401f8d7e0f2c05e90ad014e0754044803300be1d9c055801f00221b3c06b837b1976409496d86990d3e1af437986891fe63e4c0fd841d079214b4113826d0d611076055801108b604240c2841c86f732ec019902525b61a5c34c929125ae3fcc1bd8f610f870f6c7b1437b803a023487f826d04e20dec673905e8d9f01847f183db1fc11afe0a980a686f701847e2906d01ae0dea05ec0a70112054c05e4363874e125c89c40b987960d8c05c437d86fa0f441eb914a86fb44dc1ee913c817b428c1ed83d5226d02e61be838100be1d9c07c80bd017602e4055801f0d7e19ac2ed8e3d082a0d1c14581f702a620ac4008103108a3dd423f92f90c1a16da35fc15319750df602f876707963ea41b1d0ad2185029e04481d506c641041be903b014e375c02f87671f51029e0198f410d7e029c01986ce8efb41341e890508d7f02e400d81850ef90df60ea8363011202e400d837d030a1afc3bec17b1e611afe0ea808906c60df40c2806320624b6c34f86890156004420ece1901450df60308fc101ae018c81892db0d321bcc35e80330212116c828806320620f2c05d801f002200741e883dd209a41543e183c9205a14b40fd822704da09bc131903486c71df40ea819106c6017c3b3837d1a3e19aa1bec36301120df402f87670822430c335437d80be1d9c1e58413215a19aa1b1c08903aa02ac030801110a6141c1be877d030a061c1b183d10d7e3cc480d80a308220a6480e8ff900fa10749468fbc86c73d841b1901e8efb02243f781d48d7f3b341b186ba86fb214c28384e50a16075407c80b90036021c0c8837d035a482c35dc4cf08291ad61a790c486fb125425184af101e204441084410c56123c3be87d686c702e400d81a502f5029622086b48113017c0308ed703aa3bdc05280891dc2035c08f929b0dd207440c2805f00c23b5c06b811f25361ba405c801b0d7e0742044c05f0112054c784408980be1aec2338f0306c6022402f806126a1022602f8ceb0ece19ac02f80b900360df485d805f00c23b5c06b811f0d8a4b5c03c80891d8a10447828f07083a38d2044c039031a0224136834886c70f2c35d805f08ce3c0c0308ed701ae22a4473805f01f23b841b181b491cf079c47448a980be018476b84111e0a3c1c03e8e1a8d77017c030849501f202e400d8eed0d763b144548edd02fa067c0ac48a981f23bb4823881111ce059c454504780be018435d8ec5092a03e40ac805f19d61d9c1aa46bb80be018476b80d71d9a3b7435d91229ddb12546d688de814b075402f80611dae035c0318ee91dee02e400d8853014a3c2424b850b208e443477e837b0d8a1af488790bb00be018476b80d700c63ba41bd86c50d7a443c96580ab0022448c7628d2701460a44772826d1dda07ec3e4512380720634084510f80be018476b80d7030a06a408480391d8944361be80bb01720d82823c05f19d61d6e3b3866a814b075402f8ef710a6128c0a980a486c7017c0308ed701ae018c77480bb0172015c88781d10dd24a6c0bf837b05e20d8c77e40a580be3b846758767014a17742f282bf0eb64a6c374910f03a11d6e02f80611dae035c0318ee90172015c0bf837b05e2346477e40a580be33ac3b380611dae3c1c06b80631dd20f2c02b910d1e06411c88780a503f61d6c772510f8172017c00d81850d7f061c85d40a5807e074437486ef0d7e1da408484390742029433f510d80be1f0c772803d221a0c9c762510d80be015c2088f0521c7)) (q (ReplayFast.packedGroup 6 0x18ac84491b4a80f07f433f870726b91f8631587e09c0f188428d8e06a7f729042bf8a28a79f193486b93cf27f5501631686291711500e290822ea0ab027482a50d7a1ae11baa00c2d50c5a0bfa9fec4dd194d4fee3e787d90eda1d4c23584dd06da30929fbcb4d164a127459753f389ba30929f8cfb702ad4fbe65b8cb50b8e45429f6c40308254fae9f6932527d54fb66368c7f0936310a9f5cc61092e3252358c02b0032147c35853e9837606ba792c6171e494f9e040807f03654f96316862b16d5476e30e91daa48b042492281d0a7c712a49f0c3310cb54f7e08984a709094dbe089936ea48f10fc2f89246a54f18ac24d92a69feb3fd433853dd887e11f29edc4e920dd4f5690c83511fe9491e9238482a7a7468411753d189524eea9e7c0f9039a06ba9e6c62d254d4f2e91683eea78f4c748be87cf0bde3b0a9e2c5eb20454f0e02580a2a77b1efc32653bb822612129dccef91bb94eb62e093aca76b26dc2e08932a767128428153b18af24c9e99385dca75f08844e64c2d8c7a12a48f94b9997320d4461653ad844236da9d5c63f0a4e184a9d4c4e919294e9e65384df13694e9604e925aa747250c26f8b408dcb185c37253a18b02285a9cfc22113954e7608984828f13185c3c4539ba45a10621e9c3d907a644da9b2d36519414e661cf9378a72f45ec32347af8afe1ebc96853958c2e35729c8d29308314e3e28d858323714e3628a9348a70f126c647532ba656388a498c5bd0b7e24c2557c5bd155d4e0621685e299db18fc6764db78c3a36da91ec5c725a248f4719468f8d1e19229bec5bf26e54dee2e292f688530d4421453798b7a389c7c5531585724c529bac44718e94dce968923d26d13d162e087548f430e9c7c78f450f414dc611089c2a34b46947c5536f83ca06d29b6c24b0aed14c62989182a6d701541e453698b8e18bc337536788863982683c2d527ae341a9b2c4e9191d4d8e26e8b40a6c3164c32d4aaf8b7e2aba9a9d329253d4d4697c842d0bb93aae7558472a69315fc24d9348a337125c220919aa693192c9a3c7d50f4a158a9a2c22125ff143c31492fea6870b5431b875694fb16f42df8a7ca68318a457c533d8a2a171c2b14d2b8ab215541e28d2aa67715e42f253398b8a48dc2f0532f8b8a4bd2995cef905dd4ca69be85e4a64f4e3c2f251f9a3f2177a6eac32f1ba94c9624c849d1895398630d8e60a63f144430d82d50c664b94392871f0f3e1d5c22f8e22a61718f49854f399e7245aa765c62704420b54765864aa63308842e0931782060bbc27091a38c36468a98ac1cd06dd4c462c08f8ea61f1624985c32f0cad474625591d0a60f12645c852a98c524aa297ec5c50bc14bd615c85e2a5db162c2ee52e983e61412973c22125cb0b541744fbf87323efa869d0d30cc94b6e2c685dca5b3160c95585710bc632ec9b252d784364aaa96ac22105dd0e6e015801907354b4e06180b125994b4628a85c70b4d36de6db8664a59b0b448b652c5a2ea15da1cdc39b07261ac295fc103234f3ab48d352bd89322ce295cc5c716313e4e1a88f92a55f45ec32652ad8e560bfa955c51b0b061552954c57b0c913ff67fe8470a54f18743724db59b6a11ca951c9e913d6171c71952a187d601241f9529f885a17623f1c7e30ff14a762de87549f6712644cd48d7803e235a79cc2d51d953cde28885bd1f653cbe7978f390cda3cda94cc0b125f14a5e98682eb05aa2d7a94ac57f14c54a1e0b38988a5071efc3255281821e00b293fd1fb0c9949de31884e90d2949c61478418a4d300a497c4cdf8786337a36ac7390c4e1b52933c3431b0d2d3e30b8619169d499624d8c9291b7007c46d5263803e2302930c3510ff9496e1e18418a4b3009c014826b01864be28dfc0bf018246fa92ac1c106c1494e0b18708a49f009c905524983ca0e1a923c0f905d548ee1dc8d8ca47307341b6523785720dba915d3790c95488624c8c8e8da316f4368521b873e363290cc63306a219c290ac1d7018947de07c8163036547d60f385068deb145431486f4a3db477434d4e7d8c3a39f28f4c34f263a475e8eb869aa3ab4c348e6d1fb2639471621682b1237d470610b82090aa946fe135802b25f102e605c87f2989f126424e8c4e9a0b0b546828eeea3673bbc8d7d1df0ce1161e1dc8586a3570e7c8dc51a78c96406e3e787210eda406a8cdcea908d9465e765864c9f271c8c77747af8c4e3e4c3d7509f8eaa1e343e791c9213e19228c8c5850a364642878c58521e146566da8470a32318ec2b747bf8aea1f3a3d8c7bf0f61463e2748c909a37110468d51818b7a30ba8bfc019046945d62fa866aa2db10b42f046c38d86057a8acc70923ba33c28abce290c9545562c685548b5f14542e385aea28b0d3c5fa5141874e46d289fc5930bc944be25585029a37040c68d512d8772155a68dc62b1a35448e02a8418a2370eec20c51118e520baa887c4992079427684e916aa07b0b54081903d22d544363138631167d43fe3d487f50ce11ff63fe916aa1770f14856c22d0aad428e2c783b907dd422e0f98506a0db185c30d8b34a0bf06dc0625055878a1062826c755208f1f3c98e4dfd80b637f281dc34f25c50f960ad83e502ad40de2398ea905dd234600f88d0a06b12cc0ad5031841e0ab4135502d8666056a812c1b703ed407e2e38beca03b) (q (ReplayFast.packedGroup 6 0xd3c5ea4307a03e0d3ca59400d8c9a1f3c3b693ff147a1bdc00640f5a15601fc02780ed0a9a154413683b3226a12cc8f293eb069615e41cf8fb70c424574102831d11ae0c1c18882190c2600b421f8457233203d48af81a91562453463b93cf27dd45767db86211a1208e40dd915d1a8206ac5585135a412178286aca590dee2912855c04f01da12cc1d980970aa215341368fb700fe435485588d71c720864016810b0252457c194819f0c0603da855d3eb04da099c06180bf05620bc47db90ab09fa45343369126a1ab3edc03f86211a8217442e98ab1210606ac690801d22ba031285acfcb0bc10c7686a906b04de42d2076c0a1063a032c16882ab01da17727e8d13513a921ee1ee8ef681db3edc050804f063a032c20882d1054e002c1528205018602fc05d83b307820ae41cf807f0c4215e42a685510cd606940d58d2110f6141c28590e7092a13947e8802d07fa13640768ab51ff62a4a873ce3904323f44016487b882213f426b804f073e3edc03f948b005a0864170833302c2125457080ed8d6a4c7407687d910f619b4873431d863a179289ac57f13a1420e2dd85d304c50c76208831ca02313547fcc1a50cd51ad635a86ce9fd70ad410c4e3985c24042558d0910cd50c7618e85e08eff420c78d902b1fd600d43bf46b590f61ad454fca9f0b8e2a8243dcab115650c76050887b1ff244d42a8854d0af2013c03f86210b8a355c1d9831d212219ac0d28d210a0e10bc2ec80bf056a3f44016821905c238e27e8d49109fd38e64e089bf1dc6275218ec04f1f6e061471c80c3018210bc1b080070cd606940d58d2109ae526401384b327d61164a5b824f04260bc418e83151fa23e8ca4a8efb208a035c9a554b789660864170833302c1526643d804f1f6e01fc016948b896605848af83329c73013c43d8fb700fe176415a82b7000e19ac0d58d21061712cc0ac816106660c2c71c915f82520562076c0ed29322a9a7fcd13501423fe413350aba1063c6c00290aa8deb185c37a51358aa215342bc80a1009e01fc310865d1a8216ec2e885d304c600746ab80970cd603140d58d2104a217147db915d0a0e139489a515d89664faca4f9104a26b02e455a8aa315060b5ca4550b7a2be44d4336915ca0230b8c0164d4fa16e423c7e990111a9e43da8b9c35106a6280a420c01f108143ee15a824ca123482400350138c4e45ca7ead0132172424487d8d4f1fa952d633786750c5e2fe41a78c3c8d9f189c36754b39866171c61854b1869e19cc9a7833ea95f527c0b052b991d2431495c8353176d4ae65ba85c716e52ede5db85c717692c6e95c8b1aa95b4c7486287cd069e0d448b78b6326d22d8280fd01f17dd52ae5fd85c717f152a60ba81d7035d5276a4e8670a94f45a4016810f08fd52962bf89dca94706d40d981d72415528627280b8a93f0ccc0958158a93b48641a78b5c996b38cc65a41cb83ae072aa4dc0a1082940761a7901d067d4efe1a793be81db19340769216a93319343e7876d0dee2db47718baea92f12745de5495a1ea43541b49044a9270d3c19d4c7798da13a463b42e585ca0e5aa48c45709b12eae5d5835316d1523e1a8834f16c952360ba84d8a9170d3c19d934f0ce951ce39787f281db51cc3e7834f0eda2d5c37b8b5a81d703ac0768612a91312c432a52158c4e515a37ec6fd08fd078e0f19214a90f06ec1b051ed99e20d3c8f6548585ae0b545ae54838c425202a0ed41d243152061a38d9aa8ff13f426a547d869e38caa3dcc25183a13a488351cda39a33c204ac095036151e622b84d4a8ef0d3c4ec5475962613a458840b9817241baa39c351242d1196313861926f211948265455a8aa1052627cc4f188e126c639547197fa126c606546f874e4692a36c2e708e151ae11093c690f7007c43d546784a2519aa34c14307d9519e1fb85aca8cb14442d3546388d651862208a46a8bf0d441b5545d8886110460d545b8442271aa2cc7f3243143b61ee8cd49ee743b47b9827b2105474631e91d0a8af18c43198b92a8ab10ac35554539fd219c23f1c3510fc64862a28c4ab0a15513e27287e8a89b1dcc817544b83ce1b029bac44326e95126647849b2826316aa23ccb32443488463d474981b21d22a22c42127814f169e2854299cf14946735443876e104aa1ac5bd0c3208843c691c90f2e50d2a20ca3d09322922a1fc4e915994f761cf93dca87b0ec4241531f8be2130a2a4c5c10a911bbe3b486eea2af189c8ab50238b7a18646ae4e23a046388a2a4c61904421e343cb91c905de0ba407c85ef0a92120a763c5bd1d8d36de98f8db6a8770fdc209543985aa18cc3ce4ae78b8216f457354378af62972683c62d1a0d50d6711846705dd2b262e085bd15913b1e323917b1d8d50ce31d85890cad50c67548470a85f4f043c884eea85b08844f243058c62111c27483050ce550ae04e81b4a853164c9f0542789ca1a52a12c163035d508e1988e76a843143c9eb530f8c764c3a2a4c39f0a91507e7e2941da3be4b92a0dc113095211fa87fd0ff28312ac62e38ab0a83314442d45417844250568118ec69d2b1ed42888e949beb37d41755413876e4f7a7dfc42d1f7e4be27e4c2b51f9150468dc8055045d45ce8b9864aa81f0fdc1cf8412a7c312c49f0540d804e00ac22c47df82a61f7aa05c0b109f950263f8866ea113) (ReplayFast.packedGroup 6 0x104a391cb4715b22fa44f88cac89a34be42f080c305a1015e026822f040e4e1427a8fb70636055c190812d01824be48778b99291e4ea402b8c3e8007086c24a8003069619343ec875315024bdc1b54003892a01341178207270a086c7db831b02ae0c8409680c125f213d43bf947b09a2000a18dc31b0665039639182e8814b039405282f9892a4c8a052c0e5014203b49c7862105f2155c2ac86070a3e148428e866b034a06ac0d480a511b512f69a693d7097a0cf2500cad70b8e2b5246dc5070e93467c20942f981420134117802b05f11ac630e906c89a319b488540a58c1a061426a84e5013a142c2bc860f0c1a3edc03f808709a2236c01680f7028204a41ae9457014a0c7477a86a5207d13462bc86010c1e1dfc86280b9069617142f0856706ab0c8418dc14106510be607280a101da4e3c7db8621009a08bc0138521041646e42bc82f909a20134693850709ca199c1178027270a086c22c8355234216dc31285c511d20c6a268c66b024a334c822833286ab0134117821b010e199c69391a10a0e189427280a485f301342bc822f0436021c32f866b034a349c28384e505f2180c1aa42f98cbe0be48d0435589b2189420580a4863719bc3f883550e422f546788b34814b0c6c5db8b1d187e2ee461e8c191846187416b851501490c6e18d84b906aa403c33743558fe21fcc390877b06aa33c44f6435597be415c5fc431ba63a1ad486286cf0f9e1f341a785c50e1e1ddc2f082b9050e16fc5ee8bf720ae2f4a17cc4cb0825096e159824c8337067c0d1816081cb4fac65a8a010cbe0284076938f0c421ac410d804d045e4e1429091b9012e104c20180e50572176c168866b017e0aa40d2947f099612cc8938b1b229a12cc336819b066e40aa0cdc4b31f6e021c3368a9d22b63c6c8a183d1063503961fb8579009a08bc10381f9270a197c25a8fb71fa2404426884b304b603941a594b3242e289a072cfb7033643d486c8f01217a425419982f101c9066e7db82f906aa066a17cd1131ad23c5a0cdcfb7030a19ac0d58efb06660bc40cd8ef120063e6c6809038833701ec17c87491c36066c8144749866e1d2217ccf9705f23e0212dc4b304b617847fbc2b70bb123e698e93bd0f9a45bc951425b8af20d540c2905b0bc2171412d9131242e23e447d819a84b70d3c7fb8a9d02de1b5c9c98bf1263a1f3c3d690c104b62fb42df92d09fef401c1b48ff6a023197c8084fd187ee081c10d865f09ca132c8d084b30c8213f48f282f1017e071c85485d91fa22edc8588ab49fa312cc1a793ef203e1b3a358c0ed11ae2804358807f0c42155c3068521013a3f44201802d0c1a05dc26a860f09fa071c08580f69fa3197c7fc84d89abb2ed42bf8ba89637433433690c8953f3f445524a01996a1ac405080ed14012a0661a931d16364ffa500c09723d912e65008aca80074c749ff87cf0e4212e400185c716961666678901e89734ffc86286170b32357425c92a48b334c743ec875306d61f348b787cf0e424ffc2cc8a8104e64a8c8f48a1295032a7c6788a809ae718cc6b951ed88264be406192cca2e7032c85a515f839213ec0618360a26b3efc2094cb5814203b49c786210a3a155c8dc8d41012e101465a5117869e0db265ac579009a086c32e8fb700fe08bc9c2801d0b6e17142e985db0cd603140d281ab1a4e445c1a593ff196a1fc439089ed19e22fc288bc4b3293e4fac77d4d418a3a35042dd820921051ac605080ed0d61169e28a85bf0b4d42a684a8f0124963f6a78bcf17219243a407290a8a1cf16fc3d750b1987e4df461e505ba0b644cc1b490e8a11b189c98e9171293941c687a906ba22619b488b50458bfe1f7c0a09251241a0ca405f8e408e874b943a18d72a01f19cc1a794aa9f4705d426a4bb78c9a1b3c58dc7cf16361c846788bb69df73e8c8078efb208a525468050598fe21fcc3b687d11a1643527f1cfd11389280660c8bd5190e2cd44f8c25323d903b605080ed0b06025c82c85d725b11c06301857281eb18fc71c861281db03b413680f50bca4ca49bb431b8636342c630431b8f9e1f643878753050e16fc604935517890c2e1a78b54860f00cc03440f581da09b40278fb700fe18842a6855101ea032c168841107820ecc05d80bf01860a94153800b0cd606940d58d21060e141c873833302ae13fca488fe2860f013c7db807f061503d620880ed04da03d42f085c50aa215342bc804f00fe188455881a51a42141c28584e5085e12544748307040a176405d80bf056a0adc1d990e706660c6c18ed17314010c1e076826d0a161254283842f09ca42442e2839f00fe188418382b1003a009c01583c1012e031427984591c92189433787f10eda435207ac411078203d2114d1730e0103d607a833306ba15442bc80ed1f6e14b49f584b3063a41ac77d90f504a2394401a908d22e608a44f889ef23d228023bfd4ad25710c6e858906504de433a183c2692106350207ac3c10a9a013c03f862101ea018c1d98e39060e0c6c89a82b30c2649541b0824d0392009c26b8458860f001c02780ed04da03d41d9807f00c638e4671820505e215442a6839f0c4212cc9f5831d20e20c541898613087e0c1c5f8834f18690c1e2bc8fb722ba435c07c8159033e06a455883070efd457650c90ab869e281a838d0d920e209bc85e43119832)))) (q (q (ReplayFast.packedGroup 6 0x1ebe20a840508164a14313864b0f9e1db43d78b1b15aa178258dc5c50ba61b3c3f6921e95ab1054202840b250a14745fc8d010fda2ac627f8506953f1bdc5554a8584de0daa500c3b508a2120a47cc5cf0b6d235e137869a900317142728674801b0034001877f87821062391c5b70e03094434d46b58cba3b622d3c51d0b06173c2db8ce30ae1166658d90bc801b0034530439ba49e098a13ccfcb0bc506860428722801b169c00681a10f72000c13c841525564e3c1e2822f040e082c28d8a850cbe1c04703880084f309e47f187b91a161f3c39085a7001a068400184b30efe086c2cc839b162a33c46ae45999a161f348b787cf0e4216621cdc34f17da15fc5e042798f7200342d381a1000609e42728ab10d6909e650087b91a161f643a985a7001a0684001827909a612cc3068f71153e15545568a9d04360d3c88b803911f109e600685a70342000c5588a011c3a1ee446b8f6b0b4e0e6c695821b1a161f3c39081a104f2178c2e29217069e2a72500c5a7001a06840018a85082e0e7c5008d0b0f9e1db49fd86f71fc61c84259877f04362b5423585f108820ba459b4ad5a6c633c45f0477f8efe1552500c1a1001a169c5428003082e0e7c3dc8a01156312cc54fd0eb1ee209ec13890811562432a500cd0b0f9e1db45008bb915552a161cd938125f11dfe29082690efe42bc7a7827520c5169e0d085a709ca4bf436745a78006105400185a708311666809859925451dfe3bf826f04f63d323bfcf4704e241822d3ca9f0806160c1cd83f71c3a3dac65687b9001a235c2bc81a100060f142a68551005a2a142d38e3909661dfc56a866d1ee61cdc7f585d895ab41fc7b7827b21d11dfe97e90128b4f19343e787ad06ba1dfc1998c3f06a20d3c3368b630b4e2d82542c5790bc2171439b85d9242e0ad45428e3904312a161a8834f15092a7e0018a9f0829280632687cd22de1f3c3b68bb915362b54500947c97731bdc5614ad9869e0cf254fc00d03422b62468c6b5144a288c8738a16837f333400381bf197d00360d085e50006105420587b90af2068400185e10b8a10641cf800c8f5f234400f86f711a909e654a8cf114e502ee05480b505a102ae05580bb05a106863dc800303424e3c95583c5045e007454f41a1800610540d087b91a9e2edc2ee41a18f722e641cd93f91a9e4be404283f7176e068470d8bf90572000c3108579083241541cf84370a9a154432687d90ea60dbc0e6836b0f9e1db446b945f069e09e471c84fd1c3a12cc835802d04320c4c18a81590c2603e421f846f215509e63bf8333150a2d845aa8b630cda3d5c85c82790f5d06863dc800324c6068454fc41525564e3c1e2822f040e008c2c1820b0d720ecc28d8b990c424fe43808ced10030ccc25991048343000c20a87b91a161f3c3d688011a9e2edc9318e1b17322ee45fc800307ee02141cd8be9153e371406893f50cbe188420c90550cd615440d084fd1c3a13541fe802c953f357454f8a251446094c2d74dc589fa42dc0a99119223a19b487c4be98f72200432f8d4f176e17744008d4f0f72000c31085790b06176c20a841920aa0e6c1cf854d0aa210dc32687cf0eda02149318e1b17322ee45fc81851b8a0bc471c84b309fa3874016821920e20c54189861302b210fc45480f917d211bc8ae4e1d82ee51e270dc2a504cd37165d894b31dc62dba400c7b91732353c0018801082936f63359359036135a627e84d69733030c5cc4d4f8006105420c839f081632b415c8d0b0f9e1f643b6875306d60d3c50386f717c1340615282ab0b6d32d628e92ab0b9e0a242db4cad8f72287a653c253067530fe8678f5104f6419261ec0552371308e2c18f2698334c949fd4bf9817e49725f4d0491fb6211480b4bb9841a38725dbcfcb0aa52e6605882d095b345b4400c39b25f113ae92084eb04e233223dcc34500061884400866b0f720b2c93c92488f7307943dc4ab1841209a23dcc345036206d407687b88417183c10594109503070490548db84a6456235cc0270d7120061a280030c4219ac303855703ca1d6e40081b1036a020407680e92452014c0038723872600b218dc0d7023d08e616582a28007000c7db8621068a1d6a0dfc65d0472429a0d4c14d0a1503b601580270cbe482c92880c1014b4fe40034003814a044c00180a501da128c242405785d233c416a8b648007029407680030352015c308939c835318846de855680af02849c2804d00060294076938f0c4208bc013802b0a42081c8dc8057035206fc2db8722837f3edc0cf81a32416120c24281c1037e180c18d81568e47188407680a5009a08bc0d4938f000614848dc821b1f6e236c1a5915f156215e49c7862115021c8c9d48cd70cd52ac62bc931d0fb21d4c1a5915f1b8a044c3ef81af247251ea46dc8db009a08bc0d48207270a061427a8dc502261f7c26881af0276353a46dc04d045e06a401580570af2081c9c2931d0fb21d4c0c284f52776044c3ef81af039a04ec7ea8d4f0cda0db4a3d41a9889e4e7202bc5db156219ac8b693f880070294076938f0c42199c0d281ab03520d1c24184850c061834308844f08a2114c24a85572372013411793850af2081c00185b70b8a015c1a5921714c1015e27a831b220e0c8402b84d1a752329a02bc4f5211a51ea001c579226a000c02b820d09a2) (q (ReplayFast.packedGroup 6 0x267a080c62d1cbe4b9207ec88f03e6076c24a80f90c3e188c94780fd06662cac59f8467093a4a8c59040fd85e24a3c24a888f03ce076c07c861f0c462cac59f893f08ce127408080fd16424a8c0a78ceb1b063b3409052a382ba39641f38e6ea51f223c09c8e5a911f223c24a850b1671157602a855d079149ae9d78a5a911f31b4081926b241212744c186c1111d49ae07c849503b649ac3108de70a164ebc647526b892a142c310861f191e325485785c11bce2b32931c295046149762f782e8a4ab0e1c19952518c42011c11a8209046219a47db8cd9053d493e3118a3ca497162c6bd52498a1e18a432487d30f9e0b9c3cd8546a487490c2a04e8987aa0f6c74452399886040c4c352098c3e4822426c621109a2cea25cc5f9097148a6081898ca34b16f48d25209967e187c3118c750206268a8f6c9b5020631fa8efc49d18f5472e060919c96a3040c5a8484d82062672425cf1b0bb9076e2bc849518da212c4f0884d0206244452488df03b535ee2f28d7b0a154716081891498db188c51c48df83e2142a447c62313362ce40818c6c9023188c46f88110206223a8d7c4891d310d0616b8253068142c68588f190bbd457e27091da8997188c8c543998732132c97c515b81d600b28a1c0f9261a125493f4e1189b238442695135878211f278dc42f1e3544c6217842b0cf5446602c9118a23b199c14d81bea233016c76b470b86d21c2a889c6270b8251aa885c6231ffd43e606b9244a1eb02941c98006a1d7014c23e4ff1a05e11048e54f2d86a60b6c19d48f98a4623e2795cf2b1fe23cb238cc71905793e262e7867a9e5706447964bb58322061c7954b73976a0d4c5b94f85856209aa39ad167069a1cd27becfe91ef53de630d84e10ea93cfe2508654831306247914f1f9e7e3c7a0c4cf8903123df279fcf7903123e12796cf3f030e3cb27f8c18d1fe143a653389ed04422752873c04727a51c6e375871a862b093c12683150425047e06e811ea1b30d140d8417d896a05f25eccfc117b14356316862b16f1433e1fb84d2a19b0b6c19e50cb838605ea864c4a30a151b9e93d86e685cb00ac01482e4a183011c8dc8234a17f146c2c28554855b083c156824aa17b016c02e8302a1734a6c33f8449063542de20584d8a1630ad412750afa78e179c9e250ab820642a627091a6a013402403446918d2242fa683c61d1a0d429e220861d1a0e14cc79c509589ca3fea846c6290b8e19ba733ce670ce5420632f8d868d5f1abc2b1507fa2da17442da507183ba0d641c4506d8f4a1fd2835c5c50ec9418e26f87549fab14443cf87a91faa150a69ec3431a793a5630c8e948e8718cc3a14e838c663a0c8f55061836e05ea82dc1bb24d5085e1338263042e16d282cc51d0b6d40ae815874ea09305fc0198ecca08b017c1db83eca07f4ad49a6874f222d40e68ef930ca0574d3480f502982063bba80fc2d70679405e1de8d96a0231384239500fa43251cc8db500780c6018430786010649400e16b87569fd71c8416b92470ead3f8e16d834d05fd3f567b7821b04a20a6a7e8c2cb0bc93e9e16585de9f37017c8514f978c7e003430783289f173e9c2ab4f8183920d927b9c0a1082d3dc62de94649edf16f4a0c4f578b6247127a8c5bd1f150bee0e482fa969f18745a74f4b8c7a0cbc7a547d78c3a1f5a3e9c6190fa51a1602d86849e9f01e49474f4d87a200dc0344f458c323d126dac61b1b690b2616482c301893d1e081930c9e4f128c23f4f1b855638c278bc4a325d137d66fa91169c5338a43264f098b6e338c2bb41db8a06142c0ed919c9e0301fc04284169df7020404284d887bf0f7c7844ef5869a0daa778c5d70bc53ad628f83b52371381e26e9366980f301c2e38c089b8b49b40034d5d8c1e1804191456d8ada184a6a7c34503da06d2680c44308e133b62728504995b07241b0400d8c7e15ca001c0030efe003261fcbe9053d114e227845324152c0e290822b0aa9029e8e0826a801b00341a3800316064aac2c1822b014e0a7c2f18be98b9e175c1354be58966057a5dcc3471db12c6e0db920a9607000c20c800d00060d1c053829f16061544a4d85e3270216c439b40a780061064006800316060d1c31080a703ce1d6c33540a799b20d1c25993eb014d2c0e1a3862105462c0c16686b5078a01cc46880270cd6197c3ad8125028a528a581c2a10546155c16285210a3a09aa468c2a105460b1413547b98a2a3ad2391c34f235e33c217cc2531b45015e18b8612801b015c17c800c8b4f174c68085e08973174c2db446f84a60a02105c4e51b660db2055d471093212745ff405780061dfc9f5800d8f72000c310800d0e46169c9c792ab0b06146c1cf805504364a141e083b3082a17742f2932925a6171405587ed0d564fe428386b9045e082c27284cb099e081c2b98ced035a189407c86cf09725024390876d00ae11bc2208b3e8e4700343dc80030e46106420a839f07820fdc96986ab23ea139426788d113aa2c0c2df8a6c960729ac9b98a6c91a3189c32586cf0f9a1f642e2916f0ea617742f091fd0af20ae4468836f069e07340d680f9140e435c2f884411e262c0a56acbb70bc913ae66684eb17c91ebe16b8ad88e47000c3bf80030832003428e87b900060e7c20a840b0f5e27b45138a15069e29ac82c90d51c661dac2e292e10e45) (ReplayFast.packedGroup 6 0x4dc06a85f50bfa0b34162826d028a054c09c816b03be079c352905b06524fd420d93671b16035c71f87bb80f61a12352cd3f1a5e067c8308d30833f07f41788cf90d8a1b2c965923f0f921f720b5ce5b0c3e0b2c09c8153028a0ccc178843d051a04dc166826d0d4a356469f8d2f235e07f43dd8185033e34c467c816b0d960cdc91f87dd9a8e0c3467e8d3a8f773c1481281bb1a62048c6a387478d8a4b2c3e446a59cb6187c165813902a60ccc178843d051a04dc166826d269638fc6c581fd01ae047436292cb01423c1481281bb1b761f2473f46a18a1646bc091443d826e347c6f5826d1cf104de21e86a1026e10f468f826d1cf51a8621e826d1a1a39ec21e8d0d00ee0164136826b0bb637fc705842125821eea025c04b023110f614a8df8826f0f2c7a18418825f106c0e180ee8243014c08c40ef8c4219a41668833080201fc74840d58c42187c1658f15026e03bc07380e91cb60ccc0a682f101aa380c6b78d9919f21b343b487dd1bfd035631186210d4a005401483c901de187c1658e5b029a051428583cb06660bc4073813701aa04bc0d391af0d2e1a849488769024210f46c446a5826e0b2c30f8e5b06660bc407780e901ce04bc3528daf1b0233e48d4869d1d12069a352c2cb0c3e396c19982f101de05340a280e7026e0354310812f07aa069c34b86a125221da428591af024205946c7853d14b505962ed8d891ada3642097c2cb0c3e396c19982f101de053407480e7026e36ec7f98d8b0e8e069a077c1370c423c540978d37006603ba097c137006a03be07785fd0bf6049c07b82cb0c3e04dc03281b702ae0ccc17881c302ca0354311850709660f2c09780691c9e3622097c1370796367a077c165026e188478a812f027605040778dcf1b4e37cc6a281870d4904be3108f15026e006c0108833083600a400a812f1bfe34dc0198e310836188431183c91bee0f44047c08f1e9904be06a8137058a006c01088330836009c01a8e9326e24db4135812ea6db176c6c1936d0d2e37aa9b6c61f0c42165494885f90bea4db4178811ca6e304dc01a841b1c630f2c097416582ca04dc3108f1501aa0b2c70180351c620bc40948d8b023a46a434e80691fe704dc01480150c42188c1e583c91d160f447574e318c3e3fca0b2c137058a12543108f1500360084927850b0a0638c420d93671a6e355401a8164a6cf00cc0b28e92a6b335149a5d1af01f904de00a82cd19d601cc09b83e91cb6053c36092e99d2e493e52491af8c3e493c24c8a60826f0b34675801b004217e42fa82c50bba04dc2ea80c50ae6049c01385f50bfa33d49a593590646052497491aea6b3009c67a830d1cb54d2e09385f50bfa17ec0aa814b0646070407b4137858a009c12682cb19d617d42fe9325026e04a40aa8324826f0b2c1628027049a0b3467593250bba006c01085f50bfa35ec09b8329064a1c140a491af9b063a5c6a691af01f94c9630f92f78666396a09bc131027a04dc0778de71b4e373c6a281871229313624c8c4c9d1b187c1998ce09b3f188478a8d9f006a3a326cfcd9f00d14ba600d80210bfa17ec8ce81c7038603da746c0331a6d09ae1358e9299d3394472582a084d709ac1e783cd07a23ae467f81551cdd09ae1e5826b1f6e3a741ee8cea84d717741e586210cd2188c1628ce91e86105415085b107260f2400b826a99d33a341ee83d919d23a2c0aa8e589e8718843118055082a3c661c983c8953f3c6415688f891ab077c284478388861e0c26048d38b820e9c54f482b869e0d445ae44fb89f602cc06240f381e605ea185c35106150c9e4ed93711441007e00f85dd0ba24ca42f283270caa3d0c71886030a1613d427e81c3216d0c9e2578327237613d227bcb25261a2f02193c5dd0ba24ca42f2801f09ee0c9c0e180c50196234c415841491a70c9c0e184f70bba174446984fe864f177446a840b095e174499485e50cba0c9c6c344f78026009485684f707914b6606792d3809201ca8a3c3cf228d235625784f491a7179400f84f3233a032c460c40b08290c9e26c84fd0c06183405686570b760cc4193489d802e00ac1e4401f803e179446988530cba12bc15c861f0caa196c31e82bf113a3fec46048d390a6234c257865491a713943018d2d003e234c27488d4a59b08844f8515f888212642364fed8206457a6e8c3bd1ba23c3a7bec3c11e0135a67be8fc4816702dc0598085010235a279bc6191e6d15be302860f0add3e0e25683f29beb0b5c6fa4f778af20df2773cee71eed3cee79d8fed031a3e0a27bc0b701663a9c25084f68987111c2614f3d831a3cf2798c72125c9062679881889ddb181477652b98662195a952c085010616ea23dc47b07914a8e05b80b519ba1762947d3370bc91efe3df931c9f170f047c551119ea24de43d185eb222125964b284e11799498e01484552497136486584d2a4934e5c7a85209880613c4269517b8cbe2f9a856c083010a0812815c3c721593296290822b1aad26ce4d984df19493b361a79453222d3b0e16c80fb05d5159e72885670b6d31b6815911696431884931499f856e16da447d17b0a8d21362728d2c902b10142da48118206241a22ec79b04033b0c2f7854681fb03f452441db83f6080417440fd81fa125444781e71022076c9048c6d08ce117424e8103109a49244c188152496))) (q (ReplayFast.packedGroup 6 0x471c21e4063830616ea00ec2b70392354c00e8d550d76095200ec1c9085e13f415b81c91aa6356c1a281b5003a176c285814d071500760e4842f09fe018c00e834503920adc21784cf06ca0cac1c59007001a3fdc16590829ab70adc6564d5583920adc38280811aa743641b04d518a1e18d42f94d49889e102c7088482851f16f4a3742658a3a1a7420d8f870412013414782649a8f0ee42ac4d458af618a496e433da3fa1fc49a68781263e0cf269fc42b18fd34ee1958e769a6b16a474d833a9a630d0c8854d2fa77e2daa694c4f31f45340e015826304d20ac44104cfd8a561a7267dc027002a08ca67cc79b0e423e542a14cf38c3a4632376c5d30dd933a61e1848299cb173c9764ce1868e06ba66dc051008e0572667c29d1eae1052661c419082a31fe1c992f8987307c4273498589c226125d9c085085638b25b9c6030c220c8a5b0c3451a6921161658382861f018c18747dd82c60cdc26c83f724791f2627081031f9e11ca3ddc3b7090912061de84810c1a365a3b4c5c520b11d1e2e28fa68de70c0424491ea881f3cb495a8257081e05b2366c2531e591b162e291f88d4b161c00146a38b02152a350c1c909f91a7620585ba84cb028c05791bb04c91a66016916928791a069fe8c7e8cfb183c30083208adb461c168448da66e461c99f443d868a0e1a125c0af04950c3e103830e8427084c126441b8a3a155a1d6c4b509fd0e662b5856c81e3108495b405785c603c402b424385ee38d4121438d80b248c219ac1c5025906e606881b88627017c06780c4861f0e5c706426b88560e62112c07b2141067e6a4901e82ff11fc3f38d5282cb3cac7904137a28a30e2097cc13069e2f3a091c12316e20d4c5d9412386a20d3c5af411d96e60d441a78b6081df2dbc1a98bb0809704740258cea81ab16542ee404b8096396c0a78155044a377a025c2cb0c3e012c17892f68097073408e82cb04da048c031813702ca3a346798ccb0096055c663830d0d46035c0bf8ce519861b1414682952596336c66a81fd0f761f2420d841f199e03bc0e18cfa809717d42fe8137059604740b28e8d025e05341918ccb02460354334804b19d2091c0cf80510d19067e09182cb023a0594746866919d2091c0978063039a0a845f485dd0b16067c0e480ef226240c2025c6230096068c0c28845199d05960b2812e841f012420c419f8c3e188c28384b282cb055472d4137825e047409f81a6825f0734285812f026e059409893591cd105960e6812f026e048c06a862302b6011408c80a102ca19a41668ce905421ef41078be90bb904de0e6819f02bd04be0e6811d025e089467b412f829204bc6ac81cd044904be0a4861f0596048c199830d0626018c0e6826d044a362c09b8e7f01ae05fc14682951f6e1b143668e3f1c060f2c965876903fa1f246dd8eaf0f8e1eec0978eb6844b142c92741658c421512091c11d024605940cf81a7828233820cfc11d039a33dc2858ce102664d2c6634165824604c409e8d45039a048c09f850b027a4d2c734412382ca048c136819f1a3e360c3518d4c833f052472d4165823a33aa09bcd291b161a8c6ac4123824617f42fc8295051a086408e80d5059604dc675807f00be010c7db8155005a0eb41f541378bea17f419293248247396c0e68123051a176c08e8165086e04da0b2c1cd1996336c679816500f610840a68dfd19fa33da09bc1cd0c4217e42fa861f0aee1654360813702ca05ae1f492e882cb332c66d8cf3198e01ec21080d70d0904de0a4814d07d9048e2ed811d1a063edc1f486c1249e3aea08ec0d50c3e0b2c09b843d051a396c19982f1023a0c3418781650bb6001402c8e0f02463884715807b235251120b2ce5b0596187c199811d061e0c34178843d026e035413581a70d2e4a4400281238c4635c40bf8cf91a7636740d1804a823b396c0b281411b0604dc0b581fd00f617f42fa82cb0c3e396c199816502820ca4031814d05e210f401a861504da0e346a3819f1a6219f41358d5f034e1a5c34c928d0d024a44379841b26ba04740918225044e03bc19a80e1261a14cc0e1871f1ab612343ab467d80f601642ed8d551ac610849bf92b725964bac12b8f4d0b46352c2088d50871b04dc0b581fd00f617f42fa82cb0c3e396c199816502820ca403182f1087a01fc01a805901aa188406b817f0d8a46a433e869d071a01a41e5826b0b2a091c016804f1d263d34742416b887a0a3471b416582d60b2c30f8e5b06660bc421e828d026e019406a86230d4a1f740ac804b030a068c0b28da11aea21146e44165887a019430f82cb1cb605ac09b83330d4a1f740ac862301aa012c0d182f104da07f40b28dd31ad61a846ca4165887a019430f82cb1cb605ac09b83330d4a1f740ac862301aa012c0d1818505e205946be88451b55059609b81fd087a019430f82cb1cb605ac0ac862301aa012c0d1833305e209b40b28d8b1b761a863a38cf882cb04dc0fe843d00ca05ac0ac862301aa012c0d1803504da1a846b387c90e0e1c34975876900d2059413546a1887a019430f82cb1cb605ac0ac862301aa012c0c2833305e20744374929b0d4133f628591ae8fbb0bc40998313000a34ea352c16b0596187c72d833305e204dc03280f902b20c4c352850b26951a960028e2482d70b2c30f8e5b06660bc421e828d00fe) (q (ReplayFast.packedGroup 6 0x379c0d980812936101420188d1004e2c6a008c01110a607cc360884090b30b5c6a24839868a4b22348c4e522c90d360f986c0839f49f40e7405f869a2a148b3401190a60044348832f10d6017c4308f8310b215ec41c92a90fb21d4c3ea87a50a1e18a442086c1039a0dbc15c85e10b8a158a7cdc34705353e0e7cd884080bf210402f858b1f06214a348c69110813f768608fdc9fb70b5495846918022017c19984b1204d14c624c869109c23f6a030c5311cc10046429805f00c22104256815f03ce00448228840a7a713848af53cf8c761962849c44121254eee78e860d1a593f6e24c902e9f9343047ed409583d20252302ca3714ce15f4535456f8c1e181430586110ae63f242b751a38af23f421bec37d1e192fa65f485949f5b0f047d65195a3460bac2f89194a6cf16342548db88903129c240526b8a42081c2aa505f85ae1c8467893d7043614342aa4acd959a12645614dc19ea237047b84ee7a4d6279261fcc3f1dcd3cee4d28f2989d2266a040c08120bd30fe79d8191030e3ca2356d367168115164b781671801092e02382070a8a01cc0578e410496336411a822f1f6e30fa21cc6ad087130fe9968c3e8497011c2a28073015e3904103824b2776011c2a28073015e390410393d8935b26b427489a2a743059c18246ad8d5a0232894d169090543068948489224d15162a293a1040e430410386fa8a8b163c2a253c7888e303a9e2c65f0c264ef622b93bc99c3079c67053bd88aa00b2860c047046a146c860524d8c1a493237dc6fb21f6178a9ddc207197608d29d5c3931e654e861038047077208d29cbc047046915160238544a703142c0de8502a33311e48cc537da8d2142a762cec50242155a9b9c04d04694dc60ff82568a5714ac13085b687b34e541ec8e20a6db115c07b4fa981063ea29b3c4e9167145c68b5917124314d7648e857b12314d6624e8aba8497092c039515b80be01148ad499f855e267a9a4c42f0bc14cfe2f2841501962b9a7ebc4891fad32e60e1842b241a00a49fc4ae7882a1fec2094ae395ce2b8c2df8cb8a66719a4333871d052610642a885e4a65b4aac2c182930bc94c962568d7aa63f086c678467b881619ea97bc34712394bc689a860d1aad31b60b18c6ca5d3129c3dd4d7f9afe0db296ec251067d4b2e589893b02ce2bf28d2c61923494b0614882990aae10442dd52b18c5a431a94dc98709be314a84fc617213d4a5666785e0a52352944f44c7f869e02f2365c42d18fd0c6e1a682db0c5a1cb43a7830106d61b2c18d528d8a06142c272928c99db1d3c3f8836d19da3b6a365d2b10d954a360e68d68a50301fc14e415da6360d8205ec0bd06d904661268e51054e0a7200dc02900320462008c0110036017c0ae5263a742288292ec627218d0cf60b384df06793b765b982b31db92526574894902062d5a6b2d25d1ac9057608c815ca4bb0d3c92e508783fa07ec843525d86a6252a676c1cd19d93f3e7e78eb095d72bf495a8aeaa49b03dc673523f9db64d3c3d75231a5c217ac56c51fda3fa404a902c34d219947f68f3834f12c947e68b78e32a3df183c6c451e7982213844bb51b38b36095a8d4c3a70f91464660a85c7182d1b5636a87aea303283c2de8a129bd737ac685517ba30230ca8a2d14513d535561a682db1aaa3f128a2c96b02062f4a898cbcf2052259a88dc737053916ce2d98612a07340e476d503b843640ea4bfc7c912fd442e0c39116a1ff0d3c8ab50a58206429219dd0cd0676047c92692c6a14b0d4c8d950a186a647aa83ec44709d2123a838c10d022a00b23c1c4dd0f054186203926288df16fc237419989c20662275d27909d5417632e8dbe8ebf0b2c3af505b806201a246fc4ad11bd41361959070a06719748bd44658b7a1192818d06f29691f8630d87e08f17186c3c550118b7a43fa803c5bd28293fce31593488fa718a43e94fe989464cd23adc6670eb51bf608986fc9f4316fca0b4f9d8c3a50e27cac5c11f4108e61a182389f0b0b849d54f4d8b024a527a1c09322353d0602891ee9e6b07741c44f33899e467a76ec6031db90f568528f3307aa0f347834f33a26e0f6c7814f2ba0ba440a790c117021e339a768cf9d0c061bfa2c8c591077246e430094889d230f0475a91b90c1a14842418cdf25013a362c690329d13093472585210aa908261048f849d0b0b2c9c582389cf718ec8c8876120fa0ad47a04e77894e3732727c345221534ee1a28d3a9c6b091c10c4e318c620d3c9aa8fe90ce538b61d7847c9c5703e4a124e218c2e4132706c63b240937f61a690cd030e1ff26fbc1cd057248aa6f5d333222d374e24a86ce9b9f143c2be8562908b0d0c4224dc98b0a40ca6d7c103202136ae1e4804f0829369e3f7839f25521f3c7f587cc882f101c1d984169b4316f42e08ab29b3f186430d8c449b3b3e1414e4d998a3a000c6cbc3b91b2d212e42585e49b2b01ec978447b80a611ea6c8c6b91d89362e16b82ec9b130c8c19282b3042536060b390cc9a1f186c6874d7fa3ce0bfa6bec62d1aeb185c9964d7185b64f5a6b7d41b09523cd26b6c76d0c3a51b49eb4d678c3a1ed4332879f0e52359a6b5c5c104421e6c3908d67a4ba150a6b1c50d0bce3ccc2db4d5b8d3a183485b4d559d061fc43fc8721269a1d4c98691171afe2b626a9ced11a1506b622981ac8d77) (ReplayFast.packedGroup 6 0x342c3e7898912be0d4c80985c50eca4d3449392b51e5a094c7a2816304a2262c6ad8984823f0d0c6cd40dd8636392406e811f031607fc5e084950c5a261c24484e5067a19cc62987f11b5a1c8427bc0f909ed122616d862d09124ad439c873f0e5e1fe43798c4a8913058c0b38e1918a507fe6858bc10f9e1f349a69465219a261c0b38c528317047c3168e4903fe12543f4818b12de140c272833d0ce630043f888610e4203e47778b0c83170b6c24a862d0a8a12243c781cd0a0a139486286730af61fc43f9934d0e5e3cb486682ff0316166c7a285bd259d122616d84950c5a12240e6850509ca4314339857b0fe21fcc9a6872f03a23cb417f8b790dd112266b48e730912260a2a2c6d5207e51a462a41ff9a16455c3e787cd09ca4d340ff9465219a2c6c2a241ff975249842518db2823f39245aa8b67023e458408f849503fe1b5488b41ff8e9a45bc0ff8eda823f455c6f584e5039a2dec251850481bb0c6c06e811f27d6125472487e913022d8405584950daa1e3a5ffc42724651e3e16d862d06da02f46b48ecd1ce640fc6bf874f0af6109c2448167269a13bc796878f16f34bbc9634b61989a31124c0c495130226244b784990daa0b6c316836d017a39cc6bf874f0af64d3419d47e9a51a2ea236ac1cd0a15166e30b8e210eaa46342bc87f1057209ce984921883ff1394281411f81ba35145bb40dd863639245b0862d0b36192c3e787cd269a1db439591572026109c5e082db256a3cb474090bd05fe01e406e81ff04e6047c93086d5030e062c709915f1885047e316864b0f9e185c8f38bfd0dca3d1403091b32626047a2cdcb610c5a3924685915720261f3c3e684e5084e4d3439587e905b64ad479690bd05fe07fc139859b24c21b540c58e450dca3d149c991b28b37185c4b78bfd09c201845ff42739a161f643a991572026109c3e78c45131230147bc836b0b3609cc6ca47e997521fa49304b619c922d545b391571bd613940e6850716f52c8e0f6883916c2378c0e48506957b18249004ab986a6342c3e7934d1646354c765869b04362af455c431b863628ba299c5bd1fa90c6e18d81ed13e628147c18532957b09443af453383da51b218dce4916f20c6c55e8ce118060b6c316861718b6355424a81130fce36b421f8b251e2214cc8624f1198a613a46254d55830a1b52670d3c506352c6e6f7944f1bd52af618d93c517810c6e5178b1b1c922de418d8abd03ce02aca364abd85b6061455e8b1f03ce1b5424a850509ca3a0c6b49039283e088c87c4abd85b618b40c281e70daa125424c850509ca43143398e830af61fc43f9934d0e5e0cec7f146d585b645ac6f791711bd63a043e78427269a3d3c56c431b988a301459381e706361b5424a850509ca40e491f941f1ff603e40b1827d19c22af236ac62d22d61b5479c8f110f9e1f640b180f9269a1d4c670805f15790c6e18d946d092a126428284e51aa951b690f8dee86370b6c30b84dd24ee199476f875523b61d4c39f805f06352c6e7248b7917762f045d48b1b24c2513c8ab546b814206c25bccb7b16aa4f145b38b7b03ce2ddc5bc8499243e43faa32c35322de4b848f584e528ca4332a34cd69207e1394a32c1631c314b8e1a98167250e14ec97145339cce14cca0f528782ce137c9435457855a15c2a29c1ed0879367e1a982db0c66318c6248d9f088613748c18755241e14443f892e118d23cb41288d62a88b040c86350a786a60b6c313864b1d021f3c3e6934d0e56429c19d9400844b0d4c16d862722e245ac3e787cd1bde4d3439584271e5a089417f5287a41e4b8495a4c55a50e31524c2c9851302138426f8c409c930c2c5b3830b06a62ea2134ce4904d150e616785e0a84b0d0c900541b869219aa6d3c50f0c52185c6d3541984a61b425dfc95f09be2efa8c9c0af2325505e16b8fa0a7fb4ff44ee5415978e4fa49715411a5ca3bbc10d931581f24c52a04c39f248e341a9fec22113891a6666f8698a7eb2d5454b8ecb15fd4c566f393151fb14fa69f48b28a6bf0d1c9af53ef8c1a15da9f4c221157d4f660e093e8a78b128c99152398c5635d2894cb2518a648e47584011802244a27d4c0111f514ef600893c4a64b00449de524d802249327a0c0111e8141c60089070a39700449924f2180223c82425c01110953a460088e9080c700440314bb380222eca7dac0111f69339e0088ce68d77004435d46ed80221bb234cc0110d3103d600880f49983004466044fb802213ea8e3c011239535ee0088d7a859300441644f1b80223c6a0f1c01103c5068600881a0a33b0044a534e39802238e2695c0111a55100600884009067004441947ed80221fb2382c0110e0945a600891c68f1300448ce40c580220312016c011005914d600891688a5f13844c3425984b2135a030c62b08820b6c29a80610a5e14e43c545358c5611043c486470f9e1db46b88535205d4b261b5825105723dfa958c3451b0d4aa62579322a4534fac24a9334a2cb0fdc7c450459f121652813d02701453486281850b28aa03246908ae7204f00648cf4f098a463c224c2c4dd13093e0e24a850a9a8b12645bc4bbd8af628ca58dc49917792a166d591ba830700440c1486ba4523122430c4951b5a02aa3b4c2510ed1214e2058d2d09ae462422b817a90830ec423e4081802202847ec82c5059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a1426b800c8a4b4a1426bc5790bba17942ea916888f315e42ee85d50bca0b3c26b83591fa24a1423c84191a661d9c90144798c4618fc0298479076243d471c82bf07320c82275c44f1c21135e942857922d23bc406243f1a04e4cfa1dfc5bd13a50ebe9cf89e2863302b4a0542d386863a12049c49b149501be311865f089e184a006c3f105a6024c25392850af200341238319061a0efc1f581bb075e41c40ad400d85a6024c1f892ed0bae175425392850af201bc1f9800d1dda339c0388129021a25bc06243f5801613aa1f8c2d30126129c942857906be17541df812b25420fac7cb83af21ea091c2b5812e877f0b4c049835f0baa175c25392850af2031403883b707e901be253806f077e0fc2218d2850af220cc2f244078c464a142bc83eb25420ebc07a424991ba00b2097c6230a6a03d2049c4310492024c27282d3250a0d7c2e285d5025e101c247c4ad270110c604982d3250a15e42b884310392123c2eb812e891f024c21881c90af20b4c2b892850bc60aa409744318af20b4c2b88093250a17742eb812f038e3e5a203d4410d9d04be27e88df0189024e1698abb11aa135c04985230b9e3c72049c4d705a614943ca824704922aec3139285080e024c5b382b90c961f643a987cd0eee1f3c3908ba90862276c50d8b5512be1b945bf8cf122ae123c29d812e975310c48f34b678af2178c2e28b55a3fa2d9a218d35512bd024e5aa8092880f100c21840939c3a03140498f43080e00b25bfc64b0fb21d4c33686e506d645ea5aac12b16a92bfe2ea835e89af0b4c55d852506be171426b8aff0d9d2de62e785dc8863175421845258af214925b3d01312be4e541a7917a96ab05d40e54aff89d2294a247c441091d2aee2bc94410a4b4d6c292479585a615e42b8852528821e5446ac34b0af2348c80947958c7e15e43ca8eed105320a4190479585a618fc2bc8eed06aa0fca374cc7720dd14969428579095a30e42ee88d50dd1135e50d9013069e2822169c4d715760d7c2e285d516aa184417182e105a6139427a84fd0d9e070c24a88dd08fa068426c42d396aa0b8417182d30c220d7c31385c51576135c9318525092a1b3c8098aff069e22d43ca8f1301f2120c1e181a096ab0d7c2e28abb09ae188c31f8525092a1b3c8098aff0696197c227839906a9149626b92850af21494006824716532c9c23f847d076241c2593c451164e14d2292d2850a492c9e83883c3090914962938524963713f40e184d896131834790847e8a4b1834292907108fd2aee26b898d8946218226bca9706be171455d898c8127135c0ba809301892bfe7888abf8b02296a049c41509a6024c9924abb86be171454b86cf09ca189c93185790bca37dc2834ab985364dcc14f4a9791b228ac24c8a2894fb1604507498da4c6404c4c4c34f1419260e26e8be09303012c5fc496f838249324afc96523024e52493ca7d13d52376875847e91b31604435c49d147d218694285791af51fa67a084828f2b2bfc2c08b088f1f04ec28346e98bae03122b8c5d50ae11a6608986988dab16049c3459b89c2250a2a2c4e91db514be26f93a089ef138468d44b989c213744d34489893e373219cc17726d90c6e1ac80c4847748649bd945e83533f64a4d8d8d00aa3c6206ec06116fe03740d48c61178e318c7f4898d05b6186462484e1165221ac11d8abf27d2170419c423b863631641a1865f0cd617e42fa85fb16520b6c30c83530c6640a438f872922de1cac97082ff256a08ec0b184d518a213942208d510cee319c2e2857686370b6c30c863302ce110c95a87390e7a1e743c2850f0a220c6c36441a980c206a4630431b98ce459463441a981ba018463181a9278a0c6a0d4cbc716462ca40f6834516fe0d4c244941502c606a40d744898cbe2f1c59481ed16fe0b6c69e918b0bf634a41b282b7055e3e9c3af84b90af2086c8038c68863701846248bc701ba2ca40f68c5906363e0c7e7431b80c2318c5e380dd165207b41a28b7f06a603e40d78163282a34f454086c71e2a1d7a06ec06101ba31820c5c65d099503760308c0b16fe037424a928c81bb01846058b7f165203745e382db0316128c946418b931a318c624886b1fda1f247e785bd073e31648dd8c6881bb01846318b7f178e0d4c1ae80dd278a062a06ec5bd0b8231a455f80dd0cba07fe72a918a831701845948c0b178e0d745bf835318c6236446e8d9f18b2197c06e8e5521e6462c9f486d3283903765948c0b16fe079c8fa850b09ca0534a0f8de727d1018618d80dd13e601840c5849503fe12245e08c5b0a5e51946d6871f09ed14be516861702ce4a1c2de85c110d2509455d4489863603744f9806103164a145028353092a3c5c272850b218a15e442541ff863624320c5cd0b0f9e1f349a6818b03fe0d4c866946502ce2ae462a41ff978607fc69893f483ff342c3e78623177e3d1454b83431b36408c5e2418b92be37bc2728f17130d018606e922913e6037418d818b00c207fa19ec52f1885018668587cf269a3cb412892b502ce058c16d87cd0e5618b41a982ff047637bc809842709ca45bc30b833d00c2135421f86030c1a35c48bb850f0a22358c63240618c5a185c4c28c410dca3d1403085bd26e213bc3ca870c867b1c846229029164d07fe18d80dd13e6062c68587cf0e422eec8148afe8317) (ReplayFast.packedGroup 6 0x3414091a3040e2ddc6238ab70c8a2ddc9728b1e8c8b1c7c97086cd1775081e14088d90c86000c00685790bba171410384950c8a21844c38b2516f642945e04281a3460a02279c49b14710a0627988d9255600342bc821b13ea290c4e38a070c4e0d4c36685bf04a61cec39f87130ff20a04997867089e7468c279452589c2254a279c49d040f003446c864300064e3c1cf92ab04362a5c02a86210af208bc5f28207267e17742f285250822175435586b709e619f25f2cf3913c92a5e4ff89bf120e16fc2708db50206275a46cca9711b230048d1855b17ca2f82030c64300c1300e00689f297cb2f949314c01801a190c2c0806097cb342c3e6916f1f8a45c421383510e561f3c39089e710b64b9435f940097c300344fd48d9801a190c03088d9178f003432180610b0207745e389e714ca273c1a9825323ae342a5e3c00d13e616044fd4bc3828e05341c24bbf878215625dec62b0c522cf25b3cac309ba2b425aac3b323712aee04c841480a3013402881b483c7078c0da459b8b362cba07bc3b501ed1e3e1e091b88a3714348d543c7a64a134a1b8d2d109ca433a13cc3710cd503de28d83c7025d0036006857907be00342bc80f70bba4ca42f2827905a2161c7e582ab8a3a365a13cc579001a09e407bc0f7001a4a142bc82ab1d6a096c3c78b03132314d48388f268fd310bc3f5478f81ee15e42ee85c5265217941558fe923a6141c28584e51ba519f608385068a9f13cc283425b802a0f1c12d85791d6a188494291b90c1a181c30087e8855700342bc83df055511ce0ef815687bf18842ee85e507be116421693270f820a4c6cd44598596105484886a887bf179416585dd0c424e3c95585d5265a0ecc3358abb01490aae00680f70c86000c1ef85790bba21842f28a7d267e171424a82ab0f8217442058e8919b211cc2a78d9108b1153e09584ff0f1d11ce71e921f0d9d116618f806d02ad0f7e9559213271e4aac02a851b0c7e188494285790ae638e412385dd0bca4cfc9de85cf0baa4cdc355424b86560d64095831e81ef03dc125800c86f3307424c8c10867b3ecc4c842799b2e1804303860d1a8e18847e890e72145092e2bc83b907d6365c2bc858704f2092c0aa90a284f304fc851424b8c1e092a12dd2850af215642aa83c71981092e300825a836f15641d98d2a81ef15e413c83df0c860034001824b176e0de41e2867d04f2153c9f58d0b0f9e1db41d9839f09661884942857919a603dc0948317005a46848e0822b087e116434e8b55067a11ac5b38c4681ef190c006800304962edc1bc83c50cfa09e4239832b250a0ecc71c93eb096615e40ac91931c8203dc3018329069606ec8098f05261103de33e832b0c860034001824b176e0de41e28473096605648c993eb1a161f348b79285076638e42bc8bbf160600b407b8bbd036e35dc9174bbf9c7a179213cc67d06564a14006837907660f1471c8643176e12cc12580030af2155469587c10c1a04a423980f7177a056403980cf04f12ef62bc81b7204a3c1413c44738c864fac68587cf0eda0e7c259857901f205243d8833d08e628a25b3d3950b7e2ada33ed285001a0de41d983c51c72092c3218bb7000615e433e83df0c8612cc2bc87b1145628a448684f713b919f631092850af21554695860d0c0e18040948d8887bf33642f2425b864a096c1914379849600342bc91b90c02183c303860d0ab2086c15d8643176e4fac2598627000618849428379198204a46c4867d07be01cc063841887bf362419583df177919f607c814907be4a0c5924379849600342bc91b90c02183c303860d057615643218bb727d612cc001862100a2011c11683df06f219f468587cf0eda2ef40958b6709ea4fb427e4b678c864fac5b385f709a92ef668587d90ea605640e69193062a0ca41a5836d180e404a33ec04700a215e466d81610256464c0fb91d304f10de62bc8559008e01448dc8521065605845de867d06f217925ded0fb1c96177a5dbd2850af22ea675a83c11f5a46e45bfc52120e12d9e8948c4296ab15fc52e425ba4d6096a57fc0b1018207da125c00d271e4aac02a83b3250a18fc2bc851b0ae6091c71c864307824fac259824b0c424ef465d85c50f623c443674abba7f205742f28415052a2fe24b7c5dd12de4cfa46bcd0b0fb21d4c3e7934d069e354c46b935494fb17749a9933e92df17147d2495f8b8216f457248d586322b9a3cac49510c115ae94285790bba1794376804b176d003600682170ad615c625688608ad7003426bd43714b5101e1a2936e87e32dcc10943e583b20e1210bcf4d177a3d345184211842e16e20eeca7d14090036006857903ba0d642b541dd8af200345bc8fd1250a179469d82cf03ba07cc2ee8507085e1e2427983f11985077631f800d065615e420385e5059e0b1c69d8643250a0f9457f80c503ba04ac1c28d5d06460c7c33386690422135c00d915b17c9135e095864320690f96006840715fe0cac94285790bca45a40ee812b0c7e0c8c17082e3070a19a43338d5d1a760f9400d812122b60fba1f2c579001a2bfc19592850bca45a40ee812b1fa234ec1f2939b02ad11e68e28a3c880f003419584d7015a0d640ee812b070a2dcc6ae86670ae20454203807308f1101e25384068ae3055c0ad8483094e4b4a2b5d35b250a15e48b485e489af)) (q (ReplayFast.packedGroup 6 0x30bc30b929c98b3024c253873307d610fc2c58afd0dea30c2554c5bd1ae908961128c1d1551146e3b68441205e146c9eb4c55873e0bd49c78b18983b512c2c34aa9983a024c11281e71552512c316845b0156191c3e7879b1bce3162554c0f91551314e7c78b0c955318b404986170c921f3c3908c531dde2aa458b84410a222bf49eb4c538c5a1c843d68eef162e2c4424c8c52983b024c112944b183a4f140554c1d8c5a307462a86470f9e1e6c62c4c5583ce379a60ec62d01f2044c8598b0e844b089462a85878c86000a112cc55012618b411283790c8e1f346088c1d0882161c618851518162c5262ac225012618b41bc86470f9e185c6088c1d185e11042888d7117610896112941322c5089662a81131f16086c1124c55812618b432387cf0f5a1c843cd8c2f22f614447a89085073e086c6018c549a8b086c9784be59336137c6444aa996222aa45f28c1e9a573bbc58b4d1b8b1e3742670c6490f9e1eb42de851126f231448be4cdb8456155a57ec2d515f931ae32487cf0c2e14449bc93d7073e31aa02fd2e513a6017c5094cc393f626fc88989d6997727d47bc890698fb48ec0014c7798a23d42635c43f1e1d319e10d8f8a98cb1c849728c4d1ddd318e2c78d46821f045c0878cc098c318b432385bd0f9a0b549e68bb714313166510832721092bf616d8afc98ab2c549738aac98a716f462942f5888218b417a4c539d8e14449248c5184360e7c60142f58a2a1bd42b282f51cb9313610d80f91f15312e25191ce8c0b18748014081868e020204ac3430129085e10b8604989318c483e4ba5872a46625aac0b11749147e28f8b54988f1144a1e4043a57600547e086670cbe010c02294a2988b18747f546f38c621bca621c0e1217131062de8db69873161473d4c37854e3a22229c6191aa105fe229817e981718749a14bc7978e2b82603cf7d1d212e9605b91c69523024c5d291131521300e9af94671ee530061d185130a812f9616a8fa097c319343e787210f361444a048f50978f4d6456147ed8fda06ba5e0d2851af52ede30b851126f2117c3ab4b83931e137c635494d929a138426e8950929b2e0c26f894c976b25e426f8c26970b248c26f8a9a952f2e1c7bc8954932330347bc89728ad725ac2708bd28a4b4f1c60644318c2e1e346ba87970bce18ac31685411721057e0e48de281cf057c0738334840f31f427089b082e7040c8af4161a60e2e1a073c16101ce057a049c173012615e425383ea83ff129c23f84a71c5a41c20e5c1cd1bd505ce2188207001a15e47e8835d1322190c1998e5703fd049e0b981270395116667892e516bd10c61038459015a02c42184459952e030410385791fa214942b5933b0bba10b422c4b1f809619aa54bd3b10a4b024c2c380930ae22c7ca2085791322404c2e292f51322510400686270c961f643a9852506d645ec54b4b1fa346081a2b7c5fd0add07be0f782cf00e2034a575c6f728c5259678f8bb51e7a3fba292c52523ce3bd44b24abf8c5a4d024c6d18f1945081e103898d012615e46a390552806365a103c98d0126512c10384d6931b15e41038a7c8f2b4b2c57546c5876e4f2c20c46a18af6288a112cf391629081e11282072826024a103c0930b0e081a12dc621230d081e11280932896510404982252896081c4c885792026342c3e787d9269a1d4c362800d140627345b786cd1865081e9428225040e024c2bc92ed0bca46242e285d522d207641a2825b0cbe3e8c0ba866b0d420e143ef86e984623b9c701425b8c4e192c3e6916f0dd2404c4c1835304b5081e1038093289608920f4c0af015a02c40f483650d75081e049858725da1714a208207131a387a103c00d040e1e545578e95173514962928b84956f07842a74aaf955e2a3c2de8a90955f16fc2e08ba4952f51049ca49879b422abc61b4795930e081c129879493230034114493192624ed24c6d01306a646024c3c00d13dd1ade2538dca89132b2456285bf19050896049858701261adc112890309c2271c4e6849f10c108960498225130e245c27084df147e296c2448a54930f024c4c384951d96241427089df093e27924c3c57910c20fac189c31314790896049800d0af2241c270822513f2127c1f546b78d6e261c1df89ce930f16fc2e08a648d6f1adc3ca862d012615e4372849510c20faca204795801a26fa35bc0930af24e5424a886107d61adc4f293ad05aa476c48b8103147d1ade10386b704490fae1db83ea8d6f00344eb943513f5096e00689f8844b00344fa4207801a27fa049c093176e096a049c6b70126089410393fa844b024c9484207930e1e5411282071805261e1128a2e8dab13840818eaa844b089435bc6430006096e0498216844b024c948809327f6024c006857f093a27f4316864b0f9e1c848148918840f40f448641dd89d636b2049c093131a081a049ca2f040e4a142bc86b70daa024c5818eb504b62642049c6b70ab6468c2c08be103ba498c04982248dab15e436a8abe91b33ddc78183cf1e0d21ee43d91028d6f15e435b86d59da6081a35bcbc7092a218436a46ab8c4e19c2279c4f31451191638f872b236d081e46c857907be081a189c4e112290a061148670840f081c321928511b2000c955800d0af2364435c83330bba17542eb85e517f2474c189812d02ad081e46c92ab0436) (q (ReplayFast.packedGroup 6 0x21ec884474b8e961daa2c2c5851ed125f606192de92f7197c76c49719f163df41e08a01083201340088ca5014602c497c91bc92b3140c209938124e5252e281850b0b16212a49ed37d0909244e489894109ba24f2489c4e109be2cb23a4c91309ba243a368c97109be303a27bc79b0f5a3d44a078f70890312e463c84df132510c663784e113390eae4d884df19450e3e48a84df14a50a3e8308e3883971b447b7838f084a0eaa0bbc177005903ee315938c81bb1ebc885930c80bf017c06e80fb16ea0a3c4ac89eb01264c743ec8753039612542858503039a13941b7937b0171072e8558b8b0946142c0e58b62851f190c07d86f501f6079c02f80dd13d62a441a380a10a0e10640d893ab2935058624e90aa81bb0a3c0b0805f01ba198c04986270c9232ec3e740dd8c4e024c02f8161051e38842df80dd12422a2453784f71515037602f8161051e024c32487cf0eda1c843e680dd0c860ccc1ef858f0b0610c42408af1129e3d1c5ac44818b1e188424c844122be40bc4a4839f08323edc092871d0aae143430289d688632e045c48b770a2a171c7f9428f81f6307406e423796d20a3c9f2894b0c8e040c3e7876d16d2457c5b541618c8603ec251848101bb10c402f8af716e2037433180fb01262e4431586490f9e1c8411b8161152e079c3a48807951e235c5af47499bce03e494b4237886208dc07d443180be024c66186270862037402f80930e9209b428886630c924de48be87cf0f9a0e7c02087210f5a27d42708469074a2edc49b8807261a257616c87e1a87620f23a4c62719c110c6313809301f6128c9bc839f08fa372c22887490a050a3e5b4849916d50376049805f01ba0a3c71085bd15ee25545c38161257d0a3e049805f01f603740f3828f15ee2e445c38161234e1f8407c8de7155d0a3e2de8d75289618ac30b90d5051e2e0206ec05f012603ec25180dd0b7a08de251850b039a017c5b88093024602f206ecd750c562bc484f80f901ba12120c7c95309be2e52086cf7d1f16355c0868115198103ee02f89f881bb0e7c218405f81f603744f5862d012619243e787210fb21d4c9a6805f144903764ae826d01f618b404989eb05aa0374296818f12f6431c8a2862d0c921f3c9a6810105aa431c01e823722cd25ee07d89eb12ba03740c782d50c5a024c4c8897c831f0b543168093044a12548638c4d1e71037607d89eb05aa25743168093144a431c06e891b0206290a06ec62d012619243e7934d13d60b5486380f90202190c30b92e912362bf42518f751e4e121421f839f27ae03740c7897b0a6e32645f9849b1bf9063e26f818f240a2f9a57ec9eb05aa18b404986490f9e4d34863864301ba49946fe8bee9323511460b497b812610c24b9cfb70545257607d862d0126257432487cf0fb21c843a9941113d52576321895d03ce1bd4a2580a10832379c285949b072611ea4aec0fb1865089e2708226919f14449bc8c512109230e9c8850a90d731ec26e8ca0907b1be4a0386d08eb7328426f89ae890308949e283c10666120424247599776126c5e446f5a896000a378c0031b2e318c290905518fa08ba372cfb7086e0a8a240c48108311b0e31686490f9e1c8477780f918ce04021bcd2bd165d0bd64358b6081f718b407d80930c921f643a987cd22de08ea0d4c0a1035236343ad8b1e844f13744ba42259efa3294593913481f70de411382250c5a024c32487cf0e4203ec17a86c30b7e28647bc890a8d8729cc4929029154d0bd61128093044e0de407d84a30d8618242278d21240103ee31686490f9e1c8432183330dca286407d883d162103ee31686490dca28643e687770faa1e943e786170882126437880fb09c224ec17a895d0b06417a378c4ad0b1e4452372c62d0c921f3c39084a31a361bd4372849b0de22c4237ac721161a1bc66a292e48dcb2bf425191150b061b0c21f860d0dea40ac4678ca50a691b0e25191348d2312b436084130a0619e621586b28a4b5174292437986f20894049862d0c921f3c3cd87210d2219e43618c53161d1b0e0558c608d232c5c4bc9029182519e61e5862d0c921f3c2de93790cf21a445888b0f093211a437246918c5a4de432487cf0f36421402087ad0df214442de87cd0e56185c16a821d1afa42f49eb8991176e036c22487588cf31db484c893b16224f4c5874379844e08941bc451b8a2215049ee875686f3024c1bc862d0c921f3c3c084a30a3603e47ba847f090a10fc1cf9379183e2c5c6028c27176a126c9e68d070b3a1a44281451b8c5a19243e787210c2e34ac77785bd26f224ec3aa839f09be372c589437981264ba431686490f9e1c8407c8d2b15fa31aa113c379044a024c8b1851b0cf2479c07dc62d0c8e1f343bb87d50f4a1f3c3b680fb16222c345878c55236903ee296862d0c8e1f343bb87d50f4a1f3c39086171dde4b943aa821b007a16fc95582f5205203ec60688c3182a14541138c0a85eb25cc4b882f512f519e628d89db012618b48b1864718ca1f3a113c565089219e40ed86f1044d146e049862d22c6191c3e78d51162a024c8b18be1185d12066999293245a1b0a1bcc2250c5a024c30b8c590b1e12041bc86470f9e479c6a3821b1e622c445878afd0a3520f681489728903120480b8115021a20f46604c59844a18b40498c5906f2191c3e78d51a3ce) (ReplayFast.packedGroup 6 0x14b46e84017802e15e47e880170b0215e429682cf0d8a0182167c0171576005c0498579081617941678ae69577024c2bc852d16f22f1c3a48bc8956f171427b459b8b3635f457a494188163ffc2fd85f909a6136478e81c315761bb20face870eca07d42e98d3d1f02141a49bc44f08163524925839f004e2b042a0437f8c3224e449b8941128a24fc16d8b9283030dfc2854017a63a005c0c083430a661f5249ec3430a670b2c2994017927a005c4f58181263a1f3c9a68b9f0202086c3af82511e5a284a49ec1810eca17149ff834b126707cc69e4921876e24f20c0c017124224cc2968ab71826060456d8e209267248400b8933263a1f3c39087cd156e304c5648f79151a51945614ac98a5a249c557902928ca2b22609d31d0f9e4d3488989eb0d9a2bd255bca9d22262c1a499c017263a1f3c3cd89329243005c98e87cf0f3624842e286a312664c743e7934d0c3214b455b8ca520c6059c95a8aae956f4c743e7934d194a137c7a28e210b7a2a82499c52d101e42144f591131265248605c84e521151a8e55b928528721784573840322d1098e34e8db504c24c920f0c09f07763e1a0c0cad109be24ba00bc181068619749008017263a1f3c9a6872113ca27e4080821b0ebe09447968a07205224220c0c017263a1f3c30c81810eaa07849d790ae83c34c743e7879b2746166c2278db518b235220c0d31d0f9e4d3429685c1030226fc0808d89101d06062e08a7b002f005c0c085cf0ec9060600b852d250a190c16585e519de12b42ca40178cba4c743e7879b0a5a367c4908ce50a46173c47c8f890b4e50e44108f1d0bc2101403082630802005c01381e12702028c0c0841918260e7c23d86230d460afc0b2880e92434c743e786191b3e1d54321852d1242137c6e889e3273e42ba6e8c40b082a46ec99f8ae7019234ac2ca49219b3e14b4490880f22264bfc4a24db7889e36d678e8d2d1b671714a504d459a8a244a6cfc52d0b8224844df931d0f9e4d346c48101137936266c489c09b2310ac8b44d899e5a4ad4128816302ce356c1d749219242247c4078100993b0e9c64e41f583c207d249ec49f127935a62748305030e35a26c2c7cf0fb21c849a6875301b935ee9868cf101f214dc302843f1e4d35de08182ef0a7e3ff26bac52301e935761289492855f02fc1578b809aab040c84f4d45a22620aa4a5d2851295149e2938d449083188c6cd445188a2210219dc2db0675341630e8d0499db18649214c43869e33b2590c05b1885078e9f381e295cb1474960448d9642123253fc49d1a412166550885915c927be16a82d713dd29be5378a7114fe29dc53a82db0a1e185c24c9092989b3af49048c4c9aa341ac9ff45338eca17142994cf98b8a3b8a1bfc37f19dd317e77c9068979315ec4f493ad13f92f1e4e7857b13a12b1e773854b1bba2d2c98e87cf222633e42338ac68f8f190c9fb9113178d10f60f2843c8ddf1bbc3e3437d86fa0554884497b893a42223acc7590932525a1e3c34712f503de310865f1d4e113c6e58f8501ed06860d083c696ff18843098b7f08fd2cae9328c5e931f30343ec87530f9e4d343908b2b131e03745e44d47888e181261fc0c3240d043e306810f09052596306860723dd045e00a8117294503ae0758ec4800b30fc75f800512c935161708e3484d318fc473809127de09a2699d34909f934be1958f489a570f8c2854d2987c6140a690c1031d5a406c3234d1b820650c48144d03819e4b4c03984a3022a1212677c5e10a164e040fac1f50dd92ce693f90288d0739e43414b259672126c5924ce183be07c43764cc387c612ca660cbb3082932ee8968002994b27dc52b89cb0d9a282a64fc4411221327624e86f698fb15e43e0809295bf163c2ac4adb95be16f456d4c7b829e142a637c5230aed31ae12883f7040931a616285e098cf144428a8a62974f110ca304b93888e508251dca3b172618d45d34a3b8c6e18e464e49719b0a25c23a4c74909be138451d4c65a8822982630c5790576024a5b1c5e1266e0a2420c805515210e5e86f8b631de50dee2ab839706f5316e8b980a298b314346774b818dda16da0c1c183170200b25dacc5925492b062868bb4905720ac27084df158131663068efa96b32d5c24c8b5898ab4814553916692530f8c8dd482b9252137449640ef905603ba629c88124652a9e12881631ab5234e4698aa68efb1df47704c51876e1062627c4e50b8a4eea626cd29018930766b28bab175a14c418e47c38f863b22609c4191e322b9a602c497132d266626e84e113312fce359850a8f6b35f45cd44638f6a36d4730879f08c52fbe2948b819a062e025f0cf2b1c912eb66978353277e2eb25ddcc5b23be32ca368d14907ba3c2a1e9cbbb07a61b4489e4bbba29e451c89c46d1879a452a113c2270da12eae5d5834f06a22d5a5dad0830b692e2e2b485b6970310242dd4b77a1ea10623e1c7c31ed92dd688f8efd07a244925b5d0431f552d8e1e890da96c300a41e44b2d8b9e515c47c4b1f8b9e3c22588c5210aad26467ef89911dad2bf647c90590b292a5e1588262952316dc2dc808503052a2e67a8e17070d014e02983c895130b049e493b694033c4487b8fd305ee423a4c9cc4f193e321c24b8c6891b3236477440e781ce0e1246cd09b07a2425a1bec8d906f926461e88fe090f7)))) (q (q (ReplayFast.packedGroup 6 0x45d20b7c017068a0d9c0c284b5200252a40ba9441178636ec6ef8e7f1c7e0cdc0b786e703a5076600b801d030614b494281e926420d1409391890c860e1421e86bb0baa177497687bd00c2076410c8cf5004e00ac90583c90fbe0f5210cc24525890766201841509b2380425981a302b1060e00e806703b214b40c185c115b5076631386470f9e1e6c0ec908513d6444c42c41d98a5a3b9a0c1c52d0c4e389c5634127822250aa04bc40b012e1052033c01723864a940f4806704c610f4163812717663c6c2da4127802e00748e1806704c64a940f4918903b2070c85b84f480cf005c296801d04620d146cd80671dce37ca033c067002e470c95281e9055e0d940e08345003a366c29687df06f21ba2033c01723864a940f4843d0736005c8e18067003a10f454f82b9013a021c95281e90a5a08c41a28d9b0bfa46240c2838503b2049c0c1821904a20a0c3e383cb1dce38146e18dff0a531bbc0e84283802e14b437487df0506058c32687cf269a35ac3848a9c850719343e786271a5a14b4118828319ca29bc356942d1c090a0e3b6870f0a5a01842cd85c1050507668e192a50dda205435d4067802e470c95281e900ce0abc1b281d903824362033c01723864a940f483451b3610f4033839b83b21bb440a916880cf14b4118801d002e0d141b38185036a0e140a48bc300ce0de6566911306f1019e7018ddf19ee00d403342638392267c1b2401d802e07b42858507092a139400e82630c9a1f3c167cd6b059d0d7e6788aa0859f27046f789be803b028469e801d0ec9098e00b81ed0a16125431386470f9e1e6c2838ebd068a098c4f58b2309ee3d443ef85c5073e070c2f08d910825098e0f6850b2312470c28385a71d7a0d140f48b23189a1f7c0e1839b1701081e015917e83ff444c54c41e1868625020c7d217189e38a20bcc4a7164e07fa00bc1790b0214b4030801700be339400b81790b0214b4030805f059e07840c7857b0d42081c2b88bed0af618649718ca2840f15ec32186190a5a102ca218263040e2fb462a87390e7e4724332853b19e1098e03186c4831f05e42c0852d00c2005c2bd818f04c50b3e0f08179031e16042968061002e017c48a857b10c23394490849512d2429c4ca418f802e15ec2c0852d00c20b3c02f835f081614a40c78b5d01de2e549d08b8e8a5321846728921092a42ac5c4435f8af6017c7c489fc859f017c672895683c3005c0bc85810af614b4030826303c2017c2c0852d00c20b3c2bd857906be2c545a585cf0bc61ab415c8ffa86bf160429680610af6017c430835f19ca12542e2917116310b3e2bd840b1f12510c2098b33073e14c459e426380be339457c41e180be33944a24179802e0b3c0bc81e104c609b498e87d90ea61f3c390801700be165c0779485218a4ffc17484270a520dac38b82bd23d21c5445988b1256514a65d88b6f12ee30940b387ca84c7189c32487cf269a2d040778af512863604583423b82063cea0f0c01702f2017c20581e1116a139407790c483c3005c321817900be0b3c059852903c246ec1cf8c1d04c64314306884c846f48646278fc482f308dc49082cf002e017c31380630c9205e400b805f155a189c32487cd22de018c321852d047603542e286908f2b143c7f94691a7b62eb49ff437f8936312211dc6270c921f643a987cd22de1f3c9a68721002e0dfc11d8c29175e35ec6d3437f92a22db20bcc7d90ea61f348b787cf269a05e43ca823b15d2151457842378c4e005c02f82cf155a018c3248a7b0f9e1f343ec8721269a45bc3a9837f126e08dc11d86490f9a45bc00b894d1c421a444c7854516ad1a463e7869109322d646c2894e8d231db475886f7129214fc6a942378c921f343e780170c32089c2928755151a08dc080853f0a6e35b21bfc7d90ea61f348b787cf269a005c02f8aad00c6234c1bf87950d2214c411d8af08d230e7c3484aad8cba173c47c85e1154b012c145866a94f7005c02f82cf00c6192449787d90ea61f348b787cf0eda14b40308a7b193a2eac4c78447151a0dac15c85e10b8a4f6a546cc1516d22a1e2878c0a94f719243ec87530f9a45bc3e7934d0e4224de00b89370476254253cc5950bc925465ad80dd12a124de6078b6d205225d2497c7d90ea61f348b787cf0eda05e44698c9d15da08ec58648d38fb21d4c3e6916f161e08ec57741798fb21d4c3e6916f15e608ec5894063a50a102c4a091bb082a013c04c8297052217846ad806302f21bb22cdca75193a29e2167c59b002e189c16786490f9e017c46980170c921f643a98a7b0f9a1cac8b78a8d05aa42f45568fc528be48642138c5291a71e6c2e091131e8a24dc9d1459b8c4e0b3c32487cf0e42166c546892f14f640a45614529802e017c29685288b371704889859a859f0b3c00b805f06922102167c8d3059d2616256850291a74c743ec87530f9e005c296864300be1b146a28f45095a142c28181cd09ca02e42e285e105720dbc4e146c599ca3742167c01700be1b1416785cf0a463e242f085a71e3a10145fc91d315611b1600b805f0a5a19243e787cd0fb245bc3a98529130a3d14543823b154914a620591bb1b5614a422a8db4859f005c02f82cf0c9235143e78e210d8a1db47a285dd0bca171415c80b909ca140c2838495039a48ac46946c58a5a190c2ca42cf8c86) (q (ReplayFast.packedGroup 6 0x51ac074918b078e36f454080c116ed042ea4180a1068e075c82a8415250a042c0d98081045605bc21692db0de1042e6c683b3250a042c56681b682df05bc20b8176814f029c566c58d0de12b268df920c958f028411c40a7814e2b0e1658f7e814f520c05382b11f4d2b067a3871f23b24b843648c6b0e112aee10d875326291a6e30e86650e7e3b7c10d8cf30d360ae41288f9a956f2adc07c930d0e3e1c84970874f25921a6a55bc0a1068e379c0d981cd18d92ac622787e8953f0d3c0508a9f0e9e1c849a6930d23ee407a54fd11726aa073415c946b1fb2058c81d4a9d8c3646520d4cbb9289606a2087c0030b1e043a169c61d0f1901460f68345047201441694a8d8c3a1d524bfc31d00c2048a381d1270e063bf24adc569056a39024a7c95b02062e3245cc94f1f9111d623a83c8911f414477083db20a51c0e1ed91248dfb12d427a46e78dce2a0a34cc23121d238222bdc051045d15be00c87670a6b3edc03980b1244a2dda1d8c76d0e423de41ccc4e11aed0cf61a7857b22264ffc8628bff0d1d0ce60069112866f41e483b83db1dc90c56066843481bb1d4c394873f01b90c3619e89b485130a242ef4269869e0c444bf8b1c848f289c1a78a148467062448e41d98b1e07642ab84370bc1076666c85e081370ad418a83990ad20c242b74029950a026c07a863f005106fe313939881eb007402f40298136188c014865f089e393c7538cdf00be03d40148ea70136393c02f844f19be183c6738f21067100a6014860d0a1a4a145848f21092a120c1cf81bf0102086c447864c837f125404d81bf0b8241d20dfc495255e3d444e9402984d2337c04d852d250a018412381d907620cdc014858b000e526c90e8233024a06fc186800a87634a141348cdf00c2188c07ac0f50762311c381841880534a1466f852d048e076401483370ad21784333939d082210dc37e8124866f22e40aa8e70805314b412392850aee175497c80290d31091e311802b1f0a091c19b92f90baa15da19bc0072936490419b42698136188c29686090c224e9494280610a6a091c1348fbf0aed09a69d292850a6a1824311949b04d20cde11885268137018429192a50b9e3e2447c8f1d0812026c6718a8d0c46337c19b409b8a4619742958347013604ba546c60318dd2a16006806094f7024c7104a6f8e0a17824ddc57925f5267e2c18b2c932b17bc6ae8d62931f0ee4001497786ba001a4b4c5e50bc215e455b474184421d024b2c61d21a5127e24f87ba92a312c49f8494f9fae3f724a6c3dd1df9251600a8b6092872b5496d44538e52114a4a0ce5f05dd24de23b8ba507d924be00693fe925716c42ec48dd8b1615ca469c34b108922ce2708ff0826f04dc9d08bf4877b18044b2410f877a043c8dc48b191624522116d1dd1b1506de581802d045a06da458cf0b07a244ea42cc52119b5213632f92668bc7141c53e8c5b00320f1420985e3233d05ce27081728ef7110427087f10fe61db43bd846d20ae2d42125c5db0495205649684e91255178e35185e30bb63fdc1c4424b858e159c108824b22d11fa6205924a8f9718c49b4906d26791b463689152876b113c6e588dd076a38e45bf47c78a46338c5c5424d849a503410947bd87660f1471c41a9868e4f140f381a88f431bb42ee47159376040c64346efa45a0fb2374c10314891b9e565810312691b1e51e84dd14a51b161a390808d7718bc3188a4c8d5b13d466b44638c32118a279c66313ca28f45248a5d141a0b5c27946a193d608844e943f18c7a187c1f8831e8d3b059c5a3469196d63b3a1f2c4f1080609621acc34506b20f922f1c4f10a0d174e24b85808b37110424b87a089e711042794127868a07940934581888218d43c545718fd2178227dcd2d1e3a1a7485b831903863ea2279c63509ad0ce6094833882eb3c7485b8d2d0ba2174c0ba831909f5135e30c8dda84231014108443d89763b6a1cdd3f318210de62798499093a28aa19bc65d1ae90b3e7db820f841e01ca157cfb70831045e10d80f90101026e04d8116804b0e7c6e04013802600941e48f00817f02fc06085d8813b3bec90480c48107020c9404061803a018400b805f0cba14b415780a1068e3f6404e938a855f012c8c542838af22cb410b4061803a017c29680610af215ec157886116f227a424a8bc71d9627f2030c52d0c86007402f8337002e0abc19980610506189c9e281e723ea142c27284950c8e1f3c167892e866f0abca258016855f14b400e835d0c860ccc1188ee701de4192141c40b082a3e247db859510f5099e02483c8813b0274891425f84be3dfa131c40b150909160a9814d1bcd08669b18b2e803b00742c0852d04320d340304219803a024c2c0852d00c2339426b41d988a246720c1c345036a43640858a8082df49a49054067a4be0e1200ec067003a005c1a292012312001c08984070822120a033c017068a007408993d92641007600b81e5002e007405090d9059634f43638f7e803b005c03391c30039019e0f28016803b00741a580670b8a4ffa033c01703b2462400e81c91f460d1406080670306049c29692ed02de091470b416f868a086200ec017068a074c00e806703b202fc13380c10306049c21e816f04c6176c2b98cf50056029474e866a84c7074c29692ed0aee33d4122c02b25f20f2420941d38bfe) (ReplayFast.packedGroup 6 0x18846cd90ad04aa13fc38281c30b8a15e424a83491e6a05340c486f0842b18846cd851d0d9a355c57285e50b1a08642ab841115ce141c28585bb04aa178454b80270fd2180c8658215184639441cf85c50af23b141a484e5092a197438882791f3e402c82081870de11c4624a83550de223a40bb8a3b11662912378c8e912391b362f2858d0432141c3108d9b0aa246ec20c8299009a095405146c782ce2b02340c35d17c243ba144c28920b119ee65a8c228cc30f041db85948c8b2a8c1a78ab48b6315442c18419009a316a2c2c9d7137e08844fd44f3895e142a237c41522e62b9a124c4510491105e2708d208803331c9a58cf687fb44ac4a69124878f024c9bc411592e20f04251811508a2089420c80a32532104a1cdc25305e50e0e97a935486e3289c7668a14866b2e645fc8400846f0bd41a6922082b70d1c050823726bd011632d859300e60054022833502b50d660b392b486270d3c49742f98b063f4216dc09324710b260c9878c858727545368a1521d2236c4f64273885e3fda12dcb1b09e902462d88090845b179466c855482eb0b543228eee81c7163496d801f085e161499340b389a201849b2408f883e023a04bcd611abe19aa04ac0e3141a05d404a825b21ba094c39a80970e7e1fe405982b90b1a09ca0f0c5c5243105d60f08174812f038c1788097045a0a8602f8a6081672834071809504b6094c39a82b921ba1cec3d487390f2e07843318b490a223dbc2e285df0af202cc2a1425b83c208b44f541e1845a0a8412d80e3141a0b6c04b822d012a0784617825304424b9c7d087250af21c4c3d4846f265e3dba150ca5f04b62834071809521ba1ce48e480b319e1096e04b8a1f012a283411686c714be0f1c4f892d714b908b636380e3141a102c1a982a10b8a4eec2dc84e504a247ac9a78f2c81c7038c4fc41e1812e30ca071c6c701c6078498540e381c6003453041e183c215e407142198b1e000a071c313012a12d404b818514c2283450f834f263a0fd449787cf09ca109c2e2934d10aa21449dd8a5f2782094c17c92892926038c0b641e18af216242c680b309e6296a0bacb15012f1b1c1898345012a09b404b82191ffe08c4059832b1be502ce04a826d1dcd025e0ba801d012e0c4c36380950c86197c1a28ed917d62e6c11685c50cf6024c65886cd25c24bb43e68bbb0c99025e36383130166470c8c481e10816025c78e948d0dd9078618986c702ea078432f825b141a297416185c7012a198c31486490f9e1eb43dc82c3812a198c658934513d508b6363809517d60d4c0ba86ab05421fc4658934d0d9907868c481e10125086618986c70cbe096a0bac17504322d320bac3130d8e197c12d81751966086618986c70cbe4ac20bac313068a1b1c32f8d87012a2fc411091c3231205d42bc941709f632da0f0d1c309f505d636383132312470c0ba8313068a1b1c32f8d871ffe02541368bf1196e094c10c85df1c36078210cc09504da2fc465b8253012207861188dec814f11bc7758710812b1b1c0538313012a08644e680b3065602841a2835903660b24201949a836749d41c140a7843206cc4e64095939a08640538095036702cc0f040a784320c4c4e680a706e21a0400e886a812b27341b88219073600745d08633196e2fc41a981b30af202540b192b50e7e1fe43a386708367198c18989cd03660dc410c801d17423cb41288ac28367144439c873b0f2e1ea463b9084812b0dc45d08313139a028410c834528d602540d980f907fa105c1618f7f1fb2094410d8bf1169a08b479644179766526a1cdc21906262734053837119662e6c049839a87fb0864189918909a90e6e1b88219062627340538cb303ca379c07c8fdb16910dc61cd82190c3e0c4c1a2837087370864189926701420e6c00382cb108a44fc8b6832d0ade4fe21cdc2cb24f108de0d9825124a5086610c89cd07fa08644e684170626028411b86630cc20e6c313931d0f9e1e6c3d688cf1866102c7c38f89073e1fbc6184661941a086433089cc8dcb03e486b4661862608dc2d1c347263a31fc1a787cf0fb207349a6875328d6168c1b54417862603a411b8c2f19662fac20b8b488b470ae40b192dd1efd105e18980e924420b5c3268ec1232e2aec3ec4237846e0ff661a8313068e2d3454f8bf0846f0c4c0498237073602844604237801a0c4c11b80e900c221aa11bc093001a0c4c0748061173608dc5f587f1269a31521fac00d21890f1e16b834f0cc6198431785c70a2a38cc69a87f1269a4f5c3d7843f0fb90ee63188627159d0bce2888663202217ac69a42099fb208247bf42198c3e0c4c17983711b7e197c10c8983179908661898dbf0cbe08641898dbf0cbe0e6c1d9c34f156d0dc67ff8b6685e70c4c1a389cc854318cc1a986710fe24d347968aa7256908ae10d8c7c83fb198c1b8908c83af13641fe932482ef31d45ef87c9167d05be20284148217002c31086a90829002e30390bb01d2002c28f855523720ee49478667021601cc96c80af05e60a7a085c65f0cba4d4400383f525160492005c00b02161544938410b8cce181c2ab83b90dca1d9a005c6070cce09b408582a10aae0a6c2088437000e002c6648cd1197e3f342ed81fd1c863a8c65e85a300b63652085c10b0c0e1d9c6cb8fb68217154420c40e98c420d1c050810b1bce))) (q (ReplayFast.packedGroup 6 0x109c9199319044d08ce4ee81f5142e08547a5830b13e612bc1198f931dde073438f850522de3a7a119c2151e9627cc0fa8a17061612bc48680f91b5a28b451584df1ad107d610a81f5095e28ba0fac9dd042a47c44f982d50c660cc4706865b145628cc2bc858d146228bc0f981f5209e4ff426b84411fd228a20fac019146217042de89c503ea28d2112c34f1329085610a8a2f146e08940068061044f0064518422593ba28dc98e8a17044a24346c28a04844b28bc50b8a3703ce4f14283837909ca43fc50242198b7a233a10aca3713ba08542bc800d012627cc00e8b2d146200646308c7d0782086c60c8f38842b08545188019145d085651b89dd263a1f3c88989c5059614b42f289690bc216542e78a34839f00d40e790e483c328c400c8b7a80a3028402841c98b2230e411381d713ca086419981c9044a2e746488c3103c212a49b3821b06ba43043a141e1973a0854648863903ae30c450689e50c3a28f4220905f0e9e1fc40f08382844b08540eb89e504320ccc0e48227044a025451e82330c6a18dc5c74233941a28bca4289f906ba08cc127426985121f02119c61d0a1a17b48aa91b920be086c1cf872d19e208cc3938495289a2922127ca490882174c302839f0e3e4c7c2ac422583ae086419984a9044909362e3872284670c048608a48839328bc0eb821504320724113831907fa055496983d2839334640e4835b0bbd089e0eb80ee84330d7407790ee842b075c4f285790b1a160c10a8a6100be106c10d8101173a18a432487cf0e42521417442158b1e16342bc854d0aa208540748914842b29845178d57036d075e7e8858d14c20be47e881d7159a24520efc49d1479075e7e889e503ae163c2bc86290686002c9008a3d036e040c8598b7a83af3f440eb89b10b1e161a0ebc58f18ba15e44f28b9d0d8606de04a8a7f1479068e006832b108a0d2c6a8418d82ce28320bbc58916f105be10c8d170005051e2278da51f0e35240d190b6807f088428885bf05ae094c67891591c461c9401f87130f523e542d485ad031a109496140f38a3e06da071c103147902de006931c816b0ab4911829a8157037433240a382062a7204ecc3d0aa9026e2df8a7a810b4cc42f0402f81560d3c3ac4019810a142c283928502de188400c858d28a24b6c07185e5265210bc32885d90ec242fc8788c3925160c2408386b921ea0c3a00cc6f5010a141c0b78621016a4aac00c8fff0cd6181c00585571a7e11ba00cc16f010a141c05a92ab01e611bc13580b722e610ac051801925f2153c04e8c6327863e2c28583c514fa15e4017922d0cce1254272862106920d9c2f182c70d460cac13c8141013617144748a37072e2dd446c899115120bdc767894f15f503ce0b780b5255602dc8b9866718c602142858507092a13949428621235a0a5c04f82911f6e0f7c2f085790b8a10bc2ec80bf0e0a13fc15a8147073e0f04208854d03ae133407986130c4a23a453592f702ee085413481df0cee1dec59a42158f962fea0efc7c90f96321a0a3c5570c1e18041aa83330d0102de05a92ab010a141c942816f082a5154215854f016e20cc88d85e0816f02d420c80850a16141c0b794552556105421593270af2153c1c98f3309ca4a140a385e1216a1714382824f0712053405c8232816b0214283928502de02dc05a84150832515421585510a9e17940838147a2d20d2205ac0b702de0a6405a40b7810a141c0b786211ffe19aca2a800b016b4cdc2d885e4810b05bc31080b5016e02142c785510832349c3358003001616c2085c3d502a63caa042c0850bba4ca42f28501016a188408391d303da19f499b81470831041e14980bb80163b62042c0b50c42140c42585e5010a3714083866b052602ea05bc58d016e46e40b792db0bca051c08592a31096140a0a3d26d000e10b487a410b8b1a14042f280d125b602d43108d870cfa0a4c2a940b78b1a02d430386010cae17949948d87052638f205ac0b50b1a12bc6dc40b5816a02dc28140fb8c5e3fd205bc1f30216077c0f381cd092a05440a9813b0946051c0928ed90bba163c2bc85e105724aac0b78621250a0d241628833052e05741f28419245e0e7c05b831f049a189410a864d24561f3c11385250eda11ac60b8bfd181a30548c880fa842b085497b40b780be02da085c0b503e6077c0f881e7039a140c0a881530276128c085812506e30d2476c410ba556140c24a816f0c420f7c0ae85790216017c32683bd063e2dcc3e78557056a02743b6839f21de1d24575915c821717141b88a6a816b4aac0f9810b02de02d442585791b6629ac2e281cd06e318bc1b8424f8c424cc41a48ffe821707cc2f081df03ce18840858fff09e20d240ef92851065042e27f8b990856042a10acf53201606347cf40b7863a43ba05ac0b5016e17620b7d0ad02de0854125cce10bc10856239816f0cba1884083851d0b4e474a0b7c2150a3a169c3108d9b0cba05bc14b848d019615b42ab83c5014505be10a851d0b4e1884856865d0d9a11cc16882bf0cf605bc127824b186d11ce3108d9b0a3a0f7c14585db0b6d05be283816f215a14742d386cd018a071c0e48419078208546cb92d90cba1884071831f1b32267c32080eb08e51b3620a840b04aa141a10ac5e10d9a085420a840b199e14742f2858d0432141c285907f09ca) (q (ReplayFast.packedGroup 6 0x3ef444b43c7878e01e403e88fb11e20114475844713ca12a404a84c70f0e1cfc7de8a0c878f23ec1e3884d0c3e40042058ae7015a235442943c780fa01ec4f28a0d11ee3ef439d87a90b5e1be443188f51b9230e21dac07900ee066436c92e11f7a22fa1d5c10f01290c6e542831a86af0e7c0a342118186084218dd11313c90bb61ab831a85b70eac4f242a38816384213cc69d161509269c482a280e704944128072846f41246c7423387a62792113d0d121de0da48204045866201120fecabd08fd07c662f92e6837f0f2402782a28377010c29a4045826e196c2c680e714b6039c32d81bf008a47c40dd857913f20b549d789cd05da17049dc41bb908a413c0dd823306c9072e1a29422837f039c9e78a5c826f039c4f240458cb203e4301847f026e0114073c1f309e501164f2810323e224541a281e52846039c1c580cf008904de99a8a3c822b2bdc08189548117326c09b8caa808316542e78afc805f01040178fe9004300840498e21005e022c02f8495022a308405b87cd0a0645bc2728edb17b904560178041278a0064045805f0b7a307c4ce80b7167636145ed40f783e24322045c02105b6126c3158041005e024c324808b0b7a2484113408b808200bc04589211811022e4f5802f008224849e2898b1b0a2f12020c02f092a024c321808b093218ac07b805f008204544c98c170c921f643a9894b0a1632140e6850f267210b208ac041011600842de82da808303dc02f802f01161264020849501260bd4641894b190214542e3842c81ef010411b808b0c5600840498aa9005e190c08a408b805e190c04580f7022b0d344c940f78082022c07b802114f503de2de82368117190c02f8041005e0084049808b1932264c63989eb016e1f3ca2583b11341022e24a8e21016e16f43e682f50a0645bc4a584e5211a325a020c019005f5104045802f092a0102045c02f01f2008424a809316562c9484f85bd07be4bc410d87be80831ccc3048dcd076e1144a21920118a24be41f6808b22d900be24a8021012600bc9748b2b07be46941cf8484805f12541e08484804306fc24a932300421d2407b8021037e1254017862b0936010408a83c7073e256208ac0931316127c07c89eb23aa25aa020c49b0126137c0208c57093e03e44f591d517cd010626f80930c5619243e787ad0f36126c22d83c7210a01040e58251002e125431583c7073e024c32487cf0f36421410d87cd0a221f543d28f011652149c08a8279168904566228a0a805f03dc0108093005e144448884df0c4e0f1c324839f0f9e1f3459b8c4517ad03de01081bf01ee07f41248115133909260fe84df022a322a0fec999170503de01081bf093603dc08a8921146103de00c8480805f268426f8c8c8043125432183b50042264c6e5802f01ee126c1e08c9881ef0f04518402f802e125432183b50042264c6e5839f1b5a03e433180930c4e02dc3e7879b0a8217bc86389ea80430ed40df84950042005c31383c7073e372c24a850309ca4cd401783f4804312541da83eb1b96113c75386230cbe109402f80b70f9e1f343d6916f03fa10c407b8f8500420922218c3c11462126c64b4425892a4cd40df43eb837e006417a43b5892a37341da83eb093210940df8495086200644a58c80886306fc04985c70a2a10b41a6805e885b18ac9a380b6884b06fc00c8c8287d70ed424c8017148602dc3ea87a50f9e06fc3158499092a024c1e38279073e4a14281894b12d24e049f684f709ca2f4415c91691c6246421dac1bf0cc612540498dcd076a10c400b8627016e1f3c3d683eb08ca0f1c1cf841312960fdc9688c7087d726842708c72876b00640dfc1bf012a125404983b517ca18ac24d89e525361eec07c90c705ae28321dac095092a024c32f8ea71b5a372c07c839f07d62cac4f28fdb22c244441ef92f1076a086c312894087d7373404a41bf812a12540df81131b590f7e9c38a30837f06fca09809487574c3450641bf837e025424a8b2b02261214313839f078e02541e09448837f06fc24a8be509364a6c04980b9136602542e383aa837f025424a8093037e26cc5f286270936192478887d50f4a09e41d5c3eb0b160eaa0dfc3df012a024c07480a1085a512420c81bf19250f7e049904707be10945068095269a10b46448c9309760d044f2442d8936504c7884425812a12545f2849b1e220edc1f2c6ef18a10f7ea1f8ad087a733c450643c593d6024c8424021804e00845948944877b0b543a28eee84d31634134422b8c5a47243e892e5045619221cbc32d02490e5630e8cf31dbe199415c821b0e7e1c0414d43898b7a29ea1bec40b04b634b21bdc65110f50de628e878e81bf28f431e91f314b612c43188855092a110404a82f103ea45041d3930f26161dc43b58a5d0af21d743d287770a1e16041f085630922108406f86848677375461c42bf857e21ea0cdc1af036a3edc0cd8e0112a10c3e32f8ac886170e5423a43098b821d0217cd15519750ad626e8d00855b3df45d441079f82199c076857b26ae041c11a42918c420dea144c5bd0a35090e121833a84f318bc99e424f86fa0f4a119c2b718d106867b581a0842b138468d41e9815207a20faca2f03ea4aa410a41f5945e07d450b890d042a20fc4218f4b13e60c2c4ee8233145240a438f872122de1d3c8f5921906d6) (ReplayFast.packedGroup 6 0x15e2c785270a3e3edc04c807f01d2002c2c685830af2142400c839f0f7a15341e0841101760a5c2f0851b27d602fc699815d03ee09642a78369220a188418b805705210da69f581f521c2223c1b48159143214943728c348a9f44cc3818f108a4f002c3108ae50cd5147e2c682a18a120064150451b821a12ca28ac5db1b3914261a180ba84733edc11c42b1856245b449544ffa4323f1421382d50e521a4c972846b236d09a6110826889e712bc66e44f1a3b617c468744eb937a270448187c9138d135e6c986eb0861133666c92d90ab1132605b8da90f9d07fe0ff8b00898b283c18d89c081d71884075407580ea1b4a1cec07507390cf603a833c893f01d492b438d80ea0e3223ac075285d03c603a80f088e701d4590446f80ea49ba235c0750d7d05c603a817088cb01d47e3446380ea384a007c075001d0ffe03a83fe886301d49e0442d80ea4dfa212c075256d0fd603a868687d701d433f43d380ea4bca1e3c07524650cee03a9234861f23e43e08216860b00642ca428594de141a117c4eb1b490276a19861f0b1a195c7e890010c0618048aa809d0d7208bc9c18cfd2496100c993427189520112134c5c11acd08262e082211dfe4b920f5d0290206466a0d2c22108c50666081925c832f065c13a827b1c5d065e6f682711be10656124939682b71ba44f64091a49618342dd403f80ea00fa03ecd8d29361b2c2ee407b8b8a035203cc0f902b501de16587651b36082203ac07500f21f3c05b882f00f21fc43e7874f00ea01dc8b584951f8a13947bd81cd0a12215203cc079269a0cea03cd34d00ee01e403d8da3111101de41d807d00ee01d400e885a80fb006442a407780ee02dc03a407790761f3c142807d269a065c69881a5269a1c3c03b807b032a02420cbd34d034a065c4528fbd1119065e03a801d269a1eb437c8197001a066480085fb0bf236d403a419980ea00749a6807900f60664444880509c23d1419f832b11a621c20ccd34d0db601e403b8fbd033101f63e787ad269a01d403e81a50df2065c0f5801c834b22547de88b680fb1e049a6807900fa06941828fbd04d107ae32e9203108201d4006934d0e1e01dc03d834301223e542e081eb1c410c163c0934d114a3ef40d24285861e00643e7934d1f7a2792134c6c91159069603c807d034906660cc8808834b22343648890832f27ac7de88ba812321dc7de887080eb01d40d2882680eb01dc03d8091039a215403a86df0e26006442d81959f2a20b203ac07500f201dc8648847033220b2048c075012201e403b8269032e065442a84df09c203e44278dc7108d09a6134882f0dba4724142821b25ca20b2142c6dd239209a44178075012220b481492e7108e4d9c42d426981223754134882d0442216a134c1a504d208c4048832f20cd09a66ea809080eb01d440141eb9122137c40241a5834a0a1413488f109be0f1c4648079141a0d3c18288ea834b0a144278269078e01e403e81eb034a231439e8785099107ae26f8091078e01e403d83d30f0e1e1439f87f71b4622ac27483051e963f140f543d3812201e403e86c90992131427293b311c109a61e9878504d10f4e1428075103201e403e84c9102509a639e8268850b018c43383c7050a0f4c03c807b1112368c44543d3850a0cee7de8834861f00645064285850a024403e807b0e761cf43d486e10df216bc43183d3061e0cec45b43d3912a0ed600c89e4861f024431d807900ee066418788e30b123cfc47a430f812201e403d90bf04364562142c09100ea01e403e807b1012207c134873b0f521be42d7881d10c642fc10d9159100909a603a83c700f201ec4048da3101506961e381a4812323ec00c88ff07a609a44728623078e01d46cd83490122018c479426980ea208c1da8896812301d4411807900ee137c04887870dc6065c0e690c907d6239203ac07510d9024603c807d099223ba03ac3c700ea09a4048832f00f201f403b8e631eaa0c3c8064269812201e403e807712ee0d74464828511320d441344285812223241ae897700f201f403b834f04d340541878f5a83d7226c1a78898812307ac142809103d60a141348e1b0bc109a60f5826908490a161fa828520b207ac212c07900ee01ec4648a0d110223d46d1873b0e263e544f2428580f601e40f580771192283444088f71b4616fc39d871325b63b9c14243f58b8a07ac1fa807900f62324506901d0c5e05dc43143f58b8a01e403e807b1192283444088f71b4616fc74d85aa861f187c7fc41eb814207ac03b807d1ebd07ae05081eb00ee01ec6898dbe83d70c3c36280a100ee3d5c0f5863d06ba0fd47b241eb8d8a3d5c30f84251a1210b470a88a903d619742d9442d861e028403c80771e5d1096362905d237d0fd61fa80770cda3d9a1fac0771eb10c3e36284f4834b227c7de888a80eb01d482e81a51b7d07ae8df92592415069603e807700f6197c6d880a11a260c3c692407580fa01dc03d80751b624c0c6898e3b260232e42834075878e069425580750a1644bc9c081eb0b261e220d2c82d095e361c7a593c51bb2139421283f5114a228445584970349109603c807b10f221f443b88730c7252c20d2c07900ee3d8c0d2902087eb01e403d91590442006442d43c7878e039c436430fa4b20c3a1e9c9010df21ecc39f83d287d7066444b43d3917e))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c0a08e591cd6023c73240f1822a04041e580f11d5e39a475b841f0266356421d83fb060d045607a80f11996069c67b410181ea03c430f86231d2e12cc283813b1b0503d631080f5046209b474c805b000a3a4c723841f078d03d60788101023600142f285790c42187c07a8595022a05ac535850f0c3e046c07a8a6b0c6a188c30f8a45088227b400285e10b8a17942bc86150d5e0b5c50a416b800a17942bc85e10b8a046c07a861f0c42165408a86230c4e191c3ea87a502d62904287856282d700142f285790c42046c07a861f0b2a04544c280050bca15e431186270c8e1f3c3b685e10cd2025418d89cd205e0a6c1cf82b108250456310861f0c46299c51f89e7082e245ca258a5a81eb00142f085c50bca15e4310861f0c46173c2ea858b0bae15a40fa80f510ba299c51f89e7082e296c7da891681eb187c31180f5148a21bc536859b012a13847da891c81eb17d42fe80f506520d2c80941018c3e03c400285e50af218843118a4b14a2278451c84171222444c7ec89c881e3187c31184950a063192065c115170d025e080823f263a47ec0ed4075893203f2025c005032e3454686826f1a2100860028e471cea375c3858d1e800b001404b8ceb004200140fa86211d260f7474e804b0bb608c47508df900ea108401a8438804318841368231000a008404bc0cf059d0086136802119d601d603a8d1f000a188430f85db0b2a3a4c065800503ea18842fc85f50cd2187c31183db218615dc74b87fb009e0a9c25981e707924ddc0158e5b06ea34ec54540759d3a00140fa86210c3e01d4187809321d234346ff8fb721d9008604b826d00420014310861f0bb616542fc85f50aee1f1c473409784da008403a82a5000a07d433486231c12097c759827f1cde0f6471e80950a1637940a68039012d01d600286210bf217d430f8579042e2de44738572804337e413a8e36800b4a1472d8021000a03c4310834d02d6012c11885db0796050488c83051bfe01d4705416b8c42012c2ed861f0c4605ac12e9447003a2982078c005069a03c20b5c32b249e39a2078c16b0041001611b86c10c4602540108005054e187c2bc83cb05721884025858b0bb608c416893770ace033c078924f064e43a435e8f25069e4602078ccd51bfe3434705805920b64bac078400580960a444c0823707961884118828b05a24ddc06788df05e217d42fe86690c3e188c106832106aa0ca40948133036a10040bd81cf000a0c32148c237079618842fa85fd0552012c118828b05e20c841aa882906521b040998401249e073a11bc35b046e0aa415382910bea17f48d8435b8702396a11bc04b23a5008601086210c3e012c11890e91bf100861e5866906d20dc4178800d06b639bc1bd802102aa05340a08cff046e025a1bdc9810f410dc68e5862100c2296a1b4c0cf11be0fcc1f78495073e0da431380610c961f3c3b68623012a188451e902f191d0da60068e9c86b70cac73740218042024c75c43178c42187c4bf8e54839f38940e78e02860b1884773429180960a2e4c0861f066618841188df3064e16141ad83511ca9097e310861f0d31097631082311d5e380c67b8ebb084200d41c6424d869e1f92124c4ad1295091e3f88fc509da127a0fcc7550cca1fc427f41f78c32199439487550fe21cb4317850f0fae48647778d731f8a036c2e5848b08c5078e06e87f883c30b5c5db41d9860a17720eacce12191072655690c919c20352088c347014252040e4804b0bf23f64124907f03c6044434641c9858a097a0dfc6270679028e27080a2837b0d0c1658d2e837327940db89ae82cb44c44a4408d80c202320aec82b1226444c24040898a32145c04483f4823318b43149405157e255c5be849d082d02fe773823281774dac0df409d8126249c557893116721222046c0950f6901b632f8370803f37542c8809d0b1a01b400f808d1872250a04ec33100da006404e84f480db0464022806d02763a342c68e0127c6023419886570c02455435c91b90bfe4ac409080bb058e123404e801902ca3cec883406d823216349f1808d27c20cc432b860122aa1ae48dc85ff2562048404e8e8d187242c405d84cd008a0064296815700da02fa08cc58d261602ec046858d0b2213345fc835b02320ff40fa4119803203ba086cfab1d9e0f747d840bf86f628040f040bb8b1a1792046c0191baa072202bc057003218847ff84f480af002c99992ab16aa4c9a005c0bb0016154401dc2990831008e317824c8017160c02b803b162202fc04684370b1e00ec01585830b1a015c08680190a362c4405f808d0a12176c1cf852103f2009c01180e90af214b400584151d8a046420181d4823309b49f59151058a0ae404a8833295e07340dc926d037a04645358627245630c208cd11902323e447dd8ed51e4600d43ed41198b32171c12b89eb0e2a1c342e18f24801700ec2c18057017e0234005828b1db1023614e825d0bc24a7c20a403b80ae10642c68057021a163c00c93eb0a36160c08c852d04da153405f88d10a2a07640ae828b03ea1f0c19b803b210e1a9c04641d5a7d6025497c919f01822bfc61f922f0a9e07d4123915d03ee25ec0ea891083ef091c8ae8ba721ad057602b80bf0a2a178205fc58f0b1a105420586b5252a176c1458afc80af015c2c78fb70b1a006428d83d503e9) (ReplayFast.packedGroup 6 0x45452c80f5003a02dc3e787ad0f36003431380590432295a08ac00514b203d400e8059068a366c045c0b70f9e1e6c006852d075e421404583c48203086c17c40f594aa05bc02c40df868a366a047d31d0f9e4d348ea8e2b068101a61a8871f0e4245bc3a7820b1f89016602c80691439016602c8a5914a612bc7a5928d13ed02161d381f480b3021404780df01ea02dc0808d8500b22f8c05b87cf07622f2a080c059011e03d406f8627102e269c19c892d02022ab44d4833d12c504060428059134e26ac3a4838881eb02dc3e7876d01be02140348975143205cc60d408f94a6006404740df94a6037c0348b1314a6005c05b87cd0fb245bc3a98b05222e034ea278eda810b03d4069801700d202dc3ec875314a62ebc25190c90a064e040e69237010903d652980f501a6005c05b87cf0e424c3407c8cf105ae00346b5879b0f9a189c30b84a31e4e0a2421f86050a1e01a407e8aab18522ab461540fd8fb21d4c3e7934d26aa1c5ca4940f581a6005c0068a5300d22c4c251850b039a31fc58240d394a6037c52980d314a6006404780b70fb201a461380dd17c503c62858ce10095037e00c8b4281a700644d340b9985a007c06f8a46813707dc0fc409780160ab2047c0690092005c5cb407598fa4bc48a18f8a80d301a4529407180322f8a034c9e300ea01c452c80690032272c19c8a5481172b5c19c8ca880eb01a403881a314b101c603889e500e209c4a1481f5008a12544d28a3d141a007c8d48ca080e33d2c034c06900ea01640388017172e269c63c84b905aa040c8d38199092a2184650407580b201a400b8fe9194101a60348a5880e301a45a38017076a2d0a034c045095e09c404a942903ea27944d28b95147a07ac64440598032294a02ac597013501261788017006a0124617404b8a560d22024c2f1006a005c4bc8c1f162e443c50c805f119a012477780f91e4e128c07b90c91eea183428193810dda19e42da404985e200d400b8979183e443c50c862d0e521f64490864b093607d201bc7b70f260ffc232805d05f900d61a88037057200d497e93fe806f0d44316868f006b15e42ee85c50af20d4431692fb1fe9008604589b8802732bc18d8adc800b03c40108013000a00d41f485e4806b00d474b80fd0042396c009814f0d8246ba01ace5b006a004c0aa8048806b125472d801318f6493a010c013000a19a401a8973004100d692880128043004c7db80131cb605240aa803503ea0084334861f0c4606d401b804b00aa370c6868e030322301407e40558042188430f90e88097001469b8d4304f63c8a01bc1f50c3e188c56586e71ab2125c56740359cb6053c00940219cb6004c0a780350b8a139405c8021006a396c00980050cd2187c942800d00e21c1492a4021804200d427285c503ea1b3c24d80fc8043396c0098623004207d40aa81491ab2142c0ef40219cb60154010803500260014334861f027a01c401b9285001a1c141c3902c806f36cc01a402180260fa401040359cb6004c01a803702aa012a024c1491ab100de01b80130cd203e40da8fb71cb6004c0aa83cb006e03e40c28035009201646ef8eb70a523aba01bce5b0026055472d8055006e00d431185c5000a012402580591c9a377c75b8eaf083e28f44f281031036135c80940598c46119c51e404b80aa188ca208d588093188c0258a3d009201d46a540558292004a024c013000a0122025c013000a3a2c024c3e70bc900de01a86231cb6004c31081f503be012c75b80371d1628f44f28049128a0f24090802b1ab2068411d404b82aa004a01bc62303be188475783cf147a0e9c0dc40359cb6004c0aa850480630f340fa4013806217ec01a808f000a178421780130d82096a018c5fb006200d426c808f000a178421786b2806b00dc00285e1002617e42fa80d311ba023c01a840b04e500d601880050bc2004c2fc85f501a62374158803707ee17142f28579011e188433485fb00aa42dc01a850107da0e7c20883bb053e4e2c02589cf1b82274a02ac08f000a178421780d30bea17f4334861f0b3e34cc1c381c706520ccc18b4037811e00142f0842f09ea1acc01ac6c1002500c60478031099e070c0028084806300c40108037000a004c2f085c519d615e41e5808f09ca391c6fc8035201209b402c4037a70a1052018cceb006e19a42fc808f0b7603c42e281c309ca00142f2857900aa0a6c01880591be100c604781c3006201a407a4031806600c401a8d0d1f7234da034c0050cd20a6c00985e507c615e40b183cb011e1394310861f00d2402434b804b24fa013c7e1850b00b20b0c04b89e481eb034c00983cb1c1e37a401a826f2011015633480050c4217ec02a82311e2a4e2c050924b241500de00985f90bea034c46e808f0b7603c413981c302c600dc1f680f501a6004c1e586210bea17f430f900900d209b434f868905820d9c161835500bd03d60028e46806f00cc01b80311a963ee468e40f1800a1782069c013011e139400286690bca17842bc858b12b61714728829b1bf20166310861f017243a2010c0050bc9004e00981f519d60f6c749401399d607d48618e970c46187c25980050bc2188c3108013011e14046eb80591d1e0e4c208805326d6034c68f8d4d1bf21c140c8802080b33a4c02c90e2811f03d46c18115000a179408083cb01e2)) (q (ReplayFast.packedGroup 6 0xe0fa80e50032042c02c80930c86000c4f281b7122901660fa80e50032042c0ef864300da1424005899f06660164884406d81ca01b42c1811b0836190c0858003043607d400c81df0af2046432387cf0e42279497281b712a5046e072810b03ea00640ef8643000601b42bc85830232191c1cf811b01ca01b428e8551073e15e4321810b0006006404a81f503be102c78e84151986176c7db833721c213ac13e8f2480db0014072851d0cba190c085800303ea00640ef806d0bca08b415f406d8c4e0aec1cf801900da192c08dc0090f9e1db437b8a3c821703940b0814b0b06046c28e8d570aa2189c2bc8643000607d413282af0c8205942428483092a10fc32387cf0f02042c9c2877e8217006427a8009040a0fdc08588b10d221df479d81870326131a0b2c0050d72484c856865d1e8211dc1ea416181ca046c321800302c225c49e1877e82c3017c072814b0b063f2ca1c414b800a039475a86430236000c5df8ea50d720de40a5860d0c0e18047a0897082971e3c072411b81ca190c150800b06f1045e9aa826f292503d612083f481cb0184045c08b01ea30bc04580f501ca2dc207ac0f5023627941ef8d0b0f9a1f648b7872b022d046e07a808b01cb01249e280e481eb03d40fa8a8f15ee2d7c0a588d681eb022c0fa80f50092255457b8b5f1b0a052c68540f581ca022c0c5805e81cb022c0fa80e50092255457b8161170d039602f80e51432232c5b88b17093a0b54685909d0f9e1f3407f81050e421db439581232802455c8098e8103b613942e280f50dee13a41d0839c81eb4eec00440e5830a03944498af716620d4424e87fd22ae03d48094117a13a3ce401e82d50c5a42f48b8835122ae3a0427f91b7084e158411e842508e6341a072c0e5030a045c24a849d03be2e1c5628bcf03ce310c390934d08b2459c13790950a09045e0918d0b0f9e1f343ec87210e561d4c22c929705ce201c1b6862d217a45c48ab80f5884e127a072c11100bd032e002918a813b0014800408d800a461a045c08b1fd203d40458627011a039404e864b0f9a5194262409d803a27ea046c0f50116113c08b84951b5a0a8c017408b803a0bd400e81170116190c065862d011a027439487d90236191a04ed2971bde0592046c4e50116032c31680f5003a039408b816b0c8e02343e7809d0e4242749dd8cf902c905ae321811b8506024a046c01d0c5a191c3e78721252e059477185c50d460232065c01d022e022c4aa8b87019642a207ac117011607d408d816b03be03d20b5c1f3022e007408d848100120394045862705ea05ac0658f39279a192c3e787cd0e424d348b78165256a3cb4850816704ee20520b5c009003a141c272825515ce0fdc3c1909d170d046e7f4811a8297126c5c8411f82ce067a08dc01d022e189c5cd936507be1d6c004864b0f9e1e0408d84c3031a245a08dcdef17b5045e08b8c4b080e00747db83451c9e48049b286ac822f0014093834501ca022c00e81f50462366c3358fff012614d465f8009024a28fc2c2844309ba127498e8d071e4a334c3e787df0f02058c263859d10d103d600e8b9b135e40f451e40e581ca007452d40e581ca07b475e82cb1a7a07a414240e5800a037c04983430116007407291791ffe002407a931d1fb61f3c390934d06b203e4793816481eb001404580df01ca0d0c7ff8009235a00740498b5f02ce2f648e6821b04710396049801d12aa26dc16a931d0f9e1f348b78005269a189c1a186171ffe259c0048ee321420d4c79685a10979037e002811e811700744f34071800a037a02cc1f5003201642bf8a6080b315e43e0821b14d600344fe8f3913d10026004808b00e201649548c2481733cac0fa408b8116002400f804500b20d1405c81e50662413c1188a55075e066c958814b197d02e602c8009011602e49588043865a01141a283970086054490e8384817301c40048f4b1849022e0049429143a01c64f180e5017201c402c8185075e022ca0e941f0e86109c02d849e81cb002405c835105e20d9c07280588137187404d40e5868e36fc0e9835d23c606ec5a940b9801227dc7a580b881170b541a880e480e3002400f8a54801303d452c80590012017c0388d9914a901c652c806100132964045807106722c1452c808b00e2002405b87cf0f3600347a8839f0f5a034ea1d941880e300240458a5900b201540388019159a301c04a407181160024038825314b2003407a8c2723d22d0a038c009011616fc52c8059099201c445783ab17c5022e02c808b01a6045c0748be2822f01640458a59016e1f3c390811701a6022c02c80e91685034e02c808b0012296405b87cf0f5a1e6c00686270431022e52c80090b2e2b4400c808b15a5002652c80b70f9a45bc3ea87a50f9e4d3400682f10c4e03d402c81850236034c555887f15360c4c76d842702d610b46ca927b0012080c0b68ad881a7296405b805914ae36640b787cd22de003407a831b06722c1458980d318fd05ce9e2831a82df1f3c39080f5184e2f8c5a1812199e20b5c07e411b800a016408d90332315046e090811a82d70d3ca49833f0bde0b7c16e816d0dae4a243c983d30aca1732090c05914b202dc3e78721022f33c408b930c8237296400680f500b2168c5894115a63a1f348b791e91db60c4c2138d9481eb001402c83451b36) (q (ReplayFast.packedGroup 6 0x54552809081a701fc009852d0c86034a076c009193a28f2069caad14f1027682285e480ff027432e801301a6046c04e80d300fe05e412586c0813b03b4010801d00c202dc3e7879b0fa20034009861702f616f47a8878d073e1d2404e810a82f7290c1d8891a81a7004c03080d306863a1c16585e103de0cac82686ed036505e60108a3d00c202dc3e780ed003a0ec448a40d381da008400e8061016e1f643a987cf0f36003420c839f1ea211740bd83b102f2242c48480d3012905ee4878a191b0a281a0bcc7cf0eda1c841d88ffd12160b9c07e890881db007403080b70f9e1e6c006801301da020410d8d8d073e0802076c0130042007403080b70f9e02841a387d90ea61db407c857504363f6415c817901da032a0bcc1cd03ce07941b780951436457c50c4173824a01220b6d30d1425051e05b87d90ea64d549bd8312803b00744f240c38cba0a3c99290b71a5a13ec1be85f723ca180406181190651007600e865d002614b43218aad250a01240a38099052e17942f08595091e1bb20a3c6430a5a004c00e816d00c2051c0b98aad177a018c94280b708321054202817901aa17842ee83e3270220ca0bcc7d90ea6171466782b902f2139428381cd06de51d20bccde10f9905ce32e804900c62ab478a829905262d8c20c85e50ba216541f18bf31a5105be1308cfc82db004c088801c82bb062c0094147803a02fe32e80590025007603080b70faa003400989eb017e14cc05f8061016e1f3c3cd83c504361eb44f585bd002614440068f51073e300c085801c817f018400680b70f9e1e6c4f58f51073e004c04ec419052e25a200ec009016e1f348b787cf0c2e418c0bc893a80270274009801d016e1f3c006852d017e170418d8d6b13d601c49428bef01ca06047f4815d0816098c494933e817f0274009801d016e1f3c39080bf13d61a841af40bf8a5a004c00e80b70f9e1c840b689c100e2203c0a38f4728b63fa405f414780260074038816f14ea051c004802103ea02dc3e6877706fe27820a3c00d0c86102c0a38ab11b6e07742278f890cc2009c1718601092a42dc37d818f0bee40120b7c0130a5a0074038816d101e02dc3e78f790a7e14c453b416d937a004c32e852d003a02dc3e7876d0e42003467880bf011a248c0b68fe91531027604e80090026007400680b70f9e1e6c84285bd0e4214b430b9063101e02fc009801d001a02dc3e7879b1ea20e7c7808345009225a47b08413239e47fc163842b19720bb45e187ec813b004c00e80b70f9e14442de87ad0e4214b404e80bf12d225bc2ed86a28243134c00440bd8f5e3b6c0b184e5097601be70c8008805318ac6a34017889e3a9c6d28c4719d20e7c71c806f0a81004e00b852d02de1c84030800d016e1f340bd8013005205cc05e85bd124e048455040bd8052004c0bd8061016e1f34006816f0f5a1e6c30b8755017a2a8443a8a711532189c7a89085176e0e7c1d283a912b902f6009816f0052185c0bd8755012a018400680b70f9a02f40b9c6171b422a545398ab314321d5431381e0805305bc030800d1ad605ec3d6879b13d63d441cf841307ee50644ec401382e64f14014817b13ca14b40c18a0d1b4e004a0c1c52d0b7a257c4c38883037e2a820bdc17b141a05ec4f2852d0b2e018405b816f0e420b5c67880fd064d05ee9e2817a817b003405e417b82de05ec030800d17de512c0fa876d0a5a098c0048c9d143202f61a780bc82f701845f7944b001a14b44e085c11c424f140ff826309ba00220b7c7cf016e0182069c34f26aa26ec05e40178a5a005c05b87d90692034c0b780e5124d05be2de85c10a5a03944c3893101ba2a82069c349002e02dc3e6916f0f9e05bc06982210216185c3aa934d00122e1483182d7124a10f456c40d38692005c05b87cf0f3600340698f5101ca27aa069c349002e02dc3e787ad0c2e0e7c0bd89eb02160024831893901a6247a0bdc0b70f9e185c8dd800902f6418c49d417b816e1f348b787cf0c2e002483181799272151449f416f802e02dc3e6916f0f9e4d34390879b001a185c84285430a9617bc1cf82e913d646ec00490631272089449d415d801a0574264416d873213846aa40bd817a513c8624107820e2b1a076c65d11a203b40d84107868a079408381e50cbe0d140b68386820f0a5408381b082db02840c140518a1201420b5c49703e9059630e920e80df14340374161a43e19ca0a5c103033d04c61ea83ed03e901e6004865f019501de678930d043601e2002c00500ed046e00286a882330014109410b800a3ffa059c00505c901b60028f8480b300148d64049800a19aa010ced100da016473b8921076e3c040bc885901662d3c253847d0c1210fca098c5108260fdc08580df004201840244021800a0d7427a8009274e0c740109185224214fc38e907282170edc2098c511cee129c23e845125f21824900829722d901260248b9a81cb00146cd4093800a506a02ccc5125d2129c1db847d0d6e4f7c02c922d126d016602c92e9076e104c20283f718a2129c23e860d254a180c308843f01f21adc9ef809907da0524098814306463b741768cad09ce1bfc1c782db00121c7c39491d90fb2130405b84d080b30164036c3b727be129c1f24059894e0edc23e845125d21adc20983ed25f205240988143018603045b9904f06c1) (ReplayFast.packedGroup 6 0x61c1a19201065639b205ac1bd014b34c41a180a5240203940148005126615bc004834305960d9c136927912fa02d47db92f9199a3314668805d07f20cea052cd31001200141a182cb0a1202942f085e5056e35e42ca85d500924c142b7927927f23edc27c40a5908a34f41a1814502a607f2002c00501be00a2002c2cb0686178400280a5018245b42178259034e141c0d141a78686001405280c1059645b42f0842f04b207cc0d1c0a5059617848b681a7069614240d085e50af224f42e281a303221fd431781870ced069e1a180070091029616585e10346165c39b850903460d0c16585e10b2e3fdc3af8207014a01220d1c58b1fa100460088a0d07662792008c011020d000e00191ec8343000c533415b8006056a0cdc00304f106660018644832f000c3734195800626b20c8c00314d5063e00190e8831b000c5f84187800613420c1c00315c5060600192f682f7000c18e417980060c420b7c00326e905b600193a882bb000c4424147800623f2097c00318e904560018bde821b000c64a410b80062cfa083c00318690406001891c81fb000c4da40ed800624d2071c003163903660018b0a8187000c53040bf80062b2a05ec00315c102de0018ab4813f000c443409180062a8a047c00316c9022e0018bd48103000c549407f800625b203dc003142901de0018ace80eb000c54140618006275202fc003128d015600189ec8083000c513403b8006268a01ac003148900be00189968053000c536401d8afa07d200bc1c506c9003e2278008801b3edc66c81948007000c05b87cf0e420034007801d0032005a00ec00f000602dc3e78721003a03e400c82da803b003c00180b70f9e1c847c5821b003208ca00bc9e5122a038c16d400f801a000c00789e714b6245c00b8a0f016e1f3c390800f1e8e3fa451f4017801a003c48b89e7000602dc3ec8a2101ba283a006c003001e00740068a21001e051c507400d801e00744f38017000600341a281ed00a2273c0388a65011e283a00ec019002f000c05b87cf0e42003c4f28a5b002e287c00e89cd141a08cc16b821b00ea025402a80fc803b003c0748a5a802f003c52d8509002e297c0078a5b0006279405b87cf0e4227345068cf100aa086c03a8094802f003c52d800313ca02dc3e787210a3a28340808cf08007003c001801d002e279452d89cd13f228344f7835304561ce43f98ca71e5a1aac3b48a5e802f00640078016803b000c007801d0006003c0eb8a5a803b006400bc34d0115000e00b805f0a3a365c0014017801e288401a89fa802736940044011820e132a007c01100fe07d400e8061016e1f343bb87cf0f5a1c843cd800d002609b4014803b0cc63004857821b0446005c2888f51073e300c00780411b4a08bc923802f01f20fdc17585eb05b220f402d8491114d0106007801700c202dc3e787ad0076198c2888013003a0034857821b0f363d441cf8c0300fe07d4988822318021c84136896111463b0c3f0400f802e018405b87cf0f5a00ec33185110026007400690af04361e6c7a8839f180601fc0fa9311043a088c60080290cbe12d49a687210fb24c3407c8da500b22864020800f261a03643d7400f801e36143454017803a018405b87cf00224d34390801300ee05ec03080b70f9e1c8400e807b261a03e4009800d0f364d34008803b0cc600a432f87cd22de369c00b863f017a016461d407b8052004c030800d016e1f3c3cd8721269a0074008803b0cc601dc830807f03ea14b432188bd0ad62f740408bf700f61e52040c44f0cbe18fc0369071002d01de03b8a128077004400e8061016e1f3c9a68721002600ec048808100ee2f72040c0810122004448d4081803a024401d80290022018405b87cf0e420034009826d005e2f74476841719e231cc10e8d31022a286a01dc07f03ea007401d85bd254d00ee008801d00c202dc3e7872102da018405b87cf00220074390803b19e2284a01dc0f900760044009821b0102246a01dc061016e1f3c3b6807f03ea4504014865f0022007439087d9001a004c2968e210712027c01d80f9261a460204fcbd301ba027602c8a188077018400e80b7005200441c487d9002600ec06e8d310022289201dcf75141900a603f81f5003a018405b87cf0e421f34004803b19e2027404f80290a6e4a9a04fc09d00220e24527409d803a018405b87cf0e4200ec9a6801300ee0044331809d0e92018405b87cf0f3600342a0839f003a1f343138c44813b002426f8511123500ee0098061001a02dc3e780110076027450980918b7a024204ec00909be2422048c4c900c100ee050879b08320e7c7a88a12802300740088061001a02dc3e7821b08ba0e7c009803b01c9010606e880c802302fc03f852d0c86030c048801100821792008c643002601fc06180bf012214b4130809d0106102c204929520e2027c20880108123190c296801300fe034c030815d0cba4a1404888f91f12148c14682610812496c09740918026018403f82cd03ea007405b87cf001a14b43218595049e44241cf92d3012211743d8800909ea0534368810d131a0b9c3e984471491034e94281c8818702fc03f8061016e1f348b780130a5a190c069811101864a1455680d50b8a338428384e52061030e03f81f500c202dc3e7876d002603b4048c65d081605bc5da8f890186)))) (q (q (ReplayFast.packedGroup 6 0x20e403882b900f6029c01440098c36110431887568007000c4f280410006008c004809500163b7c358920f25c22a343a782d7022e02f2011c003141900260018a0d00160104001809500120d3c34d40098012008c0204009947a000e01a80550082000c38f872122de1d3c03d834f222e4d540e682b90a0e20042f04003808201ec00186b100160d3c01780250eaa05943e286650e9e4b843b987af02c6002408180510075002623882b5087e17a4a138008805f0d3c00c81a105ae06149868cf1044200ec33284dd00fa06a43fc81e7005e179c0b0403b8ea6445c9aa82bd0e360742017c66508c20ee42f94003808200d4001921b000605440d080852896002c04a808e80070e7c01780350076000a028c07f01760b5c08b403b806a00bc00c81a1010a015400c818f0342009401d8197020609a4124935c8077002c4b2400393ca03f405e80250016000c98c931709e2068410d8adf27d500be01286b10016017c01d808b015600ba011c00b004a017c73e805f004a002c011403b80be0094005807b00a2008e081834f03020e52005c0c300ae008c00581a10b82023405f803b02d601da01dc1a10b7a00a42e08663034202140ae8077205e1dac970803b163e23e431f82511e5a020201dc1a1010a40bc3b8875d0c62085c01d408d801606842de80290cba01249428057004617040028aad0302064406a80c10c5e171416b80a1011a02740bc81e30ce10236042808c81431254670850a811b1b5406040578046002c0d085bd0052198c02b8aad0322085c06a808b022a143c31785c5010a05ac817874b0ac5015e00581a10b82024201dcff1036a13b40b84023801606842de80290b82008c03b803b28960d340768091033214bc0a188df15cd00ee011800b0342170405e402380f600ec086803b147a00ec00581a10b7a00a4011811101f9008e01d80050016068406085bd0052008c1d881910e9e162c2e78383020d00ee002800b034216f4014865d155a01240c88181018200ec0978a1b020637d40e686c08077002c0d0803500470b5c22084531e8d002e01d80290b7e0234060800b01d2263c56686a5016e02442ac81910436008a005c019147a0064046803b005216fc06080bd021a015c005814701fa041c50680f3069e14bc0a580a1036d023601d80290b7e001400c80bc8077006451e808d0032366406082ab27d614740de811500761b1c3e48143073e35042ab41bd8182198c2208003020311b475482da811b42b406080e900f604040468034817733c405d82ee811b147485d8f470d8e1c7c0a192e10b760944130870902c602340c380a1005906be883900b097e44020b7d21502de460a0c6c2d50c6635fa0adc0251cfa0632087c19b1ded02ee03f81030115023605d810f030d01ce012896480a3009473e40079fd2001c073801582b60402003c0f903da0d140d780511a9e3d8400394530092070c00c920d260632e467d911d05f61782003c1ed068a06bc0e18ebd22d210bc215808d241a001c2ee801506ea104c69580728377003c23f41b993fa00744fd41b782c600220dac3e103e906ce1e881f483630f740fa41a7874607d20d1c3cf03e9067e1eb81f483370f6c0fa4195896a482a004c4d50011061e26c800882f7136c004414388160022087c40d001102ee22a80088143115c004407d8cbe0022031c01f021d016e02d839c80bf279408580d9076a2d3c00280c100be19740d4802501c60d3c93b80630011017e00280e301b20d3c1da8b4f0182017c3aa87f113ca042c318824d289e19ca02fc00501c603641a7805f0b8a009405d865f0012279405085e102165154283926d244d017e00280e3076a2d3c0d080c1028600244f280d9069e017c0d481111d4600a40bd82f304a23dfc2ed807c82f70d3c3aa920f24223cdc3f892e10bd619d425f8ad880bf03641a780c1004a017c9079211033648c20a1c65f000a038c1da8b4f018203641a780bb221a484205dc26d004a06a405d8094818305ec0a1818700c603020a1c0290b7a050a0c3c05f032a061c01441958b7e16f403a80e90341061e32e805f030e06842e080cb00e9061e6cc805e81830024060800502f701d42e08143876a0682060c66301b2038c1a793a1021502ee03a81a9002101b61a8874f048e0db2012c0c30176128c0bd80091eea197c75380b5004a113c0368fe9004207d406081430a1505ee26f8100816b128c59440258176064406186630c5e05440d0817b0042064401284e5030e00840fa857d0cde1fc43cd84f7016a41ea012c44f004207d42be8507116a386469683f7033a00a424185c7004905ee06180bb004207d40c88151034218bc00484df032a05ec0c3c5c503b105ee6e7906d0cdd054600c80c281bf00a40fa8191003203540d093270b8a176c6e789690f4d027604e80be81830d740bd8702817704042708034816b0d5c01440a583ea2eb45d5836302450266820865320a5023e4f28a0d1dce3b7a043c2d705aa023a02cc9e5033e2832006c2210b7a4cac96a839f0e4a10643cf8713010e42144dd8286800b0b2c743800500b21784006927901321c14142850306ee0544092400d92660016002800d014a02d409840a5814a00141a182cb0a1202ec0158ab90bc22fa42f240b5814a0014259400d868614240068238814b34c405280b509ea) (q (ReplayFast.packedGroup 6 0x2b4028931b063d02b617086110122046487d8dfa8157011c048832506460acc07140a5808e00c409f80a11f6e024405283230c1603a4057820e814b02f401880a1059d0146023803102760142045c1af02f5020e081802880c717040d24053810a36ba023c07700a5010e40889d68063010c88180a5008e00c40454047a206010c04180a5008e419c031800b0b0a4a3406040478b4a3a9490986b9008e001c01640838086003c0569103010600c688292d90061020e00580ab0106022a055c5a5008e001c11a40838bc2140c2178fb701060a742858ce10e6d018e0488062811702b488280ab00c6440c0488031086a0c5418c9225220e089c20f808b02e100c601890fc815b440c052c10f22090146071831e80574494893819b1df9001e01580b3001603349128007016602c4028813d0292033491280c7014a02b4013847f219206ec0d684fd02fa062406988b91335014600780b10166033c05780cd244a031c05280ad004e034402890c909fa17842ec800502fa02ec729891481a302cc06692250056002c003c267000d033604880a700c5001e00380c9a24e4494018911e816702cc00580c88167037c00580ad016605fc064c89d026102ce052850b015a02c427e8027025a02940ac80f9026202cc44e811300de283407389e5023e3ca205dc50b01cd000e770819b000502960668131014a002c44e40b3a2923c2c0cd914c814b029423f860300c6029c00780c9082a02bc05880d10bc217640a180a508fe180c03180ad075a1fac2e281cd244a04e407388b900aa29341b691f90e99029605680af028a018c048836500a703548774025a26e00948a5401b8166014a00bc01b002e014a04cc08f0175000e04c8002800f001c05240efa616000a025c007009503b60bb800281d7001c19a40e987e2000a073c00701dd0396003828081c7001ca4340df985a000a06cd1d100050356003822881a7001c6b240c5800e048a061c007023903060038326817f001c5cc40bd800e083205dd1e3000502de9e88002816b478400140ab8cb6000a053c32f000502862588002813f12ac001409d895e000a04bc6550005024e3278002812318f4001408f8c76000a046c4a50005022e00388c6810f001c5104081800e20da03fc007143101ee003890a80ef001c1ae4075800e276a039c007144901c60038a1e80d7001c51140678ca6000a031c6590005018600389c280bf12840014057800e280a00cc53b003101560038a1a803f000c00f89e70b7a278422081a9137a2764730834f1a460e6a028cd6f00050116001845b012a1384954890680874d8400140418952000a014c029147900d627980028053000c01484af000e4a3450c402993ea000c7a58a3c802b000c00f8a3e800f000c19880030052039c04a8045092a00540038a3d0882040200ac003005250a400a8035008a12544888a3914121f2404280338016292a003c007002a00d40148478802f1534075401580060d1401992b10086072c0f281270716000c1548331008a15bc90e8017002a055a019c0032562164c0194035826e000a019c0030bfe4ae2017d4330005005600183731b0e25f40af801500fa4fe427c402984e2000a012c19f1e0d008e01181b103463c0a011cf0d036644f200cc539206d00560e0819d00cd00462c48002801f3374001400d8b26000a005c01f00070034005809700050036006800b00063df403e802300c6024a006c00b00060f0401080190dfa05b4157800b00060f04010913b1e1606cc8a4400b801e002c0068988801f0034020400b801a003c005810d0a5e2832005c00b001a03f2007c00d13ca00345068023001a003c1a78106801f002c00680250342003c318810c801f1864001802f02c6407c39f87f90cca19cc2de84e5000a00a2006c00d0006008425180f72192140c00780151a0600440b940158006128c9c080f70042003406992850ae2178406285d7032218bc06f4011858a0a5c660400f8006008425185032702432400680d3028a053c79381bb0ece09ac1d68415023615c2006d285034200442e0800b001a042c01a800e801b004400184a30016068400a8029001a140c07b8ae701f209ac7934015800602d40058023002a012c072401583aa000a008c0030946002c0118075013e02d4008818301e20392008c023016e002c07680250342186433280dd0121002e02a8051002200540018033001617441084033800600840088051002a1bf40b6910700661f9c3018b1f042e16548a94033830a000c22d81131f5e05540a08f0b1fca00cc06b810900d61072028c0110316000a008c01500a2000c01480110342283496680bc80a30054020c023020d00ee318867309ca13a4037400f804a068430c800324ee003c2a48054806b008c071834f01b100be001800f0c3201bc0c384e502861a542de80288047000c7f480c2802b4f14001400b801e050c12d80058286003c0904003802a000c1a2803b006a00bc00a802300060cac04380950d620014005878d23920ba410d818f05f214340b7403b80fa012200ac015006a00bc005815a806b2794017c019000600140118231031e001c017834503da0124285814d1a7100be001834d0032000c00280230462063c0038f8d0032006c029814d1185008e02a8003000a002c0618019000e063c039800500c2) (ReplayFast.packedGroup 6 0x8c013802d02ce05a4274803b20961fc4390823305b600f4922402d89d24062013ce011171008e864806f0376058c07c805880371bf427286310ce61fc439082db01f202ea003c0070022348a003c00114c6001c31980010b8a006c136885f13d201ac16a8351004629a463385c9015a35cc8db80ab00b628443a7874d0c0a4d342458242804727a42958a1100d60d4443280b5156e246406e8775004629040298495251a2972011c0411651006e0008007002f27a403589d125ce008c52e4013974600d45cd4007800227f4002c03513f10006691800d0016171c001806913fe348c0018069000a00042e28013009201444188b29004e012c05b805116520f0c003852b152203ac2f040138006348c03480050002019403380510b8a27d441889fb010a2084016801700360f24027801304da044434180431e4500b62e2855d04623c54136852b005a1a0c0268f5c8027161483b819b20f100162e28d2300d202bc002807701aa3bf2002c0510bc210dc03b80d50191000e002800300e900160018d2300a24a344f240038b9618bc30e82d50066143c03680030af2004c1a880a900ba0012009c2d50c5e1874019850f00264f5c39690bd000600347ce8739150e1c7c3b1806d05e2171c2e2807301aa015c17f83011e5a33c4986823d01ae094412b82230b721c1c1fb83eb034e0e42009c00300a201b401982d50b8e10fc041807f00aa11fc23e8449089603e4049839f1f3203e42bc850f0c5e151c111821d01223bbc88c87250e3e0fac3d292e10e0e15949b88f2d00ad000e01980b10abe02e400186630026029c21f8055017a0e7c83d87a30e523bbc07c804108fd02f621f924709061c7c049916f1fce0bdc24591ea8027198c28782d50c3a18bc54393d719da1c7c3bc839f1dde03e4234807f0026121402a84951891000e05c80b10abe00cc28782d50c3a18bc05e866d05ee000c9eb877909260152001c0a700aa111c7f38093000606ea05ec0b905aa18bc05e872d0fe20c0402a80bf091619ca05fc0b9006602f43f8862f05aa1cb402a850f0c3a2a1c7ce871f1dde0ba407c80bf0a7e1e3205fd1eb0de613a43c580bb00fd02f601980b90c5e0b5430e850f27ae1c8477780f9014e015422380bb808206ea05cc0b100ba01b4019850f05aa18742e5862f06a200160568d7300b602ac3a793d709160012058c03305aa18740588351236e02a40ba818d0e5a1cbc390875125ca0dac29d82c9006102c601982d50c5e02bc058807f00aa02ce042801d0a1e05ac22085810cc633b2058c033015e007428782d50c3a18bc02a85650f4e1eac9eb86930606121c020914e815f171405a408d80aa111c220807f011a06ec049914f090e3f9a053c07f0107110402a406d80660b5430e92e70b820884392871f23921e7c3958a870612377421f839f0abe00748db878d08be01fc046847c806701b400580330c5e172c04180af23924b9410f805d0ac208f40538d7305aa18743ce8eef08e61092057c62f0b9600cc02e8561047a029c6b9835105aa18743a887f306da0dac7e280af0f1a09f4174871f0eae122c0708462815f0b5430e80af1dde1c7c3ab848b096e11d2057c193093d029e16a861d0e5a1a4c39093d70ff24b9477780db1f8a087c218846f0f22112422684ee81070d4416a861d077a46dc0c6872d0e5e1c843a892e506d609f43aa819310ae127a019c03300db002c043403380660d4416a861d0b9618bc0058857015a46dc6b9856100b613a42458a5b27ae02740368d0501f206ec041405b878e3fea002c2d500aa0d442e5862f014e00142af82ff109202b2002c0550c5e0d44053850f05aa18742e385cb0152017411e80ad1ae602bc2148ffb06d6088c272874f0e424f5c17580db00b6293c222844d000a28e2057c5cb00aa18bc1a880a7015201741e340ad8e5e1d44055c3c706d502a628782d506a218bc17f87310f4a1592053c50f05aa4b9c104871f0abe4ab2023c0470f75000e0a08002814b091400140938266000a048c1490005022e0a7800280d3029c00140678126000a028c0670005011e0a280028073000c0a9800e8063143c018821d044600e4110835105aa18cc30e83c700ba42f41de872d0e624f5c3d282bd0aca1a2429d809b08c212dc271403985aa18cc30e842724321fc43f9872127ae1cbc7778d7308e610ca018c50f06a20b54319861d283e3f147418e67043a08841118030805f143c1a882d50c66088c110821d0c3a00bc7fd8fc51d06399c018c7f10e423bbc2398718805f1ffc287835100620dac1b6802f0b7a48f4211849e80630b54319861d0e9e1d449eb872f1ae6122c488402f86a20b54319861d12124dec90c87f10e424d346b884bd081e036c777402580060274285814f0261001e01080410152001c5944023813a01a200bc0030262019c0118024800700c404e802f002e011c09580a5024a00e4001842b1a66105408d80be800700c400b81350142011c0528f9f017204ec094812b000500e60238017025613f40188135014202947cf80b9027604a4001c00b00061044027830b00a1000e0238031014203bc881800300723d4a028c08b032a048200bc0310142029405c80470062028405280ef024a0104048805102ae005c02481ab00620284052812500a2055c20a8393001611ea028c0470156))) (q (ReplayFast.packedGroup 5 0x24002801f0c3a00041df81f8802f027400c4003802a003c04e8002802b000400a800114c601a4003801100120214034801f000227f442f82d5004618cc90c941d201e005c08280ff0fe201e400d84dd0886144c6b64003800628f200cc003012900560018a408027000400940118022245c0348003002200a400f810309c20004004801500322e6c81487270ee611b42208c8e8033000c0008009002200a400a8019006a2e8a00cc01f05aa1b541cf8024802b12540078caf00d24a345d14011801200440348003000200a400f891913fa040c0114011801e0274001802900060254007849501da007c0428011002a246c0818019014500560018085012a003c24a801f0b7a028c64f8e608023000c04a91a5003e246c36a82d500d227fa002c069000900260438001001201ac00f8003002203b40478097092a01fc039807b0b7a138408184f08013021c00f8015007203b4039808100ae144416b800901f200fc6f380608013000c03f800905d500560358001804e007400f80150016000403489fa8003002c42b8087000209b490c941d0fe21c848148eef122e00f407f80790112110c01040278006007400f861d0c5e00040058087139e01a44fd80c527aa50743f1827d039a484404a809d0a1500560018015003b000c00e802880130154004871e803b007c000862f003a14b42ad8069004e06e4042802b04d246944df89ff0cba032c48383b10fe20392015c0690089009e034800d01422f044fc401d80020074050850f003e009c015802d08820154a0e80230a76118404d402d842a008403d944b00e100ae29e941d10c201c2013c50f00560824013402b800218dc16a861d0d5d009e00680010886110404689c90056507200ec50f003e007404281f1004e000402a89c900425074221802b804601e4081802e804f18dc00f82d5016500860008f9d28b1007e00f801113d201d400f80510c5e00044ec8ecd039a142c4f2401f8006002c01689df13ce02144f0816b0c62007c013902f0ed645bc2ee85c5004219c200fc00313be27944f084410c6200b40b580750016279c04289bd0b82381c730802b00fa13844f480ed120a007c4f5402d801a279404f8bc08057143c00e80010a821e642b140278006277c26e84e100fa032c482402386a23bbc0ba871f22de1cac90c8fc50002109c235803718821732010d47700e9006e0fd80f4800701a406a8077003600840138039149a008c00580028047017c011400380aa28345c789e5191e18cc00180fb1c663b3439187f901ba00c2013c01b2192292200dc01b00ee01040238023811600aa00dd0c9141a01dc22d801b0082) (q (ReplayFast.packedGroup 2 0x3fd2002c00b0011000e005801501da000c0028017003201a4532801f0026002430e800103f216fc4e74005802a003c05280108007007c0018085002a003c24a8011000a01e437b876f09ba03b400b82d30b7a297a00bc035002900160018085002a003c24a801f000a005c0314005802a003c00b801501da) (ReplayFast.packedGroup 0 0x500060264000800b0006297435d800d01b2001c2f282b90186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37777 : (runProg 6 (evenMask 217) (s37777,get4 s37777 0) p37777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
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
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h28 h30 h35 h48 h63 h64 h76 h84 h90 h93 h99 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37777 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4050 u20 20) u84 84),Z7337,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z5100 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1895 u38 38),Z5590,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2955 121),(R Z6384 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4227 u48 48),Z7562,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5204 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2186,Z5774,Z2186,Z2186⟩,⟨Z3322,Z6588,Z3322,Z3322⟩⟩,⟨⟨Z458,Z4715,(R (R (R Z7748 u28 28) u35 35) u99 99),Z458⟩,⟨(R Z1364 u28 28),(R (R Z5330 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2487,Z6024,Z2487,Z2487⟩,⟨Z3505,Z6852,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u93 93),Z4992,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1649,(R Z5464 u107 107),Z1649,Z1649⟩,⟨Z2680,Z6202,Z2680,Z2680⟩,⟨Z3735,Z7064,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4114,(R (R Z7379 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5121 u20 20) u84 84),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z5621 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6430 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4375 u93 93),Z7619,(R u102 Z293 102)⟩,⟨(R Z1127 u118 118),(R Z5231 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2280,(R Z5817 u48 48),Z2280,Z2280⟩,⟨Z3359,(R (R Z6650 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z517 u12 12),Z4922,Z7773,(R Z517 u12 12)⟩,⟨Z1389,(R (R Z5354 u90 90) u107 107),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R (R Z6076 u35 35) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z6891 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z681,(R Z5025 u107 107),Z681,Z681⟩,⟨Z1714,(R Z5492 u48 48),Z1714,Z1714⟩,⟨Z2732,Z6246,Z2732,Z2732⟩,⟨Z3782,(R Z7131 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4142 u20 20) u84 84),(R (R (R Z7446 u28 28) u35 35) u99 99),(R u1 Z45 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5152 u20 20) u84 84),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u57 Z2086 57),Z5664,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6484,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4422,(R (R Z7669 u35 35) u99 99),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),Z5269,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2316 u61 61),Z5930,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3417,Z6715,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z582 76),(R Z4944 u90 90),Z7804,(R u76 Z582 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5390 u48 48) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2581,Z6124,Z2581,Z2581⟩,⟨Z3606,(R (R Z6939 u35 35) u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),(R (R Z5525 u48 48) u93 93),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 Z2790 62),Z6292,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,(R (R Z7195 u35 35) u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4170 u20 20) u84 84),Z7508,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R (R (R Z5176 u20 20) u48 48) u84 84),Z1056,Z1056⟩,⟨Z2143,(R Z5691 u48 48),Z2143,Z2143⟩,⟨(R u62 Z3189 62),(R Z6546 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4555 u107 107),(R (R Z7714 u35 35) u99 99),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z5296 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2367 62),(R Z5990 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R (R Z6786 u35 35) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z598 76),(R Z4969 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5426 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2626,Z6164,Z2626,Z2626⟩,⟨Z3665,(R (R (R Z7017 u35 35) u99 99) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z794,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z794,Z794⟩,⟨(R Z1839 u35 35),(R (R Z5559 u48 48) u93 93),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6336,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3874,(R (R (R Z7273 u35 35) u99 99) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4067 u93 93),(R Z7353 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1903 102),Z5594,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2959 121),Z6394,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4259 u90 90) u93 93),Z7582,(R Z268 u8 8)⟩,⟨Z1103,Z5212,Z1103,Z1103⟩,⟨Z2196,(R (R Z5789 u48 48) u107 107),Z2196,Z2196⟩,⟨Z3326,(R Z6610 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R (R Z7752 u28 28) u35 35) u99 99),(R Z462 u12 12)⟩,⟨Z1369,(R (R Z5334 u90 90) u93 93),Z1369,Z1369⟩,⟨(R (R Z2505 u104 104) u128 128),Z6040,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3522,(R (R Z6865 u35 35) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z654,Z4996,Z654,Z654⟩,⟨(R Z1657 u128 128),Z5468,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2697 120),(R Z6214 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3742,(R (R Z7075 u35 35) u99 99),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4124 u20 20) u84 84),(R Z7388 u104 104),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R (R Z5128 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1998 u35 35),Z5627,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u57 Z3020 57),Z6440,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4386 u93 93) u107 107),Z7627,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5238 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),Z5824,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,Z6660,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z522 76),Z4927,(R (R Z7779 u35 35) u99 99),(R u76 Z522 76)⟩,⟨Z1393,(R Z5361 u90 90),Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z6086,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z6918,Z3570,Z3570⟩⟩,⟨⟨Z692,Z5031,Z692,Z692⟩,⟨Z1732,(R Z5509 u93 93),Z1732,Z1732⟩,⟨(R Z2741 u61 61),(R Z6256 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3789,(R (R Z7152 u35 35) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4153 u20 20) u84 84) u107 107),Z7457,(R u65 Z65 65)⟩,⟨Z961,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),Z961,Z961⟩,⟨(R u57 Z2097 57),Z5670,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6508 u35 35) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4443 u48 48),Z7682,(R u71 Z362 71)⟩,⟨Z1222,Z5273,Z1222,Z1222⟩,⟨(R Z2321 u61 61),Z5960,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z6727,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z586 76),(R Z4952 u93 93),(R (R (R Z7824 u35 35) u99 99) u104 104),(R u76 Z586 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5397 u48 48) u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2585,Z6136,Z2585,Z2585⟩,⟨Z3611,Z6965,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R (R Z5542 u93 93) u107 107),Z1762,Z1762⟩,⟨(R u63 Z2839 63),Z6302,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3841,Z7221,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4176 u20 20) u84 84),(R Z7525 u28 28),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1074 u93 93),(R (R Z5183 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2154,Z5703,Z2154,Z2154⟩,⟨(R u126 Z3206 126),(R Z6554 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4594 u48 48) u107 107),Z7727,(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5313 u90 90) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 Z2413 63),Z5998,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,(R (R Z6811 u35 35) u99 99),Z3471,Z3471⟩⟩,⟨⟨Z618,(R Z4974 u93 93),Z618,Z618⟩,⟨Z1614,Z5433,Z1614,Z1614⟩,⟨Z2646,Z6172,Z2646,Z2646⟩,⟨Z3696,Z7024,Z3696,Z3696⟩⟩,⟨⟨Z798,(R (R (R Z5083 u20 20) u84 84) u90 90),Z798,Z798⟩,⟨Z1864,(R Z5564 u93 93),Z1864,Z1864⟩,⟨(R u57 Z2940 57),Z6350,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,(R Z7278 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),(R Z7359 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1957 102),(R Z5610 u48 48),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2963 121),Z6404,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z4283 u90 90),(R Z7596 u28 28),(R (R Z273 u8 8) u38 38)⟩,⟨Z1110,Z5218,Z1110,Z1110⟩,⟨(R Z2213 u35 35),(R (R Z5797 u48 48) u107 107),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3337,(R (R Z6632 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7756 u28 28),(R u76 Z477 76)⟩,⟨Z1374,(R (R Z5343 u90 90) u107 107),Z1374,Z1374⟩,⟨(R u57 Z2512 57),Z6054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,Z6871,Z3530,Z3530⟩⟩,⟨⟨Z663,(R Z5014 u48 48),Z663,Z663⟩,⟨(R Z1680 u35 35),(R Z5475 u107 107),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2706,Z6230,Z2706,Z2706⟩,⟨Z3754,Z7091,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4132 u20 20) u84 84),(R (R Z7416 u35 35) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5132 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5633 u48 48),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6452,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4393 u48 48) u93 93),(R Z7643 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5242,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2288 76),(R Z5839 u48 48),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3384,(R Z6680 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z574 76),Z4931,(R Z7787 u104 104),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),(R Z5376 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2563,Z6106,Z2563,Z2563⟩,⟨Z3577,(R (R Z6925 u35 35) u99 99),Z3577,Z3577⟩⟩,⟨⟨(R Z702 u110 110),(R Z5037 u48 48),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u102 Z1743 102),(R (R Z5514 u48 48) u93 93),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2761,(R (R Z6268 u35 35) u99 99),Z2761,Z2761⟩,⟨Z3806,(R (R Z7156 u35 35) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4161 u20 20) u48 48) u84 84),(R (R (R Z7469 u35 35) u99 99) u104 104),(R u65 Z69 65)⟩,⟨Z1023,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5678 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,Z6524,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),Z4474,(R (R (R Z7690 u28 28) u35 35) u99 99),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5285 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2339,Z5968,Z2339,Z2339⟩,⟨Z3443,Z6742,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z590 76),Z4958,(R (R Z7829 u35 35) u99 99),(R u76 Z590 76)⟩,⟨(R u63 Z1560 63),(R Z5410 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2602,Z6146,Z2602,Z2602⟩,⟨Z3616,(R Z6992 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R Z5068 u20 20) u84 84),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1831,(R Z5546 u93 93),Z1831,Z1831⟩,⟨(R u120 Z2854 120),(R Z6312 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3860,(R Z7253 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4191 u90 90),Z7535,(R u76 Z185 76)⟩,⟨Z1079,(R (R Z5194 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2161,(R Z5756 u107 107),Z2161,Z2161⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6564 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4623 u48 48),(R Z7735 u28 28),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z5318 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2429,Z6008,Z2429,Z2429⟩,⟨Z3488,Z6825,Z3488,Z3488⟩⟩,⟨⟨(R Z625 u15 15),Z4981,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1633,Z5437,Z1633,Z1633⟩,⟨(R Z2662 u99 99),Z6182,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3712,Z7032,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5089 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1868 u99 99),(R (R Z5570 u48 48) u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u57 Z2947 57),Z6358,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7297 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,Z7367,(R u65 Z23 65)⟩,⟨Z859,(R (R Z5117 u20 20) u84 84),Z859,Z859⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z5615,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6424 u35 35) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4315 u93 93),Z7606,(R u102 Z289 102)⟩,⟨Z1119,(R Z5225 u93 93),Z1119,Z1119⟩,⟨Z2245,(R Z5803 u107 107),Z2245,Z2245⟩,⟨Z3352,(R (R Z6642 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4916 u20 20) u84 84),(R Z7766 u28 28),(R Z491 u90 90)⟩,⟨Z1384,(R Z5347 u90 90),Z1384,Z1384⟩,⟨(R u57 Z2522 57),(R Z6064 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,Z6879,Z3547,Z3547⟩⟩,⟨⟨(R Z677 u30 30),(R Z5021 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1703 65),Z5486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2722,Z6238,Z2722,Z2722⟩,⟨Z3775,Z7112,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4138 u20 20) u84 84),Z7430,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5148 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z5641,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3034 57),(R (R Z6468 u35 35) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4405 u93 93),(R Z7651 u28 28),(R u71 Z327 71)⟩,⟨Z1182,Z5250,Z1182,Z1182⟩,⟨Z2297,Z5858,Z2297,Z2297⟩,⟨Z3390,Z6694,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4938 u90 90) u93 93),(R (R Z7799 u35 35) u99 99),(R u76 Z578 76)⟩,⟨Z1464,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1464,Z1464⟩,⟨Z2572,Z6116,Z2572,Z2572⟩,⟨Z3593,Z6931,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z736 71),Z5045,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1750 102),(R Z5519 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2769 u118 118),(R Z6276 u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3824,Z7162,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4166 u20 20) u84 84),Z7476,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u23 23),(R (R Z5170 u20 20) u84 84),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z2131 u107 107),Z5685,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u128 128),(R Z6538 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4505,Z7701,(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5290,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2346 u110 110),Z5980,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3451,Z6758,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z594 76),Z4962,Z7838,(R u76 Z594 76)⟩,⟨Z1585,(R (R Z5422 u93 93) u107 107),Z1585,Z1585⟩,⟨(R Z2612 u118 118),Z6154,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3632,(R (R Z7002 u35 35) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z787,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z787,Z787⟩,⟨Z1835,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1835,Z1835⟩,⟨(R Z2877 u127 127),(R (R Z6324 u35 35) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3864,Z7259,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R (R Z7548 u35 35) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,(R Z5200 u90 90),Z1086,Z1086⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨Z3317,Z6578,Z3317,Z3317⟩⟩,⟨⟨Z440,(R Z4665 u48 48),(R Z7739 u28 28),Z440⟩,⟨Z1359,(R Z5322 u90 90),Z1359,Z1359⟩,⟨(R (R Z2450 u107 107) u127 127),Z6016,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3498,(R Z6842 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z638,Z4985,Z638,Z638⟩,⟨Z1640,(R Z5445 u107 107),Z1640,Z1640⟩,⟨Z2666,Z6192,Z2666,Z2666⟩,⟨Z3718,Z7055,Z3718,Z3718⟩⟩,⟨⟨Z811,(R (R (R Z5095 u20 20) u48 48) u84 84),Z811,Z811⟩,⟨Z1885,(R Z5579 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R (R Z6374 u35 35) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3886,(R (R Z7313 u35 35) u99 99),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4051 u20 20) u84 84),Z7339,(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1899 102),(R Z5591 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2956 121),Z6386,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4237,Z7563,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5206 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2187 u110 110),Z5775,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨Z459,(R (R Z4904 u20 20) u84 84),(R (R (R (R Z7749 u28 28) u35 35) u99 99) u104 104),Z459⟩,⟨(R Z1365 u28 28),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6026,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3517,(R (R Z6856 u35 35) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R Z651 u93 93),(R Z4993 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1654 u128 128),Z5465,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2693 120),(R (R Z6206 u35 35) u99 99),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3737,Z7068,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4115,(R Z7383 u104 104),(R u65 Z29 65)⟩,⟨Z884,(R (R Z5122 u20 20) u84 84),Z884,Z884⟩,⟨(R u7 Z1992 7),(R Z5623 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6432 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R Z4381 u93 93),Z7620,Z294⟩,⟨(R Z1128 u118 118),(R Z5233 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u76 Z2281 76),(R Z5818 u48 48),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,(R (R Z6652 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4923 u93 93),(R (R Z7776 u35 35) u99 99),(R (R Z518 u12 12) u15 15)⟩,⟨Z1390,(R Z5355 u90 90),Z1390,Z1390⟩,⟨(R u121 Z2544 121),Z6077,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R (R Z6894 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨Z683,(R Z5027 u107 107),Z683,Z683⟩,⟨Z1715,Z5494,Z1715,Z1715⟩,⟨Z2735,Z6248,Z2735,Z2735⟩,⟨Z3783,(R Z7133 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4143 u20 20) u84 84),(R Z7447 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5153 u20 20) u84 84),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u57 Z2089 57),(R Z5665 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6492,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R Z7673 u104 104),(R u71 Z332 71)⟩,⟨Z1210,(R Z5270 u48 48),Z1210,Z1210⟩,⟨(R Z2318 u61 61),Z5954,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,Z6716,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4945 u48 48) u90 90),Z7814,(R u76 Z583 76)⟩,⟨(R u126 Z1541 126),(R Z5391 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2582,Z6126,Z2582,Z2582⟩,⟨Z3608,Z6940,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5060 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),(R Z5526 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6294,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3837,Z7196,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4171 u20 20) u84 84),Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5178 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2145,Z5696,Z2145,Z2145⟩,⟨(R u62 Z3191 62),(R Z6548 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4567,(R Z7718 u104 104),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5992 u28 28),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3458,Z6787,Z3458,Z3458⟩⟩,⟨⟨Z599,(R Z4971 u93 93),Z599,Z599⟩,⟨(R Z1604 u127 127),(R Z5427 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u35 35),Z6166,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3683,(R (R Z7018 u35 35) u99 99),Z3683,Z3683⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1858,(R Z5560 u93 93),Z1858,Z1858⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6340,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3875,(R (R Z7274 u35 35) u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R (R (R Z7355 u28 28) u35 35) u99 99),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1905 102),Z5596,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2960 121),Z6398,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4263 u90 90),(R Z7591 u28 28),(R (R Z269 u8 8) u38 38)⟩,⟨Z1104,(R Z5213 u107 107),Z1104,Z1104⟩,⟨Z2202,(R Z5790 u107 107),Z2202,Z2202⟩,⟨Z3327,Z6614,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4908 u20 20) u84 84),(R (R (R Z7753 u28 28) u35 35) u99 99),(R u76 Z467 76)⟩,⟨Z1370,(R (R Z5338 u90 90) u93 93),Z1370,Z1370⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6044,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3524,(R (R Z6866 u35 35) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z656,Z4998,Z656,Z656⟩,⟨(R Z1658 u128 128),Z5469,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2698 120),Z6218,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3747,Z7076,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7394,(R u65 Z33 65)⟩,⟨Z897,(R (R (R Z5129 u20 20) u84 84) u107 107),Z897,Z897⟩,⟨(R u71 Z2018 71),Z5628,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6446,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4387 u93 93) u107 107),Z7629,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5239,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,Z5826,Z2285,Z2285⟩,⟨Z3378,Z6664,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z525 76),(R Z4928 u107 107),(R (R Z7780 u35 35) u99 99),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),(R (R Z5373 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2551 121),Z6092,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6919,Z3572,Z3572⟩⟩,⟨⟨Z695,Z5032,Z695,Z695⟩,⟨(R Z1734 u38 38),(R Z5511 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2743 u61 61),Z6258,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3792,(R (R (R Z7153 u35 35) u99 99) u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7458,(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2099 57),(R (R Z5673 u48 48) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6512,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4445,Z7683,(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),Z5275,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2332,Z5962,Z2332,Z2332⟩,⟨Z3428,Z6732,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z587 76),Z4953,(R (R (R Z7825 u35 35) u99 99) u104 104),(R u76 Z587 76)⟩,⟨Z1553,(R (R Z5398 u48 48) u90 90),Z1553,Z1553⟩,⟨Z2586,Z6138,Z2586,Z2586⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩,⟨⟨Z754,(R (R Z5065 u20 20) u84 84),Z754,Z754⟩,⟨Z1818,(R Z5543 u93 93),Z1818,Z1818⟩,⟨(R u63 Z2842 63),Z6304,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3854,Z7232,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4182 u20 20) u84 84),(R Z7527 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1075 u93 93),(R (R Z5185 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2157,(R Z5753 u107 107),Z2157,Z2157⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6558 u28 28),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4595 u48 48) u107 107),Z7728,(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5314 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 Z2415 63),(R (R Z6002 u35 35) u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3472,Z6812,Z3472,Z3472⟩⟩,⟨⟨(R Z620 u15 15),(R Z4975 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5434 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6174,Z2652,Z2652⟩,⟨Z3707,Z7026,Z3707,Z3707⟩⟩,⟨⟨Z799,(R (R (R Z5084 u20 20) u84 84) u90 90),Z799,Z799⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5566 u48 48) u93 93),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u57 Z2941 57),Z6352,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,Z7289,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4087 u107 107),(R Z7361 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5611,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2964 121),Z6408,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4289 u90 90),Z7599,(R u102 Z286 102)⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨(R Z2215 u35 35),(R (R Z5798 u48 48) u107 107),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3339,(R (R (R Z6634 u35 35) u99 99) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4913 u20 20) u84 84),(R Z7763 u28 28),(R u76 Z479 76)⟩,⟨Z1375,(R Z5344 u90 90),Z1375,Z1375⟩,⟨(R u57 Z2515 57),Z6056,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,Z6873,Z3531,Z3531⟩⟩,⟨⟨Z665,Z5015,Z665,Z665⟩,⟨(R u65 Z1692 65),(R Z5479 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2709 120),Z6232,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3756,(R (R Z7100 u35 35) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4133 u20 20) u84 84) u93 93),Z7417,(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R Z5133 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),(R Z5634 u48 48),(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6456 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4395 u48 48) u93 93),(R Z7646 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5243,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u107 107),(R Z5841 u48 48),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,(R Z6682 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z575 76),Z4933,Z7791,(R u76 Z575 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5377 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2564,Z6108,Z2564,Z2564⟩,⟨Z3579,Z6926,Z3579,Z3579⟩⟩,⟨⟨(R Z703 u110 110),(R Z5038 u48 48),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u102 Z1744 102),(R Z5515 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2764,Z6269,Z2764,Z2764⟩,⟨Z3809,(R Z7158 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R Z7470 u35 35) u99 99),(R u65 Z70 65)⟩,⟨Z1032,(R (R (R Z5165 u20 20) u48 48) u84 84),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z5680 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3117,Z6532,Z3117,Z3117⟩⟩,⟨⟨(R Z386 u104 104),(R Z4478 u107 107),(R Z7691 u28 28),(R Z386 u104 104)⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨(R Z2342 u110 110),Z5972,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3445,(R Z6743 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z591 76),(R Z4959 u48 48),(R (R Z7830 u35 35) u99 99),(R u76 Z591 76)⟩,⟨(R u63 Z1566 63),(R Z5418 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2607 u118 118),Z6148,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3619,(R (R (R Z6994 u28 28) u35 35) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R (R Z5069 u20 20) u84 84),(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨Z1832,(R Z5547 u93 93),Z1832,Z1832⟩,⟨(R u120 Z2855 120),Z6314,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3861,(R Z7254 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4195,Z7536,(R Z190 u84 84)⟩,⟨Z1080,(R Z5195 u90 90),Z1080,Z1080⟩,⟨Z2162,(R Z5757 u107 107),Z2162,Z2162⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6568 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4643,(R (R Z7736 u28 28) u104 104),(R u65 Z430 65)⟩,⟨Z1352,(R Z5319 u90 90),Z1352,Z1352⟩,⟨Z2431,(R Z6010 u104 104),Z2431,Z2431⟩,⟨Z3489,(R (R Z6832 u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z626,(R Z4982 u107 107),Z626,Z626⟩,⟨Z1634,Z5438,Z1634,Z1634⟩,⟨(R Z2663 u99 99),Z6184,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3713,Z7033,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5090 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5573 u93 93),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6362 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3883,(R (R Z7300 u35 35) u99 99),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4093 u48 48),(R (R Z7370 u35 35) u99 99),(R u65 Z25 65)⟩,⟨Z864,(R (R (R Z5118 u20 20) u84 84) u107 107),Z864,Z864⟩,⟨Z1977,(R Z5617 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6425,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,Z4319,(R (R (R Z7613 u35 35) u99 99) u104 104),Z290⟩,⟨(R Z1124 u118 118),(R Z5227 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2250,(R Z5805 u107 107),Z2250,Z2250⟩,⟨Z3353,(R (R Z6644 u35 35) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R Z4917 u20 20) u84 84),(R Z7767 u28 28),Z493⟩,⟨Z1385,(R Z5348 u90 90),Z1385,Z1385⟩,⟨(R u121 Z2535 121),Z6068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z6880,Z3548,Z3548⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5022 u48 48) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5488 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2723,Z6240,Z2723,Z2723⟩,⟨Z3776,Z7114,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4139 u20 20) u84 84),(R (R Z7437 u35 35) u99 99),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5149 u20 20) u84 84),Z917,Z917⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z5643,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6472,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4407 u93 93),Z7654,(R u71 Z328 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5251 u48 48),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2299,Z5898,Z2299,Z2299⟩,⟨Z3412,Z6698,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z579 76),(R Z4939 u90 90),(R (R Z7800 u35 35) u99 99),(R u76 Z579 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5384 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2573,Z6118,Z2573,Z2573⟩,⟨Z3594,Z6932,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z739 71),Z5052,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1751 102),(R Z5522 u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2770 u118 118),Z6278,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3825,(R Z7163 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),Z7483,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u23 23),(R (R (R Z5172 u20 20) u48 48) u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2136,(R Z5687 u48 48),Z2136,Z2136⟩,⟨(R Z3123 u128 128),(R (R (R Z6542 u28 28) u35 35) u99 99),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4506,(R (R Z7705 u35 35) u99 99),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5292 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨Z3452,Z6764,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z595 76),Z4964,(R Z7845 u104 104),(R u76 Z595 76)⟩,⟨(R Z1600 u93 93),(R Z5423 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2613,Z6158,Z2613,Z2613⟩,⟨Z3635,Z7003,Z3635,Z3635⟩⟩,⟨⟨Z788,(R (R (R Z5075 u20 20) u84 84) u90 90),Z788,Z788⟩,⟨Z1836,(R (R Z5553 u93 93) u107 107),Z1836,Z1836⟩,⟨(R u120 Z2911 120),Z6326,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3866,Z7261,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,(R Z7552 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5201 u48 48) u90 90),Z1088,Z1088⟩,⟨Z2177,(R Z5768 u48 48),Z2177,Z2177⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨Z446,(R Z4667 u48 48),(R Z7740 u28 28),Z446⟩,⟨Z1361,(R Z5325 u90 90),Z1361,Z1361⟩,⟨(R Z2451 u127 127),Z6018,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3500,(R Z6844 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z646 u93 93),Z4986,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1643,(R Z5447 u48 48),Z1643,Z1643⟩,⟨Z2668,(R Z6196 u28 28),Z2668,Z2668⟩,⟨Z3719,(R Z7058 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5096 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5582 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R (R Z6376 u35 35) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7314,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u90 90),Z7347,(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u102 Z1900 102),Z5592,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2957 121),Z6390,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4245,Z7572,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5208 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2188 u110 110),Z5779,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3324,(R (R Z6602 u35 35) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z460,(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R (R Z7750 u28 28) u35 35) u99 99),Z460⟩,⟨(R Z1366 u28 28),(R (R Z5332 u90 90) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6028,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3519,(R (R Z6863 u35 35) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z652,Z4994,Z652,Z652⟩,⟨(R Z1655 u128 128),(R Z5466 u48 48),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2694,(R (R Z6208 u35 35) u99 99),Z2694,Z2694⟩,⟨Z3739,Z7069,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4121 u20 20) u84 84),Z7384,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R (R Z5123 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5625 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6434,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),(R Z4383 u93 93),Z7621,(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5235,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2282,(R Z5819 u48 48),Z2282,Z2282⟩,⟨Z3373,(R Z6653 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z519 u15 15),Z4924,(R (R (R Z7777 u35 35) u99 99) u104 104),(R Z519 u15 15)⟩,⟨Z1391,(R (R Z5356 u48 48) u90 90),Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨Z686,(R Z5029 u48 48),Z686,Z686⟩,⟨Z1720,Z5495,Z1720,Z1720⟩,⟨Z2738,Z6252,Z2738,Z2738⟩,⟨Z3784,Z7139,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4150 u20 20) u84 84),(R Z7449 u28 28),(R u65 Z63 65)⟩,⟨(R Z943 u23 23),(R (R Z5155 u20 20) u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2091 57),Z5666,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3079,Z6500,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z333 71),(R Z4435 u107 107),Z7675,(R u71 Z333 71)⟩,⟨(R u120 Z1212 120),Z5271,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2319 u61 61),Z5956,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3424,(R (R Z6724 u35 35) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z584 76),(R Z4947 u90 90),(R (R Z7822 u35 35) u99 99),(R u76 Z584 76)⟩,⟨(R u126 Z1542 126),(R Z5392 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2583,(R Z6130 u28 28),Z2583,Z2583⟩,⟨Z3609,Z6942,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5061 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),(R Z5528 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2825,Z6296,Z2825,Z2825⟩,⟨Z3839,(R (R Z7208 u35 35) u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4172 u20 20) u84 84),(R Z7522 u28 28),Z141⟩,⟨Z1072,(R (R Z5179 u20 20) u84 84),Z1072,Z1072⟩,⟨Z2147,Z5698,Z2147,Z2147⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6550 u28 28) u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4583,Z7720,(R u1 Z405 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5303,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨Z3469,(R (R Z6799 u35 35) u99 99),Z3469,Z3469⟩⟩,⟨⟨Z606,(R (R Z4972 u48 48) u93 93),Z606,Z606⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5429 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2637 u35 35),Z6168,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3689,(R (R Z7019 u35 35) u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1859,(R Z5561 u93 93),Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6342,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3876,(R (R Z7275 u35 35) u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4081,(R Z7356 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,(R Z5608 u107 107),Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z6400,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4275 u90 90),(R Z7593 u28 28),(R (R Z270 u8 8) u38 38)⟩,⟨Z1105,(R Z5215 u48 48),Z1105,Z1105⟩,⟨Z2208,(R Z5792 u107 107),Z2208,Z2208⟩,⟨Z3328,Z6622,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4909 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),(R u76 Z470 76)⟩,⟨Z1372,(R Z5340 u90 90),Z1372,Z1372⟩,⟨Z2507,Z6046,Z2507,Z2507⟩,⟨Z3525,(R (R Z6867 u35 35) u99 99),Z3525,Z3525⟩⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨(R u120 Z2703 120),Z6224,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3749,(R (R Z7088 u35 35) u99 99),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7404 u35 35) u99 99),(R u65 Z34 65)⟩,⟨Z909,(R (R Z5130 u20 20) u84 84),Z909,Z909⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6448,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4391 u93 93),Z7637,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5240 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2286 76),Z5833,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩,⟨⟨(R Z545 u107 107),Z4929,(R Z7782 u104 104),(R Z545 u107 107)⟩,⟨Z1427,(R Z5374 u90 90),Z1427,Z1427⟩,⟨Z2560,Z6100,Z2560,Z2560⟩,⟨Z3574,(R Z6922 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z700 u110 110),Z5034,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u102 Z1739 102),(R (R Z5512 u93 93) u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2744 u61 61),Z6260,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3803,(R (R Z7154 u35 35) u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R Z7461 u35 35) u99 99),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2100 57),(R Z5674 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6518,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4448,Z7684,(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),(R (R Z5278 u48 48) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2334,Z5964,Z2334,Z2334⟩,⟨Z3430,Z6733,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z588 76),Z4956,(R (R Z7827 u35 35) u99 99),(R u76 Z588 76)⟩,⟨Z1554,(R (R Z5401 u48 48) u90 90),Z1554,Z1554⟩,⟨Z2589,(R (R Z6142 u35 35) u99 99),Z2589,Z2589⟩,⟨Z3614,Z6978,Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R (R Z5066 u20 20) u48 48) u84 84),Z758,Z758⟩,⟨Z1829,(R (R Z5544 u48 48) u93 93),Z1829,Z1829⟩,⟨(R (R Z2848 u23 23) u56 56),Z6308,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3858,Z7242,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4183 u20 20) u84 84),(R (R Z7532 u35 35) u99 99),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1076,(R (R Z5188 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2159,(R (R Z5754 u48 48) u107 107),Z2159,Z2159⟩,⟨(R u63 Z3231 63),(R Z6560 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4605 u107 107),Z7729,(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R Z5315 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2418 63),(R (R Z6004 u35 35) u99 99),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3473,(R (R Z6822 u35 35) u99 99),Z3473,Z3473⟩⟩,⟨⟨(R Z621 u15 15),(R Z4977 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6176,Z2657,Z2657⟩,⟨Z3708,(R Z7027 u104 104),Z3708,Z3708⟩⟩,⟨⟨Z800,(R (R (R Z5086 u20 20) u84 84) u90 90),Z800,Z800⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5567 u48 48) u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u57 Z2945 57),Z6354,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,Z7293,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u107 107),Z7364,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5612,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨Z2965,(R Z6412 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z287,(R Z4291 u90 90),Z7601,Z287⟩,⟨Z1114,(R Z5222 u93 93),Z1114,Z1114⟩,⟨Z2242,(R (R Z5800 u48 48) u107 107),Z2242,Z2242⟩,⟨Z3341,(R (R (R Z6636 u35 35) u99 99) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4914 u20 20) u48 48) u84 84),(R Z7764 u28 28),(R u76 Z481 76)⟩,⟨Z1376,(R (R Z5345 u48 48) u90 90),Z1376,Z1376⟩,⟨(R u57 Z2518 57),Z6058,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z6876 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z673 u30 30),Z5016,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5481 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2716 u84 84),Z6234,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3757,Z7101,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z7427 u35 35) u99 99),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5134 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),(R Z5636 u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨(R u57 Z3032 57),Z6460,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4396 u48 48) u93 93),(R Z7648 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z5845 u48 48),Z2295,Z2295⟩,⟨Z3386,(R Z6688 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z576 76),Z4935,Z7792,(R u76 Z576 76)⟩,⟨Z1458,(R Z5380 u90 90),Z1458,Z1458⟩,⟨Z2566,Z6112,Z2566,Z2566⟩,⟨Z3589,Z6928,Z3589,Z3589⟩⟩,⟨⟨(R Z704 u110 110),(R Z5040 u48 48),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1746,(R Z5516 u93 93),Z1746,Z1746⟩,⟨(R Z2766 u118 118),Z6270,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3817,Z7159,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4163 u20 20) u48 48) u84 84),(R (R Z7472 u35 35) u99 99),(R u65 Z71 65)⟩,⟨(R Z1044 u23 23),(R (R Z5166 u20 20) u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2126 121),Z5681,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u128 128),(R Z6534 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z387,Z4482,(R Z7693 u28 28),Z387⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u110 110),Z5974,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3446,Z6744,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z592 76),Z4960,(R Z7833 u104 104),(R u76 Z592 76)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5419 u93 93),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R Z2608 u118 118),(R Z6150 u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3620,(R Z6995 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R Z5071 u20 20) u84 84),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1833,(R Z5549 u93 93),Z1833,Z1833⟩,⟨(R u120 Z2857 120),Z6316,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3862,(R Z7256 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z194,(R Z4197 u93 93),(R (R Z7546 u35 35) u99 99),Z194⟩,⟨Z1082,(R Z5198 u90 90),Z1082,Z1082⟩,⟨Z2164,(R Z5759 u107 107),Z2164,Z2164⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6574 u35 35) u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4651 u48 48),(R Z7737 u28 28),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5320 u48 48) u90 90),Z1355,Z1355⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6012 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3491,(R Z6839 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z629,Z4983,Z629,Z629⟩,⟨Z1637,Z5439,Z1637,Z1637⟩,⟨(R Z2664 u99 99),Z6186,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3715,Z7047,Z3715,Z3715⟩⟩,⟨⟨Z804,(R (R Z5092 u20 20) u84 84),Z804,Z804⟩,⟨(R Z1870 u104 104),(R Z5575 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6364 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3884,Z7301,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R (R Z7377 u35 35) u99 99),(R u65 Z26 65)⟩,⟨Z873,(R (R Z5119 u20 20) u84 84),Z873,Z873⟩,⟨(R u7 Z1981 7),(R (R Z5618 u48 48) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6426,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4322,(R (R Z7614 u35 35) u99 99),(R u102 Z291 102)⟩,⟨(R Z1125 u118 118),(R (R Z5228 u48 48) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2256,(R Z5809 u107 107),Z2256,Z2256⟩,⟨Z3355,(R (R Z6646 u35 35) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4919 u20 20) u84 84),(R Z7768 u28 28),(R (R Z514 u12 12) u15 15)⟩,⟨Z1387,(R Z5350 u90 90),Z1387,Z1387⟩,⟨(R u121 Z2538 121),Z6070,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z6887,Z3550,Z3550⟩⟩,⟨⟨Z679,(R Z5023 u107 107),Z679,Z679⟩,⟨(R Z1706 u99 99),(R Z5489 u48 48),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2725,Z6242,Z2725,Z2725⟩,⟨Z3778,Z7122,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4140 u20 20) u84 84),Z7438,(R u1 Z43 1)⟩,⟨Z932,(R (R (R Z5150 u20 20) u48 48) u84 84),Z932,Z932⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z5645,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3048 121),(R Z6476 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4408 u93 93),Z7656,(R u71 Z329 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5252,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2308,Z5918,Z2308,Z2308⟩,⟨Z3413,Z6708,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z580 76),(R Z4942 u90 90),(R (R Z7801 u35 35) u99 99),(R u76 Z580 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5385 u90 90) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2576,Z6120,Z2576,Z2576⟩,⟨Z3595,Z6933,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R (R Z5523 u93 93) u107 107),Z1752,Z1752⟩,⟨(R u62 Z2777 62),Z6284,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R (R Z7181 u35 35) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4168 u20 20) u84 84),Z7495,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,(R (R (R Z5173 u20 20) u48 48) u84 84),Z1050,Z1050⟩,⟨Z2140,(R Z5688 u48 48),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z6544 u28 28) u35 35) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4507,(R (R Z7712 u35 35) u99 99),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5293 u48 48),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 Z2354 62),Z5984,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,(R (R Z6772 u35 35) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z596 76),(R Z4966 u93 93),Z7849,(R u76 Z596 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5424 u48 48) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2617,Z6160,Z2617,Z2617⟩,⟨Z3656,(R (R Z7009 u35 35) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1837,(R (R Z5555 u93 93) u107 107),Z1837,Z1837⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6328,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3868,Z7262,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4219 u107 107),Z7553,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,(R Z5202 u90 90),Z1089,Z1089⟩,⟨(R Z2183 u110 110),(R Z5769 u48 48),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3319,(R Z6584 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z447,(R Z4668 u48 48),(R (R (R Z7741 u28 28) u35 35) u99 99),Z447⟩,⟨(R Z1362 u28 28),(R (R Z5327 u90 90) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6020,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,(R (R Z6849 u35 35) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z647,Z4987,Z647,Z647⟩,⟨Z1644,Z5449,Z1644,Z1644⟩,⟨Z2669,Z6198,Z2669,Z2669⟩,⟨Z3722,(R (R Z7061 u35 35) u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5097 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),Z5588,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2953 121),Z6377,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3918 u93 93),(R (R Z7325 u35 35) u99 99),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4061,Z7349,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1902 102),Z5593,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2958 121),Z6392,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,Z4248,Z7574,Z247⟩,⟨(R Z1102 u30 30),Z5210,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2193,Z5784,Z2193,Z2193⟩,⟨Z3325,(R (R Z6604 u35 35) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4906 u20 20) u84 84),(R (R (R Z7751 u28 28) u35 35) u99 99),(R Z461 u12 12)⟩,⟨Z1368,(R (R (R Z5333 u48 48) u90 90) u93 93),Z1368,Z1368⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6032,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3521,(R (R (R Z6864 u35 35) u99 99) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z653,(R Z4995 u48 48),Z653,Z653⟩,⟨(R Z1656 u128 128),Z5467,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2695,Z6212,Z2695,Z2695⟩,⟨Z3741,(R Z7072 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4123 u20 20) u84 84),Z7385,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R Z5125 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1997 7),Z5626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6436,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R Z4385 u93 93) u107 107),Z7622,(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨(R u71 Z1161 71),Z5237,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2283 76),(R Z5821 u48 48),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,(R Z6656 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z520 76),Z4925,(R (R Z7778 u35 35) u99 99),(R u76 Z520 76)⟩,⟨Z1392,(R Z5357 u90 90),Z1392,Z1392⟩,⟨(R u121 Z2548 121),(R Z6084 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6911,Z3569,Z3569⟩⟩,⟨⟨Z689,Z5030,Z689,Z689⟩,⟨Z1726,Z5501,Z1726,Z1726⟩,⟨(R Z2740 u61 61),(R Z6254 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3786,(R (R Z7145 u35 35) u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4151 u20 20) u84 84),Z7455,(R u65 Z64 65)⟩,⟨Z958,(R (R (R Z5157 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨(R u57 Z2095 57),Z5668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3092 u64 64),(R (R Z6506 u35 35) u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4441 u48 48),Z7677,(R u71 Z361 71)⟩,⟨(R u120 Z1217 120),Z5272,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2320 u61 61),Z5958,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,Z6725,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z585 76),(R Z4950 u90 90),(R (R (R Z7823 u35 35) u99 99) u104 104),(R u76 Z585 76)⟩,⟨(R u126 Z1546 126),(R Z5395 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2584,Z6134,Z2584,Z2584⟩,⟨Z3610,Z6955,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5063 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5530 u93 93),Z1758,Z1758⟩,⟨(R u63 Z2836 63),Z6300,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3840,Z7209,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4175 u20 20) u84 84),(R (R (R Z7524 u28 28) u35 35) u99 99),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1073 u93 93),(R (R Z5181 u20 20) u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨(R u126 Z3199 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4590 u107 107),Z7722,(R u65 Z415 65)⟩,⟨Z1296,Z5308,Z1296,Z1296⟩,⟨Z2412,Z5996,Z2412,Z2412⟩,⟨Z3470,Z6800,Z3470,Z3470⟩⟩,⟨⟨Z609,(R Z4973 u93 93),Z609,Z609⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2643,Z6170,Z2643,Z2643⟩,⟨Z3691,(R (R Z7021 u35 35) u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1860,(R Z5562 u93 93),Z1860,Z1860⟩,⟨(R u57 Z2939 57),Z6348,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R (R Z7276 u35 35) u99 99),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R Z7358 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,Z5609,Z1923,Z1923⟩,⟨(R u121 Z2962 121),Z6402,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4278 u90 90) u107 107),(R Z7594 u28 28),(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨(R Z2210 u35 35),(R (R Z5796 u48 48) u107 107),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3333,(R (R Z6630 u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z473,(R (R Z4911 u20 20) u84 84),(R Z7755 u28 28),Z473⟩,⟨Z1373,(R Z5342 u90 90),Z1373,Z1373⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z6869 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z659,(R Z5012 u107 107),Z659,Z659⟩,⟨(R u1 Z1666 1),(R (R Z5474 u48 48) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2704 120),Z6226,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3753,Z7089,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4131 u20 20) u84 84),Z7405,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5131 u20 20) u48 48) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5632 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6450,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4392 u93 93),Z7639,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5241,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2287 76),(R Z5838 u48 48),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3382,(R Z6674 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z573 76),(R Z4930 u48 48),Z7786,(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),(R (R Z5375 u48 48) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2561,Z6102,Z2561,Z2561⟩,⟨Z3575,Z6923,Z3575,Z3575⟩⟩,⟨⟨(R Z701 u110 110),(R Z5036 u48 48),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1740,(R Z5513 u93 93),Z1740,Z1740⟩,⟨(R Z2745 u61 61),Z6262,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3805,(R (R Z7155 u35 35) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4159 u20 20) u84 84),(R (R Z7468 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5676 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3106,Z6520,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z366 71),Z4452,(R Z7688 u28 28),(R u71 Z366 71)⟩,⟨(R u120 Z1228 120),(R Z5283 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2336,Z5966,Z2336,Z2336⟩,⟨Z3441,(R (R Z6741 u35 35) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z589 76),(R Z4957 u107 107),(R (R Z7828 u35 35) u99 99),(R u76 Z589 76)⟩,⟨(R u63 Z1557 63),(R Z5406 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2596,(R (R Z6144 u35 35) u99 99),Z2596,Z2596⟩,⟨Z3615,Z6988,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5067 u20 20) u84 84),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1830,(R Z5545 u93 93),Z1830,Z1830⟩,⟨(R u120 Z2852 120),(R Z6310 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3859,(R Z7251 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4184 u20 20) u84 84),Z7533,(R u76 Z182 76)⟩,⟨Z1077,(R Z5193 u90 90),Z1077,Z1077⟩,⟨Z2160,(R Z5755 u107 107),Z2160,Z2160⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6562 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4615 u107 107),(R (R (R Z7734 u28 28) u35 35) u99 99),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5317 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6006,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3475,Z6823,Z3475,Z3475⟩⟩,⟨⟨(R Z623 u15 15),Z4979,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5436 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u99 99),Z6178,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3710,Z7031,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5568 u48 48) u93 93),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u57 Z2946 57),Z6356,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,Z7294,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,Z7366,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5115 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5613,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6416,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4307 u90 90),(R (R Z7605 u35 35) u99 99),(R u102 Z288 102)⟩,⟨Z1116,(R Z5223 u93 93),Z1116,Z1116⟩,⟨Z2244,(R Z5802 u107 107),Z2244,Z2244⟩,⟨Z3351,(R (R Z6638 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z484,(R (R Z4915 u20 20) u84 84),(R Z7765 u28 28),Z484⟩,⟨Z1377,(R Z5346 u90 90),Z1377,Z1377⟩,⟨(R u57 Z2521 57),Z6060,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z6878,Z3546,Z3546⟩⟩,⟨⟨(R Z676 u30 30),Z5019,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1695 65),Z5482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6236,Z2719,Z2719⟩,⟨Z3763,Z7103,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4137 u20 20) u84 84),Z7428,(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R (R Z5136 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z5639,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z3033 57),(R (R Z6466 u35 35) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4399 u93 93),(R Z7649 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2296,(R Z5848 u48 48),Z2296,Z2296⟩,⟨Z3388,Z6690,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z577 76),(R Z4937 u90 90),(R (R (R Z7798 u35 35) u99 99) u104 104),(R u76 Z577 76)⟩,⟨Z1461,(R (R Z5382 u90 90) u107 107),Z1461,Z1461⟩,⟨Z2567,Z6114,Z2567,Z2567⟩,⟨Z3591,Z6929,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),Z5043,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1749 102),(R Z5517 u93 93),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2767 u118 118),Z6272,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3823,Z7160,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4165 u20 20) u84 84),(R Z7474 u104 104),Z88⟩,⟨(R Z1046 u23 23),(R (R Z5168 u20 20) u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2128 121),Z5683,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u128 128),(R Z6536 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4486 u48 48),Z7699,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u110 110),Z5976,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3447,(R (R Z6757 u35 35) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z593 76),Z4961,(R Z7835 u104 104),(R u76 Z593 76)⟩,⟨Z1584,(R Z5421 u93 93),Z1584,Z1584⟩,⟨(R Z2611 u118 118),(R Z6152 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3627,(R Z7000 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1834,(R (R Z5551 u93 93) u107 107),Z1834,Z1834⟩,⟨(R u120 Z2858 120),(R (R Z6322 u35 35) u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3863,(R (R Z7258 u35 35) u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4199 u93 93),(R (R (R Z7547 u35 35) u99 99) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1083,(R (R Z5199 u90 90) u107 107),Z1083,Z1083⟩,⟨Z2166,(R Z5761 u48 48),Z2166,Z2166⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6576 u35 35) u99 99),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z436,(R Z4659 u48 48),(R Z7738 u28 28),Z436⟩,⟨Z1358,(R Z5321 u90 90),Z1358,Z1358⟩,⟨(R Z2449 u107 107),Z6014,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3495,(R (R (R Z6841 u28 28) u35 35) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z632,(R Z4984 u48 48),Z632,Z632⟩,⟨Z1638,Z5444,Z1638,Z1638⟩,⟨(R Z2665 u99 99),Z6188,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,Z7054,Z3716,Z3716⟩⟩,⟨⟨Z808,(R (R Z5094 u20 20) u84 84),Z808,Z808⟩,⟨Z1871,(R Z5577 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6370,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3885,Z7303,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R (R (R Z7378 u35 35) u99 99) u104 104),(R u65 Z27 65)⟩,⟨Z881,(R (R (R Z5120 u20 20) u48 48) u84 84),Z881,Z881⟩,⟨(R u7 Z1986 7),(R Z5619 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6428,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4371 u93 93),(R Z7618 u104 104),(R u102 Z292 102)⟩,⟨(R Z1126 u118 118),(R Z5230 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2279,(R Z5812 u107 107),Z2279,Z2279⟩,⟨Z3357,(R (R Z6648 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4921 u90 90),(R (R Z7769 u35 35) u99 99),(R (R Z515 u12 12) u15 15)⟩,⟨Z1388,(R Z5353 u90 90),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R (R Z6074 u35 35) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z6888,Z3563,Z3563⟩⟩,⟨⟨Z680,(R Z5024 u107 107),Z680,Z680⟩,⟨Z1712,(R Z5490 u48 48),Z1712,Z1712⟩,⟨Z2729,Z6244,Z2729,Z2729⟩,⟨Z3780,(R (R (R Z7130 u28 28) u35 35) u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4141 u20 20) u84 84),(R Z7444 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5151 u20 20) u84 84),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2083,Z5648,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6478,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4415 u93 93),(R (R Z7667 u35 35) u99 99),(R u71 Z330 71)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),Z5256,(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨Z2310,Z5922,Z2310,Z2310⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4943 u90 90) u107 107),(R Z7803 u104 104),(R u76 Z581 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5388 u90 90) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2579,Z6122,Z2579,Z2579⟩,⟨Z3596,(R Z6936 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5058 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z5524 u93 93),Z1753,Z1753⟩,⟨(R u62 Z2781 62),Z6288,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7182,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4169 u20 20) u84 84),(R (R Z7505 u35 35) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R (R (R Z5174 u20 20) u48 48) u84 84),Z1053,Z1053⟩,⟨Z2141,(R Z5689 u48 48),Z2141,Z2141⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6545 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4554 u107 107),(R (R (R Z7713 u35 35) u99 99) u104 104),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R Z5294 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2358 62),Z5988,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3455,Z6773,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z597 76),(R Z4967 u93 93),Z7851,(R u76 Z597 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5425 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2620,Z6162,Z2620,Z2620⟩,⟨Z3663,(R (R Z7016 u35 35) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1838,(R (R Z5557 u93 93) u107 107),Z1838,Z1838⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6334,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3873,(R (R Z7265 u35 35) u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4221,Z7561,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R Z5203 u90 90),Z1095,Z1095⟩,⟨(R Z2185 u110 110),(R Z5772 u48 48),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3321,Z6586,Z3321,Z3321⟩⟩,⟨⟨Z450,Z4687,(R (R Z7743 u28 28) u104 104),Z450⟩,⟨(R Z1363 u28 28),(R (R Z5328 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6022,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3503,Z6850,Z3503,Z3503⟩⟩,⟨⟨(R Z649 u93 93),Z4989,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1646,Z5452,Z1646,Z1646⟩,⟨Z2674,Z6200,Z2674,Z2674⟩,⟨Z3733,Z7062,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5098 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u38 38),(R Z5589 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2954 121),(R Z6382 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4049 u20 20) u84 84),Z7326,(R (R Z4049 u20 20) u84 84),(R (R Z4049 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37777 ok37777)
