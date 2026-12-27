import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422911560) (lf 972885277557686304) (lf 57349)) (node (lf 10847144912193109417990) (lf 7527172400960118521908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 1117009263874359380) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 972852293282758664) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1117018061242564708) (lf 7305703380186586021930) (lf 1400971)) (node (lf 7449468971) (lf 918844280247222326) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192783) (lf 1103475376589717516) (lf 62128917192783) (lf 62128917192783)) (node (lf 3244301) (lf 8191120057635816423436) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 119857237147676) (lf 8781560015069509140550) (lf 10403111059)) (node (lf 12953526453) (lf 9150539925943575281722) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 134703462809670) (lf 122060489244826) (lf 122060489244826)) (node (lf 3228009) (lf 909820588183601172) (lf 3228009) (lf 3228009))) (node (node (lf 10537353356) (lf 8412616112101741101100) (lf 10537353356) (lf 10537353356)) (node (lf 55530505183301) (lf 131954818023496) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 101164196823048) (lf 135805726941351) (lf 135805726941351)) (node (lf 12080701492) (lf 8191264178321450680342) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1138823) (lf 1026932874555457612) (lf 7453232293481722200100) (lf 1138823)) (node (lf 101166882275492) (lf 918833287144243252) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979607107) (lf 136354743648356) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 76972793430028) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 8486276978811053899804) (lf 7305793455477668479024) (lf 112711552966797)) (node (lf 62126769446959) (lf 112157300195382) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 134704670638100) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 909804095912099852) (lf 3277083) (lf 3277083))) (node (node (lf 3691241495) (lf 1035913683316555804) (lf 3691241495) (lf 3691241495)) (node (lf 104466155454618) (lf 900825485704495168) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (node (lf 918820095219302428) (lf 972885277557686292) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 12819095703) (lf 119858310889516) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 8855473093253559795784) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454227529) (lf 738665112659066888) (lf 62129454227529) (lf 62129454227529)) (node (lf 109955995058183) (lf 6272631660065350516762) (lf 109955995058183) (lf 109955995058183)))) (node (node (node (lf 2483134469) (lf 14630871130) (lf 882795692287361060) (lf 2483134469)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633099844) (lf 9150666044325327929434) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121139304) (lf 7453178237092054122508) (lf 8121139304) (lf 8121139304))) (node (node (lf 1187975) (lf 10469425180) (lf 108864000032838) (lf 1187975)) (node (lf 106114751766673) (lf 16107044918) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714497220) (lf 1103478676869480486) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260715) (lf 855768595756695572) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 891787497707831304) (lf 7181492323) (lf 7181492323)) (node (lf 864785695783780396) (lf 747680004065984534) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 11476967587) (lf 9150593961442522431532) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 8486484170782192386124) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 7453250292487068925960) (lf 15906676909) (lf 15906676909)) (node (lf 864793392365174842) (lf 909811794104107034) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1237127) (lf 1008926172627337306) (lf 891813892429758502) (lf 1237127)) (node (lf 95119232770189) (lf 1080962874132480052) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 1103464381204840456) (lf 5436465223) (lf 5436465223)) (node (lf 16510599358) (lf 999876089398689804) (lf 16510599358) (lf 16510599358))) (node (node (lf 3288473613) (lf 8412616103305648078876) (lf 909831583702794302) (lf 3288473613)) (node (lf 12550824099) (lf 131948912394294) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1103500667773452336) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260743) (lf 111055640723476) (lf 3260743) (lf 3260743))) (node (node (lf 8043492070650799079562) (lf 7379562415175108132908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 8486421118188385828936) (lf 5570617411) (lf 5570617411)) (node (lf 130307497435301) (lf 7969669054559328321544) (lf 130307497435301) (lf 130307497435301)) (node (lf 1035922481624170540) (lf 7453232285785140805654) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 10773348923200854310916) (lf 1116991671687888948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 136353669906516) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 7305766411889671651336) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 918839886428602432) (lf 93463857414176) (lf 918839886428602432) (lf 918839886428602432))))) (node (node (node (node (lf 548869) (lf 1026930672914726919) (lf 108858631045152) (lf 548869)) (node (lf 1035923583015338118) (lf 8265042163909842763828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 126458467762266) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 738667307118788620) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 131950724382826) (lf 101166478917674) (lf 42334217805837)) (node (lf 11879702699) (lf 1008916274136809526) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 134699570298892) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162383) (lf 7305703363693911605260) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 131951865233436) (lf 1071965570348154950) (lf 14161240211)) (node (lf 136352328261812) (lf 136351925076026) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 134704670638160) (lf 1826911) (lf 1826911)) (node (lf 3342703) (lf 909823886718533652) (lf 3342703) (lf 3342703))) (node (node (lf 2214846487) (lf 9150485875051465343020) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 981894677043822664) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 909801896485847048) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1008905281637974068) (lf 738675003700281370) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1204363) (lf 1117004865827602439) (lf 7305676355290286866468) (lf 1204363)) (node (lf 101166882259080) (lf 8265096207105371308084) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416455883) (lf 16107044970) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 6272568601973985820684) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980976582794) (lf 7379508363183486566428) (lf 891809488611885104) (lf 7527046286980976582794)) (node (lf 11216124826914795126800) (lf 981901273039798326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981901281160872082) (lf 134701314785312) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211553) (lf 693636807732150292) (lf 3211553) (lf 3211553))) (node (node (lf 10134634630) (lf 9150666010240467468316) (lf 10134634630) (lf 10134634630)) (node (lf 1564735) (lf 8412634137495366893632) (lf 1564735) (lf 1564735)) (node (lf 53332622901328) (lf 630578719991365640) (lf 53332622901328) (lf 53332622901328)) (node (lf 981870490002604060) (lf 111056043720724) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 53330676293663) (lf 11543593004) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377247941) (lf 9150666034429723279432) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040712) (lf 828753600028393480) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 112159514787894) (lf 828753601236353050) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 4630814725) (lf 15436144742) (lf 891802893152731172) (lf 4630814725)) (node (lf 837764100167843978) (lf 981883681927544884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 1117015860944126048) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905708437720) (lf 8781343810401557757964) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302667) (lf 1080949679992520732) (lf 111063023288394) (lf 1302667)) (node (lf 16174817457) (lf 119853881704502) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1103503965637296166) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211569) (lf 84667764260884) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 954857684640120876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738289045536) (lf 8486511185782886891584) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789603) (lf 74773770174472) (lf 15369789603) (lf 15369789603)) (node (lf 918828887084204043) (lf 882787994900365334) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 12013854883) (lf 1116987273641803820) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 9150593979034708475980) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129856929895) (lf 7305703361494888349704) (lf 62129856929895) (lf 62129856929895)) (node (lf 954865384912748602) (lf 909817289648668704) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 9740205138888510980100) (lf 1117012562409111559) (lf 999900283486847014) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 981886979388424246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 7305649320498383061004) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 8265060165114212745244) (lf 7453376426261984362564) (lf 5435957257)) (node (lf 3557179428) (lf 105565599039546) (lf 3557179428) (lf 3557179428)) (node (lf 136354476007624) (lf 134703329247300) (lf 136354476007624) (lf 136354476007624)) (node (lf 3342667) (lf 6979584020) (lf 3342667) (lf 3342667))) (node (node (lf 1286173) (lf 8043645201829859950636) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 8043735289215570313288) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 6125012661583527231496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1080958477897957420) (lf 7453277321781414592534) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 125906229436579) (lf 837768493851426868) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 8855419056655101018196) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856716849) (lf 882780299124572168) (lf 62129856716849) (lf 62129856716849)) (node (lf 12886040640) (lf 96764002959392) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 286739) (lf 1117002666804314119) (lf 111057654333472) (lf 286739)) (node (lf 12416589991) (lf 8855337974269622157364) (lf 12416589991) (lf 12416589991)) (node (lf 972888033719779464) (lf 125359358771296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007267) (lf 101164465160204) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136398098442) (lf 6641602571436743295004) (lf 7453376411968333201450) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 1080973869248479286) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 16441933844) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3293455) (lf 7453340366678639755276) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122323) (lf 8412724189696705167388) (lf 1071967769371410506) (lf 46732801122323)) (node (lf 34088820293674) (lf 8855464078357723643962) (lf 34088820293674) (lf 34088820293674)) (node (lf 1576312652513787934) (lf 134706147213416) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 136348770959367) (lf 108863999754260) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 4228112411) (lf 9150503889449974857772) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 1008916274808094792) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 74773770272776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 98965107064884) (lf 101165404782618) (lf 98965107064884) (lf 98965107064884)))) (node (node (node (lf 1597587) (lf 1008922871206674439) (lf 765702103586127908) (lf 1597587)) (node (lf 58827831894059) (lf 8855392017465150701620) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300426) (lf 9150593986731289870426) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 8486313007608072929308) (lf 909823888732012592) (lf 253963)) (node (lf 106114751783085) (lf 116555346772022) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 909809593067159572) (lf 3162407) (lf 3162407))) (node (node (lf 2214780937) (lf 7822230229749414133804) (lf 2214780937) (lf 2214780937)) (node (lf 11732417495893935505438) (lf 8412670166292385923136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332220182560) (lf 693629111150739464) (lf 53332220182560) (lf 53332220182560)) (node (lf 85771235967004) (lf 118753162035220) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 4362346513) (lf 8486484153190006341676) (lf 4362346513) (lf 4362346513)) (node (lf 8412670172896167502018) (lf 8412670172889455689804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 60480320979018) (lf 7453232278088559411208) (lf 60480320979018) (lf 60480320979018)) (node (lf 1138742) (lf 7305676349792728727578) (lf 1138742) (lf 1138742)))) (node (node (node (lf 11074117765) (lf 1138794) (lf 90166933454884) (lf 11074117765)) (node (lf 26941055131661) (lf 1008905279691817012) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049668) (lf 1080989262411546724) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007277) (lf 792710503452639244) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 105563585773596) (lf 999917876880851032) (lf 1695879)) (node (lf 1466419) (lf 1035951066443415606) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 134701583564842) (lf 8120901717) (lf 8120901717)) (node (lf 3277119) (lf 90162369658900) (lf 3277119) (lf 3277119))) (node (node (lf 102815008792731) (lf 1026915279751790636) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953567416) (lf 9150611986836148224064) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 6272568599774962565128) (lf 1876069) (lf 1876069)) (node (lf 11543085067) (lf 972859988789952534) (lf 11543085067) (lf 11543085067))) (node (node (lf 8338730055520019054755) (lf 954862082686631988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1117004865827848268) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503521126143398363182) (lf 8781442887394336833544) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1026922978950807610) (lf 101166210138144) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 900799099506311300) (lf 1035951068658057312) (lf 882796793409601574) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 954868679756480566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 1103490769484300296) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 7453232280287582666764) (lf 3326211) (lf 3326211))) (node (node (lf 9731940489) (lf 8855355975473992138780) (lf 909834883848290372) (lf 9731940489)) (node (lf 101716973740197) (lf 109963645616186) (lf 101716973740197) (lf 101716973740197)) (node (lf 51683154083866) (lf 16443179112) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342673) (lf 909817289648668692) (lf 3342673) (lf 3342673))) (node (node (lf 18143888187405) (lf 864785693569187884) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 954873079279550536) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7010456377123196321800) (lf 61029942616135) (lf 61029942616135)) (node (lf 98965375074356) (lf 7453340372176197894166) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 12148056197) (lf 7822284277342989189172) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 8855446078252865290324) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129789599792) (lf 891787498379329544) (lf 62129789599792) (lf 62129789599792)) (node (lf 1035933476472012864) (lf 111063023042592) (lf 1035933476472012864) (lf 1035933476472012864))))) (node (node (node (node (lf 1138821) (lf 13691347020) (lf 118754235842592) (lf 1138821)) (node (lf 11879620745) (lf 8043699249423435006004) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 909804095509004300) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 7822194192156302082076) (lf 909820590197129258) (lf 112711552868493)) (node (lf 16040452263) (lf 981896874993221686) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 16443179028) (lf 5704933395) (lf 5704933395)) (node (lf 3293463) (lf 882782499758440460) (lf 3293463) (lf 3293463))) (node (node (lf 5704687637) (lf 8486529180390187106332) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276699) (lf 109964048269376) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 630578716770140168) (lf 15101321375) (lf 15101321375)) (node (lf 85771235541020) (lf 12348882964) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 6375858207) (lf 8412670155297269645356) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1026930673317609544) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 7010501413119470108680) (lf 66528037642343) (lf 66528037642343)) (node (lf 1116991672963498036) (lf 909811792090497050) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1409359877) (lf 1026937272601968724) (lf 792723701350400036) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 125356405981236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 9150612001129799385178) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 828747003226963980) (lf 2023655) (lf 2023655))) (node (node (lf 385055) (lf 837755296490635292) (lf 909834889216999492) (lf 385055)) (node (lf 132504104607919) (lf 15033172022) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 134701180911652) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309863) (lf 84664543035412) (lf 3309863) (lf 3309863))) (node (node (lf 5972959253) (lf 8412526040109193527340) (lf 5972959253) (lf 5972959253)) (node (lf 12953575583) (lf 125357211287616) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 792708304429285384) (lf 1859683) (lf 1859683)) (node (lf 810742500255236140) (lf 130849266532372) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 126457528238156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 6494019600652427411464) (lf 16175177957) (lf 16175177957)) (node (lf 9329000502) (lf 7453277323980437848090) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 188423) (lf 16643981319) (lf 7453277330577507614758) (lf 188423)) (node (lf 24741830492172) (lf 1026919678201331764) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062962225558880396) (lf 9150666050922397696102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577716415) (lf 891789696731185164) (lf 16577716415) (lf 16577716415))) (node (node (lf 7600842271574581133446) (lf 9150449837458353291292) (lf 882809987549134910) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 1035953265466703926) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 1103489672657010736) (lf 8120901705) (lf 8120901705)) (node (lf 3227973) (lf 12348293140) (lf 3227973) (lf 3227973))) (node (node (lf 120409073885339) (lf 7379535393577343860780) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 7822338331533634011208) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 7231799291609604079624) (lf 55531914428452) (lf 55531914428452)) (node (lf 1008900880973791243) (lf 6272631657866327261206) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 29140078338053) (lf 1026919677798301748) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177416278150) (lf 125358553464916) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194319) (lf 972878683709308936) (lf 16175194319) (lf 16175194319)) (node (lf 1116994971498381370) (lf 91264834125856) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 352267) (lf 1117015861950873696) (lf 909818391173873702) (lf 352267)) (node (lf 4228259887) (lf 1035933474257109046) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 134699302060040) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 7231889365801174908940) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 8486457122796149047324) (lf 1071964470836527172) (lf 1204243)) (node (lf 134152768102564) (lf 900822187169611834) (lf 134152768102564) (lf 134152768102564)) (node (lf 122610245066907) (lf 1103500669115629636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277151) (lf 909818389160312852) (lf 3277151) (lf 3277151))) (node (node (lf 17594132365324) (lf 7822320301741961707564) (lf 17594132365324) (lf 17594132365324)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 738665108095631368) (lf 131407143526599) (lf 131407143526599)) (node (lf 900818890849321012) (lf 7453376400973216923670) (lf 900818890849321012) (lf 900818890849321012))) (node (node (lf 125906229436549) (lf 8412580087702768582708) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 8855464092651374805076) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507124990128) (lf 8191264170624869285896) (lf 132507124990128) (lf 132507124990128)) (node (lf 1116998270033264704) (lf 104460584468512) (lf 1116998270033264704) (lf 1116998270033264704)))))) (node (node (node (node (node (lf 90117) (lf 981894679258415176) (lf 107759119400992) (lf 90117)) (node (lf 88859811120685952352403462) (lf 7822320306140008218676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9150666041026793046100) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 675616911396077580) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 126453166194790) (lf 7453277332776530870314) (lf 1663115)) (node (lf 4228243495) (lf 954873077803057206) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1103478675124649996) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260685) (lf 765688909446594572) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 123155772080156) (lf 972886377069412422) (lf 12013723795)) (node (lf 136902151184565) (lf 123157785346106) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489179290) (lf 1103512763877933126) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309929) (lf 93463857414164) (lf 3309929) (lf 3309929))) (node (node (lf 1286284) (lf 8486403088396713525292) (lf 1286284) (lf 1286284)) (node (lf 55531042054213) (lf 136352864600136) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 855758700152094728) (lf 131407143297191) (lf 131407143297191)) (node (lf 12080021515) (lf 909809595080851478) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 1204359) (lf 112157300195339) (lf 747687703466000420) (lf 1204359)) (node (lf 96768164659336) (lf 9150503893848021368884) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 15435907174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108019663920054450) (lf 1071933684510261260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6346382602072256233604) (lf 774704904928591900) (lf 882802289357127728) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 1080976068271767606) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 16442523668) (lf 14295916691) (lf 14295916691)) (node (lf 3293467) (lf 909804097522712588) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 8855473069064303984668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155389082) (lf 8855337980866691924032) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018385) (lf 7010393326728413020168) (lf 53332690018385) (lf 53332690018385)) (node (lf 954848891969896476) (lf 107759119400980) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 14966579351) (lf 123156845821996) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 9150620998433449492552) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 8781388844198808289288) (lf 66527500738633) (lf 66527500738633)) (node (lf 109960223064118) (lf 6493992588950267789338) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 882795693897973796) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 8265123228703135580212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43985633099788) (lf 9150612004428334268512) (lf 43985633099788) (lf 43985633099788)) (node (lf 8121139288) (lf 693631313797922828) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302673) (lf 1026906483658768412) (lf 111063023091786) (lf 1302673)) (node (lf 132504104607917) (lf 16643981366) (lf 132504104607917) (lf 132504104607917)) (node (lf 134154915848388) (lf 134702523793446) (lf 134154915848388) (lf 134154915848388)) (node (lf 3309867) (lf 882790193923571732) (lf 3309867) (lf 3309867))) (node (node (lf 50031738724379) (lf 864785690750533676) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 8265123235300205346880) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 909801896485748744) (lf 7181459523) (lf 7181459523)) (node (lf 900814488306286599) (lf 792716001010778134) (lf 900814488306286599) (lf 900814488306286599))) (node (node (lf 12013838499) (lf 8486529189186280128556) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 9150566957436944203852) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906480301) (lf 765686708812726280) (lf 15906480301) (lf 15906480301)) (node (lf 900822189384204346) (lf 747687700647411744) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 1368199) (lf 1026940568519524363) (lf 909828290939273254) (lf 1368199)) (node (lf 130303739125901) (lf 1116991671688314932) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 134699301470216) (lf 6376005711) (lf 6376005711)) (node (lf 15973728446) (lf 76972793528332) (lf 15973728446) (lf 15973728446))) (node (node (lf 5435957261) (lf 8486403079600620503068) (lf 8191264200311683235902) (lf 5435957261)) (node (lf 12550824083) (lf 136347495776310) (lf 12550824083) (lf 12550824083)) (node (lf 123159866671304) (lf 1103503966308384816) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293511) (lf 5368971284) (lf 3293511) (lf 3293511))) (node (node (lf 8043618172539944263818) (lf 7527136367765052981292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644359235) (lf 918844282260521032) (lf 6644359235) (lf 6644359235)) (node (lf 1099008066820260036) (lf 675614717875765256) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 94565113888779) (lf 747680008495218710) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 11611185315) (lf 7379535397975390371892) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 8265123246295321624660) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 7453340364479616499720) (lf 1974385) (lf 1974385)) (node (lf 954868683179196480) (lf 891809487940616224) (lf 954868683179196480) (lf 954868683179196480))))) (node (node (node (node (lf 155659) (lf 1026930672914726923) (lf 1071965570347876384) (lf 155659)) (node (lf 11879637157) (lf 8412616116499787612212) (lf 11879637157) (lf 11879637157)) (node (lf 119310502125705) (lf 14630600794) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 747674506507747340) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 136348770959466) (lf 7453340383171314171946) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1026930672914726966) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 134699570495500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 7453277316283856453644) (lf 3211535) (lf 3211535))) (node (node (lf 945853788618670227) (lf 136349911810076) (lf 972888576092667978) (lf 945853788618670227)) (node (lf 1531963) (lf 8486484160886587736122) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 16442523728) (lf 53332690034767) (lf 53332690034767)) (node (lf 3252619) (lf 96764002959380) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 7822338316140471222316) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 8855419050058031251528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 74772159660040) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1008905281906409524) (lf 747682203089240090) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 7453250307880231714852) (lf 1335435)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 16643981418) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 6493929530858903093260) (lf 2007221) (lf 2007221))) (node (node (lf 7527046286980775231620) (lf 7527082315773431414812) (lf 891809490222497840) (lf 7527046286980775231620)) (node (lf 91882494649641645491191824) (lf 1008922871206674486) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 16443179040) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 82465519747092) (lf 3277089) (lf 3277089))) (node (node (lf 10604437638) (lf 7084360466799689891884) (lf 10604437638) (lf 10604437638)) (node (lf 35738356244535) (lf 9150503900445091135552) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622901280) (lf 8190984947447971807240) (lf 53332622901280) (lf 53332622901280)) (node (lf 1008892087498440732) (lf 999910174259494932) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 4362346525) (lf 131952938975276) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860044872) (lf 7010510420318724866056) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 116557292929078) (lf 7453232287984164061210) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 909817290051633188) (lf 9463472261)) (node (lf 837765199679471754) (lf 8855419039062914973748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 9150666047623862812768) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708437688) (lf 738667307118886924) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433739) (lf 1116978477548355612) (lf 1071967774337515594) (lf 1433739)) (node (lf 16174686353) (lf 1080983764853276726) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 134701315325990) (lf 6510288981) (lf 6510288981)) (node (lf 3244337) (lf 972862187813158932) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 11543167020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362469408) (lf 8855446067257749012544) (lf 4362469408) (lf 4362469408)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363)) (node (lf 954857684640038923) (lf 891795194289324054) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 15235080355) (lf 9150666019036560490540) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1026932872340865100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856929871) (lf 7453277314084833198088) (lf 62129856929871) (lf 62129856929871)) (node (lf 12483387450) (lf 90165322481696) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 9731907717) (lf 1117012562409111563) (lf 101166210678822) (lf 9731907717)) (node (lf 1062946280693907620) (lf 1116994970222805046) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 1103478674856214536) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 8412634117704157593628) (lf 891820483728162884) (lf 3288604689)) (node (lf 3557179412) (lf 9150449853951027707962) (lf 3557179412) (lf 3557179412)) (node (lf 1794139) (lf 134703463465030) (lf 1794139) (lf 1794139)) (node (lf 3178833) (lf 130849265942548) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236565) (lf 8265006130714777223212) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8265096218100487585864) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 6272586614173472079880) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1116987274648551468) (lf 855785094336987158) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 12148121765) (lf 9150422829054728552500) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 9150566961834990714964) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454063665) (lf 7969876220142187741192) (lf 62129454063665) (lf 62129454063665)) (node (lf 981890281211904064) (lf 1071953475719790624) (lf 981890281211904064) (lf 981890281211904064))))) (node (node (node (node (lf 548899) (lf 1117002667811340360) (lf 1071967769371164704) (lf 548899)) (node (lf 11879637129) (lf 9150485879449511854132) (lf 11879637129) (lf 11879637129)) (node (lf 110514207752328) (lf 126458870415456) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007251) (lf 855760899175251980) (lf 2007251) (lf 2007251))) (node (node (lf 86321394720901) (lf 774704901438930972) (lf 891806191687614506) (lf 86321394720901)) (node (lf 12819226795) (lf 1117002666804314166) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 134701180551188) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 7305793435686459179020) (lf 3326223) (lf 3326223))) (node (node (lf 3557007381) (lf 8486511165991677591580) (lf 118754235842640) (lf 3557007381)) (node (lf 34088820293658) (lf 9150666026733141884986) (lf 34088820293658) (lf 34088820293658)) (node (lf 1576312102422429726) (lf 630578715964833800) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 774704907143184412) (lf 111063023042580) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 8855446071655795523656) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243941) (lf 6125057697579801018376) (lf 62129454243941) (lf 62129454243941)) (node (lf 98965375500340) (lf 855768595756744730) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 7010555471708161441828) (lf 1597603)) (node (lf 58827831861283) (lf 9150539922645040398388) (lf 58827831861283) (lf 58827831861283)) (node (lf 981896882577490058) (lf 8486529214475047567450) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 810733701947621404) (lf 8781560002974881234992) (lf 385035)) (node (lf 132503030849709) (lf 1080980466318344246) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 1103478676735262756) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211559) (lf 82468740972564) (lf 3211559) (lf 3211559))) (node (node (lf 5972959255) (lf 98967589650476) (lf 5972959255) (lf 5972959255)) (node (lf 11732412989545260630046) (lf 9150539929242110165056) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101313240) (lf 74768938336264) (lf 15101313240) (lf 15101313240)) (node (lf 1080949681804935196) (lf 6979977236) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 6510092321) (lf 981879283881033772) (lf 6510092321) (lf 6510092321)) (node (lf 7822338331541218279556) (lf 9150539935839179931724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320978986) (lf 747672310303211528) (lf 60480320978986) (lf 60480320978986)) (node (lf 123154362794038) (lf 7453250302382673575962) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 13221601413) (lf 16107233392) (lf 828755801064947750) (lf 13221601413)) (node (lf 24741897609229) (lf 8855446060660679245876) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 1117018059967381604) (lf 112713499443340) (lf 112713499443340)) (node (lf 1999084) (lf 101164465258508) (lf 1999084) (lf 1999084))) (node (node (lf 1433759) (lf 8412580074508629049372) (lf 118759604682840) (lf 1433759)) (node (lf 3691421747) (lf 123152416636982) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 134701583761450) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 91262015504404) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 1035922479140749356) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953567408) (lf 9150620994035402981440) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 6493929528659879837704) (lf 57731139018789) (lf 57731139018789)) (node (lf 11543863340) (lf 999881586956828694) (lf 11543863340) (lf 11543863340))) (node (node (lf 1351717) (lf 12080037940) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 9150666036628746534988) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175194343) (lf 891813890416492552) (lf 16175194343) (lf 16175194343)) (node (lf 1035930178205564986) (lf 882796790993436704) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1138699) (lf 123154362876000) (lf 7453376409769309945894) (lf 1138699)) (node (lf 1433647) (lf 12885426230) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 747674510937079820) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 9150503880653881835548) (lf 972885277557784644) (lf 11879456909)) (node (lf 1098979476296319140) (lf 8043681238323460374586) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51683154018330) (lf 134706147819630) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162463) (lf 90165322481684) (lf 3162463) (lf 3162463))) (node (node (lf 17594132414484) (lf 8855301941074556616748) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161633475) (lf 8855392028460266979400) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 7305604282303086018568) (lf 61029942616103) (lf 61029942616103)) (node (lf 837768496066019380) (lf 7305793441184017317910) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 15369412773) (lf 105565196386356) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 9150593983432754987092) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129386946608) (lf 7969885227341442498568) (lf 62129386946608) (lf 62129386946608)) (node (lf 105562445267008) (lf 118759604551712) (lf 105562445267008) (lf 105562445267008))))) (node (node (node (node (lf 1204357) (lf 981896878281670732) (lf 130849266532384) (lf 1204357)) (node (lf 12416491657) (lf 8265060178308352278580) (lf 12416491657) (lf 12416491657)) (node (lf 58829174317131) (lf 126459138850916) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023603) (lf 76971182817292) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 8781559999676346351658) (lf 95118293049477)) (node (lf 16040583343) (lf 1008918473160097846) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 134703328296980) (lf 6107586627) (lf 6107586627)) (node (lf 3162395) (lf 7453376395475658784780) (lf 3162395) (lf 3162395))) (node (node (lf 29139004465157) (lf 1026906484061798428) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911211163) (lf 8043681241621995257920) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 6051162634893771505672) (lf 14967070927) (lf 14967070927)) (node (lf 837755301926486044) (lf 909831583300042772) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10671579287) (lf 8486457131592242069548) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 8855464086054305038408) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 7453223270889304653832) (lf 62129454243913) (lf 62129454243913)) (node (lf 102263909990454) (lf 84667764310042) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 2483101701) (lf 116557293109332) (lf 909828290805055524) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 126455917625396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1035947768177016922) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 900805692213346332) (lf 909835988728627270) (lf 647215)) (node (lf 12953460909) (lf 15301640246) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 1103500666968145956) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162411) (lf 738675003700232212) (lf 3162411) (lf 3162411))) (node (node (lf 5972860937) (lf 8486313016404165951532) (lf 5972860937) (lf 5972860937)) (node (lf 12819325103) (lf 126456722931776) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 101164196724744) (lf 6913040483) (lf 6913040483)) (node (lf 94567328563244) (lf 693636808134836246) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 2885984291) (lf 8486511174787770613804) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 136353133035596) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177933) (lf 828755799051681800) (lf 16175177933) (lf 16175177933)) (node (lf 131950724382774) (lf 909828290133966874) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 319495) (lf 16644104312) (lf 792724800862027814) (lf 319495)) (node (lf 26391299260428) (lf 9150611980239078457396) (lf 26391299260428) (lf 26391299260428)) (node (lf 129756131000460) (lf 1117024657037197418) (lf 129756131000460) (lf 129756131000460)) (node (lf 16040845503) (lf 909804095509102604) (lf 16040845503) (lf 16040845503))) (node (node (lf 1187857) (lf 7822320292945868685340) (lf 7453376422963449479230) (lf 1187857)) (node (lf 12550840499) (lf 125351439925302) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493385) (lf 1103490772168654896) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162439) (lf 104457765650452) (lf 3162439) (lf 3162439))) (node (node (lf 120409073901723) (lf 8043618180232095678508) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 112163608428616) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 7305586267904576503816) (lf 57181383196708) (lf 57181383196708)) (node (lf 1008900883859898412) (lf 6493992586751244533782) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 55528894341157) (lf 1035926877187260468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 126458065109076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 999900281473581064) (lf 16175194287) (lf 16175194287)) (node (lf 900825483422728203) (lf 91266444738592) (lf 900825483422728203) (lf 900825483422728203)))) (node (node (node (lf 614411) (lf 1117015862219309152) (lf 8781559997477323096102) (lf 614411)) (node (lf 7449485359) (lf 105560230330422) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1103512759717183496) (lf 16040714439) (lf 16040714439)) (node (lf 3326217) (lf 7305676342096147333132) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 954848890023739420) (lf 909835981749305414) (lf 1543675923)) (node (lf 34638307680279) (lf 8855337977568157040698) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 134703328591940) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 91266444738580) (lf 3318163) (lf 3318163))) (node (node (lf 10537353356) (lf 109962706092076) (lf 10537353356) (lf 10537353356)) (node (lf 46734412128323) (lf 125357748158536) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 747672307484590088) (lf 131407143526567) (lf 131407143526567)) (node (lf 918833289358835764) (lf 891795194960723990) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 8412526040113556504708) (lf 8486367063997741006900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507124990128) (lf 909801898499457032) (lf 132507124990128) (lf 132507124990128)) (node (lf 918844284475113544) (lf 891820483057057824) (lf 918844284475113544) (lf 918844284475113544)))))) (node (node (node (node (node (lf 155653) (lf 1008916274136809479) (lf 909835981346619424) (lf 155653)) (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745161) (lf 123159932829786) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 693631310173995020) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 1117019160754192486) (lf 792726999885283370) (lf 1155085)) (node (lf 7449468967) (lf 13422362678) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 1103489670241091596) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293453) (lf 8781415867995595816972) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 125354795368476) (lf 108858631127110) (lf 14161207443)) (node (lf 16711622837) (lf 12483117114) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 134703731048522) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342697) (lf 93465468026900) (lf 3342697) (lf 3342697))) (node (node (lf 1302559) (lf 900814490588217388) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8265123239698251857992) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 882780298318970888) (lf 135805189808295) (lf 135805189808295)) (node (lf 12080734260) (lf 82470352060438) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1335431) (lf 112159515033676) (lf 747687705076613156) (lf 1335431)) (node (lf 101166211170440) (lf 116560312827956) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 131956831289446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040053) (lf 675616912067182604) (lf 2040053) (lf 2040053))) (node (node (lf 7526974222789667537028) (lf 9150359765465805717532) (lf 882802290967740464) (lf 7526974222789667537028)) (node (lf 62126769446929) (lf 1117004865827602486) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 134700240994326) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 8781559983183671934988) (lf 3326235) (lf 3326235))) (node (node (lf 86871553228934) (lf 9150620974244193681436) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816283967642) (lf 9150485886046581620800) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 7305541231908302716936) (lf 53332689952801) (lf 53332689952801)) (node (lf 954848892238331932) (lf 108857020432404) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 14966841503) (lf 125355869110316) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 1080973869248757832) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 6272640657369000624136) (lf 66528037642313) (lf 66528037642313)) (node (lf 109955995058187) (lf 828752501724708890) (lf 109955995058187) (lf 109955995058187)))) (node (node (node (lf 2483200005) (lf 15301927012) (lf 7453376408669798318116) (lf 2483200005)) (node (lf 783720904639398026) (lf 8412697181293080428596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336164282380) (lf 1035951066711900256) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121024600) (lf 7969687071156861091852) (lf 8121024600) (lf 8121024600))) (node (node (lf 1433745) (lf 1035913683047727132) (lf 972888582535184458) (lf 1433745)) (node (lf 132503030833297) (lf 1008926169741606966) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1103490771497566246) (lf 1777753) (lf 1777753)) (node (lf 3326251) (lf 891797393312530452) (lf 3326251) (lf 3326251))) (node (node (lf 50031738740763) (lf 900814488306368556) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362584112) (lf 9150566950839874437184) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 74772159561736) (lf 15504023779) (lf 15504023779)) (node (lf 900814488306286603) (lf 101165136347158) (lf 900814488306286603) (lf 900814488306286603))) (node (node (lf 15235063971) (lf 9150611975841031946284) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 8412724216084984234060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1080994217999302828) (lf 8191120055436793167880) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 918836583665713163) (lf 765702099425329184) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 1630343) (lf 119856096428122) (lf 101166210482214) (lf 1630343)) (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1103472077786349576) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 6272631652368769122316) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 9150485866255372320796) (lf 909831585313407038) (lf 2214731785)) (node (lf 837768498751226002) (lf 1117024657037197366) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354476007636) (lf 134701986414640) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342663) (lf 118753161642004) (lf 3342663) (lf 3342663))) (node (node (lf 8043618171440365453450) (lf 7822284272944942678060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 9150503904843137646664) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 693629111553441800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 94567328989228) (lf 6494019608349008805910) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 12148056227) (lf 8043618184630142189620) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 8412697198885266473044) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913489) (lf 855758701360300040) (lf 62129856913489) (lf 62129856913489)) (node (lf 954868683447631936) (lf 909823886718533664) (lf 954868683447631936) (lf 954868683447631936))))) (node (node (node (node (lf 286731) (lf 109960223342664) (lf 111056043720736) (lf 286731)) (node (lf 12416508069) (lf 8486403092794760036404) (lf 12416508069) (lf 12416508069)) (node (lf 119310502109321) (lf 131956025983066) (lf 119310502109321) (lf 119310502109321)) (node (lf 64877763379250) (lf 765688905285664780) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 81000833945388945089052676) (lf 1117024658043895920) (lf 7453367404769078444074) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1035937872303685686) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 134700240912404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244303) (lf 792710507210866700) (lf 3244303) (lf 3244303))) (node (node (lf 3556941843) (lf 981870487788011548) (lf 999910174259544138) (lf 3556941843)) (node (lf 34638576050203) (lf 981886980462428218) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 134706147213392) (lf 53332690034719) (lf 53332690034719)) (node (lf 3187075) (lf 104465953177620) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 112161729380396) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 9150566955237920948296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 972852292208558088) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1026919680415924276) (lf 765696601867157530) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1597579) (lf 14228185172) (lf 765702101975515172) (lf 1597579)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 136355548954736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 7822230220953321111580) (lf 909823887121399856) (lf 139275)) (node (lf 11216124835161333678096) (lf 1026937269984591926) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972369429) (lf 16442327072) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195173) (lf 792716001010696212) (lf 3195173) (lf 3195173))) (node (node (lf 2214780949) (lf 7379508371979579588652) (lf 2214780949) (lf 2214780949)) (node (lf 35738356244527) (lf 116561118134336) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332622835744) (lf 8781280757807751200776) (lf 53332622835744) (lf 53332622835744)) (node (lf 1026906486276390940) (lf 111057654333460) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 6509830173) (lf 136350985551916) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311429) (lf 8043735291414593568844) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860028488) (lf 7231871349203642138632) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 116557561364534) (lf 828755800259641370) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 11074084997) (lf 15436177510) (lf 8191264186018032074788) (lf 11074084997)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 8855473108646722584676) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521802424) (lf 747674506507845644) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 9150422815860589019164) (lf 118759604551760) (lf 1695883)) (node (lf 132504104607889) (lf 1117012562409111606) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865737) (lf 1103512761730449446) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309873) (lf 84669374873620) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897477251082) (lf 981879282806997036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 9150593972437638709312) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 675614713043927048) (lf 15504007331) (lf 15504007331)) (node (lf 954857688331354156) (lf 909809593067241494) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 12013887651) (lf 900818886352879668) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 9150611993433217990732) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856929839) (lf 792708306576998408) (lf 62129856929839) (lf 62129856929839)) (node (lf 981886982677020730) (lf 90166933094432) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 13490004101) (lf 1117012563684425818) (lf 1071957877524906022) (lf 13490004101)) (node (lf 1062946280693907596) (lf 900825483422728246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 3260675) (lf 738667311682322444) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 8486421093999130017820) (lf 7969885260326791331908) (lf 5436088337)) (node (lf 29140413874196) (lf 7527172404258653405242) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232909840411) (lf 16443179088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211601) (lf 765702099425329172) (lf 3211601) (lf 3211601))) (node (node (lf 18143888236557) (lf 8412580083304722071596) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8412670170690432434248) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6493947543058389352456) (lf 1892455) (lf 1892455)) (node (lf 1116987274916986924) (lf 909828289865531414) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 11611185285) (lf 7379562419573154644020) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745223) (lf 8486511196778003169364) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129789796432) (lf 882780300735184904) (lf 62129789796432) (lf 62129789796432)) (node (lf 1026926274868150283) (lf 104465953177632) (lf 1026926274868150283) (lf 1026926274868150283))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002666804314123) (lf 6979977248) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 7822338320538517733428) (lf 12416508041) (lf 12416508041)) (node (lf 118760746303624) (lf 15033253984) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007219) (lf 882782497342128140) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 7084324429206577840156) (lf 909820588586516522) (lf 95118293082253)) (node (lf 16040452267) (lf 954875276826345526) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 134701314785300) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7453367388276404027404) (lf 3227927) (lf 3227927))) (node (node (lf 5704491029) (lf 8855446047466539712540) (lf 130849266532432) (lf 5704491029)) (node (lf 32438948806682) (lf 7527172407557188288576) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321435) (lf 5534653800828964536328) (lf 15101321435) (lf 15101321435)) (node (lf 810733703893778460) (lf 12348686356) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 9150593976835685220424) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 6272631650169745866760) (lf 66527500755045) (lf 66527500755045)) (node (lf 1080962875944468532) (lf 882790193923620890) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 7158066364012550996100) (lf 1008922871206674443) (lf 7305703376888051138596) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 119858847760436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 1026940568922259546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040055) (lf 6272586616372495335436) (lf 2040055) (lf 2040055))) (node (node (lf 647179) (lf 8855247889082935050268) (lf 96764003221552) (lf 647179)) (node (lf 12953460911) (lf 1117009263874179126) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547348) (lf 134702523777060) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227943) (lf 972859988789870612) (lf 3227943) (lf 3227943))) (node (node (lf 5972877321) (lf 8043591158634331406380) (lf 5972877321) (lf 5972877321)) (node (lf 12953575611) (lf 119859653066816) (lf 12953575611) (lf 12953575611)) (node (lf 1843422) (lf 747672307484491784) (lf 1843422) (lf 1843422)) (node (lf 1116978478823964700) (lf 999917870841004052) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 87046201075363972919820304) (lf 8855419034664868462636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 119860458373196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320782378) (lf 8191102041038283653128) (lf 60480320782378) (lf 60480320782378)) (node (lf 125353654517814) (lf 765696604417376282) (lf 125353654517814) (lf 125353654517814)))) (node (node (node (lf 13221798021) (lf 16107044875) (lf 7453250308979743342630) (lf 13221798021)) (node (lf 26941055082509) (lf 9150593965840568942644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 9150666049822886068324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577847519) (lf 855760899175350284) (lf 16577847519) (lf 16577847519))) (node (node (lf 1695903) (lf 8486367050803601473564) (lf 7305793463174249873470) (lf 1695903)) (node (lf 3959857203) (lf 1080987063388209206) (lf 3959857203) (lf 3959857203)) (node (lf 6510288969) (lf 134702523875376) (lf 6510288969) (lf 6510288969)) (node (lf 3178821) (lf 93461307195412) (lf 3178821) (lf 3178821))) (node (node (lf 102814874558611) (lf 94565113970732) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115624272048) (lf 1116998268758081600) (lf 106115624272048) (lf 106115624272048)) (node (lf 57181383442500) (lf 828744803935240200) (lf 57181383442500) (lf 57181383442500)) (node (lf 981879282806915083) (lf 82470351667222) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 29140078338083) (lf 981883680853508148) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486430125394151096454) (lf 119860995244116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 909828288926007304) (lf 132507192058063) (lf 132507192058063)) (node (lf 102263910383674) (lf 891803990382395424) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 106507) (lf 123154631311456) (lf 891803992664358950) (lf 106507)) (node (lf 3288719403) (lf 1008911876090232886) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 134699301863432) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 116558702215196) (lf 107759119499332) (lf 11879456905)) (node (lf 134152768102578) (lf 8265042167208377647162) (lf 134152768102578) (lf 134152768102578)) (node (lf 50033282596890) (lf 1103490773510832196) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211615) (lf 90166933094420) (lf 3211615) (lf 3211615))) (node (node (lf 17594132414476) (lf 9150449846254446313516) (lf 17594132414476) (lf 17594132414476)) (node (lf 15235375299) (lf 9150539933640156676168) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 7453178234893030866952) (lf 57731273252903) (lf 57731273252903)) (node (lf 864790093830291508) (lf 882787995705966614) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 15369281669) (lf 8043645206227906461748) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 8486529211176512684116) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192107185) (lf 891787499989942280) (lf 132507192107185) (lf 132507192107185)) (node (lf 1080969473014235200) (lf 12348882976) (lf 1080969473014235200) (lf 1080969473014235200))))) (node (node (node (node (lf 1335429) (lf 1008918476045942860) (lf 828753601907441700) (lf 1335429)) (node (lf 12416589961) (lf 8412634130898297126964) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 15301689444) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 972854491231715340) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 8264916049926136627228) (lf 909828291610361904) (lf 112710479093893)) (node (lf 1450033) (lf 1026932871938015286) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 134703462531092) (lf 6107586579) (lf 6107586579)) (node (lf 3195163) (lf 891789697402585100) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 8855464061865049227292) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 8265042170506912530496) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (node (lf 864776899690758172) (lf 909834881834975252) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 12819095707) (lf 954857686116761644) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9150611991234194735176) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 738665111048454152) (lf 66527500755017) (lf 66527500755017)) (node (lf 105562176487478) (lf 972862187813208090) (lf 105562176487478) (lf 105562176487478)))) (node (node (node (lf 4630585349) (lf 116557561544788) (lf 7453340379872779288612) (lf 4630585349)) (node (lf 102816082665643) (lf 12080463924) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 9150621008329054142554) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440295513) (lf 7231817308207136849932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 81605370723245044590002182) (lf 918820090991263772) (lf 108863999836230) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 15435874358) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109380) (lf 134701181108260) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195179) (lf 747682203089190932) (lf 3195179) (lf 3195179))) (node (node (lf 5972959241) (lf 810742498040643628) (lf 5972959241) (lf 5972959241)) (node (lf 12819325087) (lf 12885770304) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 855758700151996424) (lf 7181475939) (lf 7181475939)) (node (lf 837764098019508268) (lf 828747003898052630) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 2886000675) (lf 1008900881645305900) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 8265123241897275113548) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 7010528434717234380808) (lf 16175177901) (lf 16175177901)) (node (lf 136348502523958) (lf 7453340374375221149722) (lf 136348502523958) (lf 136348502523958)))) (node (node (node (lf 581639) (lf 16643981323) (lf 855785095410728998) (lf 581639)) (node (lf 97318390292645) (lf 1035926877456089140) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1103458883646619656) (lf 1695823) (lf 1695823)) (node (lf 16510730462) (lf 76971182915596) (lf 16510730462) (lf 16510730462))) (node (node (lf 1140957193) (lf 109961632350236) (lf 891817185193279550) (lf 1140957193)) (node (lf 12148170915) (lf 1117018059967332406) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 1103492971191943216) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211591) (lf 107756703186964) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 8855274919476792344620) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 8043699260418551283784) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 7453160220494521352200) (lf 130307497681093) (lf 130307497681093)) (node (lf 1026915279751708683) (lf 7453223278585886048278) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 55528357404677) (lf 98963160481844) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646665) (lf 14227947604) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 101164197412872) (lf 16040911055) (lf 16040911055)) (node (lf 900825487919087680) (lf 891806189405683744) (lf 900825487919087680) (lf 900825487919087680)))) (node (node (node (lf 1155211) (lf 125351439925259) (lf 91266445082662) (lf 1155211)) (node (lf 3154468903) (lf 1080969471201902646) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 134699569807372) (lf 16040845519) (lf 16040845519)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 8855392004271011168284) (lf 8191264204709729747014) (lf 1812111379)) (node (lf 34638307581975) (lf 9150485882748046737466) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 134703462613062) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342687) (lf 792726996127137812) (lf 3342687) (lf 3342687))) (node (node (lf 1286298) (lf 8043681230626878980140) (lf 1286298) (lf 1286298)) (node (lf 55530505150531) (lf 126457259802696) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 765686706262507528) (lf 127008828350631) (lf 127008828350631)) (node (lf 954862086109429812) (lf 891795196571336726) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 10846928735012479320070) (lf 864790091615698996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 1035944469642133588) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175186096) (lf 972852292208951304) (lf 16175186096) (lf 16175186096)) (node (lf 954873081225707592) (lf 909834881834975264) (lf 954873081225707592) (lf 954873081225707592)))))) (node (node (node (node (node (lf 286725) (lf 1008916274136809483) (lf 108857020432416) (lf 286725)) (node (lf 15503581351) (lf 8043681235024925491252) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125765) (lf 125358956118106) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 76967961591820) (lf 811091) (lf 811091))) (node (node (lf 42333143932933) (lf 131948912394251) (lf 909828291207708714) (lf 42333143932933)) (node (lf 7449600047) (lf 981894675969933366) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1103490769752735756) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326221) (lf 7010555458514021908492) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 10469851164) (lf 972886378143219782) (lf 12013756563)) (node (lf 16711688377) (lf 131953878499386) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 134703731245130) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3285391) (lf 101166881308692) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 8855337969871575646252) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128261) (lf 8412697192288196706376) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720846534) (lf 891787497707929608) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 981883684142137396) (lf 972859989864153110) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1597575) (lf 1080976068271767563) (lf 7010528450110397169700) (lf 1597575)) (node (lf 101166882275464) (lf 8043735278220454035508) (lf 101166882275464) (lf 101166882275464)) (node (lf 113813212455107) (lf 136354877866086) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 6051207673089068548108) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 810733698457960476) (lf 7453376415266868084784) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 14227767350) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1103478675795738646) (lf 14698569875) (lf 14698569875)) (node (lf 3178785) (lf 76972793921548) (lf 3178785) (lf 3178785))) (node (node (lf 86871553228934) (lf 1116978477548781596) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 112163071557696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 7453115184498247565320) (lf 53332287299617) (lf 53332287299617)) (node (lf 10470121500) (lf 108858631045140) (lf 10470121500) (lf 10470121500))) (node (node (lf 4362346527) (lf 126455380754476) (lf 4362346527) (lf 4362346527)) (node (lf 125907571875973) (lf 1117002666804592712) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044900) (lf 6494001586253917896712) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 109960491499574) (lf 7453223280784909303834) (lf 109960491499574) (lf 109960491499574)))) (node (node (node (lf 4630683653) (lf 15301959780) (lf 891802891542118436) (lf 4630683653)) (node (lf 837765199746654346) (lf 8486484157588052852788) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 43985633050636) (lf 9150621011627589025888) (lf 43985633050636) (lf 43985633050636)) (node (lf 136905775325369) (lf 693631315408535564) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 85769020948508) (lf 999910180299456586) (lf 1695889)) (node (lf 12953460881) (lf 1035947767908483126) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 134701315129382) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178801) (lf 909811792090447892) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 918828887084285996) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362584096) (lf 8412724209487914467392) (lf 4362584096) (lf 4362584096)) (node (lf 15369789635) (lf 972852292208459784) (lf 15369789635) (lf 15369789635)) (node (lf 900814492802809900) (lf 855766396733489174) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 11476983971) (lf 9150620983040286703660) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1008918473831350348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7010555456314998652936) (lf 1957999) (lf 1957999)) (node (lf 918836587893719098) (lf 891802890870751264) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 1122313) (lf 1080983766665396314) (lf 972878685722574886) (lf 1122313)) (node (lf 130303739076749) (lf 900822184887795766) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 7010501415318493364236) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 7822338307344378200092) (lf 104460584615998) (lf 3288473609)) (node (lf 1482805) (lf 7379562422871689527354) (lf 1482805) (lf 1482805)) (node (lf 136354006204616) (lf 1103512762401538096) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195211) (lf 122052099178516) (lf 3195211) (lf 3195211))) (node (node (lf 8043618172539877081226) (lf 105564659515436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 116561655005256) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 6051225685288554807304) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1080958476085461003) (lf 7453250300183650320406) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 15369281699) (lf 8412553066105004310580) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 981901274113589332) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856913457) (lf 7305793433487435923464) (lf 62129856913457) (lf 62129856913457)) (node (lf 12886007872) (lf 96762392346656) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548875) (lf 1080973871060746312) (lf 999910174259494944) (lf 548875)) (node (lf 11208532105) (lf 900818888634728500) (lf 11208532105) (lf 11208532105)) (node (lf 118760746303684) (lf 136354072559706) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023669) (lf 792710503452540940) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 1117024658312331376) (lf 882798992432857130) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 109958276907062) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 134700509380628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260687) (lf 909828289194442764) (lf 3260687) (lf 3260687))) (node (node (lf 29139004465171) (lf 9150566931048665137180) (lf 111057654382666) (lf 29139004465171)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 134704670769240) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3219847) (lf 107764488110100) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 918828889097732140) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 8412724213885960978504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 999873890375434248) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1035926879670681652) (lf 792718200034033690) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1335443) (lf 14228217940) (lf 8191120070829955956772) (lf 1335443)) (node (lf 58827026554915) (lf 954862084163272756) (lf 58827026554915) (lf 58827026554915)) (node (lf 927853687049044106) (lf 1008926170412744794) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 693631310576697356) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 8412526031313100505116) (lf 8191264192615101841456) (lf 385041)) (node (lf 11879702701) (lf 1035944469373550646) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 16442523680) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 101165136265236) (lf 3227941) (lf 3227941))) (node (node (lf 1543675913) (lf 7527082324569524437036) (lf 1543675913) (lf 1543675913)) (node (lf 35738356211743) (lf 8265096213702441074752) (lf 35738356211743) (lf 35738356211743)) (node (lf 436900846807679008) (lf 675614712372822024) (lf 436900846807679008) (lf 436900846807679008)) (node (lf 1035913685531148316) (lf 1071967769371164692) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 53330676293661) (lf 8265123224305089069100) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 8265096220299510841420) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459)) (node (lf 1105974) (lf 7231889373497756303386) (lf 1105974) (lf 1105974)))) (node (node (node (lf 13221568645) (lf 868363) (lf 909817291662245924) (lf 13221568645)) (node (lf 26941055131685) (lf 8412724202890844700724) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 9150621013826612281444) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521802424) (lf 765688905285763084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 7379562406379015110684) (lf 12348883024) (lf 1433735)) (node (lf 8855301943827497320592) (lf 1026943867054456886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385289) (lf 1103478677137915946) (lf 5973385289) (lf 5973385289)) (node (lf 3211583) (lf 1071941381091704852) (lf 3211583) (lf 3211583))) (node (node (lf 85232590957989897410068490) (lf 1008900880973873196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 8855464081656258527296) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 6124994647185017716744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 11543830572) (lf 82468741054486) (lf 11543830572) (lf 11543830572))) (node (node (lf 15235113123) (lf 918833285130797108) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 9150621000632472748108) (lf 127007083520195) (lf 127007083520195)) (node (lf 110620845065368920025317422) (lf 8191147077034557440008) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026922976333217803) (lf 765703198936973344) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 13490069641) (lf 1026943867054456843) (lf 7453340380972290916390) (lf 13490069641)) (node (lf 1062944631225090188) (lf 918839882200645686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 1103489669972656136) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 918820093004709916) (lf 891820485338775620) (lf 5436219409)) (node (lf 3557064724) (lf 7822320309438543102010) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 134704671424600) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244369) (lf 792723697592205332) (lf 3244369) (lf 3244369))) (node (node (lf 15944730714125) (lf 8486367059599694495788) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 8486457146985404858440) (lf 14161600707) (lf 14161600707)) (node (lf 65428391796839) (lf 828747002958528520) (lf 65428391796839) (lf 65428391796839)) (node (lf 98965106638900) (lf 972878684648833046) (lf 98965106638900) (lf 98965106638900))) (node (node (lf 15369347237) (lf 7527136372163099492404) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 1008922871877861460) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129789796400) (lf 7453376393276635529224) (lf 62129789796400) (lf 62129789796400)) (node (lf 1026926277485690944) (lf 108863999754272) (lf 1026926277485690944) (lf 1026926277485690944))))) (node (node (node (node (lf 1106053) (lf 1117002668079775816) (lf 130849266335776) (lf 1106053)) (node (lf 12416589989) (lf 112162266251316) (lf 12416589989) (lf 12416589989)) (node (lf 118760746287240) (lf 131956428636256) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023651) (lf 891789696731086860) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 7527046286976412385308) (lf 8191264189316566958122) (lf 112710479126669)) (node (lf 12819226791) (lf 13690830902) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 134701985955860) (lf 5704933443) (lf 5704933443)) (node (lf 3277079) (lf 882782498147827724) (lf 3277079) (lf 3277079))) (node (node (lf 3556941829) (lf 9150593952646429409308) (lf 3556941829) (lf 3556941829)) (node (lf 105015911276715) (lf 7822320312737077985344) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 5682227753418909384712) (lf 15101321423) (lf 15101321423)) (node (lf 810733704162213916) (lf 118759604551700) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 8486529204579442917448) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 6493992579054663139336) (lf 57731273498697) (lf 57731273498697)) (node (lf 1116991672695062580) (lf 891797393312579610) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 872488965) (lf 1026937269984591883) (lf 7453277329477995986980) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 123157382692916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8855464095949909688410) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 6493947545257412608012) (lf 16712130791) (lf 16712130791))) (node (node (lf 385031) (lf 9150395794262824747036) (lf 909831590682116158) (lf 385031)) (node (lf 16174686383) (lf 14630469686) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 1103490771363348516) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260711) (lf 82470351585300) (lf 3260711) (lf 3260711))) (node (node (lf 2214764553) (lf 8264952087519248678956) (lf 2214764553) (lf 2214764553)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 1843416) (lf 765686706262409224) (lf 1843416) (lf 1843416)) (node (lf 810742499986800684) (lf 118754235842580) (lf 810742499986800684) (lf 810742499986800684))) (node (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 123158993305676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830449360938) (lf 8781397851398063046664) (lf 58830449360938) (lf 58830449360938)) (node (lf 126452897726518) (lf 828759098794573850) (lf 126452897726518) (lf 126452897726518)))) (node (node (node (lf 73735) (lf 16107266160) (lf 828759099599880230) (lf 73735)) (node (lf 26391299309580) (lf 8486529193584326639668) (lf 26391299309580) (lf 26391299309580)) (node (lf 129756131049612) (lf 1117019159479009382) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577847487) (lf 882782497342226444) (lf 16577847487) (lf 16577847487))) (node (node (lf 1695919) (lf 8855301932278463594524) (lf 882809985938522174) (lf 1695919)) (node (lf 3557187603) (lf 1117015860944044086) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 1103486374122078256) (lf 8120967257) (lf 8120967257)) (node (lf 3195205) (lf 96760244731924) (lf 3195205) (lf 3195205))) (node (node (lf 120407060603027) (lf 1116987273641377836) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953518256) (lf 9150666030031676768320) (lf 12953518256) (lf 12953518256)) (node (lf 57181383442468) (lf 7010438362724686807048) (lf 57181383442468) (lf 57181383442468)) (node (lf 981879286095626284) (lf 1071939182068498454) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 55528894275619) (lf 1008905279020384308) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035937878814244998) (lf 123159530176596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058031) (lf 101164197216264) (lf 132507192058031) (lf 132507192058031)) (node (lf 1080966174479351866) (lf 909818389160312864) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 221195) (lf 1080987064931844192) (lf 909818389563260966) (lf 221195)) (node (lf 3288719399) (lf 1026926274868150326) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103500665089097736) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913))) (node (node (lf 96766755176584) (lf 8412670146501176623132) (lf 972885278631592004) (lf 96766755176584)) (node (lf 134152566751396) (lf 8412616119798322495546) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066955) (lf 134703328395332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244383) (lf 101166210138132) (lf 3244383) (lf 3244383))) (node (node (lf 15944663597068) (lf 7527172396562072010796) (lf 15944663597068) (lf 15944663597068)) (node (lf 8338874188302428700867) (lf 119860189937736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 693629114774667272) (lf 61029808136231) (lf 61029808136231)) (node (lf 900818890580885556) (lf 882787997316579350) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 125906229502117) (lf 8265006135112823734324) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1026937270387376212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175186156) (lf 909801896888844296) (lf 16175186156) (lf 16175186156)) (node (lf 1116998269764829248) (lf 909831583300042784) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 1597573) (lf 1026932871938015243) (lf 7305658340891777351716) (lf 1597573)) (node (lf 828759099600830600) (lf 8486421107193269551156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979639883) (lf 131956697071716) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 999876089398591500) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 8412490002516081475612) (lf 7453340386469849055280) (lf 112711552835717)) (node (lf 35737416622125) (lf 1035940071326974006) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 16442327060) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 891789699013197836) (lf 3244315) (lf 3244315))) (node (node (lf 46732801122309) (lf 9150611967044938924060) (lf 46732801122309) (lf 46732801122309)) (node (lf 104466155454634) (lf 8412616123096857378880) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708908190) (lf 6272523563778688778248) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 900805696709787676) (lf 107757508788244) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 14966579355) (lf 9150539918246993887276) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1035937872572366920) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 8191093033839028895752) (lf 66528037642341) (lf 66528037642341)) (node (lf 105562444922934) (lf 84669374922778) (lf 105562444922934) (lf 105562444922934)))) (node (node (node (lf 1409392645) (lf 1117009265149542484) (lf 7305793448880598712356) (lf 1409392645)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1117012562409242714) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528373178456) (lf 7305604284502109274124) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1187979) (lf 954848888547098652) (lf 972886383511928902) (lf 1187979)) (node (lf 16174686381) (lf 868406) (lf 16174686381) (lf 16174686381)) (node (lf 134154915848402) (lf 1103512761596231716) (lf 134154915848402) (lf 134154915848402)) (node (lf 3244331) (lf 765696601867108372) (lf 3244331) (lf 3244331))) (node (node (lf 48380659286036) (lf 8855247897879028072492) (lf 48380659286036) (lf 48380659286036)) (node (lf 864796144299262110) (lf 131954281152576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806339) (lf 882780298318872584) (lf 6778806339) (lf 6778806339)) (node (lf 864785690750451723) (lf 7453178242589612261398) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 11208532131) (lf 8855446056262632734764) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 8412697194487219961932) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676941) (lf 7305676339897124077576) (lf 15906676941) (lf 15906676941)) (node (lf 136348770959414) (lf 909811792493494298) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 1122439) (lf 16644137080) (lf 882806693175001126) (lf 1122439)) (node (lf 97318390292621) (lf 9150620987438333214772) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 134699301371912) (lf 5436465227) (lf 5436465227)) (node (lf 16510730430) (lf 972854491231813644) (lf 16510730430) (lf 16510730430))) (node (node (lf 2214731789) (lf 8265042150715703230492) (lf 891817186803892286) (lf 2214731789)) (node (lf 12148170899) (lf 126450951569462) (lf 12148170899) (lf 12148170899)) (node (lf 136903762026697) (lf 134701986218032) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227975) (lf 108856349032468) (lf 3227975) (lf 3227975))) (node (node (lf 6862900449933387776138) (lf 9150422824656682041388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 8265060189303468556360) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 675614716265152520) (lf 125909316706469) (lf 125909316706469)) (node (lf 1026915282369413164) (lf 828753600967917590) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 10773132750418740527108) (lf 1080962874132054068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 131955623329876) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 1071957875511640072) (lf 16040911023) (lf 16040911023)) (node (lf 918839882200645643) (lf 909820588183601184) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 1269899) (lf 1080989262411497483) (lf 7010555475006696325162) (lf 1269899)) (node (lf 4228243499) (lf 1116998268757737526) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 1103472078054785036) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195149) (lf 765688907835981836) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 9150539909450900865052) (lf 909835983359918150) (lf 1812127763)) (node (lf 531458844581576726) (lf 9150503897146556252218) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122060489244874) (lf 1103500669249847366) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178857) (lf 101166478606356) (lf 3178857) (lf 3178857))) (node (node (lf 10537353356) (lf 8265042159511796252716) (lf 10537353356) (lf 10537353356)) (node (lf 46734412161093) (lf 13422641224) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 792708304429383688) (lf 135805726941383) (lf 135805726941383)) (node (lf 954862086377865268) (lf 909809593470238742) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 10847144907794593103878) (lf 9150449850652492824628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 9150621005030519259220) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175169712) (lf 74773770665992) (lf 16175169712) (lf 16175169712)) (node (lf 13422878792) (lf 107757508788256) (lf 13422878792) (lf 13422878792)))))))
set_option maxRecDepth 524288 in
private def p30273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5603b90b70d2a03bc8704695837a09dc10d903d21ca093c11b86bd0e1e438436485eb055108e611c8fb920b2420c7b4807703220c3407f805b050606f417e8695047508e613c86a104721a6413c8079037a3d8479f8e2d061a08ec35f86bd0e161c3c35786b50d923db412880e1037a016c10d8f5d008246dc15481e10b263e0a7b0c2fd037a01e402d82791ec2390412891c29ec30bf40de807900b609e41869230847309e482a8fab1ec239c403c8191061a03fc12882390d861bec351923302911a8613c86a120ee1a667d98f6703220bf434c9086a31f170c228469981fe016c34c805b04364864815507784f241dc79f82fd037a01e402d918f0d6a1c2c35f8237049e3e9c10d8fbaa0ef06f403c805b04f20c3411d86bf0d7a1b0c385870f0df61ad436486a320ee03bc9098f7ea0ef0c340c8805b04f2463c17e923501e21ac41268f83055217ac7bf46a19f561a8407790768d433d8407f819120aa0c3403c8279238e05a40a486a10e0e1b0411d81bb2042086c83151c781e209e435891c7049a1af438786c9055241e4915c5eb20ed3dc69158de31ee204bc78d521da43a4382915d22b1b6248dc7b051c780f201f411d8239037609348e39020a46f04bc77c522b850648ac17e8f3f1ed23d9c03b8191061a06f411d86bd0e1e1b3c7a6833186860cc291ac07702d2052407e8eb0a45748ac6ba8f3f025e3b1a919c16d1fad1a5634a86be87b701941ed522b8506016c03b922b061a06f4918c23b0d7e1c2c35a918ea4573d9c9158dc0a45f118c84a46958e161a54091522da3ca08ea915c1311fbd47968f286a0a453186433046e98da61ba234dc70d0d35489e03a80e104aa010404552258e161c3c35786b50d9207840ff92238b260aa2910c031077147468e8823aa2630204898521f80b607fa90ec0ef08c602f2347c68f0179486e0be86b0a34b016c17e91a4a37746ec0475219837207f215ac2b501b1485e15b80d8a42b17a4246521385fa463a908c6db0ce51a7634e86dca34b469405e46e78e1e1b9a907c08105120362218c0830861483607980d88d13015c05e86890e1a19cc03480070d710b1616280d8886b020c21a520b8686233a904c0f308b5481e8e586bea407117c02b835f2405481602b920387d60f1a900c6eb091947fe07985fe8d271a4c05e51fd817a1a24386867300d147ee292913aa3f3472c37751f7861e18328c9c68901791ae68c981fe8d331ae437d8699024547d68e586caa3e70d0c15651f18a4a123a8d2d1a504011b4638386d0a337005405e919b0cd147be37d86c2a3db01840d181268db31c2c36c46e58da61b928ddd1bb017947ae34580bca33b0c3405e919d029144ee05e848f22761a2211ac30d046947a603c8234a3cf02f428581b4a3cb1c1c36051e38de21b4c34351e18d861bec34251dfa3ba28bc08a88b2a3bb044c08c88faa3b7125426884b48d231a4405e514f85aa0baa35dc6bb229e0a9a8e1d1c3231d47662ca8640a3af03c435851d580c2068409251d3846e474605e919b0d79473e38686baa39b1c2c35a51cb8e1619da8d3c059017a469c09151c985aa0ba28d4c6bd23520aa233fc70f0cfd462e8c582a8a38f014405151c580f2016c0de91b7238708dc35991c18e1e1af28d2d1a50d6946fe02d91b6a37b061c0b680bd011a46ee344870d0cf9468e070825505511ac603e804b014519be45088b103b62462333c6b10d72199c33786730dc6468a346c68d0179468e8d180688dbf1c2c36f51b98d721bec37151b7837a07fa8dac1a12367018409551b186be0f2a8d7c0d90052049a8d6c08b054e46ae33f91a98e1e1b228d3c695234b1c2c34646cd8cde1b328d1c009078d468638386a0a3334664358519f8e1a1ac234ec70f0d391b6e38686daa33b1a748cdc70f0d15058e03f8162a3331c343395191810246428a0c0832281465e33786b8a32b14f42d851938d7202f43378690a3230a4c123518f837a07f28c6c2a7231702f4363870d0d11059e03f8166a313174c32f51878c520e7425e41c98392072c31151858c6a192e31283070c95192631284df0c91460e0378412a303025c22d517f8c5e167431f517d828605ca8bdc6250c9545e60d98346a2ef06bc1a351758c6a197a8b9c109020e188a8b8c6250c9145be190832305c209128b6d16b0c450ae616682b901b145ae01780310a9d45a604b817ea2cf073c14a8244a2cb0a4c12141b1854a06c41a55163852209128b0c5bf075211421c5c38b002a1b543868664a2bf006c01883b2a2bb070c0e08324a2b70c84192808103820a4c1225159866a0c828abc08308e60db421a51558c560c041795153a2a637f41f48df2a2a745246ff83ed1be1454615486b1229f1c34363514d8186452e063851ea2930ffc1f38df487a701941e946e18dc21a5e3838696a28f0b6c1795145819a034401a41c583860714311514380ca11cc1e9514188ea10d289fc5f70bfe0a3c89ec47d01b1193e31b864e8de71c34379464d8c4a18d4326513b8e1a1baa89cc1f903d200d289bc631226b135c3215133883a13ba898c295048d44be0e38242a25b10742da512b8b86194a894c41d09e9449e2c19118a24b04240b051238c62190a890c4a1094600d288fc6430c0a0ba288ec2a30be5446e16c832b062144660e382910411445e58c84d3166d) (ReplayFast.packedGroup 6 0x19c09242ff80963d840758187025606f402d827500f20bfc34891ef221608da17fc04b00e2017c03e8f61017a0bfc09c90c3218a118420590baa21709348d841259ec204ac09280bc9eff118c2368f7f21f604cc205910a9ebb093c8a142ff88ba3ca423184651e563cbc0d2912e824b06f413a8125046e093c17f8f5ca24f459419f42ff84360bfa092c1251ebb350c09691b51ab90496194821b024a0bfe778812d236a3d72092c2750d7e47348df81bd03fa18cc36091a101d6093c8a19127025a049418782fea36305f40514f619ec202f4770812f236a3d328d6c56d07b508ee0a491e5047546a60e281faa327472c034518d88f60d941ea51678c5618941844f61825636247b080ef20193d867b08ff09f9311848024f61837a086c7e49011049e3d848a1516585361972864d0c90aea42ea8b1c4610d7145262ba835b078d413e06b833e9e7f06f479f914304ea413c88c8ea30bd63a828a3c29b08f603628a1c275235208da897c29b01b1413e82785eb2095449e79685eb1e511b26194834682573f5c364812b1b6144961b283b6a23301040dd90218116478411b46c98d923f5a34cc079049e06ec34c46c981d6418c13a821b204241e412781bb046e4704364922b0551445e903806886d70dac1b48622a1cb064c38150e384ce194a870c1df0d5e1afa845c16f211541be070804104aa41ba863c4850881427e24a837f09651a5e35b86970245422e07e86a08403080483bd1b9078d1a6613a8698a0df01d48d6504d80ea46ea35cc05b0d7140f606f91bc8ccf017433346a184fe1a8211ac07904693ef623191f09f0709e48f9470f88d246c2386d11716811c2e23092048e1309f48e2470788024522034c05700d1052603b814883fb016c0fe408f80ea023a11bc079046d052e03b814a829f01dc0a743c780ba0f1a045c0750115109603d8424878b01741e243cb80ba0f2a1e4c05d0791080e02d82028403016c100412380b2048a211c07b0845023603a808c812301d40484705890e110211dc079047519ae385866a8e031c2c38046af8e161aba381c70d2325199638686648da71b4c38446fd8da61c1237dc6d30df91bc636986f08df31bec38146d78e0e1be2355c7070d5519a638786688d5b1c3c36b46718e1e1ab200ac671002919b633680148cd719ac00a46698cd20052332c665002904960c381249ecf18dc3244f018102459a77cc08122c51b3e04091648c9f1894327442d810610b2055c07d0155029e03e80a68acb189c2b242f78c560bda361c063224d10be041842e8867020c219420980c60822125c0810495090e0408242848b020412242478102091a35ec081225d09260408248897f18a425f43d580ca0f52038c05f00e1029603e80a4814701f405140a980fa02a2093c061024d158e31385628ad7189c2b545678c4e159a2b4c6270ad1130e31484c2897b18a425e44c18c52130217ac62b05e90be631582f885e718ac17946bb80fe44920b0c07f02c1057e03f815e82cb01fc0b243d780ca0f5a1ecc06507b11ad631b91708d6318ac8a3468b86da450a11cc063223102f611c80bd20de3fdc3458de3026e3c6a34cc6bb046d1a2e84f8ff71f7a061c84581bd00ee09dc02d91b30346438c90e868b0e1e1af411b8699216d1a562df8652817b02f47dc9059210601dc0c8830d050606f411d86c30df61a8c7f28f09024b01dc07e816b029102f609280bd0cef37047ef83c3826e3c02094c061025102f6092823903fe02f46ba83bf9f320cc609b8ec6817b0184198827900f206f4186823b0d7a1c3c34586bf0e161ad433b866b0322016c07e86a102d636240738039017a46dc00a806908ba15b41ac83bf07ba0f54802433184f201e40de830d04761af438786cf03220cc477041ff9b623f5c095c1371df1049611c81251f724164841828300ee06f4186823b0d7a1c3c34581911fca016c03090ad01da02f423190af034604aa092c23904f21a540928fdf068607fc8438e7d1e0200fc7ef8fb302da03ac03b91ad04aa086c81541ff9fbe0d0c7d9819104f2421c0258061043640ac0dc909901e201c47ef80eb1f6601dc78080fd008a07fc126921a83ff016c153918d0d961c2c33586af0d6a00540f081ff0786154c848840921191aa602d86bf244a1af2092c27900f206f409286b11c823e6412882370d7a1c3c36486a88d6306f413c8f671d1e3fc4070825102da1ac27b8c0f90d4205360a6816d02d638627b3c1bd1ece09441278f69843639aa7b3c27900f20c3411d86bd0e1e1b243548e5b01c20534358c079061a08ec36186fb0d0a1a84002808a8d5309e47b4414d9cb605bc7704125824a3eec0de807904f2086c7d3824f1ece08da092c1bd00f2016c13c8191061a08ec35e86c30e1e1bec34586a90d461ac4350814d01f23dc413c80611fe203ac1a181b5024a02f40d1850b218d3dc635e870f0d521a2c03c805b04f201847b38125049e086c0d18fc9209a03ac1a191e68d6303c40b486b1049a3d9a7b6cff102d63c4a7b4c0eb06860a9a7b3c6bd0e1e1b247b380ef01d640327b3c279054e0aa41a190111ec317ac8064f3f84a2093c73546a180f20644186922d02911a5682a8fab1fae0d0c075830d04f2418c03c821b204206ec12786bb047508e67b8823920de427c84586951f791a66127821b2079)) (q (ReplayFast.packedGroup 6 0x1c0a92ac0e124a703ac68c45118a461442928c19d0636057a224c4490ca5493e23d83d8a49b01340384ba18b46167c5d0524b8b3216742ca8b9aa493125427852478b3e156a922c53d0ab1490e91b80d900fe0c92920c43b0872385291fc2a306891b8623083eb0dc20f2291ec24f23d103962f485af01c948ee128923a8d8b1b4c362523b811647848f452258082489291cc28d067d47e68fc848ca46f020414980d8a46b19a433a523380aa00d2918c1bb04a647a2917c09904d948b613a81bb049e08da915c46f0ae20f1a912c43b04aa023c8d582a8a44717a4156521d833604060808126a3cf11cc8f3521b833a0c6c149833ea433099407980a6a42702840c1520d8a76155a903c30505e94816183864ca40318742b151f3893e461a8f8c49f0979479e1b683d4877716e42ff43b18762007c1dd51e5a2e2185c2b251d385a60ba28e8c49f097d471e16d8324a38b127c26051c3814246f60ac8180a3770b242fc51b98746130a8dbc1f305f146761d48568a333131429951658c2a194a8b1c1590a01454616882eaa28f152401a514385920d5a89ec4b5225f180c321510d836614c2162c49f09fd0ace15982c4a1fb176c06c50c98546095a85bc11d02ed42ce1d184bca15f0b5418a50ad8382091284ec07b00ea404a84dc07b00f23fda845c30105f141563168642a0770aec1a75013890e110a807c1af02e93fde29e85b69fe3125427a4fbb80b61b8c36f91970d1a003490f4f8186ca101c1e940a580a602927bfc431086a0d9c22d4f7186be0fc47b6c3c70dc34844034412380b21c3c37081229e5f00f407383fd00d13cae75285771d353c6e02580a49e27170c22c43bf89f21aea0ffc10705b6057a095c623038a00d42a381fa81cb093c0dd9142817b02f407290af0ced039609581ff01ca03a4806423b8c1e194a0ffc12b017a42cc0ff821d216d07fe10e8d88825707fc1df81ff025608ec05e4eb1807601a2747c4eb0a3d11b6747846308da43ea747d10d08c243f2350c5790afe188a11dc05b037a09f435091b50d42427474790c91d62068c11d8137201a118c8074eb188ba1a840308eb1026e422c8068e5b08ca01f40799013051e0362758c45d0d420184794823b08ca3cbc8f6828f005248347b8423b84763ca2747cf1b026e3fda350c6a11e9a04dc75846a1825e04c477046998c52194a11dc4631e5507fe095827d037a02f40ff8d751b12061c6a1909b025a08ec35043c3832641520ffc0bd02563eec0be821901ea09f410e8699051a0f0c0a681fe87871a6413e81bd00b601e402591d700e2093411b91c11fe2061c1e190ad23d606840d28f7f1f011a667b68f1283ff3a3c34c903a825704ac0ff511986e20dbc311510b80f209fc8ce50c980f209fc18691d0a187466490f50b781da37da859cff101da430a858c5d90cb907f68cc81fca15f08748434d5d88c61c0a11dcd5d1baa42bc6a1830b01fa08ea857c1a1051a0d3419f50ad80be01e403e91d701b2093422e91d29f7708747dd46a19bc61a8407e8d429e2742dc0de86a101fa3c4a84ec191030e3fda84dcd8902d6350a848c1a5067d420e2dd8652825704ac831447f834a11fa82cc527091504ae10e80bd817a04ac84e505588da1ae2810c12700620f4a095c0bd0256421a7f2c36b076d3d8690f8013078d3c2623c83da88ff0a6c89e42ff88f20f62095c0bd1f7604ac0de827705fe094411b91ef0d0a038403c805b017a3d840c3816d0d220244861847f22850bfe05e8fbb017a3a3c7b080bd05fe3c246ea4fb986ca3cfe23c83d29e1304dc78943c3837a01e409990c50816432485d916321850bfe07882ff017b02f41e190831fca3cfc7848dca9e7f3a2c82c827d1f723f940b680df0d32086c81b469984a644621e1c0bd025609dc82a83c31f6639040de8ec701d605c401f902087871a641e18277037a3cfc01b90909e7f04dc70c469981d61a6473e8dc102da086c79f804120553da621f808c9e7f09dc10d9099205606e412a808b0d021a1435791cd0d9a0784911921e8d33061c03b80eb04ee016c0de8f3f21361a64128816d008608dc8e091eb01d609440de8277046e47bc3428091228611fc2204f3f837a09dc8488d2704ee06f484886999ed203ac0e9869903563cfa853c0c501860cfa84dcd27007e350a848c0eb02da40861289020a0ab3d847ef4709876e16fc22b412b8256415205ec709017a372c7f28f09826e3c2205ec709017a19da7e0c36507a53e9e1b283b2866300cc1da40bd8e123d8405e83311ae9049616c8312817b3d8405e8fa702493eae31286529f4f04dc09891b51d613d7613b85730bce454490f4709817a3d7482c90ad00fa017c0788fab1f7201dc841827d037a016c025807107ba42c47f2818701da1c2412680a7086e1ae43818fa70dd606942458525215d3eae2318fab034a42ba384c27d037a016c11b870923823e9c8f581a508c642ba7d5c45d08ca036414d90b29f4f15cc2ba90b3228e429a7aec0bd1eba415484a80ef1f6601dc13b805b009603c402f807d00e2086c1ee9099205617ac7d3824d014e10dc7ef81871f7e48bc7d581a5212d3efe38192009f57117423280d90536426a7d3c1b904ee0aa436586af239a487c2ba909108124234024855303c13d768858fab1f7e06f4077821b1f823e9c2f58f5ca217) (ReplayFast.packedGroup 6 0x163e2c786170b1537766ee8f9702de39626eec17102d638fa6c7c5c30142116a6c1c1b925b1359601380170b7616e41da47e78c724b8a3dbc0d1004e1dba3cec79d1a66344c0b68d308f3b1e7468c816f1ac91e760b8816b1a2d1b9600a86e507951dbe2dd842e8ccf019402f8dd307d23772297c76f0a5e04c495e84c50a56210a297c76f25ee461429792e501d2019403180611ea63d547a58f4108c215d433380070f3a487a003c013000e3db23cec28505063d5c32d8f468edf4614030805f0ede4b946a6476fa30a0194031805f0ede1f9c42192e51b1e36446bd8d870c6a15d417e884925d2360a3b7d2f7257a1314032806300be1e746c88d7b1b0e18d42ba917b060a1dbc3d187b709be163c3d581191db51e768c2879ca5ef461429792f725ca4bd297cc06500c2017c6b183e91ab54bde032806108060fac7be813120114bd6032805f1b220fa46c352f385a64aa2978c5b90ac54bbe2e08652a5db046425c52eb80ca017c20a51f5a3ea0aa2297c6350a5e45c2974c65b0b1d376642184d50ffd363e02f81b31b1d35566ec81331aa94b9e0968d549d5f4b9c09881371d5d4b9e76c812f1e891a5e34b8202a5c3357c0968d448fe3005c01285bf0b8607ea3d9c15902f914be29787b30366210a3d9c6350c961f9a3cec7b303661e72297c52f00be362a297c4c51e7a0c1431a864b25c24b9c3f8852f10651fc603280630f02046476f8ee91da615d43f8858f1db7018c0308ee71d563b4c32d8edb05fa14ac3d952e780c23aca7fcc2fd1ff13ace09881371d651fc643887f1036614ba970c4df25c14b9642181b30fcd4b8e03280630ba6163a970d2e325c21ffa971c0611f0a04c480a52e180ca01841f88f7b0262401a96fc33506a54b76032806325b715142c652d984ee1ae296bc667243d4b56083817ca5a70d6c1f083c4a5a306e4967c285243d464e24591930ddd1a8e02580f100e113e61b3842c846b13e40b34005861a094411a8149000a004491d42358d4646848f78683046a001c045433389da053a143c287066548ee13a923aa59b01640cb8690a5970dd431152c98516097c0e38244a58f11dc1ba842ea58b18c456052c39efe115a960c14106254afe95f8113023223da95fc8af022a28aa38ad2bf0e2a046439152bf822a044c3be51af80c246ba95ec63522e14aee2e992b98c72197295bc62f0c7d461e26f9186a56b0e0c959c53d0aa94ac630184b4a55f180432052ad8c0e12bc2ac52ab8a8a158a953c597254314ec2aa529f85be0bda910c5c9211315042d84fad8b8602841364fa5872a0e9c01a488580364882428c05301552106420845483ef01f404085c103ee09ba420c07d01020aec0f58268907b07ac17c47b1a18601a222ac7cb08aa1d4c7d187270ee21ec40a18851010201fc7d64709810601f401680190e12114a3d8ced5108111563d882d9107a3e9422a888b0eda08b493a886d00fa01fc18a814303021cd222ac83d1f4a1db43d882d90ee220fc94f92a1254e222c116925d06524aa444286390cbe171c2d9853d110216fc447887b010601f4040845521120e7c2448816a55318cc2a0860ca54f4a3c94f52a58b76115a8c4c63923114a8e31683290cbd4a86041807f09261254282886ca53f1dc441e87b11f4a1db443d82d9253e223c1648771069e4a74445529f90560204243888b211308b4844529d86524972843c08300fe140a7dbc63722f53e963b88f3d8c6a45ea77fc4870a5120f63d8875324ce1dc47d1883d1dfe0b6403e807f210e050c18a8e391e7a094412983131f6e3e9417e820b1f51421e41e927510813bfe93a87290d3218c43b8808301023bfc39090870e613bfe94785bf0e661cb42cf8640907b1d4c3b88fa30e4e20f411682d900fa020418a8e7502de3bfa41ec83d253718c494cc4d10c854a5e1c28554a10f08b420e9086a52b16e432952938a3e198a940c1f30ac91e6e26486428ee30c1c42f92810f361dc43a9529182320baa947c5bb24fd1dc615d8770a51b17bc2e3865e8ee349ac03e808104da09a42e081d30ee20c048e48794a517136c25e477183a61dc2944c6310c811dc618092890c6247243b852898c82167c423479ba5020c1c42f807d01021e6c39e863124d61f5c320859f05761f44943c1ef04d149ae03e8081058649aa942c2d302260baa941c2d305d54a063e58fa30e4e3afc428c22d10a140ce768816d1c113a1e129824f1d0d399e7338251206549fe041807d08ad49f629e85569f4308b475f4ed5810601fc28a85029d7f020475f8fa102da05bc76a4fa19d7e01f40408e0d02d6393a71bc07d010201fc0a180891f4238dc1278e34a4f7132489e5279883a16c293bc4cb1d8149d6041807f24d91c96392811502261dfa392c71702321c92939c53d045a10742db5271892a132c937c11909693e8e03e807f02fd3e8603e808100fe38c47d082511f4549b624f8504a4d716f41365263845a0c5275fc07d010201fc71a8f8d02e23afa7b8c4671ee13e4e0f5826e9cab01f403f8e3b9c76498c76d816f1ca938ee71d8f92a4d318ac32952678052032409352658992448a721c17102d6390a760c495096938ee76081711c75498e0b5816d1c2549860b78e5ea4bf014c053525d845a0c4292dc1cd039e188a92cc623039e0c9292bc07904ea1a42234c07b08d2))) (q (q (ReplayFast.packedGroup 6 0x21fe1c68749086e0914019842f08ee11cc437c07b00f2163c98d884a90ab19743318619063614023a5c57724c119de3c18755002e213c3a484370e9621543b386770a6a03cc427885500f601e42dc887f212e42547ef8525213621ba43fc0c5071a091412381c11d1521f630384f48cef213c42a8749086e029c025807b00f219dc21b80a7003a0e341228289086e029c025805104451d460ac85028e971e0c3aa8017109e1d2421b8751018e03c42178033003e0d9c1b9836d10aa162c26087670f0616e40fd874a8ea3213c3a484371046497c053801d003e012c0288751085e035c23982450e961d9a41bc1590ec7140431083248e971d2403c85b90ec61d2c817902d0a6a3f14292886f070a20d23a5c4130e96202c1bf88368e97076c3a5476380f601d42224751803e4714219458b818a031c1228033085d005e3aa878300ea01e400b88870ec616e498e887c802f1e0c3aa807500f221fc7d7858b002e074c12c8750802f01dc03d80791f66067c03a8e7d0b721d2442a843700e640ac7d880f32432426484a925f002e012c8468dc107ee154c4058413056e11e406c4fb180f201ec2fe85c70b69162e7d787830eaa21fc42a838d0b160314122824703820b2c745c5b900ee01ec03a8e8b1c8239ac797c31b0e7d3a2e07882228b171e0c3aa8855071a3ebc43f85b9001a02cc03d80751f6239c42c58e8b1f6a07040fd82451d46013402a82951a4e3a547528f2f0ae6430a2c5c07700ea01ec720819f071a39c42fa82891d463a941228573004a073c425920f08f2162a7dac07500f601dc720819f00e6088c02f85fd0fdb11f414a80d88e7f01ec03a8e911d16396c1a983430fda1cfa7d8c38d0e9210dc053801d00960144122828904453ebe3c187550e92215421b80ad001e000c05a807700f601d403c8475085e10c4019801f06ce0dd41b684fb263238d47d78fb1014e03c47da8d6b07be01a433986db078e4c6e2a085b6a63301dc03a838d049209140628293052a029c1908e491c7e38cc30d909d8aee1644425487f8e92215421b87678ece171403d807500f2096422285b703a60de429c856690c711e47c048558b8216f4413d09b10fd1d463a888238b7a21523b1c8870b7a1d8a3aac7550f051d2e1c2874a8eab1d54427481f806608223f6c1db0fd91f7e30d831e8f9f0e14222475d89b614ca3acc15925b91d563a4875d00f601e484d85b5244216dc2e3884b0c0e4ae43aa85092266218c84e851510dd1d5695c85090b8244cc3aa909d0a2a1d623e2d17b22e216242c384791f0208342b3475d80f601e42da807b00ea01e412b85e908851d2603d807500f21d742e085b90b7e208c41387490b6a48842db85c71096182431c865f04ae0ca415187df24ba1f123aed31900ea01e440f85c30b761d7443f887d04ae0a8c3f6807700f601e42da92210b6e171c42586090c72197c18a83350f9d4c6698f931b0b864c6298fc07900ea4c760ed8258a637426c3b15319a136208a3e2c3350f894c5e31b864aa62b137c25e861922e14c4e19a865ea623187c2c6530585b60c8296bc477052a1782930c00725ad3e761c292449c8b39149308f9ca5fb16842cd85a5189d4be61f58f24a2a740f48a952f7864a09748ad4707a07a37fc3838e00a07b4bf481e52f58b2616842cf8ba2a4972e749258b96846b042411a52e58802149c2474f1b81e23c6a971cbaf035a239a96ec49f0a014b3e311836b0a9a00d292bc4c90c7d3be61ae843908450e360e38ef8809301241fa8553071944ee0df82089edb09e407785eb2275375e02980a29acb01dc07f818f2335214e317864090930b4c30648458aee4b3a1f6c06100be0fb442292f91abd1abe34086af03c1211698283ed00c20fac1f88f8487db375c09783ed25c5199e24a84b287db4bd41f68667260a375c09783dd108a3db44248d6525ed21261ee9256908b191c1ee92e5109221147b685a110a63594329484980c6017c96e88491bfe15d46d952f59bae04b497a530f8d66487a97ad30507d64bd292bd2e50ca547be8f491ef24ad39c603a807b1ce14c2625486229c8b05c40b58e44a60b375c982812f00ca0184984530d85460d2a792cf2507ee0ff4882530b87fa33d2984cf7b08063df2983c12d1ab54c1602f806500c2356c6eb812d1b0d4c060b89300a60701e40de8668a603037c04652fb8c3212fa438c61d09811f9e3f38870a5c7019402f92e31bce37c41fa8df4a5c7017c9718f971bd94b8e1f183df1ed9433e1fa8df0a183142429a4f9787d23e5a85ec255011d3c9697190ea9db716e49554dd79e4a375c76d805f1a893c966eb805f07d60fa46a44dd780ca017c7924dd3845a446a333c05f1ba6199c8678dd68ccf374c1f586669ba7017c0328dd3218242f297bc8530b4a216a1f6c06500be4bec38383ed25ee37c21f6c3ed07de37fa97dd30125f64bda980c06500be454c70052ff837a1ae297ec3ef25f70fc41f59112a37f09f48df488d911a0a8c3fb52f780ca40f2974c5bd0ca50f0613b81b904aa413404783c10d02473490f52e5804e005c3148627076d433e1f890cea183100c86052e3880643ba883c60505d540f681e84010806441a81ed103080a4412792cd411e4a100c7934f9787c637a27b6c05f1bfd3d5e2a285649e8f01dc81e4f4187ca43d276dc3f11e65) (ReplayFast.packedGroup 6 0xacc01a809f04d948ae159826b04da027c0f1803485870b0c2ff51db856648bc06c4e9181863a4284bc59f0b46284274dc1ad11a52c466158b1109ae2e42748c161018e00c421a4c3789d212fa619c59f0b422e9a5fcc3ab09810f0607083c09623134c60a4b0f87da204a406c3ed1019071e74d81c7014248ac5878b1102ce0602588c02f0062092c06b8434961f034c06a931e921b24345314b0d805e059a582c4c91821292616982ec920f009c4834a45853a0d2a4f4c11923b524367fb8a5a920f034421a459186ea10d218ac6530c1e19720e3ce9b2456292418a8907148a071c8ab822b083227a47fb890d10fa16d42db85c90a7216445878143123124365fc891d26422c42483ca45038e455c115841913d23fdc61b85b50b6e172429c859118650c569158315121a241c1158b05028642ba486ce9b24560c54586890d17ce04748a74a498bee291623b8295263d21f643e85b6862b3a6c91589e90629164631c859093d3073c12580d7086a279e1ba92a685230a2414841cf839e425a18ac22b08323a444f48ff7062a279c5228143115d27a64f48a4911664c860a18ff0a63f092c0198434a63b13345bf531985a24862981c4c9099a2e42980c4c918294b961cf92aaa5a3182c25a52a786ce158a79ac3351e6948ae7518e9b0ca63cd4307833d2456197292ac59f0c8949468838640a477181c2db522b88ee10d491583670132116a915c435004e48da911c39f1f5d48660a08320a41b06bc0bc51c38a76164c2aa4e8785763a1a8c9c4951091460e31b8586a2a718d4858510b88ee0afc2fe4707a2a61c1a11dc23b2161430e19e8e7ea13b11dc2fd4e9ba13a3a6a587cff70b6a2c442e48b0ea13b02840c091c3085210ac0ab8153014242748618270a13b020c84e50c3a1860af490750c3804a033c125509d838207b484e50bd838215a274dce9b2129427612580cf0069426e2708532a133047493d50978382159284ac5010c26194a846c4c716fd40be08e92829fbf047425a4fc5873e104a7dec4e70a653ed6494811d18053ece08e82ea9f630474177477787da1dda7d7c1ef0ad53e5e26384c917393e0e264885a9d0f07bc13847fd87da1ff238ac7151d0d3da62d092b49e6312242984ea1835e05ca74dcea11e623a6a148c2950bf1071e0e3829104953cd633186610c724b5a798c0c50186092c017815e9e5f189c3294f2b8c6a198277cc1af16ad3a9626384c917053a6e2148e9a9d470afc2ff4ea1863639fa395c7890e5642dc4194e9b810639fc1499251033a008c06c4e9194563fdc5174e879dca3cc42928f349d0b12d430582ea9d030a5433143158b6e182429e831513cd39fe329860f0cc139e626384c9142539d60d785309ce30e0c3bb4e6781d2464a002c279000939960c8910a9c9303a497248538b2a214a71fc0e1247538b67438e6697430e04953488781de488a288c4630a211b8607486e08247065c091487f808242f2427c05b2605212e1f88f968667064c19948278b2a2e82411c0e31ed11e0e2dd85fe8ecf03b47de475581d63e0a387c05d0e1d1d2622f8ef88e7f00fc98046d181ce495235ec59324191ade18091b68cef0b6c18f4235833e08d21dfc19f077d13f614886bc850f16f42dd80ad050e031c05480a7106e007c21942878b7a16ec0568431085e20dc00f80aa815b162c43f80a6809b01440fd40178eaa1e0c3a48437109e005c3b385c1104d005e33b807700ea01ec27e8e4100f239f400b85bd071a39c402680d7048e0c6c331807b00ea175423d8ea3109615d474d404d8cee13f402680750cee01e403d84fd1cfa16f42dc80771c821e0c0628245048e070418d8e6b05961cfa026c07500f63a840268e9b0b7a01e473e8783015a39ac0e080b1848a0a5414485fc815b019403a807900f639f42de838d1ce201dc72080b110463a9475185fd0ae60a2490792d1048e066c0ce86b7061638b474886d105fa0a1a026c07500f201ec73e85bd071a39c42dc8783015a003c05a80b101660ef44438e6b038209140fd8295009a3cac6938fbb0e15221e1de8e7100f601d44118f2b0b1e212a411c5b90b7a01dc03a807b1c8201e473e85f51e5e44c227ec7830eaa213c3a48437104613f43b34745886210bc24f8367098113f63c18755104619dc3a4843700ea01e42dc84fd018e162c2178033003e0d9c1b681fb1cf239ec7328e7f07be460c3a244fd8f061d5400b88230cee1d2421b807500f213f44438e3f08ee11cc73d807500f23a1473f8e75015a003c001807500f20fac03486730db648ac7414e3f8cee01e403a80770f061d2421b80170eaa208c27e88871c6a1edc42780730862054c06c82b71f61221e03b8075071a21bc06b847708e609141238033039e10cc0ac85011c66392471f8619213921be218842f00660dcc8b1824889fb21bc3c186770eaa005c03a80791d021d2421b8e7f09fa007c443842e89fb19dc03a80791cfe1e0c3aa801710463a043a4843709fa221e23b84731cf6221c73acd1f1cea3a2e10e85fc910f02b400183eb110e01a227ec07500f201dc71a85b9086210bc27e803306ce07ec73c8e651d06154c70684c1257d1d1640581db0e89221e056807500f219ec3788fbd1c9d21fe00e801f048a035c217486f8f061d54411838d109e1d2421b887f01ae0a54217836d10dd)) (q (ReplayFast.packedGroup 6 0x1f3c47b88f9117e23bc47f483b97ee2ff455888ef18011f3e95d87cf10764cb45fd483ba57626648ca85c70cba18b49a2899a8f9f28ac51689d111de28ca3dbc25b268616c2256c83b15590a1e09585bb0b7216f432884192576254442a8287147a12b448d892710a62482256d30117a2314c99989c8850f04ac2de85bb10aa19444a887cf0f6e227c2dd85b908320a1c48f89a911e50a1e95d85bb050e106425689a911d9215641b886f08ee2152476c8ed11de22f2256d2bb0b7246f4256489fa57616f420c889f114a271c41b822b2635227e143889f257616f420c8ff710a608ac41b88a0913f16e42de91bd113d1ede32885bb12a24aec2dc85bd08321edc4ec8a231352296a4ecc9d91352287a4ecc8af106e08ac7c147b7a69625022c5c5bb0f6e16f404186630fbe11dc2ed858b01b1254631a8f2b22a6197421792c706e6140418c86228f9f04ac2dd88330b720a1c00b85bd0832276408e89510f9e4cfc9ab4951823a25447fb822b0ec61f7c0a0833502e606ac4b349d9a57616ec2dc85bd15b627644d48a1f2699295e19a87de93b30c2c4ec8a5695b74aec2dc85bd15b64c8c4a04adb8b7a16e495d934a90770b4c95f82ea8f9f022408e8419216e050422181790a021d8c0c380ed06e608ac1c6842f2636095c12c845d1b06382a3c8c2c90bf904ae0418ea30f9e10ac21491db062a176c3c88adb211220ec0958bf501061ff48a391d983a6474a5fac0830f564c9a41dc7cf21121e4418a85db0852020c5fa883b264d2fd618a85c7257610645fa508982b60cf4914850097eb46548448bf49337214c4cd4f2f956a2ab44298aae95b71e4418a85c725761064517908914591e4679793391d461e4456d88b315bb228c48d8c1d118d2b6e18a85c72672106495d919514bb422448c47918f9e3a8c3c8841914ba2b6c08e933f15b939fe26292bc95bb0474941895495b704749418ada94bb0c542e38fab232a04748ec8a59a5062b723c8d2bb0852020c73f8a590f2229749b18f2b06760cf4993d32701b14d8e4298a629cff4aec20c8e7f0c764c8e31a865d0b8e4c8a993c2cb0bfd4c8e8ca8a569cff39fc95d841926c614cc26292bb08324c9c9918a5aa64f448c9935363a6c627fc4fb89f913f6132495b53638f0617dc14e85c7069646540d78a4ea28f15ac2b283ad228d4d86164834ea6bf1c043464a45948a17f22b4c1590a021874310915b0ad2112c0bf412b873e04ac2b1856b02b24d7630f915a9f8b13345bc412b873e116c2b191d70c3e3f140328627073e116c2b1856b0c3a185c028812aa6ab0b243c15353859603629a4c2cb0bf94cf607985fc9f63076c7d852d1a5a20bb298fc08502f1485e17782eb0c16181425b85530c81476608e935d213342646084b318596485a3e7cea3267a4c7c3e78b31113222fc47b8c1d1159438631a865c96633a8c98f87cf21c22cc44ce8bb1956230745fb4b319cfe10645d8932316612ec6419841917624764996d1950b8e197431a8ab5183a267a8ecd2bb08322fd49a98bfa97634aec4cc91950b8e198c194932d068926665d8899917ea2ab4044863326921112870d31f0f9e4aec20c8a2f145628b44e888ef21c228ca477c63323b11f3e751933d25761f3c9aa935f11de228c490891b070a076c29d8558a6bf106499e92bb26be4aec991891926a6247a9afd323095b246446185410c660b4c4248643095a0baa9aad33d083222cc99188aea67b20dc11d886e8f9f3a8c9aa933d0f9d4c0608e930126bb466489e533d9d464d5420c933ca6b718d49acc4e122e125469418950a6af4a0c54e533d823a4a0c99e933f15754d5651e92bb10660c2c20c89d925764c8c52bca5714b64d4e2a093518c6a19749a7c5c70b614d365118a1d21c318d4391865c93b34d2c50f90e101122764222912306f20dfc262840f1415287e50f885314394d2e49c885312754d1e02880aaa68b4d1c0448445268a4d261bc86430c8213141fc840f16d94d1e5d881db05d20b4c54a534583b6465412d93438b8e4cde14e85fc983b076c8e94bcb896249124d4c3851fee11141298f9c8f9f047420c89a9179602243e78c1c97974cdc5e552cb86e64b2a9a0c1410a014cfe0ed82eea67b4c8c4a8531f93ce4c7a870cff7070a465414084451f3a022404381bb21c248c2991d32323294cee05691bca673056484a5337931e2a840ed8a4885230a44122533581120962999c38501121112998c93d144202240ba532fa2ee28a2996c29d0bf14cae14e826aa6034c0489e5329a5062b5a993c9d913b64ade2ca92b6a64b0bac30584b6a647171c2fb5321868e171c1948662a63f10bc953c4770bed48be0e982e8a4573c6c1384ecf9d9e3bac0b68e22a3b7129c0ae85009cff0cd473f5165810a09c27c1cf831fee214c52e4f8394b24c6c52b483386da11cc21747df8fbe19820e1d0c303851f8e0a084f28e57448c55b47238b8e465238ad12313a9070e0e381c30587459419241c383860584018910b0869070e0e3876302b605740a084290856020c16185350e2a070c419922a8387070c3f18723263e3e0a0e1c0830566476c917826b03864a9c18f4715838e1d8c29a81411f564c847c180850e2a1caa7c1c2bf04d91c567c184e50e294c8604181c708521d8c0ad815d085648aa98fc085201d4a9e14d85fca45f) (q (ReplayFast.packedGroup 6 0x26cc2605229866a0d424d9d3570926186499b89b324520ca40be814122f22cd427a8b27083a2cf29b3c4d726cd4da60a0817ca6cf448c5395363868a4d8c9b28c41054626da9b2d12917754d8e62d82a313914d5e8e2935709814d769418ab8a133067c84c5357a6ba4d1419a9356a6bb13049148619266e4d5e30e83292662311453acad5129e48fc53a5355866a45bc191934d852a197a9a5c63115714d1631086190642067c28f934388fa197a99dc0d70a3d4ce618f8f010c454cde19a8660a6672b148948a9aa663189c94a532d87524c9e1b3842ea647189c17085490c454c866258bc9172a1074863530189aa4432972c49309814ab62dc8faaa54f186425d9170a46305048945209a45e159a8f0c56326ba15aa8dec4c1048244828c0c4c50985454e2c68589220f11ec1e950c387fe110284cc0d3034a45ba52cc5bf25c920ee41d861d14b1403e2df83a925553e0e8b480d89e6b171c2f84ea18b4a17ca73ac4d322451a56313869498a3171c2f74b0585462c12622d1d3186b074c2b34bc7890e02242214bc5854617c25d8c5450acd20de41b933b0b7e15a2594c639259d2c160d7834a95bb00d417092ce95b309541774a5786ce10ca4d9c5bf240124ae495859f0b4a2e62495cc510b462e92486cf3514ad22ce4d98c35183a2b2241dc3a90b1716fc2b14177983a2b4a08dc90d125614d4095849f0a0205043ac811b0c52162c41d92e91f5616e40bb88b314a206b4998417795ba05dc08981ad02e505de5e38177137920ee52e858b8256162c09587590236243431492e9093e14040a08ad917a2249c5aa883b18912b668e88745098a4154858483b907627224a8c4e90979229e26e853282372544095811b114e454c2184951823604ac314908312a105de044817694b7076c9224a5987521302522c2130b1d2676192832112730a4c122411b82362434495c43306ce0dcc260812a921b04ac453c629210505de08981768f6f076c337ca590ab1046e08d812b0b17127c280815b0c52194c19a858a82eb15240f38564823705d408d4315a20e190a0bac12b0b721a6208dc12b0eb2267424f8501062a05d445387b7023622940ed91d31195046e5a08419093e140429a843702820c2c08d89c103b6127c337411ba32a3fdc140900f1d42046c25f84c1098a0de473a924501c6076c91891e1011d1ede453853d02561d644ce849f0a020c540ba84190a6a2434479891711b222940ed87b7248a0de421f84bd098a4432486c12b093e267418a8419121a2cac5828974921b04ac24f8535114e267418a8419121a27045828bc8921b06bc9909194914f0c546104175828210644a08535116e296c4ff8a55121a06bc0ba82530cdd20ee044900e8cdf29649224315825619bc2dd8419062a127c25f84c50c86448c31792bb15b119be0958759133a229c49589051076214c88f92bb0cdd24ae4ce88a7083204ac24f8535125624e48ca85c723a2131482a865c92732ca4582896c925704ac20c892b232a171c49c91d1098a447c89181db129d24e60d78a449257127c20c892b178a2c144dc492ba2ee0ca43a284770cc5229e0958759125622bc45392bb1161229e47788a692572674095849f0a020c2c49585bb083228e418ad1950b8e0c52495c1410bc6106429a8bb11256403c49c91951fee12fc2608745050213141bc845d256e49142e886c5246124ae4f78b0512552ec649b8a1b160b02242228a5986f2130249cca1d011224e24cec5bd0d3204aa483c0eb1b0520ee26291d0850f131425f41c380aa1302095c12b050e29642dd8fab0385071e483899c8387070c0e392bb10752966095843314b2279e2dc89e694b3070c0e38a59133a2ec4517490783b6474c558489f9f0609120e3c1c726aa071c095843108ee1e4211dcaad123625220e3c1c703862cb20e3c12b050e070c09581c7083208ec2e3919517b108ee2dd92a72379071e21884770cc60ca423b93370689070e09582870256430c09581c70386241c2dd823b086a0d9c8de85db0066091484c801f08b647fc05141c78a6a071a3cdd12303b625520e3d2bb113e04ac21890b10c3618b40e384330066035c1228419064a05045828c2b0c8216543cd8c44a187454c52e8430913f14d444f50bd8b7617da61cc495181d296609581c6913f227c09582878b720a1a44fc89f0b763eac52c4a5d8b763eaa52cd0bd0256227c0e18c392576241c20c843500660d9c8de85c70bb6091484c919514b2297284cc5bb0ca61f7c30a90c32302490a52cc11d213229628dec43506ce16ec48380830cc60cec19e80d9241217ea85eca3908321c8c44f85bb062930e62dd92a6838716ec0e1489f82561064218843301ae42c48a980330c3618b444f85bd048a0c940a08b051872190c26489a313522eda61ccff121792c1661c8b05184130e67f886431871442e1c28666a17b2f0c4d489b6a16f0e141c18b629f07152485e4bfd870a12ca5fbc055076d2fd60a0822b06492b6e317864294570dfc2638666943f4ab430649d9899226660ed911e838f442c21841c38386071c4cc499b823244f24ccc2bf1f59248601982449237076c93e489f8256227a476c60f0c22161a44fd2a7086121be16883248f9f186c30f8586850f279c95384348257106409586510b7a16e42dd8833050e4aec4a888551076) (ReplayFast.packedGroup 6 0x2cbc5f88be3054610741a283291e5614243f1817c8a932aac54d8ac514ea125419491330a123caa297c05117de2b4c222c2d325210e5608892bd098a1a5402885b9072a073c0a085490a5e15a416982eb05d2074c2b583790232265c5f18fc5083a094c222456995564ccc24a8ac48a5f2ebc54d852f177915265f78ad3185e14be8e9866703a60de42b541cf8a9216e40e7856505a248ba1d6c5690a1214bc2df91e1075a49fc752450d866a4d52269c1590a521424056c17f0ec602b4281439582b216e41ca84d30a1a188428289e70a4711d4217450d864a0c84149889e82231ecc08843958a9216e497881cf074e0e5431082e105c64514217850489a7056441b8502822304445208111146e0144512849d89924dda24dd12313bd125e2848528888717642fb41118d2a04446078443092a125c6158c19177610748998523088212c49bc4499840a163224bc4430cce126424a837909362b0c954849726d244a224bc497179d126e169817d24622a9224cc443092a199c1bc8ae305a6474c61a85390a8a18343198c56888701445f041118222301422184c90e55125e2a292088887014460291371551047e268899a82231a5408889e9023d106e2a0931b0c1a08ac437438f8a1219821bdc5b91ead047e028811f09ae448c55341d58a121f8a0c9c1b30695047e02883dd02d2154418588351062265c5f78baf083a2aac169863105d60ba40ec81d5023e181c24d849d0b6e199412986d5071e111208fd1330c1a44a40c9854301fa19b2088c695022201443c4811f1446284c519909f1499047e088869500a21e2408f87150292427c89189cc8293448c4e7411f822201443c4912313a1044634a830b02d20144221870d09a604445c68acd187e21a443589b71786131c1bf8483096612e429885290882125c24c811f031a106c289866b0ded044602881690f4a10cc24a830b096a199c088811f06fe0dec5498815102226245d39133225214340a4869f0cd719ac0ea91d28f4b12545e88b65154a131c169866725520de45e785451889134e26484d30f4a448c2648a8706fe201e89784b28f4b134c24a84c90616199c891838706fe0dec3d287a1151e251425a91292266044428681490d3e447c0ea866a89a7132426991231531134e26491230cce251c540837922fe2a7c31c8edb154612242d2911d0a52134c537470d8e1a2f245ca8e7918623124623837f22664c84402c50925751c3699184cd26061c345af8b8512fe2014403841d05a618c424a8ff105d60ba4899860d01fa047c0ea81930a8619b2269c509266d110e02890c309a62dd44cf8bb309062fac5d98c01083a110c0428ab523a6094c43e814102f5134e9ab84d3155239d45b444d394e2134c541897916e20b4c20e82e903a63a841bc856b0ace16e42a28b7324422fb2750c41d088211142918253247613ba538d12315622a0c4a4841d090645fc2208529155e0de428486391db64cdc5598a7105463a829abca951cea2d62861cbaf17e62aac5b58be317de18c420e864321861902336c149234219b2991d12315362a2484f8ac4a1870fe4861489f913e0914979c01d00660eca8aec04f04453f165d78be317de107443e4ea58a9216fc2b18565073245749b84bed96de134c5f64c4795ae311c73c92f31891152630f8549133939e6618849517e51e263c48a1314aa131c51947898f1239e42698a028f1328242668a288e1b2aac2668a888ad316fc2b48750848300940e8824101b110ce2198ea509ae2f82219cbd71f8a3062067c0cf26e107a603f802b133904ae095845080a310cc1d4839b075e014416d82f703d24d5a028d375255a10cc1cd83a90e1a0ebc1d180510c6a4264953932327061e2298ac3ed0ffd1e263c5878926e1073e4ce81cf064910ce34a84330d2a4cc40289315093e1d6425e8509098a28dc51f8eff142d4c569ba93150d2a4cc40288a372706426631a8335266e45d423e851f019242629c1ca3f142e121c4f9930114094e06218937f88ea11dc8705375a6ea4df616d937b83e60bda9bac05126ea29040289377a6c6190a9bacb1114814dce2a093678b9216ca9b2c9b314a94d8e31889d288670b6c2608fa305ee128425181f922720304219532d89aa281290cc4890a5137662438a16819f033c1224b1189ae28da219c0a70305014602884330e1b127c3ac81590a364cb4282443380a20ebc1cd83a916224dcc219805107524cc41d184e91bb21c32866c321064602049a2470d89d20b9c386936706122d5c59584872199452e03f80810645376625f861922964cda219c051075e0e6c1d48433162318d4953932326ad10ce02883af07460e6c1d4933126e63e8c27484331bb22c449a284d7181e12fc249936324324d929b1c32926c510ce1738341061213a47d18433218a4dd4587934526e200bc0949376a6f30bac1698ac2a6ef3dbc25f849315864ddc9b1d36926c54dde19482fd063e0e3483353758c8618c455f8a97083a2ada9b9c05107520e8c1bc9331182a4c849b689b2a6e34d1401a936f82aa26729b6c4d916f1452e0c1817d24be05448a55321a64230c29b5c41d0e094d5e7d1818302fa497c0aa80c100694d1617082e3006926ce9a5864280a347142608695136618749a281a50a3e031c0c180a700a2159a9aac3230642020430d93549367))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8660781d717752a6e243910c94eb1ac40608a7524ca132492a8ac094eb2d040d98c2d261a26b2358c0c1154e44dc5f040ad82b20b6c8ad86b1133a0094192838d260a0cf43158a750ca616ec056851b0cb648dc74582cb044529d6315805114ea29f62e2865294eb056416d899d004a0c94982833d14e245a491b43a18b4249f2060c3a1018229be0288c10874303044d180c1074228dc521c1db23a62ae2510c02f26dd277e26f92bc936b3cac3f8851e935313148b84985936a3074565474383b61af2336c4c72431125e20e89a88843074c17b432f890e14c20ebc4cb221506c62658834832749644ce40c193be030209fca87088a2da208bcbf9072e4d12060c0c10cda189432985bb00a228845218a75022e064c09f8a6f1735064e5378986827f076c8e98ae11522246c92283f52601045e08b8193027e260208bc2e7002e045c2d084890bda171c87084d5092d045e0c9897d130a25143a181b305a60bac086811705d20d1c1a581b103ae0ca413c832f22ea171c8ca841f0842466a53ac6250ca6056453a8621089b1414226817e9487288433686250ca616ec0288a43169e25cc60e8a7c94872884060805114862c7c53b848909aa0b4c29882eb026e04b40c1817d0d4605540948d5e9487259c0ed82e90c120b4c2ab85a114d92886060866d0c4a194c2dd83a113e628845378a10944327cc0c9893287430b6c90342fb854648fc1948c5122e904fe244930081a314f42d940c1818219b43128653257a137c26285bb0f6603441d08633023206cc8bc813f05d60bec55b43a18c662cd2068cb2d17be06cc1a582a3132503060be815102b201fc33683a101820c640688aa08743035c55140c1926e05f431287810cda194c95e84df0b7603043f8832907411fc68ba847d1e550e864f98933247e28fa060c15102b228840aa807f0c4a194c2dd851f15363cac5218391074212a459440638b76017c03180c10fe20b3c1114a4382a2290c9214aa386762a8628f8f2a81a30b8c170937f01a20e441d0914481a3034430f862108a602749a283cd06ed2a6e28f85e121c129d653881e9133a0c94190802505260cf47c14a718a3610a42814a618a1214aa510c6350c4a2882521c09708a528864bb90e1131f11d428f497788ee4b2c21a4971806612a2336c9df0cd9259685b84b292c710748ca469f83b60ba2336c66d0d3e01444b18a6f1671258e58f870da57a1314530466d926e1a7c3368a0f12c62594386898f183a2a824b2c70d1441258e4fe8971183a29ea336c66d126e1a7c4bb8a4314de27cc4b1848307021104922841903b625944b4815924d9290e34f89370cda25dc29e8a4314e22a6c53a87590a124744262839495372a1c60e897c94eb1ecc5b44a71940e280c3ac932d0a120e52521cb1b162e27b44b0849f0f6d25de521897714df1354530c1b314a714ac28486c91e5525de5218977083a46542e390e10a1239fc1ca4a4394862984529896392c630745374a6193de294e2418381149b10742204a438a7a2c5c4f68b1512c2076c4fb86210cdd19b649b869f0cd9283e5478985183a283a4bbc977150230745004a278706199a336c0510f6619b45138b35170e1c345df4a27944e28ac9388a0a944f49c450e466d944e2cd4336870d1453281c2228a868cdb19b450c4a27892a289c1c28a29211a12ca514ca2b083a26a44bd4a27892a132c93b84b30232285e1c18a0093ef10747fb8bf50cc927d626182f700aa0dac1da49df8a1a056484c469f8d3e277c49b8051257a137c3d98a27132a2f9460e8aa88d3f277c49b8051257a13143d984ab895628d434f8c07070a4bb24f3c1db1f39277e49b805113be4af426f8a2513262f6460e8aa693bf4af44ef84c524e2199c1c28a3893bf131424a84b50232285a49bc3051e79134e4ce8325005e134a44fd11907b5134e01984a924b50eb608c935c839f13545b3405180a2227c0e78a368223133c5bc405180a2056444f8111075a227c0888051039e39fc95684d31bb228fa44fc05102b2227a056c1590159227e16d899680a31a54998805090630cd433b889f0489014602881cf26fa04444ef8a511486286c5148a53092a426449b89f7054620c24efd09913be288449e8a6113fa121c5e285c7257a4384262849693bf289431a89df143224d452589f5090e2f142e385c921c2291c3e2c5450f89277e51f89df13de064c49749df892a121c4f98933178a44cc4cdc5c70a1243824cbd15b05ed227e06b8295252520c6418913290fb0414094486f8c72197a435c3031e79064e151819290d31064228483788ea10c23f1c1f30acd19ae2658395836614aa0e7c2e7022246143d98111072a014495e84c5039e19ac59a87e3106b04647424831868a142440ac3291e551f8e0c98be905462652335c7e30cd5204616982eb02322cb23f1c695257a13143f193690cc91f8e3198baa8f4b014c0c0466ba57a13145ee8633892a49ba0e7c6330b7204440288395039e054433584430a3e3cac194917916691d8e27192bc8e1b120c980469f975a19b62228a988cd7073c0a086950cca49c45d54665883a44a427986070a124d42319cc0b00a20e549388bdc8ad3186c8bd45498b9214be15185ee872b044431a864b02220e5429787b30a910e9e1d385668a931a54028854905a60bac08c8997175e) (ReplayFast.packedGroup 6 0x267c885899084b3090401282870fee12ac12c82e717c2442c55144ab98022ff45e842598482009414387f7015a0144255910b144618ac12c44ab8fee28cc5d9862b2462134a143c287095612545ee44ab80a24d644b28bdc850f0a1c24a89f717550a1e02880ad0c4a096603184d2848300940568c0f015a09044d08c0b03b60b9c028853d257a1564270813f09560e045d64241815a24dc51a402787062d72012c0ad086e1cdc012860f0c6a20c43fb86350c5a009c4e489570a7a2122013c0ad0c6a10dc307883100a207a40ed80270282054427884f50a121064120837904b20a1c60e87bc84b30cec740831e848312cc9228c00804f014432c8320804b02b40288a2103d2090439b876b004e26b43fb805103b60094031c14111190096056805106422674192916909a60cf4012822b246e194412c8517010a197423b8456804f02b40288a2103d218947d584d3004e05444398623067614e4031874f00a218940f48a21015a134c01386230a723eac0a888730676018c3cb8a2f13ae153c00e877c8f2f12544c9477d828213c427a85090832426c1db828680c7050417381db0ab20de417480630c160a1c20c84f48ed71cdc0568c0f015a014452e88b31342246c95e84e1027e16844c24737815a014451081e90fce1dac3be87370483143419a933706a6054418f865f0a2e0e341448f01048a00cc0e08241095210d404b88730ca2115a3bec60f0c6a18e48418a631282297c42a8a648e6f1f9c3b5805103d21cdc51987970fee199c1bc817d028205447f884f108321424143833b0cc11cde0568051144207a43128a5d09a605040a8802710e6188c19d877d127a24c439b893f145e275c49d8593256626f47f8477d80a218940f48a21015a134c013887306760ca43118a5d0efa27ec51f49bd86f21064143477d80be01943be89bd1ce2199a4fdc15100a218940f48a2f13ae48fc4fe885513f5275e2a69371013a060a3b5c76b132f0cd418083508ed71dac31a87f7132e0504028888da18213c23fbc49517c1196632c85348ed701443159083015a28840f484d3004e481c439832913ae1fdc3b5888d0689275e028862b03d2288405684d3004e21cc19d86b10c4605448418a2f26e230b44eb89ac945f0dac1ba828693af188c92d854d063e0ca491f8b5510aa2d4a4dec4e108291f9e05687e7146921ce99c865e906318d431c8c3f106226dc61e88558b2617242f747e7815a481c607402782a21864254802706d60dcc143875186764d3418f428788a6025c29a851701b102b602881e902b21454190899d21121d4419d802510aa45a453880d880a302b40288a6e82ef0a1c891405182ee014405691371575045e08b84c082ef014459480ad90e602b416d87e714a205dc4de47e7815a18845b982870fce2dcc29e8873015a18843db89a28fcf02b416d887313ae1f9a439c0ad0c422dcc14380ad10e628bc52182d10f371e6c1744a43945e21cc06089c916e602b4310866e945f21cc05682db018221e453141c7838e28ba43cd12313b921de16380d890e721cc5b987e70a7a02b431087b709ae2cba439c7e7015a0b6c26b93768fcf03044d687e716e614f405686210f6d1f9e05682db177d033e30e84a122a502b606789a3015a033c52144998a9a1262056c0ad10f22dcc58884c509860de442982f703a6033c51081e901822f2c92387e6815b033c51081e9018221dc528887314aa02b243bcb7310f2033c43b80c126c921de29e80cf05ee074c2ab85950b3e21da5f2d12115430e5c260487785ee28840f480c117961f9e3f3887694ab2f2c17b4879819e030452a80cf01822dcc17b8879144207a45e540cf9542135c0674955a2462552067c0cf169e2a82067caa109ae2a8406793768cdf076c17486090cdd2f8e1bc84c2954303040678aa1177d2f3e8e98ac2819f2dcc17b80cf144207a406084d722461ebc5e546c98c622ada067c2f506020bdc0f881e5018228840f48bcb03d2009c3fb80cf03661b2418f4bcb83e2079450f9121098212fc1c984e8943f07940f88034825716ec09584510a12106427742ed943e0bb25dfc0c114812ef62dd845a975f0b6c17b4b73815a01446088b7300a202b45ec84c900a2448c55d4b73815a0144594c0c118412b360ed933f1796447a565d1e309152b26264911f0cce154c3224abfa246253255cc5bb14e91c564cc87149547288c60e8aa49367448c56448ef9596420c54c442188423e722f7d27d0bde093c06848319882420c5e146b183e20bda11dc6b113a22ac4797823b2312167c55946b18c6223bc60e8641145a167c8c48a30893b09d48f740ad959a02b42868159093a26cc358934b182a28dc55c8c050a7a464a24ec0ad0a1a05440ac8335159a2a8c2648831093a2ca48918abe9653448c4a5891b0b2a167c55e918915812a8e06089b315452b360eb89b3815a14340a8815910630cd416d8677106207048aa40ad936602b452189a2815b02b44d98a3693af448c4eb49b393662b342648b29169f447c0ed8b2fa246252a594c0ad136612745664ae183b626b2566c0c1015a2a8e5208aa1958630744d64a758ba617da4d9c0ad03af28940eb81db1325075e8e98aa6815b02b40eb8a7509a226ca53ac0ad0d63030460c41d797ae02b6056862b018229d484186b11542499455b81d7152d)) (q (ReplayFast.packedGroup 6 0x16e453a4a0f8a3214d23a8c65f052a1d44191810702c10d26151834893fb176487e49fb892a27de08a84b4866f0ce419b80d893eb145429a49eb8a8a4a0222cc07d010611624eec07f010614122ebc2b70bae17f24ebc0f1014d151e2b585650a8e0eca4e8c137025a354a4e7c4d9100126f627385368b031604311474f875e1d3a4d9c49f0946059a418c03502aa43320fcc1f91061265611690ae930b3abc6c092e71a7525961d4845a92ab0e6c25084c0927f01fc0408324927b39ac81b8251205524ee2dc8564926b2c3412149219c5a41fc73b8255204d2236041888c92370694190449782ae125a2b1c0550ac5208e021882291df0b6c17a48b3833a059a0e3cc0f038e30aa446c367006921e643c8ee51a8e04c475a487990f2358409b8f5090f304b40978d8c8f7b1ef44a048778fee303a439c1530a0120c63b582f490270b5492e480d89ae4db23f3c1050c451ef64f5822d14c51eae2b2879b8c3e0bda3b5c2dd05be00d23a7c39b0d611c564c489c1098e267a358d29f05ee0b7401a469f8142115a0e7c4cb039d18b604a8182892f129c28041d583aa2f72226cbe1099e2e0a213c4571efe109c8a043a1a63a2f7210fcbd5099a2dda0eac4cf16fd0276028802500cb131429b402580a2009404e821f09b6019402881d5089a186c24b406580a2009403283a10a6e014426d84dd18562e0c4d681db248a0e045dd44ab8b4230b224bc0511f46143419a93370cbe05441a98517051e21da1d0c051043e137461584dd135a18a484184db09ba2e0c0ed83a11859019610f8051004a019426e8a40889b0cd4316853506a60c7c28b82c7241d02762268b4f0139113604e806526ed10861ce84c2882308ac208441b82b21412208c4190b6d096631084be813b027410fc53700a1027602880250c52194c03284db09ba0c2404e82590c360b8412084112312197c10485f503061a8c026821e8823096418c817c84b300943148051013a420c03284dd0612136c3298259063e060c351841b098210440e0804c8837014c92f83b5018a2482208c6190cbe17d411442598c5a0094028809d09b61374587833b0a6a060c28b865b267a490a0f4c4c1022f0d941eb409d804a014426e84db161e18a432985c5022e02720a4ca650b42284a08bc6211f46045a04ec051004a18a432985c509ba136c58781e90c5a052418f85350a2e060c04e8097089e46f406c414980a218a432981490b8908ee113924d0441052619d862d030614d404b8517248504ae2cb8c5880cb0094095823b0c52420c16d82f705ea07a40f8821b03ca019416d82f703ca07c43148051144207a426d81d5029108ee012812b0c52420c16d82f705ea07a449b81f10436079411d8065897e186489089f500ca105211dc2db05ee07940f88051144207a431484db161e052650f91210982106c1b5412b8292009416d82f705ea28840f480510c52194c2e286b1043604ac03281d5073a136c20841d587da448c3d14149829200920e3c41d1775052616d82f705ea28840f480510c52194c2e28149097e130c29984a1073a145c1e9821b060a287c383881282930b6c17b8a2103d2014426d84dd0d622c3c095c1e517ca287a031c0630ca502b61809142804b009405682db02560b443cd8878825704ac05682db0c2a009425590830f66052488f81db157e199c8918385128d05260a48385038e199c49a41c7892e1c52095c0ad05b60094226912313322742056c4ab004a10840e380ad12aa448c4cc89dc815b108405681d522162cbc24a91230cce0de4566812b139d075638a89a0838f00940e38025089a009425580ad084207a4316869f00a218ec0ea823b224616ec19d87ab04b11086056862b21061d3c210876b13651086315908308421dae8859123152d10862f1862b22461084477474f815a071c31590830d3e07568918a95083a4adc7fb8aaf04564aec0ea83248d3f448c55444d3a576174c8c485170bfa0cec9a944ab804a075c92a8024889b448c4a44287943e0bca0ebd2c50c85071e8918ab081270e142694063866a0d4c2fa865e804b009403182db05a229049488be080c7018c0e380510c421ef49c0861b1f56171412081d726b20ec430f8fa302fa050418c8151231245d479587f105fe17d42848377050e203406c9345012601ac07b4287a6b20a1c24a802714b62682143c4f126b2009c259406397ba01440eb861b038e4d6402886210f7a12ac031879717560a1c5b3406380a218843de84ab00c605f20ebc2db147a01440e3861b26b21ecc16d81d70e9e12542598385142d071e34f805105b6186c9ac81c70fce11343b588b28fcf0b6c51e476b892a1daa34fc1d700a20b6c16886210f7a4d6c3f3869f0cce0e0c4bd469f8d3e289c50247e7934228d40ed91d3150e0e0c52d47bd8a2a458a0ebc2db03ad11367d5862102b211323bec9cb03b629923b5c4b30706283a3a7cbd513422ed44f38a348e6f18dc9ac4659888a2812316c33d02a20c82269c38316c912ae5f38995175a2da4143c1db07024912013c385004d096629a851701b2025c96142418676176c32f4025804a02b4120860f0c6a194c2e282590fee134c31a86390c5a12ac143910b1546106e02882f505ee085c2fe86550a690a1e5d98bff083a44a40a0841a84b318d46074241804a0904143825909a7) (ReplayFast.packedGroup 6 0x9e434686df078e0fa46e143c3a3120f0c79e83050f090f0e03f888111161e649828841111e16842b687f900fe4c143ec805d010601f403980810f7e499c1958d231bc635c46ab8dbd08ce0d7c07f822d04660f1c3b686dd03d619a40208d98816f02dc79e888b010602046dd8dd5078616bc6ef43c3816e020c6ea807f1ade3cf432d90871bb621b20c9c08100fe471a05bd169127a02dc19a8770816f0f0c31286390ada032c064807d010201fc69580b7067e1cec185820d042209a4387865b2306187430f81928e1f004403f870f0376359c34e8d9e8e1f020403f8d6b1b8a1a76387869d066534ae39d8211111301f444492531a41222607080e31b991cee31c873a834f01f40408d1f01c6370a05bc0810786069c03f8d6b00fa347c1af84670c7215b402e80c900521cec1068d950082049c05b8d50834f0f0c1af84670c7215b40d3873b8b1a187c39d47698ed2222411687d68e77032c064808100fe0c9419f41a780ba032c064807d0052020403f820d067e08440938269034e35b46908d971aa6010405bc0ff016e35920d3c07d034e09441278d1a834f0324014812706161d0439d849d034e04846a643c381960324041807d0102349c6e08d2b078608346cd9317042201040dd8253067e09a46e5830b0e8238fc0d58d88878702040418dc100fe35d42b680731b62163c13e81bd0cb60f0c6fc4d2b810601f469380e31bed24f68b48881111614f449e85c70ba6223c2d085b1111624f432d908710da15b403e846706be0f1c36e86e30cfe465c69691bf083a37442768d2b1b6a08341088d9f10fe373a6e8c07d00fe35a468b820d0422359c43f8d6c9a5b020c040807f1ad63714276917e927b01f4040858f041a0844134876d127a34b42d78da39a3e365412a8db89a5b34b46e882551b4524f6041807d0102349c49e8dc09bc30c346f0517f8a0621b28b4c0c90052049c6ad8d87025a35028a3c5bf228d458e019803105c945162de8faaa26f0ea44388a5a989300c42528505189213fa88ec31d0c452d3e0f5826a85af16845a7410f85ae043c17550fd98f243f4685511184be475a861d0c31465442e31286290c56299408c8c02a1370fac1fb909aa2030cd49358454a1ff19442ff509ba136340287ec3eb1a01430e1c28a22a18303a40738cdea16f1824174509fa55e1552153c0ef054d426e67d805520ed42660dc908d84ee487a83fc44b077141ee08e88e497e7245c08e8bf2a0f3013c89250778c4e18a489248b791fe046445b50598bb617e281bc6250c5218ac81b8a4102322f8281bc4d1098a18a429b902b89ae2f5a813c9dd0a3d3fc62cc86409f8b0c049b044f78656446c1a2822b26550dce1b984f708690cc600e83309f5f07bc2e082709f3f07bc7cac5c10ac91f163e290e09f230ea425e4f838612088248dc19f12353d4e1dc84db07693d4602b805900ba356a789c5250369275e1a1827920dd012e02589d69d0314f494b4a2f8b8228ba71ccf131d0238e229fc25500260024359867f0ce221fc0f0853f06fa1552797c5bf0ad53c4e0b88e389c6705c40b58e329e0310ac1bb4bf18aea2fc2100c575050608023a5c46f0e953b6e129843d13193b3606e80689d97178423e86609d8b0a541254ec38702155275ec4dd22e13ade2cf92b29d6b3ad483c90ff0aee444275aceb520e615c483d4eb58aea15cc8804e3d9c7a05bc0b58e569c7b38f40b88f949d4b3a9470b4ea19d42382a756ce1d1d9605b47724ea99d8605b476e4ea59dbe05b47624ea19d7a05b47694e399ca605ac71c4e8182de3e4273ccee91c4205b47664e7782e205bc7cf4e7591021db40ed87988ebf1cb43af82531d7d1abe02082550d5e21fa6aacd55027a04c47b74e71805a0ed2735d25b0485376e2768dda9c5b11d427c4dd982623ada6c6c3bf097d3586181864c9abf15d49304d4786be119c1e34d3b8c8634e63188a8498b3057c628c01b187931260cf815e93a3068c8d947ff8ffe274469c4c479d5204c46984c4580f201dc71a4c4184fa213a61ec031076930d6019803105ca0daa618c12d1c21248e02780711227103429b48d5922606cc46a48e391c616844914c2fa36604a4061801b00e12fd6239836d07b52fc67dd83c7001f003c00986b897df06cc0d688d097db0f9c82c4be786ce148a5f2c5b92375213e427930e97bb14542804bcb81ce47d40344bbf8ba6161a5dac05503f52eb618281f30ad20bca2ebc5d7067d0dd630e85010a0a0dd42914b7388ea10b25a7c4850bd907660ec91c8965f01544464b29a57a1314529493d8456094c49e423d847a0142374c35f08ce017403d818f0d2647ac37491c10cfe108c8f4814301211b960779214816f02ec05b80b30dc92c3602b91fc955310e4024484388c24b4a416c46706be0f123ffc13702623ab23c0c78110b61ebc89b88428f031e041f687ff257a137c416811915510e3e194838e95b3039c0344acd825e04dc7a94abf89ca21e2554d2830f5d295623781b914a92a8e16a8312952f0e8c9784a71825e04b46c84a6fa46a01a2443c27b110d298e0508f1294bf17047d74a5b8b7e467243fc0e110fd0f0602e83c08d5309dc35447c58c6e1f1252ac57720ee2112528cad906950ac616082b101b1290e2a583d2853718d432e829b1e5528be0f78f56944318e42ef865e942f))) (q (q (ReplayFast.packedGroup 6 0x640bd824d0196008405f8083005a02041678325219a188432d85070f0e1fac394886705461b723afc24d0e760014060875e8ee3094c1288eee8ebf064c31b80cd010601f4040807f064a187c2c48f3d257a1f1410684df1f021c94229881901be0f0a39dc005019a00b442f83d30e6e0f6a388c19310810016002893710bd0f161828fb6800b001442f83c5019200a4093807f00ce1c4409781371e751c466238eb8878b3e8c1e246f787e23c921e2c0cd0196032405f87110e4a46bc93a92bd09be0f14041812f026e2b347a68f4b09da1bda388c08300fa01fc39d814f029a1c443f480cb00fa00ac0d58e0701ba00dc7b8856d0aea0824769473b8e2e4a0c38c4711819200a418381271d5d1bde1f888028deb3b5c728816f1f1d1b760d581131dad1b068198eba8b4f392c7c4816f1da115a60d581131da10f1606680c924ea137428f43bb8b7e49fa05bc7cd045a2192043c22d0f9a10743e3407382de3932002c00500e6021c2a28f9f016e0a7c06580bf059e0dec10586f6853f0cd48a540b78a8a02dc7cf8454816f151406580c9067e3e7c06580bf23120b3a043c0050c4e02fc065808700e602dc94a82ce816f01cc36e80b6810f00142e08073019a032c064807d010201fc7438f9f057e187c30b85e1064a0cfc32f4073800a021c1dd86f500e60cd437a8193017e0064040807f053e4af479e821b00e21034192861f0acd0a7e065802b04121efc3cc91d91f05053e6ee8ea480e700141e2808707761bd42b4830b019600ac10480c9010601cc014808100fe049c44486c10ec21c440a78dc91b9636e46b68da71aa6119c13e81bd031e1ae20a7cf51000a15440418073010201fc14f82510546053c6b58dc11aa2169c0c7846726bd1c46041807d00e6020403f8d1f1a4e349468b8d211a3a34540de8467031e4b62360c07d0e221b0469285751a391c466e485751b4d1b067a880cd0196020c039808100fe053c2b885751b4a36c46b48d4f1b6e094413a8467031e17842f1918a829f3d44041808100fe37bc6df8d731b5e356c13e81bd04a2063c07f876523d21274360841f2342053a37ac07d1f5e144a2b4c0cb00560eec104808703260cd43cf877505a648bc11143bb810e00141dd86f7078a144c2b48513066a1fe43a08f3d041a1bd237bc63925b515a6040807f042a0c942b483350ff10eee0028545010e0ca431c85870b1a174c1e283bb042a3cf4447923f0ed90eee0028087019603241a085450c72161c2e9858d078a0cfc0c983bb1e7a08343a986f580fa0204374cda30dd2346c1278d208dd309441298d96877701f404087bf0f32223c3b682a31b72348412991d2810f0014041807d00e6020403f86f50dee0eec38887bf11161fe48a592670fb21d7c1958d711b7a348c6f18dc71aae08c4116823301c2119c1af818f01fe1ba4347919b083a4684043814a8777001437b8021005a00a400c802b00fe18d495e8f3d22ea0eec2a2858d041a2eb486682e50e750eee8ba80cd01960eea3afc08100fe36fc6f08d7287770eec2f0473b8c4e032c041807d0056088c104857b1eae2ec431185bf09763e8c39288191a86344c21d8d448def033406580bf0032217c95e8f3d22ea01c410d86f7081a16e45d885e08def02fc00c86f68e1f08542c646f7843601c48f2840d0ad51bd603e808122964a1c22a43c580fa020494340b7832202da002c005078a217a36ec33505761152289c0cb0192115419f44238c364c421e2c0bf010601f400c808100fe4af479e8071043a086c18284df081a09a4229817b0e4a0f0c06f87a925061dea1e1c07d00fe05ec0418ef11e3a154c3af8e1881bf01f492080de861b1d5c39c874d24e21d6a100ce090aa6385206fc08300fa114c0408ef31e06386c76d8f1e800b00148b480cb00560824041808101be0c346d882011b6e15c444140df81be0c362ba884c81bf213401480c9019600ac10480df024e353a06fc0cb005608241868db50cb602046d2807f1ad236ac13f818f010636c4233807d1a3a017403983c307ba20b436f868d01be35ea1e1c8010b2e211a186c07f1ad2063c0418db106be119c016801909da144c37b86f50dbe1b9c1e2842307ba0f8c21b83b51b5908066d285af1b6d069e32483b8816f452c81d8454800b15b48b4808100fe02dc8c483c3000a2204445888f0b4208040d3903b064611520d3c1a71101080644588810ada06440d3c7f922961f6402e808300fa01cc040807f0f7e499c1958d231bc635c46ab8dbd08ce0d7c07f8233078e1b743348043008249120c8c08100fe0642002c08100fe3cf4002819186461dc2002cf3d2312020403f8323019200a409382e70ada020c039808100fe001410882170f9608046b58dc11b7a069c6d28d950322119c0dc82830d710806041807d00fe08046918de31ae2355c6d58d9906be03fc13e81bd0082213a100c08300fe0c346b48d751a96119c1af82fd0f6a1eec2d08200800b15b402e808300e601fc444870f000a371c6e58d6d04fe0644233835f0d1a1b7c1e540058ada222438780c90052049c03e807f0e761e9c7b3817b0e4a34bc6988d331a2634f40c780048f4f203c3e187a70fba17ac1958de48e770fa403e807f1bca34a46bb8d8b032200160b680048e1f01740418073010201fc6b58dc11b7a36e4233835f0322) (ReplayFast.packedGroup 6 0xc38c477384363842001c003001a1ec23b4c45f0ecb1a2c70c4761824e380a3afc4611c351d6e2f28e1a8eaf1d5c6f583eb21e51d5e1ef83e51bf91d1e2de82bf169d1d0689d8228826b3fcc6c081351e891cf609a813b027a3aaa39dc73b04a6093c715473b9c4e09447ad47399666236408e89fe8e671ccc44c811911211cce089811512611cc62c1847b0532207c1ed472f9c761cbc71c8ed88e5f0d0c71c8f068e5b490478f47278e4e3ca421e8e1a8e4f10fc21c8e18839700cc0e5893b07711c86230852707ce123a38fc51721611c7602a83b88e37014c313862906ce41fa38cc2850d111c5e010826e8ae315c42b985751a0515c6666857119891c4e02990768ad343f41f4840318e1141e192819d063d12de47c8119116111667aa8ff91fb51156083815e864f17fc14fc0f503ef013c038414d87d60f7c6f640df8a8249e205bc61d0c322efa043c083010201fc19386210a090016002807d00fe037c25b8455029a021c3ca87930b3205ec3c787170a8a3afc7cf822d0e71021e22a81f7029a0c2c04384b7000a01f403f817b0e221c842cc850703e627ac2df82f70c42277439487570fd6206c04480b6829b021c0a681930f9a3e8c388871b0e7a1f020a6c08701be00143c3877324ea1ecc39287170e4e0a7c3ba408789d615a40438455096e001403e807f03261f5c3ea85a50b321f0c3e98a590f8e05fc20e814d0e35021e2758455096e001406580bf00fa01fc185817b0ad207dc38880870e420b3c22c85a50b32141c0f98bb107461fec3a38e370e3d15a603e807f02f612dc06f873b0eb5021e03e807f02f611540fb8711010e1cc4389871d1ba61c62043c0cb0e220324185845503ee001425b87210b32141c4f5833f0a8a1f8c1bc85bf09d63afc0a68e550ad2021c19587b88a0f01f403f817b0e5e220c7d0876088b316fc22c4455896e1cb40c98455000a211c2cf8fa30e661c4428381ab068e0cac3dd472d896e037c00287950b3e1e32390c07d00fe05ec39987691d7d12de7d180df000a1c8493a84b70e2e1c9475f87270eea49ac39c829f0ee608b43c947278c760d040d583091db112de390800503261c4439684b70e4d1cf600281930e2212de93a863b00fa01fc39e84b70f911cf606580c9067e395493a863b00fa01fc19587ad096f3b5426884b68e5b1c4438e8ebf03261f043c5872d045a1fca390d28f0ef21dec390878b03261cb405687f30fd61f843f792730f811cb605687408e434a3c3bc877b0326020c03f878b0e421cb44c687650eae1e1439e472d8e5a020403f881b0f8e1d7c0a181ab1f191cb603e807f011202dc39687d50356050c71740b780fa020405b81ab1c9d1cb6044808300fa10740d58e5a8e431ca438d872d0e421cc493987128f1701f404085bd1f251e160a181ab083a3e6236ec22d0db91dfe03e80811f251dee94780df0eb51de694780df0eb616e4934475f8f8e08b441246dd810601f4040807f011239f471a841d02861f52043c193010e1b723adc7870e2e1dec3c9841d029912de272837b9c8a3ab218ac1f306f5037e3ad8113000a037c25b814d062a49d4002928f09ae01944308875083a20720a6c08300fa01fc0a687791f3205c4720475b9f461c9a2b5c4db0a6d12de17384b700fa01fc0bd8725000a1d7c3ad82eb05a6485c3d644b781be0b9c03e807f02f61c942dc82eb0c160b4c17781d30ad60de425b87ac8ebf1d7c0024779810601f403f814d1d8d1d7e173807d00fe05ec392831481bf001406f8fa3062a044c393474d82260c5206fc0050e9a037a3adc4d110711d3600288570b3e211c26291b9139d11661d484588e7700143ca859f0b4a16643c6877914b21e3a36ec41d1319008600c802b00411ad626d84be8ad31fac3f284d10ccd141e00287ef0b3e1fd222ac0050fa2167c3eb43c3927e115206fc4d1105d001639d800510f6037c43683c324ea20fc265807d00fe05ec28381ad0e69141e03e807f02f63b9408a8734878749d4272430d8326115206fc00501be3e8c39a40df800a222c002873b10f606b406f807d010201fc20e882b061a3e341e181930fb208b43b685c31f250f0e03f879902263ae2186c87b035a032406f84eb019a13b40a187d903261e64089851f1dcd037e041807d00fe05347cc4021857e07ea002c005019a00b41ed8005019a00b401083d28183100c1fe8f1e80434c5c1e28f6700421cec3f4807d00fe05ec39280df0f960b543c58717035e3afc1878eb88043001431b8625005a00a40c9802109d603043af85790d6a137c254862305a2037e3c2807d00fe05ec39282ea818300842758193000a18dc312873b019a020c03e802d005203042bc86b509be3e0425484530c460b4440c830d22960ca432985c100fa01fc0bd87250102037c1a2829d04d2074c17587930efe3e743c640df85d61dd2060c0c9019a1cec01084eb0a3e4382010c6370e7601f4040807f0042037c06083250c3e3cf42c48211041a09a2060c193010601f403f87390eae1d043ad80c10eca49d4389874d035e047475f8ee10b5e3b3a06fc73b0106020403f914b064a0ca432d86210a0e1fac8bc88608043064c00280cd010601f400c802b00fe09343af85790d6a137c7c0845302f61c9401092f103f60f0c06f88210fc21c843bd81db0ad1008603e807f0326)) (q (ReplayFast.packedGroup 6 0x441e480b30406380c70381891c360d742b68c7d1c22087410d8e0f1c1238846c1877500ee388c702857f0af245ca100ce1305fa00460088e0a816711746898e07079215b41018e03016604cc6188e1d043a085410d87791c1e382c7048e1b0402388a22ec2030f850f2601883db0406380c018802f01ae117423c847b0412387c70d8e231c16065c1ae83d71c060f7405983c91a2511c61018e0300f203e4238845d08f211cc70f8e191c36065c03d835d234d11c601883d30406380c05984698f82344a059c40b0166381a1e4c7191c410cce3ba8e2084e70d7470d4203801646ca05cc321049502be2be85850c4501e605780791c4609ec1014079815e09cc01782090bba02bc1398023005200bc00580d90172092c70682751c1e0ccc03c87b086670b2c2f040b9805209cc01180af0062006c0178c7d268a02e410482c18af6160205cc0310052008c00d9345061602bc13980f9005e129c08484351c0a3864104856d0b06385c190869d0cb6387a057c2730062006c0118029005e002c7058285050609dc13e8e231c26383c7068e1b01721eb47038d1305824d1418d824525ee0acc704865b0bc200ec70f86570a4a02bc08287ca815f15b405d80af18fa188c3508e171c420fac7b88e671c3210dc96342c19c1609dc707800b005209cc05c82831c26008c06c827d1c1a00bc36782c1067d02e670582851c4611dc70c847d1c3e386c13e8e0d0506384c05d80b904e603e4017824b06160c6c70284ed06661a9437d850f0a4a381a12ec18d0f65012613b8e0701d611ec0c4805b081608042b683d523ce0bfc1ac83651c32387c70a846924821b540248e20840309dc07581b9243e1acc8cb86ad0402387c23192cd00f61d92100c47b0d16218c1e98e191c2a0d645548e2080170804689800b07ba0f242388e168403002c70d83c91c2e035420083f70401002e70d800b08c6387c12e87c71a25097670d800b08be38641e48e1704ba3874288c40b0d15097670d800b08c6387c0d18e03033704cc703400b9c360d7412e8e070a22344c0cd8e130342002c701447181aa030c2b9400b8016386c1ae83c91c2e1a5c7058185018604cc6188e1d0816493410e8e091b06383a0cdce1b06ba09742888d130792385c06a80c30336380c238840b0ae70f4c00f807088e311c470e419b8d2e382c70d835d0016061414191a4816704cc70e400b9c360d7434b8e0b00ee02cc702819b033a380c0058e128a23381c28880771c0a066c3e545119c360d7412e86971c16061436b868886bb03b4703425d8ada0f2470b8e1b0a22344c703868d0812102c7108e151c3a149c2b983c91c2e2fd470d86971c16016c0c280d31c321c9c1ae848b0dde1bac36c8703155209f413b8e091c1a383c0e0825d04891a361e48e1701aa0f62288c56d0792385c0c280d50dc21a341ea91e706ca386470a807b0a211b8634b8e0b0daf0a0c3e68e128d1b15b437083c91c2e06142038e15007a2c342b9c07b0f75144601e8b0c8793386c1e48e031c0e03b4230819b1c0a01dc0c286971c16016c0d08e1305061c0c37581a31c3e14942888d1307d6122c21b868f0dae035428784eb09da386458684f9007a3852288c3c91c0630bc70d84610792380c0cd8e0500ee061434b8e0b00b6381c07681a11c260a0c34786d70d1a1b7c0d18e1f0f16144470e44718ae611c4711478b87ba103471091491c290f2670d8e0701da118434b8e0b00b606143e88e13033a381403b87d30f161a3436f879f07911e2e34b8e0b04ee383c70381310f151f4e34b87951c151f4670d8e0708c203b434b8e0b05061e54005478b8f16344a3e6c1a10f851f2e0988e028e330a1438c47c9a4b6092a3e3c1a30f87380c3e0c1311c0d1eee5fa8e188d2f381c34b81850262380c70881a10336068c1088e131c0a387c7108e0f00ee1eec70d80570806118c7b647bb8262380c0d18e1f0a4a386a3dcc0eb1c0d1b1e20180e908c62c322b9ce1d0dc2344c0c280d501a6381c0998e031c22066c10a821d043638147058e0f1c1201dc02d8283037203ac3d486b90d8e15b43aa85e30bc111c67038e11027a344c0cd8e0500ee068c70f818508e2388410a821d0436382c7078e090ae6241a370ce1d027a381a34bc0111a25080e70782111c21080670e8f811c29040623d83da80230854708400b832a016417e800b0d1a469c8e680110405002e005800d0d2d01e603c85831c2e017471080db018e030c06280bf0402344c3d68e1b1c0e383c23085eb04ea093c080918a8403386c100846108ca385c2c18e228403386c01d856d04021b8470b47b5824e040c3f342019c0e386c063803b1c42100c3c7856d03a619cc33c867b233e1be437887b51c16160c7118e21080617942d48e4904023e0470e47b5837609f490f47b388c647ea3d8ce11041a38223d6c05f01ea03623d4c18b04f21c0a3d3c36b246504060c28189030e380c0808e048f3f0fa471047958aea38823c9c03b0f1f03a4034478d9c1e1e2e10e8e108d8b03bc2f5848e8b9f15d490f4281852a11dc96b842f00664ba41224237850208dc36285ce86e711d41b94787815e12323c2c31725ed1dee03c92fe8ef3119470d47758bce15cc3ba807900ee00347068e051eba0c6c149824d048d1dd613b805b0d72462c0db81bd049a24e470647198ae6) (q (ReplayFast.packedGroup 6 0x13743c04a318b7a49a2516c49f0d7527ae311831d1cd527765ca85a11895273e19b8350829b05346ff8f412209271e5cc925d1301263e14987c2927b10641bb414da5f205346fa458b93a246d4795439f873e162a084c10902f91b0630c84df21650bb608e82ec8b4f169c3604939927205bc0b68ee29273000c0b58e5c926b463c8eb49319626168457e492b9256314c6198c5a8b4f169c0b8816b1c61210680a812d1e651c564208714920f022400148fd8812045a47cc3650812031c1e948cf9d3a43ec21e90ea916f03bc0768fe2916b190c30184f10d9122c622f843b0916478c0474891a24213023e7c3cf0f9d223e31184a7894e129401a488995ca2d5c1958b129107170c22d448f88ca17a42474881a03640242bb8fda90f7121c2f885c7257a438426285091dfd21d63178ff090d30e04863486788ee10ba432c15d10c3129c08547ed81021fb242bc07721c911560ce831908a9213e06e874a909b046c1624847a1f2423c2d790f090831334264897e907f076c8e44839954e134456147718ee2000a417c9c71396164c4e248278c4212842518a1f05ed20964068b831043135460c481f8c36187c2c4481d88ae375c228481b8a1244ca407c4db0985200e466832b11951fee8b884c51d810bb6264853d09724ac4176855324ad1fd643f91ab23451fce73b8e6302d6391a3f7c0191ce10e3e0d99179071e14aa3f5c07d04d11fa678d82688fcf06ac47e41ed8022434a0f1c1e303da00d23f2c1c905ca02ba3f0c8b7022a044c5194125865604920a4d0970291131e1bf8483098e12e42988171088d1f7616a92908faf3ba45388f548fab1f547f385e7202d1f562f585e51fd5057e22a916d02bd1f4e52788af035e27e23e8cf0d1fda04b47b547cd98a213023e5cc4b1df224a23e3c8cf0366237a3e1c61b0c2a18843e447c1820647523ddc10702c91ee606a80d7019a4d1419f47b3a29645ba390c0ed0e4105361f4814c8f6310ac62446e588ca1b9204ec551013900962a880248f3f136c210479388061e4a3cdc5c324451e562e192688f1b00dc766478b80ea31123a8c33b0ea11b5e0709224889b1b5c2264111899604423c2c51d211101e61b280788ef71a2c22b47418e82089a0cdc4fb03351d5e029836708960ed21f0c31b018603143168934831f063c3ab83ef07ce0f846f4418f831e1dec1fd83f31be11dee87584011bcd063e0c790ec8ef34aec2be91888eeb16545cf47738c160c4a3b4c86909dd1d9689580508ec3461c30c86488ebf0454772475b8a3642c23aac6371eae083496d473b822a3c8238cc4dd097d1bee0a184f08dc30cec19146d98a8a296a334c62725dd14fe26e9204831f063c881410f8372016c12a804100ea1acc29f867f0ce219a4913810f03bd1b5e26c84d116cd073e0e7811117ad16062c0873b1c511b568b191188da73f447af81311b511b3e14b82088d730cac8bc46ad837a310234fc1ab22f91a76230848c8d2f42dc2ab469385720d4a348c40d07611a3616383568d134c5c2be858e8caf18e428b85dd0cb917461cf8f2e851711d41454581810a1cec7ac82551ec915fe88c83d28afb0a5c848457b805e00cc9799147076d12de25b8115022628b22b9c6390cc11446893866084ff09fc1418fce88fb3f0c72682531f9d11ce57a81b315cd11c61169372825716f434c401180224bf409585a30b3a3132095d2fd02563152234c4850be504ae2a892fd025511760d291888793121c2f643a7856e41621b7c79b0acd0d762a283a6869b06ac1a343338b8609c2145c367086909ce1398115023222d2139c8fd022628c2100c201046f1344815404980923a34736824f1d05080e494811314c9080660c84cb17c1066e0cf898e8333067c0b3418f8eae0fdc6f9413584fa1dea090cd55026902d61d184bd0c3a4bc2059c5c30d3d01ee23181990e050126024908504a640e2024c25504a240c201ec0ed1ab90046925882725ea2ea2001c2031c06000c234400d807a0fdc3c7400b8b5e08da001c78d1c360044001800b001a1d82007c27708c20fa42ba86c50dde1b7c8e68f60801b09dc3dc8e211c0e06240068e1708c20fa45f8400d801e381c0c4827700b638842f587b9001a066c70e840b0ed21a4436687551c2638443ba821b1c460124704400d84ee388403d80b5001a38641b68473016638741ff86c50dde47348d6921e816701ec2888e18801f381c00585210a4a387c007807b00ee3864702847509f6147a007ce0703121dcc70385271c3a149470f85210f72388470481b9001e385c431847908160f4c271807986de1302007c4610aea4b62001c0031c2e1d7c13980b31c16000c70b82031c0601e47038189001d02ce1018e031c0e04c461882151a25003e3ca8fbb001e0f2a011c28b0411000e1018e0300b202cc63e83c90006382c0908e05031e01e403b8e210b06388c10385850ada008c014800b0eb619742e884790da6036406d86928243041c08480ae800711c41018e030242080c701847105fa384c03c83c90ada02cc22e800b1c22000c707834d067e386c1ae877b1c1a486c70280770d7206e43c28e088007080468980b3079215b403c80310f720ccc23d83d307ba000c34443338f7202cc1018e0308e20bf470983331c45117614682931c1e38343dc877a840311c41018e030402) (ReplayFast.packedGroup 6 0x182c9608bdc871318fc3008631252e2a02187cb8116f62e0c070c59f061d028628a8fbc804f02843128027210603820a3c509256e051a050c02701c216ec0508aef16da0e244bc883f24d2280a2b7c1432576462428483290ee613c21c4c02701c20284577829311b611345b4814316ea2b6c45a880516dd051e95d8a8c814302840a3802701c216ec9348389170e2e34503897d13b22e121c4c02701c216ec9348af10142051c1c487890e2a20fc220cf97171d0e261c485bb24d21104297ca13107e2622220c4950cce0de495b844115922c4a220c5bb24d228344028768871316ec5ce831195b629d45cb4293a256183c15f8aa91f5a07040a4c24b1d8a0a4c32f414795e2038401380a101662dec0a3844d092a16ec259837908a2106427785091f7902ce31590828143009c0708af114620524050844d01661cac5c640b3892a02cc188811d1d810c46472911f0c8a154c25940b3892a284c45486fb0a124adc95d8a0c814316ec05080b3057e42747bf414981c228c45ce811f1415051e503883f12f90386070918501c21894013814716da24dc501912b12f2076c8e98a82828f038431a8027028e4af479e84c5029224dc1c48b8b062228421c4c937071228a431292bd098a18d48958441062227b2220c6670aa64724496923f065627321c4c635170e282c188c1190ff505265798495060a49bc4f1414781c2009c0a3814885f7076c34b41478562051c5c58b1b12fa2a1c195923e828f0bec0a38b23130e2a446e98ba4828f0c4416c8495071225840a38b2087130cac1a4d23f12f50c463128495086e29b422087a10a5e0a8c4cd85c708d645d48708a8f0652142411692b30b9a0d24188924885f72e6c58f82fb13010ac6312912a82932bec573814913c604649418a668293052417d8958829307ac61740e196ce0e2401380e10ade2bf45ce85b702922a4c1588989173a16dc60e814885632e341588afc8b6f0c042a1835113120ca454982d924ba2e9a2b7c3a10ade167c2db814913d22e2a2dbc3010a860d444c3832915220b6492e8ba48adf15bc2d8ca0b088a2a2a2b7c30115160d4416c8329138e150e180883c87432bdc2cf8afa81c303845c142b1a2560ac49388b948563017c3078a13102e2e3490988e5161e0e8433085190a2e0ac41a943a182860ce40b18c8e828f14f42f7925d0c1a171c95140e1804e0e240708147043e2e2c4f48a10843f113492a414795e2087c5c5849515222e9429e8146843f0e845438631043d142e28b8534874312542858631028e18fc29e83a08a171e544a28a8f24fa214c2f781d3151a171c31c865f22aa0ca4168925c888344ac4a2438996ce0e245c38b8b171a167c9448a8687132bc40138b7b088224ac0a2850b15260b64195838924ba074c4c491d303d6284a285c59f25362a42220c02715e22dec1878b25174e49f40e98a9307130b64195911b024a49741158143131223941c3c5c3014209ba188c25707123d1a187d289150903865ce80e10c89087e10f863e84672a442cf8a92828b2c8c2cf8b24804f05148c28145004e08cc5ae8aed16b212545b1831115da18d43128a81061e2d842e98779103e163c23c857e8623125495d8b6115020c3e16c92a884672d9c0a2802704662fc45bb4233970e125411992bb0a1244cc5cc4233970e12545cb8b990a8208cc40d90e0846710749a74145828a2d6a118c5d30f21051e16c86310c1905165bb8af1004e05140a38b7116ea107429e85b7045a25e442985bd14ea2dba0a3c1472576142424a838522662e9c1d08666828f12540a38231174e2e8c29e841d0b6e4654894830f0ade1832118c63d0ee9051e1c28e8125422e7a0a2caf1004e2db45ce84951732107489491330a124aec5cb862f0a8247dc98d40e189a22e72013cb89004e2d745ac8495257a3cf4262830524de2802013cb8901c205145b48027257a3cf4262830509720464503414581c22e245f88b6681c32e242208b6d17322e1c20e84951736202c4049129226605140a38509244243845cb85c7062214d42d8823304622e3c2a187050a16404c43d838701c2466a220caf915ee2bbc5798afb083a0e142208e8097132d6c5b38af1188a2e245c58ba5175218f629e841d092a0e1425992b322523fdc31e91f697132bc4622838518662e3475b8b8898672bc46228385186624ac20e844188824652619c385256630cc5d344418bca1102622cb9917362e1c20e8495225244cc0a081430a12238429a8b8f1883404c042817a98674abc94b4c31950211145004971805e25c2617c30505f1266e297899b09dd2fc61c28e7f0ccd2efe02f868d139d2eb642884c092ff2e3c5448c1d12fd2d3e5ba809317392c4e4cc897e8a6714542994b0fa0f62dd2586c5150cb90a1e02f828690e7274490e92dc8c1318d44398510862318e42b9865d0652171c18886090b652b362df845a94ab0c6c0b1484f850a213a519c35b14a9216e12c82f68ffb04c40968c5e8f5f3af426e92fa8f4707ac5d7478185ee1dde31084c087db170434c405f959a017c3d78781161e0c143bb8a330ffa0fb422287a28f03017c5868781060a1ebc42d4b0d8f5e2b34270885a8f5f1ebc566d2eb26292aa6050833294b717047d54061898a448a02fcf3d10b6018402f81210f5f131489187ae949f130431082f49467)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13140c040a181423cf40e743a1835e294a119c4c511be1f1c529414583ae2ea2091c09b11b9028604d80270142137458c847302460c1431f412391762a240d58b288143048c184879501420e8443d892b046605145c0859f1ba62622050c09b098a0282085c10b17f200d2091c09b098a009c09184dd060a18b428488b50cca18fc57d8aed1dfe2bd231fc8e1065618fa316cb191e5618d4194862d0c7e2382332c945152118fe16a834705d61f1c0b58aa28c5b0e3c57a4375834a4cec19f412386ea026c26288910742048c11981452246236a1cac2af057a03621bac02709ba073e262829282472c7c545832b039d02860918b2511ca02841a641239a7218fa050cafd164a0cac549409b8136009c31480a1004e18a432985c501361fec091409b8246461404d4235846a0dd204dc027072a026a1bac3750cc1182628983368b9b22cc0b385190cc10e563148653072a060c2278608872b060c0be844f098208d429a409b804e026c1ca453189d212fc26184a1076a0996029818281370994013853101350dd616288b281370994013860903060dd40138629013624b2298c619186d0dd60c18027024618a432982672115099601383950a6e009c09182650c72004426288a884cb0dd43148653030605f404d826506a60ce44d984c1186a3d4a1bacfa30c52194c0c1817d0c5a099c132929f0f020d4c3ab83371166145c162412396322e04298802702460dd495e86290eca18d426285cd071e2d7a2e6c6650e321d6428485cc8e332a6c5c24665a6d219945bf4531902e0dd609183750a61182627484c28a63009c3148531014302845bd4531804e0e563148a7c86eb2c645c0921306ea20941ba839524aa223a1cacb9d171e135c0d98645069617ac298437596f601940c0d2551705048e58c8b8116f6229c0c0812308e60dd495e84c511c21824284897b03b6474c1ca8a888c132384795832922f225fa1bac7190c6a009c24f83750c111c6631a80270c5244ac4ac871886eb1424013849f0c5244ac25f84c5101605041ba85050c46458c291480b96f23bfc405495982fa08d431484c102fa30d41da819f0036059a4a2ca8915362a02496cc350769238650486b9139911ce57a84731651229e09188178c6a3af401341818246009c314865303021c64284817d046a205c25f84c5114e22d65918b151dfe2c72453c4bf098a0e545bc48179f462fe45508715240d202e0928a808e3318d479588170a21060626e871910b6130c2508055076a113c45382350301048e7d1880b024622d44708825028a1424496839513b924b62cf8b93036629845c948e1971e2c7c0d98b8f173a135c530487b95ee21ec5cc48db9752277454d8b64916b202c41288a98c8a2e0a448c645111f2c945d48b6515362e5243dcb1f1516374c4c0412390f6202c0138309111e188424f84a309422094274812902463dba0f6c2ed040a454a091c80b104a13a40f6856d21a2224401386291e2e03ec32e910712ee42fc862812322462e0a448c639104a13a40f64221844a2234110488f901630dc013429f844a0a7c110488d81ea01c243dc02710161e8461b4831a43a05f21d0c3a115f9209e8b1857e9017009c29a85190a2a1a6440589b302f9207e351818290371a8c1328222902f06740be480b8982060c0be844f00a630f40b34809824a2a4a402c0d50bc1025e04b81828ff70cd415d835289a74aec28c84d2804f009c5b342d981e602a2013c0270ec60b6202fc05f11211fb602f87ec8f73017c4e747a780be223a253c05f094d1e8602f882683c7017c0f1478980be1ee23bac05f166115ee02f857a8d27017c349477380be1e9a3b5c05f165d0ad602f82b4866f017c19b476980be27f23a7c05f10611cae02f888c83f3017c0fc44d380be134a38ac05f0ed51ac602f874e8cd7017c358465980be287a31ec05f2689182e02f8adc8bdf017c96745b180be3e92297c05f246d11fe02f92428567017c159444180be11fa15cc05f05710e2602f913e8623017c89c40d980be036201ac05f00690bb602f912085b3009c21982939a762e0a088c5bd14e9009e4de82ed02221894895802705b225ec7d88a0482230bb401389bd05b230c41c281150c6a45c426284b8804f009c08889bd05262372176c93713790b664de89370b610a4e31a862516f626a49748024822304445b3421f889a1912088c111126e196454241cf869a2382088cb7b1706087c5c040a1a2560272013c027014227d43b140a196ce009c08881cf052616ec93480a115e22dec5c18b7911ba2dfc50282d505d90a4e0138af1039e04442dd829324d2028416c852f086625ec4cc8a0485b32e742208310839f2d9c1c4811115e210cc16c81cf16f50b665bd8b830b7a0b621c4c0a1004d0b661c4859514ea2df20e7cb83071225ec2ca8b7f150a2df416c929d23110446187918502221d8c187411197020c3c01381cf022116de29e8349845a16ca0e7c6350a2a1984194862522560d2458c41118222461418741119702009c2db85090a2a04445ac8b6b039e3bfa088cb19004e16dc28a8509022217343358b5e8b9b3bfc5bc45b796f60c3c57880270b6e173458b870d16d517361878e7f004e2bc41878b7b16b63cac19483850966124c3059341062516de29984c516ce3cac19485b709660e145ad45b78926) (ReplayFast.packedGroup 6 0x22d246dc0b5147d230e43088c515a22a7c4a98adf11862b1a3d1c5bf0f4523262cf8a388e33131438c48c3883a2f1a45ed123118522d605a874d22462322430d12305a6131443082e8915f18ec1009122915b02d45608a3f115709cc94148658b3e2192448c0b50a5516566128595183d219626b8c1083af02d40eb446b9566167c556400b88d6002a05ac1230169068e0d181a10cc11ac611c826a8c5f0afc2de8747047207ac44845a982b616a42818621123516a60ad850482ef1be42d440b582ee07b4358856b10ca18bc32184c501692266037876501ed21960bb886518221654609474186121d02432c62f22691d5e2ec85fc8d6300143ab85b9088621942ff87750a3246643584893829e15d4039cea11c6601cc7c5486582ee18bc31d82010c851d5e0bb86b10f0216543ab46b182ee190c317c62f0d611f4e54b83a310e11e462688aaa8e330e8c405434f85c6219214bc2c90452089c89d8297069d19be52785d585ea16961d283930e2912b610885fc86730be40f8847e82ef00140bb83390cc905de0bb80510462126a23fc71505e905de0bb81ed046212b424d92bb231206942e993490c720b6c120847f0bfa08442ea44ad91de126e95d9189034a175a0bbca1702ee07b424d84ad13a5131e5888642895b18c4321856b162105de0bb890502ee12b460e889a895b23040bbc49b03da001425685d30f22199428f8176895b126c0f680050462462433283290a3e131c0f6866f128612b41a3451fa3124aec0d280b7093e0f461e8851e895b06bc2b5894e893700142d2849b115a174c8c483290f22199499789f08937169424d88bf11ee307444c449b8b4a12b42d2849b02260bba24dc1db093625222d2c5a50fa62ae445788ab09a21c623e9c5a5157200142e9918906521e4433288930fa60e144f7917714351f4e3e9834713f1224e40384c9146d16962d28ab91126474c55c85a50936224e45e88c3118e279c44945a5a05e1692332d1892576069426985d68b4b047490b8aba89370b4c33282ea83db07b42cc849b0b4a2e020f6c1ed09362df2425c6430d6318c455e44cd811213322d2c49b0d6116762498176893716742d281ed184a4cc424d46b1a662009a219c5c70b6507b64258433004e07b40f980050d622ec2188c95510b612fc251831083db22d40f6884b1177074c45d41ed909610cc013854517620ebc1cd81ed02ed22ee8e98a04916b212c54244558a2a1152425c4d90b4a22d40eb41ed800a18640f6445588aa198237bc6f71096433c6f348b5942e126a3e3c6390ba6462495d85190b1e0a5c269833e898f29dc4619177159d0ce600286390e3e174c8c48339057217f224dc4d92246168c55d44338936131c5418631086601960328642886718ec2198642898f1f1c24d85a517bd126e24d84c703e6131c5d8837909a2201a266c1150005054e2e681530a2a144224dc4d1093622d4502449b91761f1c2d284cd093522ee26688b5898e1de688f81d30ef22ec23e3ca17098d1de61bc8806898f009c2d285a3183e009c26c85a30c72001453a85d3257604442dd858f0f221de42698051098e448c55644c78b46448c54e8acf098e230a2afc6270abe1f1a454c04b0305229e06382ce912348ac111410182023c2432e488f8a8a4b6c1b2915290f70e8c26d880a902f07cc1b7480b800a202c40b84bc90c3074c40548178942128c40b4853823249ea40bc1f503ce00d2405c5670c3a12f2404c1010bed1fee0d588d48f8f12ec31145238a46046a3d1c3a924023e423c0c4d117b11d96428804b015202ac2099349003e04023abc4d117b51c668978bfc8df73c2420946c9a38a316496e4665a57e076c399463f847e09aa316c61d097d163e2c7858908f2290a302c05522b9180e0d581728bab17541e8858e8adf131488f4531822a4ac2295c4d7182d11ce0ab88608743177c2ee80d886eb3e8c3d0409b9f461e8425f4027813618d432580268627496c124430fa43a4c120e7cc5100bd009e013809b16324af426286351d7a0e3c5bc4147a5760dd48c441458a3a3cac0ce92dc824716f475140a18a3e144204dcb830142048c04d8335231205145bd830f10a6051c0e7430f8142265c09141cf90a62a320a3ca0d183a260a0a2c1cf0135048e04d814516f6009c0918147028a18c4187414791762a2426b81ad028e14aa187c8250c85073e0958026830304ac028417394a205e2050cb7b0142026c5c18b1903560d1c194885323122df20a2c0a116f6026c4298af116fa15bc31c85d3161a2dda091c6290ca616ec29840a1950a0284013809b16f618a49748a05183a25ea050c8dd004e3e8c3d081cf097d026e0a2809b02464a14502409b83020514050809b11762a244e681ad022605cc0a0823314ce45448ac42338226453a0c0c0270f5e0c3a0a2c0a110d60c3a070c37923010346765865e81432c6405092bd01a203840918a050356044c1a382eb02e60ca498c40e19702026c0688b7b11ba03840d5930d0f462622068cb1901424af40508b81004e474404d8b7b11ba034457e8b8d02862022068c59f10a6190430186050d922bc45be81430df60c4c28483290ae5028658c802701422dec0a284dd098a06041d081ab068e0ca48ba85c717220344115867715124a145044181804e051426e809b04650516262814516f6)) (q (ReplayFast.packedGroup 6 0x12f23d5c86b09d11e9e01387a7101a2082187d1b5061d1ade0a6802683ab07548454297a1ee43cc2018dea83ab075414b821b22850a5e180829703aa0b240f982270bfa0c0c31dc707004d0c0e2c1924e852f075427383031f6e0a5a0eac63b0602075443584e70f56434a31dc6b70c76113427380610602434a3d3d0f70f4e3802425c3b306ca1c1a3d3c3f722251bde315819305b61e9a01bc039006e000a0a6c6f7029921261069152872f493417c4109872e042240bc1b9021e4232405c2ff249e438235bc6b7098a358422646b790d62e0c405886b0d6e205c2d08c20902f205c5f04839a36a27443304817a56a3082405c86b09ce0c046018929022a3c5a403cc19035a242a3f1c28f0bc11eae35b892a8c0f0e0c2aa860709651ea60d68f3087973f547eb835f079508d625182348f434aec2e9858e8e2f0a6432f466586f2111a0ffc1ff05e918fe2de808100fa1c5c13644d78c363b14332865e881f00cc15f81e30b7a18fa084c4d705e902d605a840f0c7620e405a84c5081e136408491b91509042605a84c500c22f8c084477983a644da3a9c1ad12d51d460d586088e9b0e746c7474b87361c5238cd14102351c3e09489848d9317043d540b9825246cc90e91b5020600bc06980b88d53025406c437586ea1302304c8d70366245215dc2bb03563a6c5a344d78c42135a247c3350c1103be077848e8af700ac2bd41cb837e072a264c3dd099111560768454882303b420842378c3608da337cfa30cdd0c467d183108cd7067452a4665862e263a250c4a11541190e02b8a6e8c63034c3a843c180820f02316c1b90d5116761f88d5e8af700742bd40eb81d61ea201ec18d0079072e00e81ca8993100c84d4285850a1d2a22ac46117d910460c68f1283f307e417c4387870e104453142bb91a606cc48842318d6e3e8c1808231015a0aea1bbc12905be0bd2157c3770c321632137c38307022eaa123c09f04e209bc157824a846f188422a8bdc83db07b426441f581aa1b220f6c1ed145e167411b8061101e07d211bc1ed145e0de40308108843f0e941c9866a83db07b40f982f903da07cc5d782370c7207b40f985450fc6018431d8247111e0814108821f253e0e6c1d7803500fa01243a9423783da15143f183a3099108c63d08aa1067107b60f68231046d079e0f3928a8a3f174c2fe423783da08dc28f819309a5147e11b81ed2312144c33242378a3e08dc05a451f83da018432286390c561314406851f09360b6c31686228c031dd42fe45d183e20be22d8c6211542135a0f6c1ed0b3b009c03084d90c8915be16d862b1fca07c45d744d797f21c52124c4c50a6e0802123c38d0492091c2a681d683db07b4264c0610c76103c41c864488b71c3c209440f80c24a220f6c1ed1f461e8425f84c501690e4618082878c42128c250828683db18ac1c881ed14f90e4603081f58c8a190426b934a83db136c1ce91f3081e105c8ab91d708a5079e1d2811f85da1ad2084c6410c0218c42aa8aba816b018432240658212188a030c1ed016a1664032806103ce21ec0fa8391155e047c4ed4391872207b403281e703ea018443d845a8723079c0f6806100ca21ec1c841f580c2079c0f680b500ca166443d81f5155e134442541f583da018403281e710f607d41c8c63b1071079e05a859900c2079c1c884c9155e2b4442989da899301840f3839100ca132422dc64326c61de4553439180c2079c26481ed016a1664032800507222b440f9846b0ba2455454f8a9b14f10e460f3806100ca13240fac5450fc60de44038aa683cf02d42cc8391109601940f683a3176200140fa81e700bd0e46032871903d9019605a859f157601863188643016a018443281ed0ad6019219dc33b14410d762a583cf07221294780406580c2448c2b780b480c3019403081ec80cb019445740618746018440541d78c721d32032c63100c902d605a81d7016a2b041ae81ed016a205c22d85b1258a30a460f8a3f0a7a1674424481783da21ec1ae45b189b6026a15dc30106ae0aec295c5c524d111ae30f82dd05be16c43f1445b8a56116c05a81ed102e4b1443080b508d6190a430c0b50a5607b422d8817098e448a40bc3a3102d14ae05a8909016a2b0405a859503da02d41ae852b10c2116c26d8b3f03560d1c194832b160e18e416d83211b1a1982430c0b50b2a001422d852b06021e423cdc4db23a114ae05a81d78a56075a3c8c657177d11ae2688ab288b707b422d879108d621ec9b1929914491e4623588c911b611ae235845b0ad607b23c0c515058911ae23587810b32047c55784b725051e0605a878111562aca3c0c0b5258a4a623a6c5df0b1111ae3a6846b09a223d2235c74d08d628bc0f68a5903ea02ac2689285152a252408989068e9b11ac3a691230ef222fa1aec0b5098e075a0fac1f506b911ae456859f257e11ac456856f8b3e1e02235d13d016a448c23544c789a22f7a22dc45b26c6131a22dc791112216640f6856f0f36116c1d188b510c2231245ac3a314be230c8f884c50e9915be3cd81ed0f220e8c2a2856703a615bc405479b9122167c482879b1122167c26b9285159d1e6e448859f0e9a22f23c8c791046e4dda2b9c3350ae51e46457879b09931e442648aa68f371d34460445b874629642df916108b62fd4209879b23ad224605a8a3f1122) (ReplayFast.packedGroup 6 0xd3c25388af0a2a14cc27f84e710661dac20941d1a2b6058401888851122074443c84170899074627381bd8df614d20b2c2db175e456c0f28507043607c4187819302ca0c3c0c98305238a474446b839306ce1e042744165860a02d40568161168207d4082c2ed03ce073a01bc0b5060a02a40568037017227d410084e5019711ac5dd890b1096397c77280890eed02e603980b911fd01ce0398c2b17d62ecc58087f7083a050c27a40b9921601ce08a80030d3e022419b4037816a0c1446480cb0bc602a405681651842074490e80b913a246d48d98129020a499c3c580d301aa0614017803101f22d0410483db10962eec4858073029e38ec13f81dd03a6086c10b879d0dea00dc368823507020df45e58643037a4cd211ac55b248a15d462b41dd803600bc05a8c210b4e017c25f8c51081a26b43ce808903ba398c72e86c71cc1074605680b5060a23240b28c210152074410d8b4103eb212c5dd83131215074618281d1238a49d410f825883a302d418280ad1682242c5dd884b03a2130430c8163135a169c0448e630aa6395a0e8c0b5060a02b45a0890b1776212c52b825903ea116400284bf0b4a186445e83a508b212fc30c861d05da08d40e8837b042a1cf43ce4459881a0c4e4d68089000634640978e2483eb398c8088bbb087640520b2c8c902ca274409481050eba1f320b2c0ad016a0c1446481f5168202a418981e503e2086c2b5802703da001402f86b718a2059446643139192032c0548305016a18ac17b885b0c42186c3dd84db0d6e0c4c0138459119b23340d5814f07d224e47cd445983da087410a8049121617f429a89570356196c22c48cd924a165c48f48c9a662032e065852a899b2294493892510aa247a065c305016a032c05480ad03e62ebc23584cd114e30b2266c8c9000a032c1b7446b92ea236459584cd16650dbe0f9836f06f202d418282f7046e11ac5f0844d0e8923260658305016a02b4464820109ca1d2c80c48c981520c1405a8c2d03e62ebc05a80ad05ee186c11b87bb119223323cdc1ab1215032e31580cb14f907d68e285150f3607d246dc8d31859235e5d7834f0cb1234e6108593184d02a69a382d923ae02a40558223018a007410448cd92ea23645958b4515d6050c0448e4691931e4444e832906864a32065c1f306de2ebc9bd861b0d1a032c28980d0879b470c1e648c58ba23b0c5d0853d18ad1fa65ab8b510fd22d4a461c9c925662712460c3b109ce11347908deb026e400243dd1ed10f507d60fa82c4917b44c48c8865e82a7054c0be48b5867e0342457c129112122b627b884b02f113de46684f71195203646c8aeb168a20348be48ab82a62f723c8d23f0f220d1a453c84b113b0d1c986895f0656255a34fc97512be229434f89b69123080455f487ba3aa19820b1c163033a067c33047ff8ffe3b5c6bf812f1e8521ae0968d5890cb1dc4776436b86d64c220c7c18f004d0dfe1bf838311d5214e0d988528b2b167c2ca48619f460dd41c985a50cb20bda429c1ab1139212e0d981ab122d208605a8b08901b11fc46c450781a6091428347e996aa21544ba47d78b3216523dcc0b518411eae10e87e88f4f30044cf8b01156a374c5994791835622923bbc115133d1d2e23f8bef122d095e04482568e8b30e425944c7898e30b2396c3d302990a5e27381d484b30bdc274825883db0a5c0f68d488e4f13a404d4711a49e17da218c5750d59008e2068022850f02b493391b30b4a0a1c06982cf05e612fc89d84308d6f0bfc29a468d875e1d2a31dc77705e511a65e68c55138a2d44151846883eb295c5f381f50e8917462e88afe82cf060c05380c302cd17465958aa51322374c5e843cda566315a1a8c3cd06a243541fa90dc879b437c1e690e68a8702d45a042af8a960aba285c4b50a162fea112d2451855008e11480230449142e1bf8383179912d61c08383176511fe0d681ab16990f361ef90d886a30fa41f190d6866f2bfc5e1869f16550c0606b88a6859f034c06182ce815b0c0438880ad0d1a0d44285833686ef30e425a40ad8602422c0f88711015a11fa1abc1f30a5502b6180908b015a0ddc49b84e50a860482056c301015a1c44845854307260d5c16387b9079a104a2a1c21906ad1366922919506f224f2218c40d044d109628d84fe88031f2413443ff9fb604b477d43fb87be43e21ddcf7707be3df205ec42501790e661c0838313150e5e4e285a113950e461d886b6862340541f59008852f1f5c09b8dd885271c1c7d381d583aa0a5c20283f907fe37a2118c4cf09b223fa0fcc7270e5a3c720eac29703aa0fec1f98dfe83ab37b420090f4821300c41db40ad8602075443582311ac20e441498301015a0e641dd81f8815b0e448458055015a0a4c1808109076e0d9431d41099f460422149c391015a0e5c188844d060217444258292872f026c1d84391898611341498297852e0e441fa83f71c010e466fe83fd222508c6056823109cd0c362188837216102b618080ac83db29c46b140ad815a07563468396815b0be4056854303aa0c3416482271f8a07943c886ce83ab150c0ea81ed00aa0bd41868715021249a41cd85c483db293c0ea40ad85f202b40f687ab10d620940f980110f4e38040138117207907b63d5864f03e207b41c8871108fe0d943838b82872307543d587110722))) (q (q (ReplayFast.packedGroup 6 0x2b601b88ef175e086c0f980230c720b6c315856f09ce15fc0c7405f8c5600dc011863905b62ebc0f5915b03ca141c35d86230a7202d40f981f103a6064c02f83790ab23082039c5a10c0d00de01183c5015a02d40398023020a02cc61580371f460ce425280bf0a96054c6168be1236e0be461081d31f3a2eec215835d09fe009c284866d18310416039883d004618e401b8073015a082495d81530eb629d428e861d0a961dbc0ff8504817f01cc01b80b323a247142748873081a261201bc0ad016a02cc0118147185a01cc05f80371f460ce4615854b17c20be417a81d303e618846108f69004e0f3c3e785c709b100de05680b5016602fc01b8104817f02cc0398023015a051c12c80ad016a0454039883c816702d40568b41016602d43ca8c2b10422b0c6e989ac816701cc41e80ad004602cc039862b0ca646dc2e240a5889e060a039c073016a02b40be814116822c240928ac280e7008c05a80ad023e187c16e82f100e6054c05280bf0b861dfc2d882310f62091c38a40a5815a02d40398023023e187c0a980a5145e30841788c2d0c422d044858235069a0a7419481e7016a2eec01186390cbe008c51786390c56171c2ef82d70802009c03e821f0981054e31c92bb2312174c14940a58a5602b405a807300460c5405f4073804602d405680b300e61e5408a4073815a008c059811f046e0bc416e82d1016a01cc08a8165014a30840a9827f082e13141438224852715f42c442878a7a2f8461c8bfd0c1a14c4479427f816a047c052853706f208dc262874517c1054e09088c0814b047c16e82f1015a02d401180b300e6045426b86570c421ad42608535004e0de43f78519072a09a405280c5067e21bc2e38c21095630b42f692b3090a2f42039c023023e08dc17880b5145e2ec4039868d06dd047e01180ad0936047c05a80ad05ee07ac05f411f816a008c05680b305ee07ac08a40b3a576462428c85d6804724dc011862b2106008c3ca80b3023e0b7c05a809d1841047e08f862b04fd047e08f815301661394100830482a70b7c08f80ad016a02cc5d781d302a62d445a986bd16ad054e5d78c2d02a60b6c8ad81410cee08ac85682950cc6142428a82932492303a08fc11f016a008c05982df050e0bca08fc2df062607c4059819303ca047c00882ed016a13041bc8c2d016a02b43f483cd1186313c2a48c5286272ebc059410584020412182c8ef175e086c187887885e7064c5d784a10982128c32c42df8d2a008a149cbff180215045ff8c0326ce3002059c0230c5644ac05a8023016630b414989ac853f1dd42ff4287873a004440382868527309c5848471185508c6118803783ce00da143c4e9104a4062118c80d046222b414e916484ff44ac0114225924e30fc4fd8c00841302d4056811483cf08042728be110961d7c485411596821e6c10440cb864e088a05fcc2d114e2d0201bc8d9022a2cca011c03711de00dc41e802281730a6c2f0409b817e01c2011c0cb04fe07cc0e981e7016a02b401180371842026c33780b88137008c05a84e90136048411241e7804600dc05682f502fa186c16f81e70b9909fe01b82f884b319bc3934023806e23bc011415386521e42090c50b169d032e01b8f3c817308942e883850f4d024e244848511d1008e49b80ad006e20f401180b5012602e410084e50196475c055801b115d02e601b9275238a47442ea84e8812727d4011407391161cd43ec876d10561b74436402380e6008c49b80b50402242c5f08c3913ed008e01b80731e7a00dc41e80ad016a2d044d6890b10962eec0448023268e394a011c2f30c420b7425f863b004613a2039c0371e7a02b405a827f0242308401b883d17c201cc61680b909ce11341d8802701261cec0a940b98eca02e2039cb4117c2133403981ab022a4c7a090c56b015a02d40908a31006e09645a08287268e0a4c30d87bb1072261410c924d018a030c19f87d10e5e200a149c03705e90a1e01b82f30c76186c16e8292824300dc41e803704b209fc05a8037015a0a7c40784db050e244c090429f804e00444628468852702a414f427f806e46da12cc4dd0c9908d6425834a846313dc23f834a84130d1c44e888883eb274428841dd9c7a3aa4001415391fe243c48f8231144d04161bb8be0806f04140f58baf05ee00dc2de8747074e1f0a01bc0b5060a054c01b810503d60bdc16f81dd04021b242728129185a234c7c38f37025a40620a9c037020a07ac17b82df0c362ebc0568152820b00dc08281f510620c14104821b05e211cc0ee88ae841300dc0fa8831060a0bdc16f81dd115222420fac9f50209079e28a84970c42186c455410583ce02d418281f30436074c0828c2103ea13941128379096a105c01341f5816a0c14610803706ea0de42ac92450a76315a0f3c305006e041417b82df03ba22a445741dd860a21843934105820a0b6c5d781e5042e077405885fd063e196c29a41dd820a0d5c5d741bd8ffe1f542f581679d664b82082c0371f460c140ee81e503e607c410d817d02ce00c408283b9037a009c273829283bb00dc17b861b05be17340be41d18aa6308201bc0370c5e0c1401b81eb175e02d417b82df0252187c7cf82dd185a234c0f6816589ae1eaa054c2090d9e1c5a01bc8c901520c1401b819305b62ebc18781e503e2086c283816503a2) (ReplayFast.packedGroup 6 0x244189402787b63f4407a9057082e39bc83280ef20c2000406d80c7004e10dc21d906306ce0e4c7d481871dee05bc0cb906c804f0f6c07a9057082e39bc83280ef20c211841f380db004e407443f86870de203cc246402787b6103407a905707ce4194013856120d617ac2ff8b8081d70ca41a180eb06aa1f6a077c0ef007b00f473740ef9986031c000906b10c6417c1f3906501b610fc07781c120da054c32a889e838311941ae4153a0be419421f808520d6000466186a106e6114c79e8061177503be7e880918dda19fc1f040018002419483485251fa10006834800120c200f47378fd100ea017483283e7012207941e88da901ea03cc82b409181de419423183e707a236a407a905704f209d482e905302a61bbc37686df0cfe024441690628123419406d80c5032e21fc80e81c1215a3b14126831b085602420cbc437087e219c1b3905e81df41b4227807500ba419423183e701b609ec07786eb0e06215c0cb840081e717ac835403d81e603c41134001a0ca41a42318001007a418c1b683fb1cde03c40798da920ae09ec0a9906d0dde219c8e5844b081d0fee834906508c60fec34386f102a6113e82b80f507b50fee8348001007a418c1b683fb1b5203d482b8fd104f641b4433843707c110ae0b68fa8807b4194231803d0dde1bb48e586e70cfe10ac82b80f31cde3f4421d83e088570f9c832827904ea417482984171cde10ac82f878d11f236a2215c749104613ac27681690cd63ea220bc0f107b5103e006905e807b0f9c83280db091610ec73780f3007a415a000d06520d2118c1f380011cde03c40799057007a36a402b906508c6036c37588570da648747d4415387ce00f4832400180023f4201ec6c520d5000603a906520d2118c1f380c5081e00f402b80011b5203d482b841720c6054c126825504a240748569052882f015c6d4806f0d15103e1f3906501b6031c375848b087e10ec82f90631f021a2c8338409027a36a21f3d065018e0f74207906707e60f9c82f8fc120c1016602c8f5e881f4194063840f20d60fd47c0905e881f419483083e920d510067d4921d1ebd0fee1e88fd087c31cfc77b43db9fa236a41e8c1371ded0f3e31a90e12122197a1e6cca30ca50f1629787ed0cbd0f067da8a6487770ca4330865f0a12171c29683430be10e9e05a87e0874b232c08e8ab4872713ec5b9416f82de00fc07e807700ba11bc13d868f23d6468433f814b011a13ac21b842c870f09dc12a807500ba11848c5848507810df61be838707763e121c3c3e307d23dd21becf7d1ef60fd47b94165874605921bdc4bb076d08de11b886486ef008c520431186220ddc1f883e91b150dde80384031b0d03ee07d80450d590dd688483fb22290dbe00c802d07650d762f2848c86af02d45724247848e25021a7c5450c6e212217bc4cb071d0b061a78a8505ee2c641ae8b7b05822df41ab8af106de25ec1ba8b8117ca171c5bf854106910dd617b8b1906ea46145c1437585820dd45be435785ee2c641ab922886eb1664944435785ee2c64183835685ef0d745bd933105822df45c0836f10ea2e0c31a82f7150a4a1446e80511d7a11145b342f786de25ec5bf8af1045a0bda1b7c35d16f6170454284450d322d9a1aec551004d0d3e0118a048583009c542835d004602d45c186371762223c1028a05150a189c1a78801088a4a145b388dd075e2554953817d006a041c160435d804622ea1a7c34f06af02d45c1434f8f8a009a04dc01901350c461888d90837b23540de81ad16910d3630481ad0ea22d2a0d0c63513a2068479543399012104a184c02306110cde959927d06f2074c1c341f5904e0f4a0d0c1a103e90c9e229918f23610c5618c82e486270f7c34e41c592e20712187d11902010b5e16b857e860b45d42be90e085f3165c02442f7950a446c57841098036042217ac0c501860cfc4da42f38a0e05844ce42f1851a45d2176cee31b1604bc7a742df8f3a0a541f5814e85bb25b40d989b885b700bc00d81fa85af11e429a42d18faa405480d85e91fd102e605c90e0855f07740a783df052b24e47cd89391c863b22049c8df01262452149c8411f09078e0f18268850f2fd408b845084ff094c84042678356240a12ec84f1dbd09663958456848f267c08e88a4846f000c3b882551df908d608988a484631e942604225876205320f9c1f30069087e04087ea841311e423d8662828f4da455140e180c2008c0708209043e4a240a38aa6843f4a2445f84d10c89038632280e1213d08269b1864083ff09dc36b41f38056103a0f8c6c10c9100de01b87e48217128408541eb84ce206a0f3c02323510796076825c837b0d043fd419b87c219aa0c9c0852025063e8b192ca82cb21c42b3415381c622c20a3c11d24a1043e0dc810f10890496044899e823f05342098026822b25c40e441058336243205fc0f70ed102ce31c92b90cbe161c0d283d0815b496c0a4405f91ea12544804023926e008c31c803705b6064c31588ef175e0c3c0f281eb041a456c056805f02aa19643b9911925960aba056c037175e07c40f2819300461bdc2a588d680bf00dc5d788ef04360c3c02f8891016a017c01b8baf03e618ac011863905b607ac477915b03ca141c35d86230a72085c10d81d3061e064c2698657184202b42ac8379082615e461681bd0aad)) (q (ReplayFast.packedGroup 6 0x45ec95d85d3095a163a039c0730046292c09f835d06da2fa2039c35d00e62f521b6c38303c901ce09f84cf00e50da60ed89a086bb3cf418387af181a04fc2d0813f180a2cd424481b3202903be07785fc827f04fc1aac0b5181d04fe1aa813f0c6a192c59a863526b22f5431a82f7180904fe1aa8023027e281a1aac9df05810c960c7842c8637094412a9028862b0c541298255199d0c56658825119650c4e1a18ffe81e7139407941d583aa0b0200bc0b5002e2172178c11917ad0bb64fa9380802f008c31280170ca50b6620982c0858702d461342b3a65228da0d7c8f3165606bc5e4416782ce0bb2070c3091fea1d2c07082ba8557196c85e40f3874e03ca150cc990ca50a4626a87a883ab1c1c08b81d4851f01e41e9428d80e2013c26042898a5213140c184c3010a199213cc8db0b2a1f5c60d426d8b3e309a130c76901b2197c14685fa84bf0a3c17840a18c6a0282121c8530ea62252071c16708060fd44358d3e81bb037407480e31a3103766c580dd1cb908fe11f845f1f9108fe8038467201908ee7a48d85025e3b72110c05503cd07ce1c090b70ab1079608c9324839b0eec1a241c784ea06ec91e41c1a6fe10ba0b8c54502e106d695f83810706239c0898a1481330264291419786d20dea0c9c1070629063623a811a831715147ca40378b0a00da0c3c255241905c631b888f0acd05be9a382d9044505b68ca85ed087215520b5c3bf2239059679983f71e45054e0248237257e1684139413b8276238c48c413b8b2e166c48e413998f234041f28cfa8267250408c899e8257008c3a04129826604e409484df004613140958c2d14820cbc09d874d177504ce26f80231482054c26f84db026627020a9c4c509be008c09c8a41025230b44d68ac3065e2eec60e814b8d2a308209cc4df0046290409484db09be04ac09c88070c5244ac0c18c2d038e064c5dd413989be2f3c26f81d302ca04e2099c13315ad04ae26f84db183104a609581288277242c9428ac28253137c01189ad09be2b0c0948a4082732b84610413389b6137c8e98c1d03a60594621412989be30743e98c208133026438c410389c2481207fcc23181210745dc40f9a60e361a07ac3f1058103c62b1856481df145c28c82b8813f0e944f04099813e02642dd9269023613ec16140998b76027c04c84fb0ca618ac08d40998b76026414881cd212a16ec2fb865b0641027e2dd86530b76115c309841b013216ec8ff881c813316ec04f80ef0b520afc078827104d602643f685fa81e303bc2dd865326621e5404f80f104c2115a078c2bf0c2a18fc2dd826d063e026422085f881df027c2dd84fb085203bc3298615057e246c19083250a5e026407840ef813e10a404182e312360acc3c1409f81de476c84384ff094a4a9404f81f281e7080478b40f18b7609b41388bbd047e1daa077c023023503ae3f0800281cf0fd469f40918d4605ea046c033003e07ea03bc0e7245a00ec88b403fa43a274401f40759e3a3ff40b88e9480bb0fdc160405988060b02021c4eb086900fe43e8500807b24d4229402980c2309a013c0610b5500067e88027243a0f446d48ef70272419c4e880010252006c038840b20c20174832846101da41ac1ee8031005200bc01e905f1f523bdc07e816b030e41a429280911cde00fc8da905c807f01dc1948f6d1cca415c829828904be44443a78242807b10340278221043208ea000c03d1dee419402190691fa2149423183e701b600fc0b8809120be0004565808c8003000483280c7086e10ec27c9062800313ac01e80591fa2000403a905d0f82009e0138f5e812310fc565882280eb010c83490650002030c03a84110686415c07a86d30206049a03ac04320d20634832852508c61a9c379850e8087010c07c405981223f42021cfd101e239bc048807520be41940788e6f087e03d482b83e710461a1c37886e520da196c07a905700863f4482e835506862342021c04301f203c40bf404381f205a403a905f00023f4409d861f0c360f9c83280db0186330c07a80f120ae39bc021843f104603cc34186850d0e1aac36686f10dca41b432d905d068609e40da82ab09021ed402c904c80eb00047e8813b07ce419406d80ff1b5203d407890571cde01d4099906710c61034830805d08c202440778ef702f600fc079808b0cfa03ac381905d04f6196c83640ef9fa203fc6d480f11cde04cc8338091081a03d400083e702961f040778f5e8297415c7e8905d06aa482a09dc18b031241743e08f5e82673f44000861f0c36030c66181330f6a3d7a07fc06701f3000430f861b0186330c3da86d281e7000430f861b0c420314661824d04a227ac82940ef9fa2009e0968ef6800300046d4802720ce04ec77b400181e239bc7e88001012305c477b400181e239bc832800120be10fc01390671fa2149c07a905707ce036c41186870de203cc2484001800223e4830400181e239bc03a8fd101ea415c01390670002419406d809120be03bc21b843b20c60d9c716839309d63ea40b6818702a6052c07c80ff23da3d7a0a9c46100ba149c35291a10d361bc434786a70e420a840da40efa0ca3f44013906708aa1bb433f80f11cde0f847e840919fa203c47379065087e115437786df1085009e83280db01de418420b8e6f07b603d482b8fd1004e417c21f906b0bd6) (q (ReplayFast.packedGroup 6 0x4f43be840704e231c438d8d4718e509b63128629098d081e10380d88417164c136413d98ca154c637413980ce0c546418c7f049e3202098c0670445048664e85751929019e09886250c5204e409e82c104160484033847b1f820f94637413d80ce04c40909107003e2232090c121041604e409886270c22183c312858d00220afc1438c7119fa08641ca813c850f04c4105813905820fa414b8c74824304e4090420b82720f82033c13900ce0486109821118d9019e10581310c4e18943288121043a019c388801119e1019e105806702620b043138625050e00442b882bf184e168c4e14287874a0486090813900c231e2090c20b027204c43128651184e04841438392841718443078589041623b2090c1390262189c31286290241082e32881310272189c31286290426082c63d8c7918ca0184150877b02430ec40908c6e8543018409c81310d1631cc31386250e264b246378c690aa616bc6294139827204c4328868b05420ef43bd42a18c4e18a409883b106cd04e609882c10c4a18a409c8d0107de0a8209cc62902620b04312840507e2139c67f406782620b0431386110c1e18a4315824d00ce023410c8bf70416454c1eb813887cb0fe42738c7686cf04c416086250c5211342738cf907fa343a09cc13906ce4c2c638436787c60fc4637406787ca019c14bc21d19d9019e1f2806706ce04c4160829718ea0fce67e83f11a150f960338367049a04c416083950ad20a5e09882c10c4a18a43898296872b04c4328804b072a1a2c1dec71308a10e5610e8ceb043a04c416083e919e10d9e09882c10c4e18a43288c89072a32141d8877b08ae321c1b383eb076e013c62e439582620b041fa8c8a80cf021409882c10c4e18a43288067077a04f43bd83b107ca0f9c1ca8c6e87cf0ff41fa8c7487cb189c31481310ca2021403383bd027a1dec1d882c10c4a087467483f907ea139c684413d8582189c314865119fa0fd42018cf5027a31c21dec067010a04c416086270c4a18a43288d0b1a021dec1d88cfb07e60a862738d0e80cf04c416083bd0542019c1f890fc85430a841f0cc79074b087467842a1810a04c416086270c5219441f183e919ee31d409ec3b1021215ec027825882631894314862b054208741f083a71922317c098813d074a328427289d10a690f86150821d07c2318c0be921d0ffa31821f0c3e1192205f4097921d19490f86098813702fa487464643db86820c22150c2a119e21844307821300020f6c67585750b1a0a2a1edc6250c52102c1248cee854332ac3288c6d026e0a821e2c6270c4a09e21d2c6250c5218ac1d38c8c83fb06e40fe8eb0873f342c63c82c121fa46341fb8cfa872b100c67b439398ce31c42bb8c7a871718dc1cd863d069e157c32743898c662cb20b6c53d02d90e0e9b4899484c3008c51e80b504c2249c9428ae284c309841b9864a84c3008c51e91dd004628f41b9928304c10dde16f839486e718d405a8023148218d405a8ac30c6a02d419b89f510ee18e41c58c26802b1bc400a4337866e0dcc82a43378c6a0e241d283371856306431a8639184e172430b8c21073e0b04244859b0bd90cde1c183a507260e241bb8635185618d431c8c270b2614ec1698855135a3ecc19b890a874b0e2431a860f074a420c60143a586ee11141c9438987120e4e31a8ac287130ddc16986350c72309c1b9861717c22eec9768379070a30841c484af0ace074c968438b85a60e269548c2a870718d45f043778c6a0dda1b9c6350401045608a80a88693251c497898b205e225a19fcc2d135a1d0c610432582521392188c57700010136026800285ef008c19242ef88ee0ada16fd3430cc10ade011818f0869061e0c382ee8563067c1c4428b81fe306c334828a81ff0adc59d80ff182602d43868c2681ff27d414582b117720b0c8a280ff184a4d6c43482c085630ac4161428b856e2cec4d3802314760a2c55e42b7a30a0b0a145c28b182611145ed80b50f5e309a145c2d305d2307422281d318362f6c05a91372662309c5dc8c2503e2121c98082c084c329ec56982f715610896221826083e7059c0f6831108060fa49838d40833316fc4b24181a2be4bcc1724017802e0e2a03dc01700f504fe00b8d8280ff005c7df4015802e0052039c5170789009631a8073070607cc09f83dd230a0dec8b884c522f6087415b82cb1016060479590e107c20cfc3b4802500fe01f416f8728830304fc1ee8073230a07cc1bd880b0c6a008c1c1917122f60874165822509ba0534188828b074a06642dd881d0bee06042e383db0a760d244d0419987ba1544628925f120206040cc817a844b18d4039855103e604fc1ee917b043a0dcc1b6822486f73edc108839286d3085c8bd41f3804607cc1bd8073027e1e0c5d08a1883e70e0c1b4838303e6474c4a641f3827e01cc60e878303e62a621bdc3e500460dec52343e58a3e01ca1bdc0730a3e01cc1c1813f187626c40ed878306f649121f0c07307a20e0c01181a5067a43842e383db0a760d244a6895b070646144b486b90a6a26ba1a4c34913aa20fc5344349983a28f41a489e487b72c2c61d85b713610f4622e92ba874b06b40d58b42833b06740cf8f2a872718d43d04383824601ca125c7c912e2092a1bdc38117810dce09f83dd0ec50db638f928f0f06283c3ba435d8c6a) (ReplayFast.packedGroup 6 0x1c8954009804628d455b92851201001e31286290492002403386510bf2002400386270c22183c312800f0022343c67782150b1209e2008c007002e086c00840178012001c20588ed0c4e189413c8cf08023001c205840d07ba002400b80111a21005e0048007081623b41e24011800e340467d8cbd042a28cc665400f8c4a18a42738009000e189c308860f0c4a343c0088589042a33ba004c0070012086c00780070052019c32885ff081a102c0048027016a189c308860f0c4a18a4315845b04f2339465e8017026600ec96b825508a2012c6454017801e001c01480670ca217fc01386270c4a0024308840d0c1e102c22d8279042a332c6808cfb06b6011c05a8d0b197a18a431587e107ba09ac6c792d7002e10e46834029804e40dc68780290012019c31386110c1e189432885ff0072163413c4039842a001a014c027001e02d400384090052013403386510bfe189431484b10072300c65985eb1971013603386510bfe02d466c8cf70bd6442a01cc6270c4a18a4258855317f500a603386510bfe189c3128ce11976342467c85eb0aa63152013c625016a189c0138c9b0052074464940298ca20f32013c651079a001c0048215001e02d4308860f0c4a10242c68121184d003e16080b50012001c03386270c4a18a4328862b04361a8c40f82710fc203ac6498c9704aa085400783cd01960e5a007c65100ce09c43138625079a324c64b8c9b0006154c12a89c480131894314800909ca33bc31286290401002600386270c5233b400482c119e20fd41f48ce920f233aa004ccf100ce335467680090a42001c31386250bd614dc205840d19d633a40078001041e32d42a9806118a900362ba8028800f001c004c06721fd001e00380270012003401c85eb026e32ba01cc137195900360038009193e19442f583cc800f019c00382270c4a18ac51f8067004e43040068009000e013413b916706820ab41ab86cb23963ac403480391491013603390c1198e459c654806706820d4c02680690cf219ec36686f1110e1d9c666865b1991013601c8c94804f317c01380b52215009e004802718e9005e0dc805b0c4e1894314862b002e287405a90c2802f04640868016804f17ac63c400d800e019c11183dd0c4e18a4006802718de31d45fb836518e20fa463c4027801a31d41fa8c78801b00340138cf707ce342a013c00d07ba0fcc3138629000e019c3029124801b132400381308013019c66f8c6b2182001c66080090ce6015c0338c97025e329c8da8cd7050601ec4e88ce28013019c00480690072325a004c067001a336431386290ca20f741f583b119b61c4c3bd4007800e019c0048cdf050e009c127823919a1009e03380070012342c026820d0ca21ac40454009800e009c0048239078a00ee0338ce5197a093c6694009804e019c00490c1000e194403b8341047209ac0458ce5197a334c01d8275054e1b2c8e58069001a0f7487e811719f501de0038239004e019c00490c1000e1944135808b19ca32f4669807707ba43f41cf91e71a220394683407780ce001c328802704d6022c0048cbd21823ac433991cf00ed022e313862500c220ba03bc0670c1e339465e8cd300ee071c688830b0532201445a404d804e019c1144027837e001c30780a8801300241068c6c8013001c63c80610c4a189c0338c6b18ea17ac62a862b0ca23194358877c800f002463c8067000e009c004856d0ca2342c0478d110b06340487e808b19e20834026408f8c22183c2e381250b0d001e0138009011e001c2c18d0b1a2204960928cbd041a33c2092c5e904f6189c314807707ba0fdc67d83b10e2610dc3fa8c8a80ef00ec312862b0bd228fc13d86271796076c05a8c54800f019c04790c1040a009c004856d0c4e18ac6858d0111da43f404584610b8e2ed40038cbd00762b6433986750db619c46a38d070e360e34669804900ee46540f0408f801231e2045d0fd05b101361388cbd0e3600ec56c8d072422480a013c00900ce3392004c02700ce00241068cd4804f0134033800918d6337c201856d19661e4c33c86f9004d0136033800918d6337c20182c101d215b431286290ca21794673858319b6104c20a8461098a0134106800719661e4c01d86730cea3dc436d867f0ce23374385871b06c2320c138838d027207840ef808f0116167c7ef8124809b019c66a80098ada04f400485e70bd634342c18cfd07e20b04209806721820a1c01d8eb11ee219d4682867f08ee1c6c644887f086e4c9a004c13d0ada09b41ee804d04f605dc106802700ce43042b686ff0dfa1b6c33d80691d6200241438cbf0e16160c65b4177809a09ec2b6813d04da0f7467682a119e61bfc37e85830db619ec675878f00121c2a026c56d027a09b41ee82050c5628fc03390c10c4e05dc143829704520a8438086fd0d9619ec154878f0f1a093401c804c85430f742b68026852f0f7403390c10c4a009c38086cb07b60ab2143ccb9041a33b20bbc03b15b22f2c33c81db02ed09b6313862905820f9c1f8840319fa33dc892858307621c4c02a8d0d086e32241368cb8827b189c3148c750bd604f416083e707d231bc63883b10e2644942c1843718ba015463d8c6504db09ec3fa413d98ea17ac2b6826d016a31dc1ee8c750bd6019c31386250ca218ac2d58c550dfe1b6c636820d18ca))))) (q (q (q (ReplayFast.packedGroup 6 0x414412a8ea680eb3a748548255208d017e02f9007202a0f8c7ff405f80be400c1f48ffa80bf0fd41ef900880734af427080390d464af4270800709ba14d48af91ed10c6019a01cc039000e4af427084dd22be01840bd4039a57a14d427084dd000e457c8f688630a2e1464284805513ea00e4062915f02c221441b783b12662008c97982c1001218d403387ad1e7a086c10a888f048a01d43cb805f069226ac242829480eb08dc02484b70b3609ca033c1f3058100e695e84e109ba001c1b785350a2e146406c8007257a138426e915f076227d431a80230c62009c2ae81810249001e95e853509c2137402a89f50c6a001c062825f007201d44318dd71246019c22b85bf0c62022c8ba82990275022e08486350046196c04783b7003a0b9409286890051019e03380758072001c95e84e10a6a145c4fa80c5058218d4318816300ea1a2c21a801f00e2053203ac2c1007a0c9c00f872c8073001c95e84e10a6a145c1608039103e053417f833b025d00e60528026800f4af426e84e10e1214d428b851901b2025c79e92bd0046137409e84e10e1214d428c851701b20b0426280550c6a192c1b6858b01821a8c10e821b042a01ac003837910c615ec04582450846054c2f087331356000c16880390972079201cc0391e7201d42bb8f26800f3cf4011863513ea015495e84e109ba14d428b813d06da162c384851901b2030410a821b043a1a8c160803d0d1610d40038e910b2200cc3d982af0b1a091432d809500920dd448488a30b922282060c2c1027e030495f82730b4207b209fc86303e504f695e853509c20b044fa85bf027a218c2c581f30d46109a09ec5bf257a14d427082c100aa2b3495591d705fe053209dc6050446065c09040db8e6607e41a440759dea3bec40b8f0a80e740fc12a8e9280c327d40ce818302c1017e4519133112d015695e805f00aa086c79e405580be138402a880b0cae18d4075861f07a600b479e820d042e075c01381eb141e03dc06c405580be018402f89f50c6a137409984e1058201cc0a683b100aa04242e1825880e707bc02fc05f057a4af402f8075019a145c039407589c20b0426e8075003200b404d83d301b60ecc0a640db8b8649fa03ac25f00e9025609d82c080e70a6c01385c30cd201cc03aca0f01b101ce870847b00e6087479e407389c213741c8405f8c6a0254134805f0a6a1464039405f812a27d49ad92bd02ca14d40da8883257a13744fa809526b6059429a81b514be142409184c5018a09a40048635103e0bb40df92df1e7a08542c581f517b22cb403a805f11f644cc4734075818a06fc160820704de07740cd80750ada034203ac2c101b6031c18e813d01d614e41be8351032a09bc03a81e708be0d0c2ac813f1fa5081e16080c7052a0c740cd80eb06a209bc18990a283eb002424a89f700121254160837f0965079e85283e9214106d603584dd036a1a442e08546836b170c2134165a57a13749ad80c7012a09a40da81e702ca0ccc1d841e78c6a04bc075831704461b0c8ba4165a6b6039e0a682c0812b087c95e84e109ba1a8c160800f036a0ec40b280e7141e053404a880b004e195c10381ea82cb27d431a835d02c9039e95e84e1001e137435180e7036b27d431a8a2f02cb045411140e780460b0435183b1029a1a2c013822304c60c0c0da80c182ca03040738d4482cb05946a441b5a57e09cc0da91df0b42211a097c635004604ba0f2cbd9165a16843f3418b8952016a078c5c10a8a062c95580f107163e9c3aa41d183ca2cfc0f38a7303a22ce40118c1d13e5079e091896683cb008c4f981d11672079416085a103ce0bec4b341e783ca0b040f38b370912074459c85a1004627cc0ef8b270be61a5c14e81d315520a4446841e78a86008c4f9863513ea4af475e8009098a0e220f2c02313e6077c59381d11672150c0f2873705161d0c007896683cb2cdc0ef8b2700ae2cb401181b113e5077e0e88b3903be0b042d0838125662cf20efc1d11672008c4f98543257a137c596838503c907460ef8b270a864cc459f8635257a13140f38b2d1d7a2cdc0e88bef065d07462a19331167e0fb40e841e794e6008c22289f283bf008c4f98a73107620420e8c02313e6259c0e882c109aa077c57482d51dfe2cf4284881524b9077e290805083a3259c4f981f11672307453941c993ea0022003c007056d071600382ee8387001c17b4115800e04520c7c007031d06fe003824a82ef001c110416b800e24b20afc0070da904f6003816a8273001c16b4133800e0712098c007061d04be00381f4815b001c0564125800e0daa032c00700c9048600381e680c7001c0314037800e00da086c00702bd03ae003857e81cb001c84140af800e02ba065c0070501023e0038c348117001c7f2407b800e182a03bc0070bdd01a600381c880cf001c2244061800e438a02dc0070c45015e3b0879f016a015c192842080af0e748e2404d816a30aa023c33f148100ee5208113121500e61ff8f628053007400f854e804f001c3294025800e070c0f34009801246141aa4009966a008c0048a34802f166c16040098012005c1aa8a5b134100261aa92bd098a002426e883517a900261aa92bd098a18d4004838f15890026605824d001201441aa92bd098a18d46e9838f1605005e1aa8025180d004624282c0801f) (ReplayFast.packedGroup 6 0x12dc4498903025a2ca40e8403f8e6600fa038c237009212dc2cb92be803f0aec0de82f90485006e059863522f6002c05986350c92202c160802d01de006c79589b5229a068c00f81f703e5007e04580b3001618d4324802d01de006c4da819d10160b04091814d00be087410d86a3012201ca00dc0b30c6a1924998800b0046006c953801f02d60cc462880290149007e52e80b2803702cc04590a7001618d4324880b058200b407780e5043a026c10d86a300e2007400d801f0292078c459809100a901ce039824281cb02cc00586350c92202c998811e81174614059404ba2d6016a01fc237011500b605986350c96048c01680e51152002c05993310c6a048c072803f1e7a192401681111f461d6c3ba804b04460c1405481cb0e62104a025c023011a086c38e8101082500b6059803f0c6a1924072813f2662008c0258019005a01f4002872507723cb440c8003087a3c8a025c111016600fc07281230c6a1d6c14f804b0bfa1da400588988097044405986350eb617d40259174822302cc072813f033a1474281410d868a225201fc0b30c6a45c4059863502461d6c088803f22ea144c2fe804b857248e201fc00b016618d40a2849f00d2039409f82c50cb604442ed875b24ea4cc4282810d0d2605a406c803f0246009440580ef00461dd4025406980d202a2025c2c10446012c035816b00e60df41a8805f05ba252c17e81c10b2e25bc0d989ba8383416c73989d72049051607784e2822302cc0778110827f18d4011818f038104460a284e28167008c1068123024a4cc43dc81db01660ba205bc37912a102ce16a82d3027d002e005851e810340a473482512069008608492830279002e05985d3016e044431c8649266215b401185e3010201f4041800500423e8c3928ef51e5a3ce4782800304a606ec0054111853a462419480b322020d1411340b3859202dc55c8a170222174c8c492bb07a203bc13580b30c3e15343ba8479148a48e4209841500a20bcc094888484d74aec1e88272816f0f4495d826b016e09ce28d8774816f09ac1e8877515724aec53a88370b7a462450b82c1053a0ca431c80ef004611e405b82c906f6002402682910f7210741078a2b090608841068125004a076c825426b8ba617dc00280230b7a16e41bd804d0f7209ac93e40ef81ca001c0f289f50012001c026841d01de09cc1b982970cba14242774297800e27d4004804d083a4cc439187b881df27d4004800726621ee407785c712c60132077c00726621ee44fa8009004617dc2de804d0a7a03bc3ae85092266124c10687b7024903be00380ef26621ee416082970c722e841614297800e4cc43dc82c1070210dc4fa830d0012013420e829705321fbc85c4299800e4cc43dc82c10702197c21b89f5061a1c7c004804d083a0a5c86590b906623f0485d87c70d9e0c441614297800e0c22077c5f70b7a03bc38f865f091e0b342fe40ef8bee16f4998861b07860a5c16080ef0eb90a5e003863905862e843dc429589060b02148c34503ad06be0d7834703ad06c60fa81e7036206fa0abc15700110a2e3ac8008816b02d45f94047816a011a01dc0b50075027e05a809e835f02d40d74287816a0aca094c0b502510a0e05a874a848f02d41234281816a0f0213dc0b50f7909e605a877c846b02d411a4273816a21da138c0b5126109be05a87ca840702d4101426d816a1ce2135c0b51ce9098e05a87f684b302d43cc424b816a1efa124c0b50b5908e605a885e845302d442c4227816a1fe2110c0b517c1087e05a8c2c842f02d4561420f816a3062106c0b51481081e05a8b4c83f302d45ab41f5816a2eca0f7c0b5154907ae05a899083cf02d451141e5816a2eea0ebc0b51655073e05a8bd2837f02d45e441b5816a20a20cdc0b511e5065e05a8916832b02d44944189816a22920c0c0b513fd05ee05a89e082e702d453f4165816a272a0b1c0b51381054e05a876c829702d456b413f816a29aa09ec0b512ad049605a89ac821302d44a040ff816a242a071c0b51195036e05a809d0295030624f8008804f171401340a585ca016a03ad1c50011018627f800880ab01cc121805e807306ac0898172806300bc0e74007a57a13841608039000e05340038039257a14d428b851909c20b0481081ed02ce038c20183f51b09001e29a85170a324af4270809b000e097c3d6400780ea4af42708f3d0436026c3518039000e14d416084dd00aa18d401182ff0d163cfc5d8864b042a1f1c019803106e201840eb817b048a054c06d408b83f2263203ad2bd09c23cf410d86a30072001c16084dd00aa01cc03a808b0732029485a90511d4e03043578215037241f2060c007087a0bb488740a5800e4af402a84e1058200e44c683e305da233a045c075257a138416080390d463cf410d807309ba015401190f50116025c49989ab134a264c08c859b17624a0c4a94097a6622692045c5a10b2e26ac2fe85d301fd01d695e84dd00aa138416080390d463cf410d807300be001c03a81e7011626341f48e9308760bb4874408b9e7a086c35182c11d32410c87780ed1e7a08542c5907106fa06241c3407587ea0e641ef8e9f209242ac21f86af0372085483a407380ea01cc1fa83df1d3e412412a90aa80e7079c03983e91d320954821407580ea022c1f190a32082095474b408ba16a)) (q (ReplayFast.packedGroup 6 0x19631b839b075e001424c803525aa151431b806480071ba407a8002805b00b403d407f857601541a640798f3a03d40a74021821208d40104073818212fa038c3df058101be1f482c080db0fac160406b87ea0b02031c3e30581017e24482c080ab168416040098a020022025c503001101160ad8008807f147400440338a360022016c15d001100ae0ac800880530004068401f800202e200ec0010209006e80782c28033065c0c48bc50b920b0c31c818905460732009c5c125721ee4161820b0b9205b2006c287016a28da005d28303dd000e04080031cf6093c7444003863609fa000c0130246000c01180010c6a03bc19b9331003618640068129109a002c3c286550c01003600180010c6a03bc274400b804606342124003800203bc97d8336800303bc028800b00460034310861f00d2000c2ff801d0596006410e821922f624ec00d806d003e000447e84bd01e500060288000803f000420582fe8033000c2ff82cb004600648bd898503460894998801a8033000c00e830901de0034171887b000617fc16585f705c202c400c865b003e01143b4401f8192021c4da401980da00140f64003801a0b84058800b0c4201a417180ef00a2008c2dc85bb00c601140149171024e007c0b78019053a17d41b491750cba064c00190270ee9000e9bf851b08f20024033811f06f245d419484c500460f7426f8261000600ac0de8eb5083a199c971402b81ba11f40158fdd200a16bc805402b805612dc2ba8880805734cc1428eea8007090c399810d00063b4c767825d1a65006600c80bf0bf9007e077802922f601448b885bb001a0b84058802323ae087410d801f0106001404d8049081a137c01f401f805245ec74585d904360874077805123ae003417080b1008a0b8c09380630b7616e4005862100d21da4035806f006a0b041ac801f0056017c993802d0066396472e83e91cc500ce2f180331fb63f3480a8fe903fe4042019c98d0066401c21d900480670fa404b8f4f1f963f647718fe10b2e03ea016c049005a0fa47e58e5d04a63f82016ce5906363f8a015c2c1004620cc08b807900e200fa014c00d05c202c402280630b72002c3108069048203bc0288023003600a42fe87690096002c0954029809a16ec077800b0586018c16585f50eea01b432f851b08ea11e4194800900523ad200ec5ff066a143499b82cd22960ac2006c00d0162002c054824101de01440119331127e2674283831f005a1d6c3ba80d90bfa196c08d84ff094e04c40358605023d003600685b902e90036019802b003a03bc028800b001a17fc2fe85bb0bb202ac03980f700de0b0419883d525be012c8bd821b00a9012e16187b900de0b0496f804a80e701b448d8768801b03bc028800b05960b24098807f00e6084c10e917b00030a0c0708001001a3fba039c02f023e01cc184870e80ff007407780510146008c0198099254901ce019801d034e0cc2036c65d0cc20cf43b4404b8b2e0382022c33d01a61ecc0cf87de805b058435d8107009500a620e81ae80371ee40a98259183a092a00cc0190056008c111933103f5005626084e28027048c00d80b30c6a03bc8b8801309c6102c0364013816618d48b8802300164cc4016801b00e622f408a80ef0116178c11184e30342097c1ee83cf0bb207142fa80a1030a06740468101067200a47a88885086e011407280e9002a004c0768d7b037235e2009c01300fe123437686e7017a08bc6a88d7d025a34da022c0ef01664cc4016808b0036008c005863500e645c427181150446097c1e785f5011a040419c8029110a0de40d08044811b02cc31a802302be023c2094029816603bc045802d0c6a006c005811500464cc4039822304be0f3c2ec80a1033a06148b884e30bea07141ee81a1117a178c080833909520de4014805b05ca00740db83b9086e0054022c09102ce10dc059808b0c6a45c40d08f5101de00b400d800b022a008c99880730446097c1e785d9014206740c284e3038a0f7445e85e3008a1184046848d06c61bbc37686df0dce0f1c2a080bc808b10dc1ee85e3008a41d480f90730f26117c8fc4045886e0f742f180450176117c0529044808b01fc246827d0dde424c81491cb0f2500567a88014805302cc045863522e2068400581011ea2006c07784e3005a0454011933100e6088c12f83cf0bea0ce42ec80a1033a06140e283dd117a178c014854f077206dc21b80a7002b039407480151b0e36fc6d780ed04fa01fa00ac0151bf637046c48db10aea03b409a401586be04446bd8d691b2634d407680fd008a00542464111822215d40f641119a8e1b8c36f91970dde1e1c90f40e99b8636cc6fb8d771a8a36746ff8df106be03f4022843081cb03946fb84671be10396230845f1bdd029e2f180ef01664cc4016808b0036008c005863500e645c427181150446097c1e785f502020ce401483b9086e14e41bc81c507ba068445e8091011a02ec0b3846108be411483980a59ef211b40fe82fd0556436a048c0e902cd02360468091091a1bbc38081ed0ab20922048d051205a408c823827d0b390236758867b0de212340b340738266023416d82e50a9e062a036c023016618d48bd808b01de00b417a91710342006c27188bd0016045410e806d043610343c18757014e070c0508183033a00fc11b80490b02) (ReplayFast.packedGroup 6 0x4c180403b843a006201cc80b001500de000801d0042002c0038029946e4cb451f800b000e28dc02f910c8043277c005401d8026074200dc1dd029e018c3f98e7880333cf4005401785e228da001c0030015004e8c2800a801b1444051904f1d1d002e006801307da008c00c81d1001600a4045801b002e008200dd3310025005e0148017011600740ca40178026003400b803703a61b6416185490099005e00680570026005c00d40378546004c006825b010a0662014c00b00f22084009800d0ef2472200ec1ab261a00e451f40138026008c005808b042e083401d92828033003401180190002002c02b800f009a403c3dc8013013a01742868573006e0efc05b40138002002c006800f0046015c3dc801d04e20154009401d8f72008c005800f003a0234092401d8f7249f40264019800201741618023001a002c02b800f09d21e8c0234013947e09e48e4400d80f2003402e802300260e9c005800f01fe0744301812480270884005800f01b61f74410400d844204641008e848017008c0058221041a111410b400b801603fc011820d250a085a005c00d03ca008c1068001043e121c00c834102d21a6400586690f72013429e821723a60a2428480130b8e0f242f885b30aa609d483784468017002c011820d024a0e0c0264019805200340f28019014e121c0e8910d098a130c1bc801c805300340f28019014e0304014841900c2142477f84c500e500a600c800d03ca029c382837900e9006600c800d0a42008c0d8401d949a013200cc2210016003403c91c903a600640538487009a293420e8379070a488405087b88033029c0ef800b00f20b540118019074e0baa00cc00d014e148400c850904023bfa00cc00d014e121c00c81410096106462040198016003403c8373014e0eec551400d8002087c006801d009a002c10786690f7200a40e4841d004646542e385c900320b0c19492b90a1213cc1068143028e03fa014c1d70016008c0f3802903de0cac0a340298046079c005823303350076026800b0046003400e8a37037e081c0b182a3045a095c1c18196803b049400e81c9009a002c11690af10260ca400c912d0b6a06d40eb841f065a432498681d91e8d0076011818100160c2c13d911b02f500662e385c900c9003602e820e8017008c014882100b60724052800b2452003451b8163032e00e4103400d80b60724410800b2452008c01480a5000201e40068165032a02640fc8203030d00360268821001648a4014812503a2208402d81c9014a00342438029160a0062006c05b0392208405280290002073c0f581bf0102066a005c0291042016c00580c103920c2496f8335032214341638045003a0ad4019806080170dcc026805b104200a4000800b25be0cd40c8850d26260b1c16f804507421f8a005c0230052208402d81c9014a003403c800b00d602440b9406b9042016c0e480a5004601e4014800125060a04123826d090e027c00c405b80d603fc026805b01520b0a02dc0970a12208402680890c7215140f2841d226613cc24982630472050402d82310c7a0e6c9724097812e2082054c0a70b92037c0f240a78002087a04cc00103f209bc1a54081960a075a035c07900d600a4942813d007205ca035c02300ba01ac51b9285029501ae0148023041a06b4089928300d605e2032c86f058500a6410802900460202014c02900c90036011800c8017026400540a580520142051c2df1d1d0026015800881432ec4161409f85ce4a0c582826c813307d408e819a812f00a429a80508123038c0a5809f00d64832044c2170f72022460e8078811b076c106408b8052036a044c0290249021e11e86e08053003c0be80290a1201340a0802b03ca1074279408380fa1aa2014c535009a00043348029010600ac0be40838f72087c0f2820f04420e149b5402981060cd419486690f720134011820d00020934185828b0052074410f8229042e07941078345054a474c20e8347232a06ec0d485cb0939020e0078083009a19a4043808900560c8430d865e81131ee4115802980523fda043c6690f72013429e8083045610ca041c6690f72013429e8323063e00ac30d80831f5a197c2e3927903c9020e18f861b064605448a5837680d704f404481ee80bb01ac011805d0103085c941820c80f3008c106406b82064c5c183805d1e3201ac78781171e2201bc78a406b80d63c5202ec0790046017400383a680f314d40be800700ba14240a081c904c613c202ec0010ad6017403c81830d4605f490e898480bb14d44e8805c80b30164803901501ea362a02cc05900da01bc6c840599b0e0164804405d8ad6020426086190c4204e40418167010e08ec02e80711b0d021e09b812d1ab201c46ad40838ad6020426086210c3204e430e853f0046086c35181830406159c04187b9025a01547bb8f8500e23df2041c5670f72015480a900300e24022040c56b01021a8c0c18078810315ac7dc816703da016403780f880f314fc032c023007500de29e85592566015413c4029883a0792002cf2b0fe200a40698e8e800700dc95385450c6e0ea41cd83af074628bc428805b145e18dc44780050c7a13f41028035020e4c5c7db834f042a084400183d30f120822001c0790006226a01bd2a70a8a18dc02d806507360ebc002863d0c6e0e8c44792d5006d))) (q (q (ReplayFast.packedGroup 5 0x39647e38fe3116e010412a85eb01263f5431682770372071c3fa86d71eba3f7421b90050196402a019c01b00420234351802907b240548048fe91f9a398c038900303ee024c0628fdb0002043c2f0901a80573f6413b81b9009a173a014c02100360044063828c803f008440f801b802200840f48021003601ac41c8066803700840ea4009802200140048051005605fc043803f0066020a009c28d0023186403980610122022430e8001107200a400886a3011a024c2b3858d006a060c00f8a2d0116006c04a803d00260a4a01ac621000a02cc19e8320803f187430c80290126163404880c11d1e007a014c61900e601843108039010a03aa008c61900e6018404480e6800b0074002800107da20ec04e800700c600545818029006a253c56a82a3002248fc1948f350cbd00d64d18dd3182900a60038bb6802b02ec00e400d80c60e3a002c021003a008c00380010052017c010802300c6023c052804f076a00142b68001000e20e402586a3011a026c44681f70146024c26284bb018602a424c8015015a003401a810b04d2055c0a0809f0016016c02a823708fa1604490811305fa22e202ac9a500aa257202dc00104d2001c03180a7134a01544df838f00b5029e16a823708fa1604490926302260bf446340a580c620e401080050146019a02fc0050042017c08f80a3810a02e204fc269009202ac034ce631fb63fa440b8fcc80bf018c00280930042033c26040158c3e458c8a940058042001400a809f0072008c031808f076a013c03340158002018c00a800f01120eac02f812100d2088c05b80a5014d01d603f805880bf000403181f7018a030c05340158072039c3518074800b012c003800501820052002c06300be001c00681a5000901d6011806308a6063c045804300e9015e02b8536813301240554019816a006204bc0990031024e10a801880d701ac00c408d84360062042c5dd08f20212040c0070146020203fc01d011a099a02fc09701aa007a009c093052a017c478400d80260032005c01300fd0016002800a81771c3400540b9825e002a05bc25f001502d6078800a8167067400540b182e2002a055c013048502a600990a6803f007c00540a7802622d2052c013059d028600982ba813f162c005409d83e2002a04cc7550015025e009851081233af4005408d80262fba045d37f00150226953800a810b438400540819e56002a03ccf67001501ce8b8800a80d7191c00540658c6e002a031c6350015018626f800a80bb004c596405b802625ca02bc4dd0015013602082550d66473433886cb03c201548d14007800e002a025d2bd0015011e1088018808b) (ReplayFast.packedGroup 4 0xb4021823f012615b436f91cd21320f2a00fc0050022000c5fc801b00ca01e425084c100f600bc0058001201e003c0bb86a3007607dc06282450042024c2b680688017006400880030982006c032900f001e05dc0008009012201e402c80a1003e002c05581db20a241240368da0804b006400880030982006c032900f000a003c0bb8bf900f200242508001019a035c063804500f607dc6eb802f00b2091401040198022000c260801b00ca403c002800f17f201cc03c84a100023f0406680c7008a18f40fb80af0275000e00d80790022130400180851f81000e00884c10002002400d806500f20244002800300fa1a8c5d6805300320164018800b024e07b2001c0110982002400d806500f20244001866918a21fbc0148074800700940018027003601e41c680b0804b0044260801b00ca00942b080968007004426080270012006c0328079012202c400180470092024c0558058804f0004013402980360194008804f00ee006c04984228043002400d8065012201e40058098803f008c01b4009803601940488009000a05f40aa8151003e0c64040401f803601947d180110982099403b401b80ae006c01d801f00fe006c010808d0d4600a41ec8033006a3f2c7f390071cba024c01540358036008404686a300520f64002830b00de)) (q (ReplayFast.packedGroup 3 0x1d2001c0010186006c03c80128003006c03c800b0136006c03280790022000c260800b03ee0314351803b0032403c002800f02ee2fe4250800100f600bc1228021003e009c0128fc700de3f2a013c01f0002006c001900f002213040328005001e05dc03c800b0d4600ec2508bf900f600bc0fb80c5048a008400c8fe700de3f8a012c0010036000c807801109820194002800f02ee01e400586a3007612845fc807b005e07dc0628245004210dc18580250d021afc43f81c71c9d009600c80010036000c807801109820194002800f02ee01e400586a3007612845fc807b005e18f40fb80c5048a008401291b30216) (q (ReplayFast.packedGroup 1 0x3a1402e40078002001c00683ad17ad001600e8023000e02ec51b40038002001c0118015002d000600d80790002035414780030012006c032809100f2) (ReplayFast.packedGroup 0 0x4b098a000c00280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30273 : (runProg 6 (evenMask 217) (s30273,get4 s30273 0) p30273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h80 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4480 u43 43) u107 107),(R Z7464 u80 80),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),Z5352,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,(R Z5784 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2939 57),(R Z6879 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,Z7636,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5443 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5021 u43 43) u107 107),Z7822,(R u65 Z424 65)⟩,⟨(R u84 Z1431 84),Z5549,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6646 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3795,(R Z7112 u74 74),Z3795,Z3795⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5252,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1724,(R (R Z5677 u43 43) u107 107),Z1724,Z1724⟩,⟨Z2657,(R (R Z6783 u28 28) u80 80),Z2657,Z2657⟩,⟨(R (R Z4278 u43 43) u107 107),Z7280,(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4532,Z7495,(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5369 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1888,(R (R Z5805 u43 43) u107 107),Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R (R Z6899 u74 74) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,Z4932,Z7705,Z293⟩,⟨Z1191,(R (R Z5460 u91 91) u117 117),Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R Z6154 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,(R Z7022 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z499 12),(R Z5047 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5594 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨Z4080,(R Z7148 u74 74),Z4080,Z4080⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5277 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,Z5699,Z1751,Z1751⟩,⟨Z2678,(R Z6804 u116 116),Z2678,Z2678⟩,⟨(R Z4321 u91 91),Z7308,(R Z4321 u91 91),(R Z4321 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4592 u43 43) u107 107),(R Z7541 u104 104),(R u1 Z41 1)⟩,⟨Z1060,(R (R Z5388 u43 43) u107 107),Z1060,Z1060⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5835,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6926,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4957 u43 43) u91 91) u107 107),(R (R Z7752 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1222,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1222,Z1222⟩,⟨(R (R Z2187 u74 74) u110 110),Z6406,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3522,(R Z7059 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨Z1606,(R (R Z5623 u43 43) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z6741 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4204,(R Z7189 u80 80),Z4204,Z4204⟩⟩,⟨⟨(R u65 Z843 65),Z5296,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5727,Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z6823,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4372,(R Z7386 u116 116),Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4624,(R Z7590 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5412 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5962,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6943 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4996,(R Z7782 u104 104),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5503 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6518,Z2285,Z2285⟩,⟨Z3647,(R (R Z7076 u74 74) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z647,Z5235,Z647,Z647⟩,⟨(R u1 Z1674 1),Z5658,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2605,Z6760,Z2605,Z2605⟩,⟨Z4236,Z7221,Z4236,Z4236⟩⟩,⟨⟨(R Z887 u20 20),(R Z5325 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,(R (R Z5759 u43 43) u107 107),Z1820,Z1820⟩,⟨(R Z2874 u117 117),Z6849,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4428,(R (R Z7429 u80 80) u104 104),Z4428,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4489,(R (R Z7472 u80 80) u116 116),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),Z5356,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1848,(R (R Z5791 u43 43) u107 107),Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z6887 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4712 u117 117),(R (R Z7647 u28 28) u104 104),Z267⟩,⟨(R u71 Z1158 71),(R Z5447 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R Z6082 u104 104),Z2047,Z2047⟩,⟨Z3382,Z6985,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5026 u43 43) u107 107),(R Z7832 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5557 u43 43) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2401,(R Z6674 u104 104),Z2401,Z2401⟩,⟨Z3825,(R Z7122 u74 74),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z710 7),Z5256,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5683 u117 117),Z1732,Z1732⟩,⟨(R Z2661 u116 116),(R Z6787 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4286,(R Z7293 u80 80),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4545,Z7505,(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5375,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6905,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z297,Z4940,(R Z7713 u104 104),Z297⟩,⟨(R Z1205 u20 20),(R Z5465 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u107 107),(R Z6298 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3470,(R Z7037 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5054,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6726 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4092,(R (R Z7158 u74 74) u104 104),Z4092,Z4092⟩⟩,⟨⟨Z768,(R (R (R Z5281 u43 43) u107 107) u117 117),Z768,Z768⟩,⟨Z1755,Z5705,Z1755,Z1755⟩,⟨(R Z2689 u20 20),(R Z6808 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4328 u91 91),(R Z7322 u28 28),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4602 u43 43) u107 107),(R Z7550 u116 116),(R u1 Z45 1)⟩,⟨(R Z1074 u117 117),(R Z5393 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1956,(R Z5848 u117 117),Z1956,Z1956⟩,⟨(R (R Z3118 u116 116) u128 128),Z6931,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4963 u91 91),(R (R Z7757 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u84 Z1226 84),(R (R Z5484 u91 91) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6438,Z2254,Z2254⟩,⟨Z3546,(R (R Z7063 u74 74) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z5212 u91 91),Z620,Z620⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5633,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R (R Z6746 u74 74) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4211,(R Z7194 u80 80),Z4211,Z4211⟩⟩,⟨⟨(R u65 Z851 65),(R Z5308 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),Z5736,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2826,Z6832,Z2826,Z2826⟩,⟨Z4384,(R Z7405 u80 80),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4641,(R Z7594 u28 28),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R Z5423 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z6952,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),Z5005,Z7797,(R u7 Z341 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5512 u43 43) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6538 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3670,(R (R (R Z7080 u74 74) u80 80) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z652,Z5239,Z652,Z652⟩,⟨(R u65 Z1694 65),Z5664,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6766,Z2611,Z2611⟩,⟨Z4244,Z7242,Z4244,Z4244⟩⟩,⟨⟨Z899,(R Z5336 u117 117),Z899,Z899⟩,⟨Z1824,Z5765,Z1824,Z1824⟩,⟨Z2888,(R Z6858 u104 104),Z2888,Z2888⟩,⟨(R (R Z4436 u43 43) u107 107),(R (R Z7442 u80 80) u116 116),(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4505,(R (R Z7477 u80 80) u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),Z5360,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1866 u104 104),(R (R Z5796 u43 43) u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2951 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z271,Z4921,Z7667,Z271⟩,⟨(R u71 Z1167 71),(R Z5451 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,(R (R Z6110 u74 74) u80 80),Z2056,Z2056⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩,⟨⟨Z450,Z5036,(R Z7842 u116 116),Z450⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5574,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6710 u116 116),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3966,(R (R Z7130 u28 28) u74 74),Z3966,Z3966⟩⟩,⟨⟨(R u7 Z719 7),Z5266,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R Z5689 u117 117),Z1739,Z1739⟩,⟨Z2665,(R (R Z6791 u80 80) u116 116),Z2665,Z2665⟩,⟨(R Z4298 u117 117),(R (R Z7297 u28 28) u80 80),(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4561,(R Z7510 u116 116),(R u65 Z32 65)⟩,⟨Z1038,Z5379,Z1038,Z1038⟩,⟨(R Z1921 u117 117),Z5821,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4947,(R Z7721 u116 116),(R u7 Z308 7)⟩,⟨Z1210,(R (R Z5469 u91 91) u117 117),Z1210,Z1210⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨Z3498,(R Z7047 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z551 12),Z5198,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1577 u63 63),Z5611,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6732 u74 74),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R Z4108 u117 117),(R (R Z7163 u74 74) u104 104),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u12 Z775 12),Z5287,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1759,Z5711,Z1759,Z1759⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6812,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),Z7336,(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R Z7559 u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z1079,(R Z5399 u117 117),Z1079,Z1079⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5857 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),(R Z6935 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4982 u43 43) u107 107),(R Z7763 u28 28),(R u71 Z329 71)⟩,⟨Z1235,(R Z5489 u91 91),Z1235,Z1235⟩,⟨(R u12 Z2258 12),(R Z6474 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3610,(R (R Z7068 u74 74) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z628,(R Z5216 u91 91),Z628,Z628⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5641,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2560,Z6752,Z2560,Z2560⟩,⟨(R (R Z4219 u43 43) u107 107),(R Z7198 u80 80),(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩,⟨⟨Z859,(R Z5317 u91 91),Z859,Z859⟩,⟨Z1797,(R Z5748 u117 117),Z1797,Z1797⟩,⟨(R Z2850 u63 63),Z6838,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4400,(R (R Z7413 u28 28) u80 80),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4654,(R Z7610 u116 116),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),(R Z5433 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z6002,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,Z6965,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z361 71),Z5009,(R Z7806 u116 116),(R u71 Z361 71)⟩,⟨Z1316,(R (R Z5523 u43 43) u107 107),Z1316,Z1316⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6562 u28 28) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3696,(R Z7089 u74 74),Z3696,Z3696⟩⟩,⟨⟨Z663,(R Z5243 u117 117),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5668 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6770,Z2619,Z2619⟩,⟨(R Z4256 u91 91),Z7259,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R u84 Z904 84),Z5342,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,Z5771,Z1828,Z1828⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6864 u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨Z4450,(R (R Z7447 u28 28) u80 80),Z4450,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4520 u43 43) u107 107),(R (R Z7484 u80 80) u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),Z5365,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R (R Z5800 u43 43) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6895 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,Z4927,(R Z7676 u116 116),Z289⟩,⟨(R u71 Z1174 71),(R Z5456 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R (R Z6130 u28 28) u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3428,(R Z7014 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z456 12),Z5042,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1485,(R (R Z5589 u43 43) u107 107),Z1485,Z1485⟩,⟨(R u127 Z2437 127),(R Z6716 u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨(R Z4064 u91 91),(R (R (R Z7135 u28 28) u74 74) u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u7 Z725 7),Z5271,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z5694 u117 117),Z1744,Z1744⟩,⟨Z2671,Z6797,Z2671,Z2671⟩,⟨Z4308,(R Z7301 u80 80),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4568,(R Z7520 u116 116),(R u1 Z37 1)⟩,⟨Z1047,(R (R Z5384 u43 43) u107 107),Z1047,Z1047⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6922 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4952 u91 91),(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨Z1217,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6382 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3505,(R (R Z7053 u74 74) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z559 12),Z5202,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u127 Z1589 127),(R (R Z5619 u43 43) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,(R Z6737 u74 74),Z2507,Z2507⟩,⟨Z4192,(R (R Z7172 u74 74) u116 116),Z4192,Z4192⟩⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5720 u43 43) u107 107),Z1763,Z1763⟩,⟨(R u126 Z2809 126),Z6818,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4356 u91 91) u117 117),Z7347,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4613 u43 43) u107 107),Z7582,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5404 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),Z5866,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3256 127),(R Z6939 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4989,(R Z7774 u116 116),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R Z5494 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z6502,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3635,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z635,Z5223,Z635,Z635⟩,⟨Z1659,Z5653,Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6756,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4227,Z7203,Z4227,Z4227⟩⟩,⟨⟨Z881,(R Z5321 u91 91),Z881,Z881⟩,⟨(R Z1816 u107 107),(R (R Z5755 u43 43) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 Z2859 127),(R Z6844 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z4416,(R (R Z7418 u80 80) u104 104),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R Z7621 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5438 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z6022 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,Z6974,Z3357,Z3357⟩⟩,⟨⟨Z387,Z5016,(R Z7817 u116 116),Z387⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5528 u117 117),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2334,Z6614,Z2334,Z2334⟩,⟨Z3754,(R Z7101 u74 74),Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5248,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1712,(R (R Z5673 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2651,(R Z6779 u80 80),Z2651,Z2651⟩,⟨Z4268,Z7272,Z4268,Z4268⟩⟩,⟨⟨Z910,Z5346,Z910,Z910⟩,⟨Z1832,Z5776,Z1832,Z1832⟩,⟨(R (R Z2926 u116 116) u128 128),Z6871,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4464,(R (R Z7459 u80 80) u116 116),Z4464,Z4464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4484,(R (R Z7466 u80 80) u116 116),(R u1 Z4 1)⟩,⟨Z943,Z5353,Z943,Z943⟩,⟨Z1837,Z5786,Z1837,Z1837⟩,⟨(R u57 Z2940 57),(R Z6884 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),Z7637,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5444 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6058,Z2041,Z2041⟩,⟨Z3376,(R Z6980 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5022 u43 43) u107 107),(R Z7823 u104 104),(R u65 Z427 65)⟩,⟨Z1433,(R (R Z5552 u43 43) u107 107),Z1433,Z1433⟩,⟨(R (R Z2345 u110 110) u125 125),Z6650,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3799,(R (R Z7113 u74 74) u104 104),Z3799,Z3799⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5253,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1726,(R (R Z5678 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2658,(R Z6784 u80 80),Z2658,Z2658⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z7281 u116 116),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4539 u117 117),(R Z7496 u104 104),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5371,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1893,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1893,Z1893⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6900 u74 74),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z294,(R Z4933 u117 117),(R Z7707 u104 104),Z294⟩,⟨Z1197,(R Z5461 u91 91),Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R (R Z6162 u74 74) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3447,(R Z7025 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z519 u43 43),Z5048,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5595,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2459,Z6722,Z2459,Z2459⟩,⟨Z4082,(R (R Z7150 u74 74) u116 116),Z4082,Z4082⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5278 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨Z2680,Z6805,Z2680,Z2680⟩,⟨(R Z4322 u91 91),Z7309,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4594 u43 43) u107 107),(R Z7544 u116 116),(R u1 Z42 1)⟩,⟨Z1070,Z5390,Z1070,Z1070⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5841,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6927 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4960 u91 91),(R (R Z7754 u28 28) u104 104),(R u71 Z320 71)⟩,⟨Z1223,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1223,Z1223⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6410 u28 28),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3524,(R Z7060 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z609,(R Z5209 u91 91),Z609,Z609⟩,⟨Z1614,Z5625,Z1614,Z1614⟩,⟨(R u57 Z2524 57),(R Z6742 u74 74),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4205,(R Z7191 u80 80),Z4205,Z4205⟩⟩,⟨⟨(R u65 Z845 65),Z5298,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z5730,Z1777,Z1777⟩,⟨(R u126 Z2818 126),(R Z6824 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4376,(R Z7398 u80 80),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4627,(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z5413 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z5970 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z6944 u80 80) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4997,Z7784,(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R (R Z5504 u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6522,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3649,(R (R (R Z7077 u74 74) u80 80) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z649,Z5236,Z649,Z649⟩,⟨(R u1 Z1675 1),(R Z5659 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u116 116),(R Z6762 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4239 u117 117),(R Z7225 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u84 Z891 84),Z5328,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,Z5761,Z1821,Z1821⟩,⟨Z2878,Z6850,Z2878,Z2878⟩,⟨Z4430,(R Z7437 u80 80),Z4430,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4491,(R Z7473 u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z997 84),Z5357,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1853,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1853,Z1853⟩,⟨(R u57 Z2947 57),(R Z6888 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4716 u117 117),Z7654,Z268⟩,⟨(R u71 Z1161 71),(R Z5448 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z6094 u116 116),Z2052,Z2052⟩,⟨Z3384,Z6986,Z3384,Z3384⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z5027 u43 43) u107 107),(R Z7833 u104 104),(R Z436 u74 74)⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨Z2403,(R (R Z6682 u104 104) u116 116),Z2403,Z2403⟩,⟨Z3854,(R (R Z7126 u74 74) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z713 7),Z5258,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,Z5684,Z1734,Z1734⟩,⟨(R Z2662 u116 116),(R (R Z6788 u80 80) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4288,(R Z7294 u80 80),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,Z7506,(R u65 Z29 65)⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨Z1902,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6906,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z298,Z4941,(R Z7716 u116 116),Z298⟩,⟨Z1206,(R Z5466 u91 91),Z1206,Z1206⟩,⟨Z2136,(R (R Z6310 u28 28) u80 80),Z2136,Z2136⟩,⟨Z3472,(R (R Z7038 u74 74) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5195,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1554,Z5606,Z1554,Z1554⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6728,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4094,(R Z7160 u74 74),Z4094,Z4094⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5282 u43 43) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1756,(R (R Z5708 u43 43) u107 107),Z1756,Z1756⟩,⟨(R Z2691 u20 20),Z6809,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4330 u91 91),Z7326,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4603 u43 43) u107 107),(R Z7552 u104 104),(R u65 Z62 65)⟩,⟨(R Z1075 u117 117),Z5394,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z5850,Z1957,Z1957⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6932 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4964 u91 91),(R Z7758 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),(R Z5485 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u12 Z2255 12),(R Z6442 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3547,(R Z7064 u74 74),Z3547,Z3547⟩⟩,⟨⟨Z621,(R (R (R Z5213 u43 43) u91 91) u107 107),Z621,Z621⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5635,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4215,(R Z7195 u80 80),Z4215,Z4215⟩⟩,⟨⟨(R u65 Z853 65),Z5310,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R Z5739 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2828,Z6833,Z2828,Z2828⟩,⟨(R (R Z4388 u43 43) u107 107),(R (R Z7406 u80 80) u104 104),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4643,(R (R Z7595 u28 28) u116 116),(R u84 Z179 84)⟩,⟨(R Z1124 u94 94),(R Z5429 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z5986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),Z5006,(R Z7798 u104 104),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5519,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,(R Z6542 u28 28),Z2295,Z2295⟩,⟨Z3689,(R (R Z7081 u74 74) u80 80),Z3689,Z3689⟩⟩,⟨⟨Z653,Z5240,Z653,Z653⟩,⟨(R u65 Z1695 65),Z5665,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z6767,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4246,(R Z7248 u28 28),Z4246,Z4246⟩⟩,⟨⟨(R u84 Z901 84),Z5338,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z5766,Z1825,Z1825⟩,⟨Z2897,Z6859,Z2897,Z2897⟩,⟨Z4440,(R Z7443 u80 80),Z4440,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4506,(R Z7478 u80 80),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),Z5361,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5797 u43 43) u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2952 121),(R Z6892 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z284,(R Z4922 u91 91),(R Z7671 u116 116),Z284⟩,⟨(R u71 Z1169 71),(R Z5452 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z6114 u74 74),Z2083,Z2083⟩,⟨Z3390,Z7009,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z452 12),Z5037,(R (R Z7844 u104 104) u116 116),(R u12 Z452 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5584,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6713 u74 74),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z4056,(R (R Z7131 u28 28) u74 74),Z4056,Z4056⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5268 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z5690,Z1740,Z1740⟩,⟨Z2667,Z6793,Z2667,Z2667⟩,⟨(R Z4300 u117 117),(R Z7298 u80 80),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4562,Z7513,(R u65 Z33 65)⟩,⟨Z1041,Z5380,Z1041,Z1041⟩,⟨(R Z1922 u117 117),Z5823,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4948 u117 117),Z7722,(R u7 Z309 7)⟩,⟨Z1212,(R Z5470 u91 91),Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6358,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3500,(R (R Z7048 u74 74) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5199 u43 43) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1579 u63 63),Z5615,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z6733 u74 74) u80 80),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z4112,(R (R (R Z7165 u74 74) u104 104) u116 116),Z4112,Z4112⟩⟩,⟨⟨(R u12 Z777 12),(R Z5288 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1760,Z5715,Z1760,Z1760⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6813 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4342 u91 91),Z7337,(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4610 u43 43) u107 107),(R Z7568 u28 28),(R u65 Z68 65)⟩,⟨Z1082,Z5400,Z1082,Z1082⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5858 u117 117),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z6936 u28 28) u80 80),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4985,(R (R Z7764 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5490 u91 91) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R Z6486 u116 116),Z2259,Z2259⟩,⟨Z3613,(R (R Z7069 u74 74) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z629,(R Z5217 u91 91),Z629,Z629⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5645,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2576,Z6753,Z2576,Z2576⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7199 u80 80),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨Z864,(R (R (R Z5318 u43 43) u91 91) u107 107),Z864,Z864⟩,⟨(R Z1813 u107 107),Z5750,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u127 Z2856 127),(R Z6841 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z4404,(R Z7415 u80 80),Z4404,Z4404⟩⟩⟩,⟨⟨⟨Z194,(R Z4658 u117 117),Z7612,Z194⟩,⟨Z1129,(R (R (R Z5434 u43 43) u91 91) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R Z6969 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),Z5010,(R Z7808 u104 104),(R u71 Z363 71)⟩,⟨(R Z1336 u94 94),Z5524,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6566 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3750,(R (R Z7090 u74 74) u104 104),Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5244,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),Z5669,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6772,Z2620,Z2620⟩,⟨Z4260,Z7265,Z4260,Z4260⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5343 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,Z5772,Z1829,Z1829⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6865,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R Z4456 u117 117),(R (R Z7449 u28 28) u80 80),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R (R Z7488 u80 80) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),Z5366,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1874,(R (R Z5802 u43 43) u107 107),Z1874,Z1874⟩,⟨(R u121 Z2957 121),(R (R Z6896 u74 74) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,(R (R Z4928 u43 43) u107 107),Z7677,Z290⟩,⟨(R u71 Z1175 71),(R Z5457 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R Z6138 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩,⟨⟨Z457,(R Z5043 u117 117),Z457,Z457⟩,⟨Z1487,Z5590,Z1487,Z1487⟩,⟨(R u127 Z2441 127),Z6717,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z4068,(R Z7139 u74 74),Z4068,Z4068⟩⟩,⟨⟨(R u71 Z742 71),Z5272,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5695,Z1746,Z1746⟩,⟨Z2672,Z6800,Z2672,Z2672⟩,⟨(R Z4316 u91 91),(R (R Z7302 u80 80) u104 104),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4574 u117 117),(R Z7525 u28 28),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5385 u43 43) u107 107),Z1049,Z1049⟩,⟨Z1928,(R Z5828 u117 117),Z1928,Z1928⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4954 u91 91),(R Z7748 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,⟨Z3517,(R Z7054 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z561 12),Z5203,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u127 Z1594 127),(R (R Z5620 u43 43) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2509 57),(R (R Z6738 u28 28) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4196 u91 91),(R Z7173 u80 80),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),Z5293,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R (R Z5723 u43 43) u107 107),Z1764,Z1764⟩,⟨(R u126 Z2812 126),(R Z6819 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4360 u91 91),(R Z7356 u28 28),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4614 u43 43) u107 107),(R Z7586 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5406,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5869 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u127 Z3257 127),(R Z6940 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z334,Z4992,Z7776,Z334⟩,⟨(R u121 Z1268 121),(R (R Z5495 u91 91) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2279,Z6506,Z2279,Z2279⟩,⟨Z3642,(R (R Z7073 u74 74) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z641,Z5227,Z641,Z641⟩,⟨(R u1 Z1663 1),(R (R Z5654 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6757,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4228,Z7204,Z4228,Z4228⟩⟩,⟨⟨Z882,(R Z5322 u91 91),Z882,Z882⟩,⟨(R Z1817 u107 107),(R (R Z5756 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2860 127),(R Z6845 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z4423,(R (R Z7421 u80 80) u116 116),Z4423,Z4423⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4668,Z7622,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5439 u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3359,Z6975,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R Z5017 u117 117),(R Z7818 u104 104),(R u1 Z389 1)⟩,⟨Z1353,Z5529,Z1353,Z1353⟩,⟨Z2336,(R Z6622 u116 116),Z2336,Z2336⟩,⟨Z3756,(R (R Z7105 u74 74) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z700 u74 74) u80 80) u110 110),(R (R Z5249 u43 43) u107 107),(R (R (R Z700 u74 74) u80 80) u110 110),(R (R (R Z700 u74 74) u80 80) u110 110)⟩,⟨Z1717,(R (R Z5674 u43 43) u107 107),Z1717,Z1717⟩,⟨Z2652,(R Z6780 u80 80),Z2652,Z2652⟩,⟨Z4272,(R Z7273 u104 104),Z4272,Z4272⟩⟩,⟨⟨Z915,Z5347,Z915,Z915⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6872 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4472,(R Z7461 u80 80),Z4472,Z4472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4485,(R Z7468 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R (R Z5354 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1838,(R (R Z5789 u43 43) u107 107),Z1838,Z1838⟩,⟨(R u57 Z2941 57),(R Z6885 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,Z4704,(R Z7641 u116 116),Z247⟩,⟨(R u7 Z1148 7),(R (R (R Z5445 u43 43) u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z6070,Z2042,Z2042⟩,⟨Z3378,Z6981,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5023 u43 43) u107 107),(R (R Z7825 u104 104) u116 116),(R u65 Z428 65)⟩,⟨(R u84 Z1435 84),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6654 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3800,(R (R Z7116 u74 74) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z705,(R Z5254 u117 117),Z705,Z705⟩,⟨Z1729,Z5680,Z1729,Z1729⟩,⟨Z2659,(R Z6785 u80 80),Z2659,Z2659⟩,⟨(R (R Z4280 u43 43) u107 107),(R (R Z7285 u104 104) u116 116),(R (R Z4280 u43 43) u107 107),(R (R Z4280 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4540 u117 117),(R Z7499 u116 116),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5373 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1894,(R (R Z5808 u43 43) u107 107),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6902 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z295,Z4935,(R Z7710 u116 116),Z295⟩,⟨Z1202,(R Z5462 u91 91),Z1202,Z1202⟩,⟨(R u121 Z2126 121),(R Z6174 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,Z7026,Z3449,Z3449⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5049,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5596,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,Z6724,Z2463,Z2463⟩,⟨Z4084,(R (R Z7153 u74 74) u104 104),Z4084,Z4084⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5279 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R Z5702 u117 117),Z1753,Z1753⟩,⟨Z2683,Z6806,Z2683,Z2683⟩,⟨(R Z4323 u91 91),(R Z7310 u28 28),(R Z4323 u91 91),(R Z4323 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4598 u43 43) u107 107),Z7546,(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),Z5391,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5843 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6928,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4961 u91 91),(R Z7755 u28 28),(R u71 Z321 71)⟩,⟨Z1224,(R Z5481 u91 91),Z1224,Z1224⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨Z3525,(R Z7061 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z615,(R Z5210 u91 91),Z615,Z615⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5630,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R (R Z6743 u74 74) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4207,(R (R Z7192 u28 28) u80 80),Z4207,Z4207⟩⟩,⟨⟨(R u65 Z847 65),Z5301,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z5732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2821 u117 117),Z6826,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4379,(R Z7399 u80 80),Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4636 u117 117),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z5415,Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z5974,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,Z6947,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),Z5000,(R Z7785 u116 116),(R u7 Z339 7)⟩,⟨(R Z1282 u91 91),(R Z5506 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6526 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3651,(R (R Z7078 u74 74) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z650,Z5237,Z650,Z650⟩,⟨(R u65 Z1689 65),Z5661,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),(R Z6764 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4240 u117 117),Z7227,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u84 Z892 84),Z5332,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z5762,Z1822,Z1822⟩,⟨Z2884,(R Z6851 u104 104),Z2884,Z2884⟩,⟨Z4432,(R Z7438 u80 80),Z4432,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4498 u117 117),(R (R Z7474 u80 80) u104 104),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),Z5358,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1859,(R (R Z5793 u43 43) u107 107),Z1859,Z1859⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6889 u74 74),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z269,Z4722,Z7661,Z269⟩,⟨(R u71 Z1163 71),(R Z5449 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R Z6102 u74 74),Z2053,Z2053⟩,⟨Z3385,(R Z6990 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z443 12),(R Z5032 u117 117),(R Z7834 u104 104),(R u12 Z443 12)⟩,⟨Z1461,(R Z5562 u117 117),Z1461,Z1461⟩,⟨Z2405,(R Z6686 u104 104),Z2405,Z2405⟩,⟨Z3866,(R (R Z7128 u28 28) u74 74),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5259 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨(R Z2663 u116 116),(R Z6789 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4292,(R Z7295 u80 80),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4554 u43 43) u107 107),(R Z7507 u104 104),(R u65 Z30 65)⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨Z1919,(R (R Z5814 u43 43) u107 107),Z1919,Z1919⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),Z4942,(R Z7718 u104 104),(R u7 Z302 7)⟩,⟨(R Z1207 u20 20),(R Z5467 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2140,(R (R Z6330 u80 80) u104 104),Z2140,Z2140⟩,⟨Z3489,(R Z7042 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z547 12),Z5196,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1555,(R (R Z5608 u43 43) u107 107),Z1555,Z1555⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6730,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z4100,(R (R Z7161 u74 74) u116 116),Z4100,Z4100⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5283 u43 43) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1757,Z5709,Z1757,Z1757⟩,⟨(R Z2692 u20 20),Z6810,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4332 u91 91),(R Z7333 u28 28),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4604 u43 43) u107 107),Z7554,(R u65 Z64 65)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨Z1960,Z5854,Z1960,Z1960⟩,⟨(R Z3120 u128 128),(R Z6933 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4977,(R (R Z7759 u28 28) u104 104),(R u71 Z326 71)⟩,⟨Z1228,(R Z5486 u91 91),Z1228,Z1228⟩,⟨Z2256,Z6446,Z2256,Z2256⟩,⟨Z3550,(R (R Z7066 u74 74) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z623,(R Z5214 u91 91),Z623,Z623⟩,⟨Z1637,Z5636,Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6749 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4216,(R Z7196 u80 80),Z4216,Z4216⟩⟩,⟨⟨(R u65 Z854 65),(R Z5315 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,Z5741,Z1792,Z1792⟩,⟨Z2829,(R Z6834 u104 104),Z2829,Z2829⟩,⟨Z4392,(R (R Z7409 u80 80) u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4644,(R Z7596 u28 28),(R u84 Z183 84)⟩,⟨(R Z1126 u94 94),(R Z5431 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3323,(R Z6957 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),Z5007,Z7799,(R u7 Z343 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5521,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2310,(R (R Z6550 u28 28) u104 104),Z2310,Z2310⟩,⟨Z3690,(R Z7083 u74 74),Z3690,Z3690⟩⟩,⟨⟨Z654,Z5241,Z654,Z654⟩,⟨(R u65 Z1698 65),Z5666,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6768,Z2613,Z2613⟩,⟨Z4248,(R Z7251 u28 28),Z4248,Z4248⟩⟩,⟨⟨(R u84 Z902 84),Z5340,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1826,Z5769,Z1826,Z1826⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6861 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨Z4447,(R (R Z7444 u28 28) u80 80),Z4447,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4507,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z5363,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z5798 u43 43) u107 107) u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6893 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,Z4924,(R Z7673 u104 104),Z287⟩,⟨(R u71 Z1171 71),(R Z5454 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z6118 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z453 12),Z5039,(R (R Z7848 u104 104) u116 116),(R u12 Z453 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5587,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u127 Z2430 127),Z6714,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z4058,(R (R (R Z7132 u28 28) u74 74) u104 104),Z4058,Z4058⟩⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z5691,Z1741,Z1741⟩,⟨Z2668,Z6794,Z2668,Z2668⟩,⟨Z4304,(R Z7299 u80 80),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4563,Z7515,(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5382 u43 43) u107 107),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R Z5824 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6920,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4949,(R (R Z7725 u104 104) u116 116),(R u7 Z310 7)⟩,⟨(R u84 Z1213 84),(R Z5471 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6362 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3501,(R Z7049 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z555 12),Z5200,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u127 Z1583 127),(R (R Z5617 u43 43) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6735 u74 74),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z4116,(R Z7167 u74 74),Z4116,Z4116⟩⟩,⟨⟨Z782,Z5289,Z782,Z782⟩,⟨Z1761,(R (R Z5717 u43 43) u107 107),Z1761,Z1761⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6815,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4348 u91 91),(R Z7338 u104 104),(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4611 u43 43) u107 107),Z7572,(R u65 Z71 65)⟩,⟨Z1088,Z5401,Z1088,Z1088⟩,⟨(R Z1973 u104 104),Z5860,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6937 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4986,Z7769,(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5491 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2260 12),(R Z6494 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3632,(R (R Z7070 u74 74) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z631,(R (R Z5218 u91 91) u117 117),Z631,Z631⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5648 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6754 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4223,(R (R Z7200 u80 80) u116 116),Z4223,Z4223⟩⟩,⟨⟨Z869,(R Z5319 u91 91),Z869,Z869⟩,⟨Z1814,(R (R Z5753 u43 43) u107 107),Z1814,Z1814⟩,⟨Z2857,(R Z6842 u28 28),Z2857,Z2857⟩,⟨(R Z4408 u117 117),(R Z7416 u80 80),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4660 u117 117),(R Z7616 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5436 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z6010 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5012 u43 43) u107 107),(R (R Z7810 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5525,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6602,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3752,(R (R Z7093 u74 74) u116 116),Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5245,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),Z5670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6773,Z2623,Z2623⟩,⟨Z4264,(R Z7267 u104 104),Z4264,Z4264⟩⟩,⟨⟨(R u84 Z906 84),Z5344,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨Z2908,(R Z6867 u116 116),Z2908,Z2908⟩,⟨Z4460,(R (R (R Z7451 u28 28) u80 80) u116 116),Z4460,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4528,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),Z5367,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z6897 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,Z4930,(R Z7691 u28 28),Z291⟩,⟨Z1182,(R Z5458 u91 91),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z6142 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3443,(R Z7017 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z459,Z5044,Z459,Z459⟩,⟨Z1490,Z5591,Z1490,Z1490⟩,⟨(R u127 Z2443 127),Z6718,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z4072,(R Z7146 u74 74),Z4072,Z4072⟩⟩,⟨⟨(R u71 Z745 71),(R Z5273 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5696,Z1749,Z1749⟩,⟨Z2674,(R Z6801 u104 104),Z2674,Z2674⟩,⟨(R Z4318 u91 91),(R Z7303 u80 80),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4576 u117 117),Z7533,(R u1 Z39 1)⟩,⟨Z1051,(R (R (R Z5386 u43 43) u107 107) u117 117),Z1051,Z1051⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨Z3079,Z6924,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z317 7),(R Z4955 u91 91),(R (R Z7749 u28 28) u104 104),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2183 u110 110),(R Z6394 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3519,(R Z7055 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z564 12),(R Z5204 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u127 Z1595 127),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2512 57),(R Z6739 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4200,(R Z7178 u28 28),Z4200,Z4200⟩⟩,⟨⟨(R u1 Z823 1),(R Z5294 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5725,Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z6820,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4362 u91 91),Z7364,(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4615 u43 43) u107 107),(R Z7588 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5408 u117 117),Z1103,Z1103⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z6941 u80 80) u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4993 u43 43) u107 107),(R Z7777 u104 104),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5497 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z6510,Z2280,Z2280⟩,⟨Z3644,(R (R Z7074 u74 74) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z644,Z5232,Z644,Z644⟩,⟨(R u1 Z1666 1),Z5655,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,Z6758,Z2592,Z2592⟩,⟨Z4231,Z7209,Z4231,Z4231⟩⟩,⟨⟨Z883,(R (R Z5323 u91 91) u117 117),Z883,Z883⟩,⟨Z1818,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1818,Z1818⟩,⟨(R u127 Z2868 127),(R (R Z6846 u28 28) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z4424,(R Z7427 u80 80),Z4424,Z4424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4679 u117 117),(R (R Z7625 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5440 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6030 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),Z5018,Z7820,(R u1 Z392 1)⟩,⟨Z1358,Z5530,Z1358,Z1358⟩,⟨Z2339,(R Z6634 u104 104),Z2339,Z2339⟩,⟨Z3757,(R Z7107 u74 74),Z3757,Z3757⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z5250,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1718,(R (R Z5675 u43 43) u107 107),Z1718,Z1718⟩,⟨Z2655,(R Z6781 u80 80),Z2655,Z2655⟩,⟨Z4274,(R Z7276 u116 116),Z4274,Z4274⟩⟩,⟨⟨(R Z938 u20 20),(R Z5348 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,(R Z5779 u117 117),Z1834,Z1834⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6874 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨Z4474,(R Z7462 u80 80),Z4474,Z4474⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4487,(R (R Z7469 u80 80) u104 104),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),Z5355,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1846,(R (R Z5790 u43 43) u107 107),Z1846,Z1846⟩,⟨(R u57 Z2945 57),(R (R Z6886 u74 74) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z265,(R Z4711 u117 117),(R Z7646 u28 28),Z265⟩,⟨(R u7 Z1149 7),(R Z5446 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6074,Z2044,Z2044⟩,⟨Z3380,Z6983,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z7828 u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1438 84),(R (R Z5556 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2347 u125 125),(R Z6666 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3823,(R (R Z7118 u28 28) u74 74),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z707 7),Z5255,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1730,Z5681,Z1730,Z1730⟩,⟨(R Z2660 u116 116),(R Z6786 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4284,(R Z7288 u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4543,Z7503,(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5374,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1898,(R (R Z5809 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6903,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,(R Z4937 u91 91),Z7712,Z296⟩,⟨(R Z1203 u20 20),(R (R (R Z5464 u43 43) u91 91) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3469,(R (R Z7029 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5052 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R (R Z5599 u43 43) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,Z6725,Z2472,Z2472⟩,⟨(R (R Z4088 u43 43) u107 107),(R (R Z7156 u74 74) u116 116),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5280 u43 43) u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1754,(R Z5703 u117 117),Z1754,Z1754⟩,⟨(R Z2688 u20 20),Z6807,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4324 u91 91),Z7314,(R Z4324 u91 91),(R Z4324 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4600 u43 43) u107 107),(R Z7547 u104 104),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),Z5392,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5845,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3107,(R Z6930 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4962 u91 91) u117 117),(R Z7756 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),(R Z5483 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2253,(R Z6430 u104 104),Z2253,Z2253⟩,⟨Z3545,(R Z7062 u74 74),Z3545,Z3545⟩⟩,⟨⟨Z618,(R Z5211 u91 91),Z618,Z618⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5632,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6744 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4208,(R Z7193 u80 80),Z4208,Z4208⟩⟩,⟨⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5734 u117 117),Z1788,Z1788⟩,⟨Z2825,Z6830,Z2825,Z2825⟩,⟨Z4380,(R Z7404 u80 80),Z4380,Z4380⟩⟩⟩,⟨⟨⟨Z141,Z4640,(R Z7593 u28 28),Z141⟩,⟨Z1121,(R Z5419 u91 91),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),Z5002,(R (R Z7789 u104 104) u116 116),(R u7 Z340 7)⟩,⟨Z1288,Z5509,Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u107 107),Z6530,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3663,(R (R Z7079 u74 74) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z651,(R (R Z5238 u43 43) u107 107),Z651,Z651⟩,⟨(R u65 Z1692 65),(R (R Z5663 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6765,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4243,Z7232,Z4243,Z4243⟩⟩,⟨⟨(R u84 Z894 84),Z5334,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1823,(R Z5764 u117 117),Z1823,Z1823⟩,⟨Z2885,Z6856,Z2885,Z2885⟩,⟨(R (R Z4434 u43 43) u107 107),(R (R Z7439 u80 80) u104 104),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4504,(R Z7476 u80 80),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R Z5359 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5794 u43 43) u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),(R Z6890 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,Z4724,(R Z7665 u116 116),Z270⟩,⟨(R u71 Z1165 71),(R (R Z5450 u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R Z6106 u74 74),Z2055,Z2055⟩,⟨Z3386,(R Z6995 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z446,Z5034,(R (R Z7835 u104 104) u116 116),Z446⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨(R Z2425 u63 63),(R Z6694 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3868,(R (R Z7129 u28 28) u74 74),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z716 7),(R Z5264 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,Z5687,Z1736,Z1736⟩,⟨(R Z2664 u116 116),(R Z6790 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4296,(R Z7296 u80 80),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4556 u43 43) u107 107),Z7509,(R u65 Z31 65)⟩,⟨Z1036,(R Z5378 u117 117),Z1036,Z1036⟩,⟨(R Z1920 u117 117),(R Z5819 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3020 57),(R Z6917 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4946,Z7720,(R u7 Z305 7)⟩,⟨(R u84 Z1209 84),(R Z5468 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,(R (R Z6342 u80 80) u116 116),Z2145,Z2145⟩,⟨Z3491,(R (R Z7043 u28 28) u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z548 12),Z5197,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1559,Z5610,Z1559,Z1559⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z6731 u74 74),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,⟨Z4104,(R Z7162 u74 74),Z4104,Z4104⟩⟩,⟨⟨Z774,Z5285,Z774,Z774⟩,⟨Z1758,Z5710,Z1758,Z1758⟩,⟨Z2735,Z6811,Z2735,Z2735⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),Z7335,(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4607 u43 43) u107 107) u117 117),(R Z7555 u116 116),(R u65 Z65 65)⟩,⟨Z1077,Z5397,Z1077,Z1077⟩,⟨Z1969,Z5855,Z1969,Z1969⟩,⟨(R Z3121 u116 116),(R Z6934 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4979,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z328 71)⟩,⟨Z1232,(R Z5488 u91 91),Z1232,Z1232⟩,⟨(R u12 Z2257 12),Z6450,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3608,(R Z7067 u74 74),Z3608,Z3608⟩⟩,⟨⟨Z625,(R Z5215 u91 91),Z625,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),Z5640,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z6751,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4218 u43 43) u107 107),(R (R Z7197 u80 80) u104 104),(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5316 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5745,Z1794,Z1794⟩,⟨Z2848,Z6836,Z2848,Z2848⟩,⟨Z4399,(R Z7411 u80 80),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4651,Z7599,(R u84 Z186 84)⟩,⟨(R Z1127 u94 94),(R Z5432 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z5998,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R Z6961 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R Z5008 u117 117),(R Z7801 u116 116),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5522,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6554 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3691,(R Z7084 u74 74),Z3691,Z3691⟩⟩,⟨⟨Z657,Z5242,Z657,Z657⟩,⟨(R u65 Z1700 65),Z5667,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2618,(R Z6769 u28 28),Z2618,Z2618⟩,⟨(R Z4254 u91 91),(R Z7253 u28 28),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩,⟨⟨(R u84 Z903 84),Z5341,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z5770 u117 117),Z1827,Z1827⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6863,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4448,(R (R Z7446 u28 28) u80 80),Z4448,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R (R Z7482 u80 80) u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),(R (R Z5364 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5799 u43 43) u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),(R Z6894 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,Z4926,Z7675,Z288⟩,⟨(R u71 Z1172 71),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z6126 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3427,(R Z7011 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z454 12),Z5040,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1484,Z5588,Z1484,Z1484⟩,⟨(R u127 Z2435 127),Z6715,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z4060,(R (R Z7133 u28 28) u74 74),Z4060,Z4060⟩⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z5693,Z1743,Z1743⟩,⟨Z2669,Z6795,Z2669,Z2669⟩,⟨Z4306,(R Z7300 u80 80),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4567,Z7516,(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5383 u43 43) u107 107),Z1046,Z1046⟩,⟨Z1924,Z5825,Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z6921,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4950,(R Z7735 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z1215 84),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6374,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3503,(R (R Z7051 u74 74) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z557 12),Z5201,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 Z1588 127),(R (R Z5618 u43 43) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6736 u74 74),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z4190,(R (R Z7168 u74 74) u116 116),Z4190,Z4190⟩⟩,⟨⟨Z811,Z5290,Z811,Z811⟩,⟨Z1762,(R (R Z5718 u43 43) u107 107),Z1762,Z1762⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6817,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4350 u91 91),(R Z7343 u28 28),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4612 u43 43) u107 107),(R Z7578 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5403,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5864 u117 117),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u127 Z3255 127),(R Z6938 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4988,(R Z7771 u104 104),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R Z5492 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2261 12),Z6498,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3633,(R (R Z7071 u74 74) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z632,(R Z5220 u91 91),Z632,Z632⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5650,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6755,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4224,(R Z7201 u80 80),Z4224,Z4224⟩⟩,⟨⟨Z873,(R Z5320 u91 91),Z873,Z873⟩,⟨(R Z1815 u107 107),(R (R Z5754 u43 43) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2858,(R (R Z6843 u28 28) u104 104),Z2858,Z2858⟩,⟨Z4412,(R Z7417 u80 80),Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4662,(R Z7618 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5437 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6014,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5015,(R Z7813 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5526,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2332,(R Z6610 u104 104),Z2332,Z2332⟩,⟨Z3753,(R (R Z7097 u28 28) u74 74),Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5247,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1706,(R (R Z5672 u43 43) u107 107),Z1706,Z1706⟩,⟨Z2632,(R Z6774 u104 104),Z2632,Z2632⟩,⟨Z4266,(R Z7270 u116 116),Z4266,Z4266⟩⟩,⟨⟨Z908,Z5345,Z908,Z908⟩,⟨Z1831,(R Z5775 u117 117),Z1831,Z1831⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6869 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨Z4462,(R Z7455 u80 80),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4531,Z7494,(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),Z5368,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1885,(R (R Z5804 u43 43) u107 107),Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R Z6898 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,Z4931,Z7699,Z292⟩,⟨Z1184,(R Z5459 u91 91),Z1184,Z1184⟩,⟨(R u121 Z2115 121),(R (R Z6150 u74 74) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,(R Z7020 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z460,Z5045,Z460,Z460⟩,⟨(R (R Z1495 u94 94) u125 125),Z5592,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z6719,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4076,(R (R Z7147 u74 74) u104 104),Z4076,Z4076⟩⟩,⟨⟨(R u71 Z746 71),Z5275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z5698 u117 117),Z1750,Z1750⟩,⟨Z2677,Z6803,Z2677,Z2677⟩,⟨(R Z4320 u91 91),(R (R Z7305 u80 80) u116 116),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4584,Z7539,(R u1 Z40 1)⟩,⟨Z1054,(R (R Z5387 u43 43) u107 107),Z1054,Z1054⟩,⟨Z1937,(R Z5833 u117 117),Z1937,Z1937⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6925,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4956 u91 91),(R Z7750 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6398,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3521,(R Z7056 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5205,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R Z1600 u91 91),(R (R Z5622 u43 43) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2515 57),(R Z6740 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4203,Z7182,Z4203,Z4203⟩⟩,⟨⟨(R u65 Z840 65),Z5295,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,Z5726,Z1768,Z1768⟩,⟨(R u126 Z2815 126),Z6822,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4364 u91 91),(R Z7383 u104 104),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4616 u43 43) u107 107),(R Z7589 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5410,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5958 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6942 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4995,(R Z7780 u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z5499 u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2282,(R Z6514 u104 104),Z2282,Z2282⟩,⟨Z3645,(R (R Z7075 u74 74) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z646,Z5233,Z646,Z646⟩,⟨(R u1 Z1672 1),Z5656,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z6759 u104 104),Z2596,Z2596⟩,⟨Z4232,(R Z7217 u28 28),Z4232,Z4232⟩⟩,⟨⟨(R Z885 u20 20),(R Z5324 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,(R (R Z5758 u43 43) u107 107),Z1819,Z1819⟩,⟨(R u127 Z2869 127),(R Z6847 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z4427,(R Z7428 u80 80),Z4427,Z4427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4683,Z7634,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5441 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z6046,Z2033,Z2033⟩,⟨Z3373,(R Z6977 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),Z5019,(R Z7821 u116 116),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5540,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6638,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3793,(R (R Z7108 u28 28) u74 74),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5251,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1723,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1723,Z1723⟩,⟨Z2656,(R Z6782 u80 80),Z2656,Z2656⟩,⟨Z4276,(R Z7278 u104 104),Z4276,Z4276⟩⟩,⟨⟨(R Z940 u20 20),Z5350,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,Z5781,Z1835,Z1835⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6876 u104 104) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4478 u43 43) u107 107),(R (R Z7463 u80 80) u104 104),(R (R Z4478 u43 43) u107 107),(R (R Z4478 u43 43) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30273 ok30273)
