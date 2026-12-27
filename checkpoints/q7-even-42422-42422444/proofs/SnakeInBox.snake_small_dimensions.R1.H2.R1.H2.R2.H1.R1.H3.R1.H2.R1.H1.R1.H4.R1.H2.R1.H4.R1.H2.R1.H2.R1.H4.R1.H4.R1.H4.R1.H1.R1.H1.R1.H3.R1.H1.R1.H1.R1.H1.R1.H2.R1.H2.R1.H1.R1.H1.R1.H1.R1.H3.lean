import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080983766665396314) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 12885770304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 747674508655378444) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121139304) (lf 7969786166841337839658) (lf 8121139304) (lf 8121139304))) (node (node (lf 106507) (lf 14227767320) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 15033172054) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080977173958426768) (lf 828755799856988180) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3260721) (lf 999906875724578884) (lf 3260721) (lf 3260721))) (node (node (lf 14161191059) (lf 85769021210652) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 5903633718300100444168) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 882787997316579350) (lf 1794139) (lf 1794139)) (lf 774704907143184412)) (node (node (lf 17594132414476) (lf 954862082821095476) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691323553) (lf 909828288926007304) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 7453340377673756033056) (lf 61029808136231) (lf 61029808136231)) (lf 1026922978950807610))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 123158724870216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 7453340366678639755276) (lf 120410416455883) (lf 120410416455883)) (node (lf 3211529) (lf 8191264189316566958122) (lf 3211529) (lf 3211529))) (node (node (lf 6346382602072256233604) (lf 15435874328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (node (lf 46734747664404) (lf 101165002719252) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195211) (lf 1071978764487688286) (lf 3195211) (lf 3195211))) (node (node (lf 83418980732527781374738436) (lf 9150666010240467468316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 6493947543058389352456) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756454942) (lf 7453205266386399789082) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1035913685531148316)) (node (node (lf 6375612447) (lf 9150566944242804670516) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181763) (lf 74773770584072) (lf 42336097181763) (lf 42336097181763)) (node (lf 13282196226605860044900) (lf 999887085186564128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 12886040640))) (node (node (node (lf 2483134469) (lf 1116978477548142616) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 9150566957436944203852) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758931085) (lf 6493929535256949604372) (lf 13758931085) (lf 13758931085)) (node (lf 3227925) (lf 7969903263730184568880) (lf 3227925) (lf 3227925))) (node (node (lf 1695889) (lf 7084360458003596869660) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 1071938082557460500) (lf 1777753) (lf 1777753)) (lf 126452897726475)) (node (node (lf 10256777031044682629126) (lf 9150539918246993887276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 720650714149552136) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 101165405372442) (lf 123710025179297) (lf 123710025179297)) (lf 1026915282369413164)) (node (node (lf 53330676293649) (lf 7527172404258653405242) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853765) (lf 6272559594774731063308) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957436039342) (lf 7453340379872779288612) (lf 131957436039342) (lf 131957436039342)) (lf 1008918476045942860))) (node (node (node (lf 73735) (lf 12885426200) (lf 73735) (lf 73735)) (node (lf 837765199746654346) (lf 9150593983432754987092) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101190349) (lf 8781343814799604269076) (lf 15101190349) (lf 15101190349)) (node (lf 3195173) (lf 111063023288394) (lf 3195173) (lf 3195173))) (node (node (lf 11879456909) (lf 900805693153017884) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 5534689829625983565832) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 7453250300183650320406) (lf 66526426865689) (lf 66526426865689)) (lf 9328836632)) (node (node (lf 85232590957989897477251082) (lf 837768492509249588) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1432179870104141854) (lf 828755799051681800) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 57731139018789) (lf 7969741125347505913888) (lf 57731139018789) (lf 57731139018789)) (lf 1008905281906409524)) (node (node (lf 2617548835) (lf 9150485886046581620800) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 828747003226963980) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 1071957877524906022) (lf 2023651) (lf 2023651)) (lf 123154362794070)))) (node (node (node (node (lf 155659) (lf 1035951068658057312) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 954873077937373256) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 7453250294686092181516) (lf 14564270277) (lf 14564270277)) (node (lf 16712122584) (lf 101166479114282) (lf 16712122584) (lf 16712122584))) (node (node (lf 1155211) (lf 131948912230424) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1117019159478976598) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 765693307493105684) (lf 5839167571) (lf 5839167571)) (node (lf 3244351) (lf 999906876395864132) (lf 3244351) (lf 3244351))) (node (node (lf 12013756563) (lf 119857237147676) (lf 12013756563) (lf 12013756563)) (node (lf 12819259559) (lf 6493929528659879837704) (lf 12819259559) (lf 12819259559)) (node (lf 50033282596890) (lf 999881586957139990) (lf 50033282596890) (lf 50033282596890)) (lf 864776899690758172)) (node (node (lf 10805813403) (lf 8855392017465150701620) (lf 10805813403) (lf 10805813403)) (node (lf 106115288670369) (lf 1071957875511640072) (lf 106115288670369) (lf 106115288670369)) (node (lf 135255434215590) (lf 882793494874718240) (lf 135255434215590) (lf 135255434215590)) (lf 1116994971498381370))) (node (node (node (lf 1335435) (lf 16107266160) (lf 1335435) (lf 1335435)) (node (lf 1892519) (lf 125357748158536) (lf 1892519) (lf 1892519)) (node (lf 981897982156300426) (lf 909804095509413900) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3178765) (lf 972878686393663536) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980775231620) (lf 16643981336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 9150666047623862812768) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 882786895523250196) (lf 117112149942421) (lf 117112149942421)) (lf 3162463)) (node (node (lf 117108525670533) (lf 8412526040109193527340) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 7969687068957837836296) (lf 16711688377) (lf 16711688377)) (node (lf 15034212570) (lf 7453223280784909303834) (lf 15034212570) (lf 15034212570)) (lf 1116978478555529244)) (node (node (lf 4228112407) (lf 9150593965840568942644) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 909801898499457032) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320979018) (lf 7453232293481722200100) (lf 60480320979018) (lf 60480320979018)) (lf 109960491614280))) (node (node (node (lf 4630814725) (lf 1116987273641295896) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 9150621000632472748108) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 7969669061156398088212) (lf 6375989323) (lf 6375989323)) (node (lf 3227927) (lf 909831590682116158) (lf 3227927) (lf 3227927))) (node (node (lf 1695879) (lf 8264952078723155656732) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 5460866824533992112136) (lf 16174686383) (lf 16174686383)) (node (lf 48934106603545) (lf 7453178242589612261398) (lf 48934106603545) (lf 48934106603545)) (lf 94567060045848)) (node (node (lf 48929945346069) (lf 9150566939844758159404) (lf 48929945346069) (lf 48929945346069)) (node (lf 1532077) (lf 7453223270889304653832) (lf 1532077) (lf 1532077)) (node (lf 1859683) (lf 7453367395972985421850) (lf 1859683) (lf 1859683)) (lf 1080958477897957420)) (node (node (lf 87046201075363972919787536) (lf 9150503897146556252218) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 7231790286609372577804) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856913457) (lf 999889283538534436) (lf 62129856913457) (lf 62129856913457)) (lf 1117004867103031372))) (node (node (node (lf 1122439) (lf 1026930672914726936) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 9150621005030519259220) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079631) (lf 720657308937617428) (lf 16175079631) (lf 16175079631)) (node (lf 3227943) (lf 1071975470918910040) (lf 3227943) (lf 3227943))) (node (node (lf 1187977) (lf 109961632350236) (lf 1187977) (lf 1187977)) (node (lf 3557179428) (lf 6272559592575707807752) (lf 3557179428) (lf 3557179428)) (node (lf 66526426767385) (lf 855785094336987158) (lf 66526426767385) (lf 66526426767385)) (lf 123154631229464)) (node (node (lf 120409073868947) (lf 7527172400960118521908) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 7969759126551875895304) (lf 12819325103) (lf 12819325103)) (node (lf 57181383196708) (lf 7453250305681208459296) (lf 57181383196708) (lf 57181383196708)) (lf 98965375500340)) (node (node (lf 6644097059) (lf 116561118134336) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 7969687071156861091852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 882796793409601574) (lf 1859763) (lf 1859763)) (lf 131950724382806)))) (node (node (node (node (lf 548883) (lf 1035953267681312868) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 1008916274136924232) (lf 12148056197) (lf 12148056197)) (node (lf 118760746287240) (lf 7453277316283856453644) (lf 118760746287240) (lf 118760746287240)) (node (lf 3187075) (lf 882798990151155754) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 14630469656) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 16107044950) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7969786154746709934100) (lf 14295916739) (lf 14295916739)) (node (lf 3195205) (lf 999917870841004102) (lf 3195205) (lf 3195205))) (node (node (lf 29138736029715) (lf 1026906484061798428) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577454231) (lf 675614715594063880) (lf 16577454231) (lf 16577454231)) (node (lf 122060489244826) (lf 909809595080851478) (lf 122060489244826) (lf 122060489244826)) (lf 954848891969896476)) (node (node (lf 88521223348365) (lf 1008905279020646452) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 7453367386077380771848) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 87967910117408) (lf 57731273498697) (lf 57731273498697)) (lf 105562176667712))) (node (node (node (lf 1597603) (lf 810733698323546136) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 126457259802696) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 909804097522712588) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162383) (lf 7453340386469849055280) (lf 3162383) (lf 3162383))) (node (node (lf 647185) (lf 7527046286976412385308) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 9150621013826612281444) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 999880487445512212) (lf 972894631594852500) (lf 972894631594852500)) (lf 3309929)) (node (node (lf 954848892909928580) (lf 7379535393577343860780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 6125039683181291503624) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 7453250302382673575962) (lf 1843297) (lf 1843297)) (lf 837764098019508268)) (node (node (lf 18144022470681) (lf 125356405981236) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111478853827) (lf 8781623031379431981064) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 765702103586127908) (lf 1957999) (lf 1957999)) (lf 1026930675532202056))) (node (node (node (lf 13221568645) (lf 1026919677798285336) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 1008922871206690900) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 6272586620770541846548) (lf 7449862223) (lf 7449862223)) (node (lf 3195163) (lf 909834889216999492) (lf 3195163) (lf 3195163))) (node (node (lf 1140957193) (lf 8855247889082935050268) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 6051162634893771505672) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882121) (lf 7453205264187376533526) (lf 66526426882121) (lf 66526426882121)) (lf 105562444922904)) (node (node (lf 18143619751945) (lf 1026915280154820652) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581213) (lf 6494001586253917896712) (lf 1581213) (lf 1581213)) (node (lf 15504023779) (lf 8191327230915257237530) (lf 15504023779) (lf 15504023779)) (lf 837768496066019380)) (node (node (lf 123708011454621) (lf 1008908577555529786) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 8191020978444014092300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175186096) (lf 972867686445547556) (lf 16175186096) (lf 16175186096)) (lf 1008922873824018516))) (node (node (node (lf 13745036271621) (lf 13422362648) (lf 13745036271621) (lf 13745036271621)) (node (lf 26391299309604) (lf 9150666041026793046100) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101173905) (lf 720657311219318804) (lf 15101173905) (lf 15101173905)) (node (lf 3162411) (lf 909831583300108350) (lf 3162411) (lf 3162411))) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 12416622757) (lf 7231790284410349322248) (lf 12416622757) (lf 12416622757)) (node (lf 136903762026697) (lf 999900282413105174) (lf 136903762026697) (lf 136903762026697)) (lf 126453166161944)) (node (node (lf 8043618171440365453450) (lf 9150485879449511854132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362584112) (lf 7231916385199915925512) (lf 4362584112) (lf 4362584112)) (node (lf 125909249589412) (lf 855785095008075808) (lf 125909249589412) (lf 125909249589412)) (lf 12080734260)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 720652910891106316) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 1071947978161831974) (lf 8121147495) (lf 8121147495)) (lf 1106006)))) (node (node (node (node (lf 1138821) (lf 126453166194790) (lf 1138821) (lf 1138821)) (node (lf 1324083581831888902) (lf 13422477384) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979623499) (lf 909828289194442764) (lf 58829979623499) (lf 58829979623499)) (node (lf 3260675) (lf 972870983906541610) (lf 3260675) (lf 3260675))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1117012562409242714) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 101165002440724) (lf 1744981) (lf 1744981)) (node (lf 3260743) (lf 130849266532422) (lf 3260743) (lf 3260743))) (node (node (lf 29138736029701) (lf 9150620974244193681436) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107989974287270038) (lf 675614717875765256) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332690034775) (lf 6272613645666841002010) (lf 53332690034775) (lf 53332690034775)) (lf 981870490002604060)) (node (node (lf 720662262378037388) (lf 1080962874132316212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 8781532959386884407304) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 909815092638990368) (lf 66528037642341) (lf 66528037642341)) (lf 1035933476740448320))) (node (node (node (lf 1409359877) (lf 981870486713761816) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 954875276960628812) (lf 12416589989) (lf 12416589989)) (node (lf 5167939596) (lf 1071933684510949388) (lf 5167939596) (lf 5167939596)) (node (lf 3293455) (lf 882802290967740464) (lf 3293455) (lf 3293455))) (node (node (lf 81605370723245044590002182) (lf 8486276978811053899804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 9150666049822886068324) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 909808495569223700) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 954862087519248516) (lf 109962706092076) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32438948806682) (lf 720650711867850760) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510329888) (lf 101165405093914) (lf 6510329888) (lf 6510329888)) (lf 94567060389932)) (node (node (lf 53328528777233) (lf 12080463924) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182403) (lf 5682263784414951669772) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058031) (lf 909828290805055524) (lf 132507192058031) (lf 132507192058031)) (lf 1117002667811340360))) (node (node (node (lf 11074183301) (lf 1116991671687872536) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1117009263874195540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 7453178241490100633620) (lf 14966972619) (lf 14966972619)) (node (lf 3178785) (lf 122058139484230) (lf 3178785) (lf 3178785))) (node (node (lf 3288473609) (lf 7379562406379015110684) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 630578719320277000) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 828753600967917590) (lf 66526963769429) (lf 66526963769429)) (lf 112159514787864)) (node (node (lf 1269787) (lf 1116987273641803820) (lf 1269787) (lf 1269787)) (node (lf 864793395117523100) (lf 7453232278088559411208) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15504007331) (lf 8781388857392947822624) (lf 15504007331) (lf 15504007331)) (lf 954862086109429812)) (node (node (lf 123158188531868) (lf 9150593969139103825978) (lf 123158188531868) (lf 123158188531868)) (node (lf 47833655337027) (lf 7453160222693544607756) (lf 47833655337027) (lf 47833655337027)) (node (lf 811091) (lf 7453277330577507614758) (lf 811091) (lf 811091)) (lf 1080980467862077524))) (node (node (node (lf 9740205143286557491204) (lf 1026937269984591896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 1026943867054456918) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174882961) (lf 828753600833699860) (lf 16174882961) (lf 16174882961)) (node (lf 3309867) (lf 909831585313407038) (lf 3309867) (lf 3309867))) (node (node (lf 5570256915) (lf 9150539909450900865052) (lf 5570256915) (lf 5570256915)) (node (lf 828761849185206420) (lf 8191020976244990836744) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136354476007636) (lf 7453340372176197894166) (lf 136354476007636) (lf 136354476007636)) (lf 136348502523928)) (node (node (lf 18143888236557) (lf 8412634130898297126964) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575601) (lf 792708308187611144) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616135) (lf 999900283084193824) (lf 61029942616135) (lf 61029942616135)) (lf 954865384912748602)) (node (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 7453223273088327909388) (lf 57730333745223) (lf 57730333745223)) (node (lf 2040055) (lf 8781559997477323096102) (lf 2040055) (lf 2040055)) (lf 1026940571136852058))))) (node (node (node (node (node (lf 155653) (lf 1117012563684425818) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 9150666030031676768320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 7453232280287582666764) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121139288) (lf 792726999885283370) (lf 8121139288) (lf 8121139288))) (node (node (lf 221195) (lf 123151745466392) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 125351439925334) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069697294480) (lf 765693305211404308) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3309873) (lf 107759119417412) (lf 3309873) (lf 3309873))) (node (node (lf 10403111059) (lf 1116978477548617756) (lf 10403111059) (lf 10403111059)) (node (lf 16577454265) (lf 6051207670890045292552) (lf 16577454265) (lf 16577454265)) (node (lf 52232909840411) (lf 8781532967083465801750) (lf 52232909840411) (lf 52232909840411)) (lf 810733703893778460)) (node (node (lf 15944663597068) (lf 8265096207105371308084) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526449) (lf 972878683709308936) (lf 12953526449) (lf 12953526449)) (node (lf 135255904018658) (lf 882793492593016864) (lf 135255904018658) (lf 135255904018658)) (lf 1035930178205564986))) (node (node (node (lf 1335431) (lf 15436177510) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 8486529204579442917448) (lf 1368227) (lf 1368227)) (node (lf 120410282221763) (lf 855760901994168332) (lf 120410282221763) (lf 120410282221763)) (node (lf 3227913) (lf 909820590197129258) (lf 3227913) (lf 3227913))) (node (node (lf 7526974222789667537028) (lf 136347495776280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (node (lf 48384216432660) (lf 855765297758978068) (lf 48384216432660) (lf 48384216432660)) (lf 3260747)) (node (node (lf 83418980840616371454885892) (lf 136349911810076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515701) (lf 828747002958528520) (lf 1515701) (lf 1515701)) (node (lf 12913153249393488019486) (lf 7969714100451206758426) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 85771235967004)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 1071931485487415304) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282160193960349040712) (lf 8781650066171335786528) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 954873081225707592))) (node (node (node (lf 4630618117) (lf 10469212184) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 1026932872340865100) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713499443340) (lf 828744804740546580) (lf 112713499443340) (lf 112713499443340)) (node (lf 3277077) (lf 909823888732012592) (lf 3277077) (lf 3277077))) (node (node (lf 1433739) (lf 7379508363183486566428) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 1117024657037197418) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 828747003898052630) (lf 53332287348821) (lf 53332287348821)) (lf 131950724382727)) (node (node (lf 10134634630) (lf 116559775957036) (lf 10134634630) (lf 10134634630)) (node (lf 855786745484361882) (lf 6272631650169745866760) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321377) (lf 7453340374375221149722) (lf 15101321377) (lf 15101321377)) (lf 1035922481355735084)) (node (node (lf 87045020344130017658339344) (lf 7822320309438543102010) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571875973) (lf 6493920523659648335884) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080995317645164718) (lf 7453367401470543560740) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035940073810214988))) (node (node (node (lf 188423) (lf 954873077803057176) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 123159530176596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16174932173) (lf 6272613642368306118676) (lf 16174932173) (lf 16174932173)) (node (lf 3227941) (lf 1071967774337515594) (lf 3227941) (lf 3227941))) (node (node (lf 1187981) (lf 8043681221830785957916) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 5682263782215928414216) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 792716002487304214) (lf 66526963769417) (lf 66526963769417)) (lf 119855827861528)) (node (node (lf 85232590957989897410068490) (lf 7379562419573154644020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1432179320012783646) (lf 7231889363602151653384) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57181383442500) (lf 747685506053357600) (lf 57181383442500) (lf 57181383442500)) (lf 1026919680415924276)) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (node (lf 47834057990211) (lf 7010456379322219577356) (lf 47834057990211) (lf 47834057990211)) (node (lf 2023635) (lf 7453340380972290916390) (lf 2023635) (lf 2023635)) (lf 125353386082390)))) (node (node (node (node (lf 286731) (lf 1035951068926492768) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8265096218100487585864) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 7969759128750899150860) (lf 13490495625) (lf 13490495625)) (node (lf 16712122552) (lf 1071957877793341482) (lf 16712122552) (lf 16712122552))) (node (node (lf 1269899) (lf 136347495612440) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 15435874390) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 828759098391920660) (lf 6107603027) (lf 6107603027)) (node (lf 3277119) (lf 1071964470836527172) (lf 3277119) (lf 3277119))) (node (node (lf 14161240211) (lf 9150593952646429409308) (lf 14161240211) (lf 14161240211)) (node (lf 12819259543) (lf 828744803935240200) (lf 12819259543) (lf 12819259543)) (node (lf 122610245066907) (lf 82470351978518) (lf 122610245066907) (lf 122610245066907)) (lf 900805696441352220)) (node (node (lf 86322065875085) (lf 9150539922645040398388) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194036617376) (lf 855758700689211400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135255904018598) (lf 8781532972581023940640) (lf 135255904018598) (lf 135255904018598)) (lf 900825487919087680))) (node (node (node (lf 1597579) (lf 16644104312) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 1035937872572366920) (lf 15503515811) (lf 15503515811)) (node (lf 981896882577490058) (lf 972854491232124940) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3195149) (lf 999900284157935664) (lf 3195149) (lf 3195149))) (node (node (lf 139275) (lf 6641602571436743295004) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 7453367392674450538516) (lf 119311307415701) (lf 119311307415701)) (lf 3277151)) (node (node (lf 117110136348821) (lf 810742498040643628) (lf 117110136348821) (lf 117110136348821)) (node (lf 2039993) (lf 8191047997842755108872) (lf 2039993) (lf 2039993)) (node (lf 123160269373646) (lf 747682205236772890) (lf 123160269373646) (lf 123160269373646)) (lf 1116978478823964700)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8781559980984648679432) (lf 55531042086981) (lf 55531042086981)) (node (lf 60480320978986) (lf 828755800930730020) (lf 60480320978986) (lf 60480320978986)) (lf 981894679258415176))) (node (node (node (lf 9463472261) (lf 11543085080) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 1117004865827848268) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 8191029990041315360788) (lf 7449731147) (lf 7449731147)) (node (lf 3277079) (lf 972881985465417790) (lf 3277079) (lf 3277079))) (node (node (lf 1695919) (lf 8412526031313100505116) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 5534653800828964536328) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 7969687076654419230742) (lf 53332287348809) (lf 53332287348809)) (lf 94567328481304)) (node (node (lf 18143619768329) (lf 8412724198492798189612) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532061) (lf 7969732104954111623176) (lf 1532061) (lf 1532061)) (node (lf 6913040483) (lf 909811792090808346) (lf 6913040483) (lf 6913040483)) (lf 1116987273641295879)) (node (node (lf 87046201075363972785569808) (lf 954865381355978810) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125908377182341) (lf 666609715362562060) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129789796400) (lf 90166933372964) (lf 62129789796400) (lf 62129789796400)) (lf 116557292945492))) (node (node (node (lf 1237127) (lf 1035937872303685656) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173961) (lf 7453205263087864905748) (lf 15101173961) (lf 15101173961)) (node (lf 3260711) (lf 122058139566174) (lf 3260711) (lf 3260711))) (node (node (lf 11879587985) (lf 7822338307344378200092) (lf 11879587985) (lf 11879587985)) (node (lf 3557179412) (lf 6493920521460625080328) (lf 3557179412) (lf 3557179412)) (node (lf 103971162662587912732344344) (lf 101165136658454) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 125353386082328)) (node (node (lf 837755303000948874) (lf 7822320306140008218676) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105565935583406) (lf 8191120055436793167880) (lf 105565935583406) (lf 105565935583406)) (node (lf 125909316706469) (lf 792721500045443104) (lf 125909316706469) (lf 125909316706469)) (lf 1080962875944468532)) (node (node (lf 11476967587) (lf 1116998268757917760) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 6272613637970259607564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 909818389160575014) (lf 1728691) (lf 1728691)) (lf 136348502523990)))) (node (node (node (node (lf 548899) (lf 1080989263955099748) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 1026930672914841672) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 7969786150348663422988) (lf 1663051) (lf 1663051)) (node (lf 3195139) (lf 7453367404769078444074) (lf 3195139) (lf 3195139))) (node (node (lf 42333143932933) (lf 1026943867054456856) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 16643981398) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 792714905257377812) (lf 14295916691) (lf 14295916691)) (node (lf 3162439) (lf 118754235842630) (lf 3162439) (lf 3162439))) (node (node (lf 29139004465171) (lf 9150611967044938924060) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577257623) (lf 7453160220494521352200) (lf 16577257623) (lf 16577257623)) (node (lf 122060489179290) (lf 8191327228716233981974) (lf 122060489179290) (lf 122060489179290)) (lf 954848892238331932)) (node (node (lf 10805813397) (lf 1026919677798563892) (lf 10805813397) (lf 10805813397)) (node (lf 13624713411) (lf 7969876220142187741192) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1071944679626948640) (lf 66528037642343) (lf 66528037642343)) (lf 981890281211904064))) (node (node (node (lf 7158066364012550996100) (lf 837755296490422296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 1117002666804592712) (lf 12416589991) (lf 12416589991)) (node (lf 5167988804) (lf 8781559983183671934988) (lf 5167988804) (lf 5167988804)) (node (lf 3211535) (lf 855780693203468336) (lf 3211535) (lf 3211535))) (node (node (lf 253963) (lf 7822194192156302082076) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 81370840350740) (lf 117112082825364) (lf 117112082825364)) (lf 3342697)) (node (node (lf 954862087519248530) (lf 9150449846254446313516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576115739) (lf 6493974564656153624584) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018337) (lf 828759098794573850) (lf 53332690018337) (lf 53332690018337)) (lf 864785695783780396)) (node (node (lf 18143888220177) (lf 9150620987438333214772) (lf 18143888220177) (lf 18143888220177)) (node (lf 125907571876035) (lf 999873891047030792) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929895) (lf 7453277329477995986980) (lf 62129856929895) (lf 62129856929895)) (lf 1035937874518523976))) (node (node (node (lf 10000375941) (lf 1035926877187244056) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1026937269984608340) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 828747003763834900) (lf 1695947) (lf 1695947)) (node (lf 3244315) (lf 107764488405060) (lf 3244315) (lf 3244315))) (node (node (lf 2214731789) (lf 9150395794262824747036) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 6272523563778688778248) (lf 16174686353) (lf 16174686353)) (node (lf 48934106505241) (lf 7969714098252183502870) (lf 48934106505241) (lf 48934106505241)) (lf 109960223064088)) (node (node (lf 48930482233365) (lf 9150611975841031946284) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482925) (lf 828753600028393480) (lf 1482925) (lf 1482925)) (node (lf 15369789635) (lf 972862188887408666) (lf 15369789635) (lf 15369789635)) (lf 864790093830291508)) (node (node (lf 123708011454609) (lf 1116994970223034426) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 666609717644263436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974947) (lf 1071946878650482724) (lf 974947) (lf 974947)) (lf 1026937272601968724))) (node (node (node (lf 9739988966106397196292) (lf 1117004865827602456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26391299309580) (lf 136353669906516) (lf 26391299309580) (lf 26391299309580)) (node (lf 16174915729) (lf 8781370836397368541204) (lf 16174915729) (lf 16174915729)) (node (lf 3195179) (lf 972881979022819390) (lf 3195179) (lf 3195179))) (node (node (lf 1543675923) (lf 8412670146501176623132) (lf 1543675923) (lf 1543675923)) (node (lf 12416622741) (lf 666607516339306504) (lf 12416622741) (lf 12416622741)) (node (lf 136904298930377) (lf 101165136936982) (lf 136904298930377) (lf 136904298930377)) (lf 9329000472)) (node (node (lf 981886983751221386) (lf 109963242962996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362584096) (lf 792708305905909768) (lf 4362584096) (lf 4362584096)) (node (lf 125909249589412) (lf 101165807747104) (lf 125909249589412) (lf 125909249589412)) (lf 864793392365174842)) (node (node (lf 12013887651) (lf 9150593972437638709312) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 7453205258689818394636) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 7969903258232626429990) (lf 8121147479) (lf 8121147479)) (lf 704523)))) (node (node (node (node (lf 1204357) (lf 1117019160485757030) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 9150566955237920948296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 972878683977744396) (lf 58829979639883) (lf 58829979639883)) (node (lf 3293443) (lf 93465468256298) (lf 3293443) (lf 3293443))) (node (node (lf 81000834017446539126980612) (lf 1117018059967332376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 909828289731313684) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293511) (lf 972888577166475338) (lf 3293511) (lf 3293511))) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986675349635222) (lf 8781325793804024987656) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332690034767) (lf 828750302701420570) (lf 53332690034767) (lf 53332690034767)) (lf 1008892087766876188)) (node (node (lf 2214846491) (lf 1116991671688151092) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 909801896486158344) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 8781559994178788212768) (lf 62129454227529) (lf 62129454227529)) (lf 105562445267008))) (node (node (node (lf 2483101701) (lf 1026906483658555416) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 9150539935839179931724) (lf 11879620745) (lf 11879620745)) (node (lf 13758980293) (lf 5682272796012252938260) (lf 13758980293) (lf 13758980293)) (node (lf 3326223) (lf 909823886718713904) (lf 3326223) (lf 3326223))) (node (node (lf 1187979) (lf 774704904928591900) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 8781559987581718446100) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 10256524826167014998022) (lf 918828889097732140) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325083) (lf 7453205256490795139080) (lf 12819325083) (lf 12819325083)) (node (lf 53332622901280) (lf 909828290133966874) (lf 53332622901280) (lf 53332622901280)) (lf 94567328825388)) (node (node (lf 53330676293661) (lf 9150666023434607001652) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 5903624713299868942348) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957436235982) (lf 972878685588357156) (lf 131957436235982) (lf 131957436235982)) (lf 1117002668079775816))) (node (node (node (lf 13221666949) (lf 12080021528) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 14227783764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 7969687075554907602964) (lf 16040714443) (lf 16040714443)) (node (lf 3211553) (lf 12348883014) (lf 3211553) (lf 3211553))) (node (node (lf 3288604689) (lf 8412580074508629049372) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 7453115184498247565320) (lf 1482931) (lf 1482931)) (node (lf 53332287332377) (lf 747680006213517334) (lf 53332287332377) (lf 53332287332377)) (lf 116557292929048)) (node (node (lf 50031738724379) (lf 11543593004) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 7969741112153366380552) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 828753601639006240) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954862086377865268)) (node (node (lf 1008911880453062800) (lf 9150611983537613340730) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56629748359235) (lf 675616916899020812) (lf 56629748359235) (lf 56629748359235)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059)) (lf 1117009264881107028))) (node (node (node (lf 9740205143287027277830) (lf 1035944469373550616) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879686315) (lf 1035951066443415638) (lf 11879686315) (lf 11879686315)) (node (lf 16175079569) (lf 747678906701889556) (lf 16175079569) (lf 16175079569)) (node (lf 3178801) (lf 8191327250706466537534) (lf 3178801) (lf 3178801))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 12819308723) (lf 666607518621007880) (lf 12819308723) (lf 12819308723)) (node (lf 136354006204616) (lf 882787995034877974) (lf 136354006204616) (lf 136354006204616)) (lf 136348770959384)) (node (node (lf 15944730714125) (lf 918833287144243252) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575585) (lf 855785093397463048) (lf 12953575585) (lf 12953575585)) (node (lf 61029942616103) (lf 101165808025632) (lf 61029942616103) (lf 61029942616103)) (lf 102263910219834)) (node (node (lf 29140078338083) (lf 9150620994035402981440) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 7969732107153134878732) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023655) (lf 972868785957175334) (lf 2023655) (lf 2023655)) (lf 1035947770123173978))))) (node (node (node (node (node (lf 286725) (lf 1026943869403299936) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 828755799320117260) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121024600) (lf 909828291207708714) (lf 8121024600) (lf 8121024600))) (node (node (lf 352267) (lf 125351037157400) (lf 352267) (lf 352267)) (node (lf 11611185293) (lf 1117018059967332438) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069563076752) (lf 7453250299084138692628) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3162431) (lf 1071964470836248644) (lf 3162431) (lf 3162431))) (node (node (lf 12013723795) (lf 10469687324) (lf 12013723795) (lf 12013723795)) (node (lf 12416508055) (lf 6124994647185017716744) (lf 12416508055) (lf 12416508055)) (node (lf 51683154083914) (lf 909809593067552790) (lf 51683154083914) (lf 51683154083914)) (lf 810733704162213916)) (node (node (lf 17594132365324) (lf 8412670159695316156468) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526433) (lf 999900281473581064) (lf 12953526433) (lf 12953526433)) (node (lf 1108016365720846502) (lf 7453367399271520305184) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102263910383674))) (node (node (node (lf 1597575) (lf 131950724382826) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 8855464086054305038408) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 7453367388276404027404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3260681) (lf 1071950177185366058) (lf 3260681) (lf 3260681))) (node (node (lf 7527046280383705464964) (lf 868376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1117015860944126048) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 7453340371076686266388) (lf 119311307530437) (lf 119311307530437)) (lf 3342667)) (node (node (lf 117108525670547) (lf 7379508371979579588652) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 693629114103578632) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 720660609754202138) (lf 123710025195727) (lf 123710025195727)) (lf 1080949681536499740)) (node (node (lf 4228112411) (lf 8412724202890844700724) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 7969903241739952013320) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 1071944679627227168) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 954873081494143048))) (node (node (node (lf 2483200005) (lf 810742494416699416) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 9150611993433217990732) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 675621312663830548) (lf 1695823) (lf 1695823)) (node (lf 3162391) (lf 8191327243009885143088) (lf 3162391) (lf 3162391))) (node (node (lf 1695883) (lf 7527082315773431414812) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 16643981418) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 7010456384819777716246) (lf 48934106603593) (lf 48934106603593)) (lf 85770966892568)) (node (node (lf 18143619768341) (lf 94565114232876) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581243) (lf 828752500516749320) (lf 1581243) (lf 1581243)) (node (lf 15101272225) (lf 7969849208440028119066) (lf 15101272225) (lf 15101272225)) (lf 1035922481624170540)) (node (node (lf 87046200935750735069642768) (lf 8265042167208377647162) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 828743704692031500) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407076245678) (lf 909817289648947236) (lf 131407076245678) (lf 131407076245678)) (lf 112159515033676))) (node (node (node (lf 319495) (lf 109956934729752) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 9150611997831264501844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101190345) (lf 828750302298767380) (lf 15101190345) (lf 15101190345)) (node (lf 3162407) (lf 999917876880851032) (lf 3162407) (lf 3162407))) (node (node (lf 10805715081) (lf 900805694495195164) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 5903624711100845686792) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 7453277321781414592534) (lf 53332287234073) (lf 53332287234073)) (lf 119856096296984)) (node (node (lf 120407060603027) (lf 9150449850652492824628) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 765686708141637640) (lf 12953575611) (lf 12953575611)) (node (lf 57181383442468) (lf 8781397864592202580000) (lf 57181383442468) (lf 57181383442468)) (lf 1035926879402246196)) (node (node (lf 2886000675) (lf 9150503900445091135552) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 693631313126834188) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023603) (lf 882796791127900198) (lf 2023603) (lf 2023603)) (lf 125353654517846)))) (node (node (node (node (lf 548875) (lf 123154631311456) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 9150539933640156676168) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 765688909446594572) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905708208312) (lf 7453340383171314171946) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1400971) (lf 704536) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 136347495776342) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 792714902975676436) (lf 6107619411) (lf 6107619411)) (node (lf 3309887) (lf 972888576092618822) (lf 3309887) (lf 3309887))) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 7010438362724686807048) (lf 12819161239) (lf 12819161239)) (node (lf 122610245001371) (lf 7969903249436533407766) (lf 122610245001371) (lf 122610245001371)) (lf 900805696709787676)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 7453340364479616499720) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 909815090625691680) (lf 62129454243941) (lf 62129454243941)) (lf 918839886428602432))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 8855473093253559795784) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 76972793839628) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3244301) (lf 101166881767472) (lf 3244301) (lf 3244301))) (node (node (lf 253969) (lf 7084324429206577840156) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708356) (lf 909808493555925012) (lf 118761551708356) (lf 118761551708356)) (lf 3318163)) (node (node (lf 117110136283269) (lf 9150395803058917769260) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 693629116385280008) (lf 16711622837) (lf 16711622837)) (node (lf 15034212558) (lf 7453232287984164061210) (lf 15034212558) (lf 15034212558)) (lf 10470121500)) (node (node (lf 6375858207) (lf 1026919678201331764) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 8191327221019652587528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 60480320782378) (lf 7453250307880231714852) (lf 60480320782378) (lf 60480320782378)) (lf 1008916276754251848))) (node (node (node (lf 10000343173) (lf 900818886352863256) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9150666036628746534988) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 675621314945531924) (lf 6375989319) (lf 6375989319)) (node (lf 3293463) (lf 104465953521726) (lf 3293463) (lf 3293463))) (node (node (lf 927837190414745734) (lf 8486313007608072929308) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16174686381) (lf 5682227753418909384712) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 828750302432985110) (lf 66526963769431) (lf 66526963769431)) (lf 98965375057944)) (node (node (lf 48930482233367) (lf 9150593961442522431532) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581237) (lf 738665112659066888) (lf 1581237) (lf 1581237)) (node (lf 7181475939) (lf 7969903251635556663322) (lf 7181475939) (lf 7181475939)) (lf 1116987274648551468)) (node (node (lf 106113677893777) (lf 8265096210403906191418) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 7453151215494289850380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584153648) (lf 7969903257133114802212) (lf 7584153648) (lf 7584153648)) (lf 116557561380948))) (node (node (node (lf 1368199) (lf 109958276907032) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1117009263874359380) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174915785) (lf 7969714097152671875092) (lf 16174915785) (lf 16174915785)) (node (lf 3309863) (lf 1071978769453793374) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 918820093004709916) (lf 1319057) (lf 1319057)) (node (lf 29140413874196) (lf 828743704423596040) (lf 29140413874196) (lf 29140413874196)) (node (lf 123709622493385) (lf 909828289865531414) (lf 123709622493385) (lf 123709622493385)) (lf 125353654517784)) (node (node (lf 981870491076804746) (lf 900818887292551220) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 765686710423339016) (lf 1581121) (lf 1581121)) (node (lf 15369781444) (lf 7453277327278972731424) (lf 15369781444) (lf 15369781444)) (lf 1116991672695062580)) (node (node (lf 12013838499) (lf 12885606464) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 828750301761896460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135255098540210) (lf 972868784883286054) (lf 135255098540210) (lf 135255098540210)) (lf 136348770959446)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018060974129252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1035937872303800392) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 792710507210866700) (lf 50033081294923) (lf 50033081294923)) (node (lf 3227907) (lf 7969876238833885413418) (lf 3227907) (lf 3227907))) (node (node (lf 42334217805837) (lf 1035951066443415576) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 9150593986731289870426) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 855785094202769428) (lf 14698569923) (lf 14698569923)) (node (lf 3211591) (lf 1071975465952673862) (lf 3211591) (lf 3211591))) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096216887446) (lf 7969669054559328321544) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 120410617757850) (lf 972859989864153110) (lf 120410617757850) (lf 120410617757850)) (lf 85770967367708)) (node (node (lf 10805813389) (lf 1035926877187522612) (lf 10805813389) (lf 10805813389)) (node (lf 14161584323) (lf 8191237149027105013768) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 7969903254934091546656) (lf 62129454243913) (lf 62129454243913)) (lf 1026926277485690944))) (node (node (node (lf 1089541) (lf 900805692213133336) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 9150666034429723279432) (lf 11879637129) (lf 11879637129)) (node (lf 5167988748) (lf 8191327223218675843084) (lf 5167988748) (lf 5167988748)) (node (lf 3244303) (lf 882802288686039088) (lf 3244303) (lf 3244303))) (node (node (lf 647199) (lf 8264916049926136627228) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 1117018059967381604) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761551593620) (lf 7969903248337021779988) (lf 118761551593620) (lf 118761551593620)) (lf 3285391)) (node (node (lf 954862087049461892) (lf 105564659515436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 828750301493461000) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510329944) (lf 7453277323980437848090) (lf 6510329944) (lf 6510329944)) (lf 900814492802809900)) (node (node (lf 35736342732825) (lf 126455917625396) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 1071931485487693832) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897103) (lf 7969786163542802956324) (lf 62129856897103) (lf 62129856897103)) (lf 1035937874786959432))) (node (node (node (lf 11074117765) (lf 98963160465432) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1035944469373567060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 7010456383720266088468) (lf 1827023) (lf 1827023)) (node (lf 3277083) (lf 111063023042630) (lf 3277083) (lf 3277083))) (node (node (lf 3288473613) (lf 98966515908636) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 828739306377019400) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 720658410730946582) (lf 66526426882073) (lf 66526426882073)) (lf 109960491499544)) (node (node (lf 48929945329673) (lf 125355869110316) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482909) (lf 7231871349203642138632) (lf 1482909) (lf 1482909)) (node (lf 15369789603) (lf 738678304516898848) (lf 15369789603) (lf 15369789603)) (lf 900818890849321012)) (node (node (lf 105563922071696) (lf 8486484160886587736122) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670172896167501956) (lf 8781316788803793485836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974931) (lf 765703200816054310) (lf 974931) (lf 974931)) (lf 1035944471588290644))) (node (node (node (lf 79791760533807327459983364) (lf 116554004594712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741830492172) (lf 1117012562409111638) (lf 24741830492172) (lf 24741830492172)) (node (lf 16175079625) (lf 738671707447132180) (lf 16175079625) (lf 16175079625)) (node (lf 3244331) (lf 104460584534078) (lf 3244331) (lf 3244331))) (node (node (lf 1812111379) (lf 8486457122796149047324) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 7453151213295266594824) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454554312) (lf 1071957876451164182) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 131950455947288)) (node (node (lf 1286173) (lf 7822338320538517733428) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 7453277314084833198088) (lf 4362469408) (lf 4362469408)) (node (lf 15369535652) (lf 909828290536620064) (lf 15369535652) (lf 15369535652)) (lf 900822189384204346)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 7969714092754625363980) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798679) (lf 8191264187117543702566) (lf 7986798679) (lf 7986798679)) (lf 1138774)))) (node (node (node (node (lf 1335429) (lf 1117019160754192486) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 119860189937736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99739700883462732043010058) (lf 101164465848332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3318163) (lf 1071950177185087530) (lf 3318163) (lf 3318163))) (node (node (lf 81000834017453136398098442) (lf 15301640216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 972878684514615316) (lf 48384216547396) (lf 48384216547396)) (node (lf 3342663) (lf 999917871512141912) (lf 3342663) (lf 3342663))) (node (node (lf 46732801187861) (lf 1116978477548781596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287171734) (lf 5903651732698609958920) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909938767) (lf 7010483408616565243930) (lf 52232909938767) (lf 52232909938767)) (lf 1026906486276390940)) (node (node (lf 2214846487) (lf 12080300084) (lf 2214846487) (lf 2214846487)) (node (lf 1017928978064244931) (lf 972852292208869384) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500738633) (lf 8191327234213792120864) (lf 66527500738633) (lf 66527500738633)) (lf 1080969473014235200))) (node (node (node (lf 4630585349) (lf 1035913683047514136) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 116561923440716) (lf 12416491657) (lf 12416491657)) (node (lf 13758980237) (lf 5903633724897170210836) (lf 13758980237) (lf 13758980237)) (node (lf 3178773) (lf 972874282441424944) (lf 3178773) (lf 3178773))) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 1117019159479009382) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 972858890352525332) (lf 52232641372183) (lf 52232641372183)) (lf 9059893259)) (node (node (lf 84023517438318590189256710) (lf 9150503889449974857772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824091) (lf 7969714090555602108424) (lf 12550824091) (lf 12550824091)) (node (lf 6510280736) (lf 972878684917268506) (lf 6510280736) (lf 6510280736)) (lf 981879286095626284)) (node (node (lf 53328528744465) (lf 131953475846196) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840344261) (lf 6051198665889813790732) (lf 125907840344261) (lf 125907840344261)) (node (lf 131957436235950) (lf 101166076461092) (lf 131957436235950) (lf 131957436235950)) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 1116994970222805016) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 9150566961834990714964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 8191048004439824875540) (lf 16040845519) (lf 16040845519)) (node (lf 3244321) (lf 130854232637510) (lf 3244321) (lf 3244321))) (node (node (lf 9731940489) (lf 9150449837458353291292) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 7969624018563054534664) (lf 1532083) (lf 1532083)) (node (lf 66526426865737) (lf 7453232285785140805654) (lf 66526426865737) (lf 66526426865737)) (lf 116557561364504)) (node (node (lf 85231410240267290920763402) (lf 9150666019036560490540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 747672311913824264) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 747685503771656224) (lf 1876069) (lf 1876069)) (lf 98965106901044)) (node (node (lf 123158188531856) (lf 9150666026733141884986) (lf 123158188531856) (lf 123158188531856)) (node (lf 47834058006599) (lf 5903651734897633214476) (lf 47834058006599) (lf 47834058006599)) (node (lf 679987) (lf 972878685722574886) (lf 679987) (lf 679987)) (lf 14228185172))) (node (node (node (lf 13490004101) (lf 1080980466318344216) (lf 13490004101) (lf 13490004101)) (node (lf 11611234469) (lf 123152416637014) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069697327304) (lf 7453232284685629177876) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3211569) (lf 909834881834991684) (lf 3211569) (lf 3211569))) (node (node (lf 10403094675) (lf 1008892084881113116) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 8781316786604770230280) (lf 12416606359) (lf 12416606359)) (node (lf 136354476007624) (lf 7453367393773962166294) (lf 136354476007624) (lf 136354476007624)) (lf 1105944)) (node (node (lf 18143888187405) (lf 9150503893848021368884) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 882806691161735176) (lf 106115691389105) (lf 106115691389105)) (node (lf 65427989127207) (lf 1071957877122252832) (lf 65427989127207) (lf 65427989127207)) (lf 981886982677020730)) (node (node (lf 55528894341157) (lf 126456722931776) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 738667311682322444) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929)) (lf 1035947770391609434))))) (node (node (node (node (node (lf 548869) (lf 1026943869671735392) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 9150503904843137646664) (lf 12148056227) (lf 12148056227)) (node (lf 396356904081195016) (lf 765688907164893196) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 136905775325369) (lf 972878685991010346) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 614411) (lf 126450683002904) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 15301640278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 7969759133148945661972) (lf 1728595) (lf 1728595)) (node (lf 3211583) (lf 972885278631592004) (lf 3211583) (lf 3211583))) (node (node (lf 14161207443) (lf 9150566931048665137180) (lf 14161207443) (lf 14161207443)) (node (lf 16577405079) (lf 6272568599774962565128) (lf 16577405079) (lf 16577405079)) (node (lf 51683154083866) (lf 972859988790263830) (lf 51683154083866) (lf 51683154083866)) (lf 837755301926486044)) (node (node (lf 88521223397525) (lf 8486457135990288580660) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953460897) (lf 101164197412872) (lf 12953460897) (lf 12953460897)) (node (lf 130857387704486) (lf 8191237162221244547104) (lf 130857387704486) (lf 130857387704486)) (lf 1080966174479351866))) (node (node (node (lf 1204363) (lf 136348770959466) (lf 1204363) (lf 1204363)) (node (lf 1433767) (lf 9150611991234194735176) (lf 1433767) (lf 1433767)) (node (lf 927853687049044106) (lf 882782499758440460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3293449) (lf 909828291610361904) (lf 3293449) (lf 3293449))) (node (node (lf 7527046286980976582794) (lf 16107044888) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 15033253984) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 855765300040679444) (lf 119311307530389) (lf 119311307530389)) (lf 3227993)) (node (node (lf 117110136283283) (lf 7822230229749414133804) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581241) (lf 7453178234893030866952) (lf 1581241) (lf 1581241)) (node (lf 123160269373646) (lf 738675005982015514) (lf 123160269373646) (lf 123160269373646)) (lf 1080949681804935196)) (node (node (lf 6375596059) (lf 8486511179185817124916) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 8191264170624869285896) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 747687702794911780) (lf 61030076604459) (lf 61030076604459)) (lf 109960223178824))) (node (node (node (lf 4630683653) (lf 954857684640038936) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 125358016593996) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 7453160227091591118868) (lf 5302214727) (lf 5302214727)) (node (lf 3211543) (lf 972874283515314224) (lf 3211543) (lf 3211543))) (node (node (lf 1433735) (lf 810733700605444124) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 136355548954736) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 693636810684973078) (lf 66526426882133) (lf 66526426882133)) (lf 85771235328024)) (node (node (lf 13745439023113) (lf 1116987273641639980) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532085) (lf 738665110377365512) (lf 1532085) (lf 1532085)) (node (lf 123709958062240) (lf 882790194058133530) (lf 123709958062240) (lf 123709958062240)) (lf 94567328989228)) (node (node (lf 87046201075363972919820304) (lf 9150485882748046737466) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 7010429357724455305228) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974385) (lf 972867685371658276) (lf 1974385) (lf 1974385)) (lf 1080976070084001868))) (node (node (node (lf 581639) (lf 1008916274136809496) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 16174932169) (lf 7010483405318030360596) (lf 16174932169) (lf 16174932169)) (node (lf 3211559) (lf 118759604682840) (lf 3211559) (lf 3211559))) (node (node (lf 11879456905) (lf 9150485866255372320796) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 6124985639985762959368) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 7969786155846221561878) (lf 66526963769369) (lf 66526963769369)) (lf 123154362794008)) (node (node (lf 120409073885339) (lf 105565196386356) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 7453250292487068925960) (lf 12953575599) (lf 12953575599)) (node (lf 55531914428452) (lf 765699902281170976) (lf 55531914428452) (lf 55531914428452)) (lf 1035926879670681652)) (node (node (lf 3422871587) (lf 9150539929242110165056) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 7453178237092054122508) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859795) (lf 7453367402570055188518) (lf 1859795) (lf 1859795)) (lf 126452897726550)))) (node (node (node (node (lf 286739) (lf 1117015861950873696) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 116561655005256) (lf 15369347237) (lf 15369347237)) (node (lf 14564270217) (lf 828759097855049740) (lf 14564270217) (lf 14564270217)) (node (lf 3162371) (lf 855777394668585002) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 1117012562409111576) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 868438) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7453277320681902964756) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 111057654333510) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 8486529180390187106332) (lf 1220629) (lf 1220629)) (node (lf 16577454247) (lf 7231799291609604079624) (lf 16577454247) (lf 16577454247)) (node (lf 122060489244874) (lf 8191264178321450680342) (lf 122060489244874) (lf 122060489244874)) (lf 918820095219302428)) (node (node (lf 10537361549) (lf 981883680853770292) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 882780298453483528) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 972865486348402720) (lf 66527500755045) (lf 66527500755045)) (lf 954868683447631936))) (node (node (node (lf 1597587) (lf 774704900767711256) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 9150620998433449492552) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 7969903243938975268876) (lf 1679437) (lf 1679437)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453))) (node (node (lf 385041) (lf 7379472334386467536924) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 8855473108646722584676) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 972858889278636052) (lf 118761551708308) (lf 118761551708308)) (lf 3342687)) (node (node (lf 810733704834072708) (lf 7084387488397454164012) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711688377) (lf 6051252706886319079432) (lf 16711688377) (lf 16711688377)) (node (lf 14967062734) (lf 765696603746287642) (lf 14967062734) (lf 14967062734)) (lf 810742500255236140)) (node (node (lf 1318945) (lf 9150611980239078457396) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 972852293282758664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 58830449360938) (lf 7969759141945038684196) (lf 58830449360938) (lf 58830449360938)) (lf 1008916277022687304))) (node (node (node (lf 11074084997) (lf 1008905279020367896) (lf 11074084997) (lf 11074084997)) (node (lf 25841543503907) (lf 136353133035596) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731143) (lf 5903651739295679725588) (lf 7449731143) (lf 7449731143)) (node (lf 3162395) (lf 107764488126532) (lf 3162395) (lf 3162395))) (node (node (lf 1187857) (lf 810733701947621404) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 5903588682303826657288) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348761) (lf 720658408449245206) (lf 53332287348761) (lf 53332287348761)) (lf 102263909990424)) (node (node (lf 48929945346057) (lf 123156845821996) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581229) (lf 6272640657369000624136) (lf 1581229) (lf 1581229)) (node (lf 7181492323) (lf 909811794104107034) (lf 7181492323) (lf 7181492323)) (lf 1116987274916986924)) (node (node (lf 123705863938193) (lf 9150539925943575281722) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 7969660049559096819724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175194289) (lf 909817291662245924) (lf 16175194289) (lf 16175194289)) (lf 981901276059746388))) (node (node (node (lf 1122313) (lf 1117002666804314136) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 14227947604) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079629) (lf 8191075026037589147668) (lf 16175079629) (lf 16175079629)) (node (lf 3326247) (lf 130854232637544) (lf 3326247) (lf 3326247))) (node (node (lf 1450129) (lf 9150503880653881835548) (lf 1450129) (lf 1450129)) (node (lf 3557064724) (lf 7010429355525432049672) (lf 3557064724) (lf 3557064724)) (node (lf 136904298930389) (lf 972878684648833046) (lf 136904298930389) (lf 136904298930389)) (lf 126452897726488)) (node (node (lf 981886983818403978) (lf 8265042163909842763828) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 35738356162593) (lf 828759097586614280) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369781412) (lf 7969786161343779700768) (lf 15369781412) (lf 15369781412)) (lf 1116991672963498036)) (node (node (lf 15235063971) (lf 9150566950839874437184) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 7010483400919983849484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 91266445000742) (lf 2023543) (lf 2023543)) (lf 704519)))) (node (node (node (node (lf 1106053) (lf 15301959780) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1117002666804428872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 101164465569804) (lf 50032947060803) (lf 50032947060803)) (node (lf 3252619) (lf 909820588183830570) (lf 3252619) (lf 3252619))) (node (node (lf 80999653353768227677749252) (lf 1117015860944044056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 882806691967041556) (lf 14698569875) (lf 14698569875)) (node (lf 3227975) (lf 122052770775110) (lf 3227975) (lf 3227975))) (node (node (lf 46731190542357) (lf 1035913683316555804) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287270054) (lf 8191029983444245594120) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826911) (lf 999881587628425238) (lf 1826911) (lf 1826911)) (lf 85771235803164)) (node (node (lf 10537312397) (lf 98963160743988) (lf 10537312397) (lf 10537312397)) (node (lf 15235326147) (lf 882780300735184904) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 8191264183819008819232) (lf 66527500755017) (lf 66527500755017)) (lf 1035933476472012864))) (node (node (node (lf 872488965) (lf 85767678558232) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 136352864600136) (lf 12416508041) (lf 12416508041)) (node (lf 42336164282380) (lf 972854492306014220) (lf 42336164282380) (lf 42336164282380)) (node (lf 3260687) (lf 7453367408067613327408) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 8412490002516081475612) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 15301689444) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 8191264177221939052564) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 9150485875051465343020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 32439015923739) (lf 7231844327605877866504) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332622901280) (lf 7969786158045244817434) (lf 53332622901280) (lf 53332622901280)) (lf 954857688331354156)) (node (node (lf 53328528777241) (lf 1116991671688314932) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 5534689831825006821388) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058063) (lf 792723701350400036) (lf 132507192058063) (lf 132507192058063)) (lf 1080973870792310856))) (node (node (node (lf 13221601413) (lf 1080962874132037656) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1080980466318360660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 693635711173345300) (lf 1958095) (lf 1958095)) (node (lf 3293467) (lf 118759604551750) (lf 3293467) (lf 3293467))) (node (node (lf 2214731785) (lf 9150422815860589019164) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 7231754255613330292744) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 7453223278585886048278) (lf 53332287332425) (lf 53332287332425)) (lf 112159246352408)) (node (node (lf 48930482233353) (lf 9150620983040286703660) (lf 48930482233353) (lf 48930482233353)) (node (lf 1417373) (lf 747672309632122888) (lf 1417373) (lf 1417373)) (node (lf 15504007363) (lf 7453223284083444187168) (lf 15504007363) (lf 15504007363)) (lf 918833289358835764)) (node (node (lf 123156108116112) (lf 9150566947541339553850) (lf 123156108116112) (lf 123156108116112)) (node (lf 43435608825923) (lf 675616914617319436) (lf 43435608825923) (lf 43435608825923)) (node (lf 974899) (lf 7453250308979743342630) (lf 974899) (lf 974899)) (lf 116557561544788))) (node (node (node (lf 9740205138888510980100) (lf 1008922871206674456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26391299260428) (lf 14630469718) (lf 26391299260428) (lf 26391299260428)) (node (lf 15101141137) (lf 7453223277486374420500) (lf 15101141137) (lf 15101141137)) (node (lf 3260715) (lf 7969903271426765963326) (lf 3260715) (lf 3260715))) (node (node (lf 1812127763) (lf 8855392004271011168284) (lf 1812127763) (lf 1812127763)) (node (lf 12148056213) (lf 7969660047360073564168) (lf 12148056213) (lf 12148056213)) (node (lf 123159866671304) (lf 855766397270605846) (lf 123159866671304) (lf 123159866671304)) (lf 131950724382744)) (node (node (lf 18143888236565) (lf 918833285802065972) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575609) (lf 7969786148149640167432) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455)) (lf 918836587893719098)) (node (node (lf 8338730055520019054755) (lf 9150611986836148224064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 720652913172807692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130791) (lf 909818391173873702) (lf 16712130791) (lf 16712130791)) (lf 1008926172627337306)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269638) (lf 9150593976835685220424) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99740291233317385788735498) (lf 1071957875780075532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178761) (lf 7969903260431649685546) (lf 3178761) (lf 3178761))) (node (node (lf 112710479093893) (lf 1117019159478976536) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 9150612004428334268512) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 999900282278887444) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162443) (lf 1071975465952804952) (lf 3162443) (lf 3162443))) (node (node (lf 83417800140907063963435012) (lf 10469851164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989973884518550) (lf 6272586614173472079880) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105784551419033653416149022) (lf 720660607472500762) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1035913685262712860)) (node (node (lf 4228128799) (lf 8412697181293080428596) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 999873890375745544) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 972865487422292000) (lf 66528037642313) (lf 66528037642313)) (lf 12886007872))) (node (node (node (lf 1409392645) (lf 1080949679992307736) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 1117004865827684428) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 6124994653782087483412) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195157) (lf 96764003139632) (lf 3195157) (lf 3195157))) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 9150666050922397696102) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 4353854988144777773126) (lf 999880488116797460) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 94567060045835)) (node (node (lf 10256777031044749778950) (lf 112161729380396) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550758555) (lf 8191075019440519381000) (lf 12550758555) (lf 12550758555)) (node (lf 15101321433) (lf 999900282681540634) (lf 15101321433) (lf 15101321433)) (lf 1008900883859898412)) (node (node (lf 53330676293657) (lf 136351522422836) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 6124985642184786214924) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080995317645164718) (lf 1071957877390688292) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 981896878281670732))) (node (node (node (lf 1105927) (lf 1116998268757737496) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 119860995244116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893214409) (lf 693635713455046676) (lf 13893214409) (lf 13893214409)) (node (lf 3277089) (lf 972888582535184458) (lf 3277089) (lf 3277089))) (node (node (lf 10805715085) (lf 105563585773596) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 630578721601978376) (lf 1466531) (lf 1466531)) (node (lf 48933972287513) (lf 7969741119849947774998) (lf 48933972287513) (lf 48933972287513)) (lf 9060401176)) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 6494019600652427411464) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 55531981545509) (lf 7453232291282698944544) (lf 55531981545509) (lf 55531981545509)) (lf 981883684142137396)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 6272586616372495335436) (lf 56630151028807) (lf 56630151028807)) (node (lf 64877763379250) (lf 101166210678822) (lf 64877763379250) (lf 64877763379250)) (lf 119855827861590))) (node (node (node (lf 900799099506311300) (lf 1117009263874179096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234445) (lf 1117015860944044118) (lf 11611234445) (lf 11611234445)) (node (lf 1008919579920498832) (lf 747678908983590932) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3244337) (lf 972885277557702724) (lf 3244337) (lf 3244337))) (node (node (lf 12013707411) (lf 1026906483659030556) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 5682272789415183171592) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454554312) (lf 8191237156723686408214) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1138712)) (node (node (lf 17594132414484) (lf 112162266251316) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691389089) (lf 101164197134344) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 855771894828744736) (lf 57731273252903) (lf 57731273252903)) (lf 1008908580441292858)) (node (node (lf 55528894275589) (lf 1116998268758081600) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745221) (lf 6272640659568023879692) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528373178456) (lf 7453277332776530870314) (lf 66528373178456) (lf 66528373178456)) (lf 119856096428122))))))
set_option maxRecDepth 524288 in
private def p26170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f960728ec7069e22e27d2c36f01b60cd41478fe51bb51946042865f0cb61ad435d86770ca23e927f2c085047a36a40f182690ce2096a797cf2f0ce539c6134823d1b8119b66e0823d1c9118e6146823d1b8239e41348f3b0c3715fc73843e39b5a08f470240b981aa01940f08041043219b435686390c36193405c801502820f8c70b4fa780ca08f47d38dac9fc734a411e8d3a9fc315fc6824f7b834a01947bd46459b5208f46ed462381ee068c06c861f0c461ae435b86450cba3e6475181c49fbf15140ec4f9181063e427a3c0850112096c12c81e304ce3d1c6d44fdd810605d40c8815d01ea311a7edc54103ad3f662a081d887cb0f9471d4f9182c6195632a825a9ee715042964efb9da614b232acf730ca91a36356868c8d130a6403281a51f223bec33486b70d113f5e0d48f0c8d4b1a3c352464f8d72193a7eac08101aa09bc02080969fa71adc35d86630cd219f4101821b1fa3163415e4fcf81e6051409d4fcd81163efa7e5c0fd00653d767ae825a9d6702347594eb980a23ae27e4c2ab0b893f1e13780d51df13f1629880dd009601a40e38175014611ac03f4fc380ca086a31bc63701713e160328f848c2f019430b4fc1891a3ad27dfc0ef1f7b11540664fbb858e03327dcc2c90199190e35a86429f6f02147a846938d26187a7dac17503a93d061c88f409f6703bc0664fb185263bea7d6c0ef1f593ebe34a86a18d761a827d6c08d053e0332214c08f08513ca607581d68d2f0e240ea463581723ca409e4631817218c431a86b90d6e187c34b8075000e0fa2216c08f08593eae03682a10199199630f86b90cca3bea7d4c4550a5d3e9e0f082189f4b096c007815c9f4700dc04d4fa19eaa19d27cfc0d9088e1a2a7cec0d9089a15fc345463b8c7602e27cdc0b90c621ae430f80769f3301840a5813c9e83169c20f468b87fa01847a043638d6a1a2c1b14f7582963dd27cbc631017124be19a892e9dff3bfc10d4f9580b23b2a7c7c0611f1d3e4e14c8f0c9f230cd41af407b80c201ea7c7c03b00e53e360a580d7051a3c327c5c0611de93e261b782c09e1b018479a86ad0cda086400780051e193cd603086270c9a3cd27c3c6b50d153c3e05c8f0f03913e1607b81a3010a0cd40ae8f7b0c92194a78ac01501723c543094f838d5a19e27c0c0fb028701ac0a14657834a020c32b469d8d1e1a7232bc35f02ba1a3435686568c6718cc05c4f17866a02e478b815c9eff022c07881709efb3d5c0e14f7b81ee04ea7bcc48d0a32141a7bbc2a306d5095604282549eeb018406b819d038604ec324865c9ee71ad433b4f718cf21ab43174f6f811203841408f469edb122c270849e9ed718e405c4ed585b20baa338c6711daa0aea19cc2d906713da6119831e9ecf08bc18f4ef381be3bca7b2c45701993d8e06e88b89ec30dfc7634f5f85b20ba27aec0b91e2a19ca7adc6b90ce108860f2858104413d6635b86689eaf19747aac6b70c453d260328f489ea7052c0e14f5180c602e479481409e9f03b47a6c54503b93d2e3398f2f05793b460268ed09e9300e4039462b8d7618aa77bcef705793d1e02a80a08c2f02e431a86170cd2087a79dc08500ca079479d82570cce3d1635d86729e4b019479d490f833605e405c80990c621ae431448b98112012c050461d917223340fe890e8c23199433686110c3a187c34d8f249e8718d405c4f41817218c431a86110c2e187c34b8f259e4a01da79fc6b70d2d3cf633686ad0d353cee0f2821a9e7306440ea4f37872212f41f74f3580e6000c09d42bf857e02e2799c0971e630aec3158f2f8d7619f2796c08f08a60332795cf2901713c9e79380b88c931adc3244f298c921adc31a4f278c6e3b3409d42bf8c720afc341c61d0d053c9600383ea9de702240c88ef29e471ae43224f2180c600ec06b814b1deb01cc05c8ef50c3d3c7e35a86549e0b019478280b89e133c243324f1d834604ea78dc6b90cc93c6635d86508d271ae43494f178ca23c5635d86329e27195435a86a29e0b3c1431c4f1181723c3e77a865882df022c0b7464b8c961ad43354f0d827601cc785c6451e131ae430f4f078cb618fe35d863e9dfb023477e4f0584323c0e30e866c9e0315342d44eff8cda02e430e86389dfb0aa41304efb83ca086277cc2bb1def02e433d8ef58d7218c2779c053014105ce04581729de3115c2e24eef877612b2776c1b70a6d3bae2f885970bfd3ba60ad817e865317e4194860a897f17d41f084be9dcf0dac065852c8c1b17e43064ee5837e14da771c1ed00653b860dd83728c1b0cbc3064edf805a00bc2ad4edd85520972242c2a704bd11f623e80c109093b6e00d802f079d09f60f5827d04b93b6607d812e9daf199476ac6b90cf51a1635c86849da703040eb4ed180d2039403f4ecf8d323b3635a864a83df0314064803283db07b40f785ec9d970bd40974ec980d203b4207807e9d8f03940ea4ec588ba0332761c0e503ad3b060728069081a01fa354c6b90d513afe05e81da9d7b084c2ba4eb7811e0e4c75b4ebb8a8611542954eb980d203a4205807e9d6f10ec22984249d6b10642824eb385560982758c1f104b916b620c85ac8a131064284447788ca11dc0664eaf8be63ab626a86029d57042c0b64ea98922124c0194ea78c06175c1744ea585721732751c519091a1412138c2b904e1) (q (ReplayFast.packedGroup 6 0x7a66048d6906de34c40bc8fed02470a3406a804104de3cca05ccf4719f234c410d8c09017238341f18b67024638120f3c0ed08fd048e01b80d5034a020c14680650246199c781862b0c4e3dac03b844507e2079c6d68f95013210bc076847f0a8a387c2028e2283cf00dc06a8f030c4e01dc33386190c56078413782030d660e9c2194123834a0a3410c821f001e07a40f381e11b5a3e540918f811909048e01b80d501060a34032857d0c663d0c315863f1e323d5404c815d02be01dc03981551ebe048c24583a5093915f601b80d51ce2187c310864f0c7e05740af8f5f0afa048a7e2c5530f3600ca738ce7100ed3e560ba817b1f2a32121f1c3e301aa0a3402081e104de08643338f1b0c5619ec04b82bb02ea0db476340b99c1a0c546708083034a03dc05c8b67006e03541468f0d028e053c6428e1f1f8a087c78185450c4e01dc1f884f70956384c2018e229f8b388c2bf8e1681730a3411e80b91b593e5607d8f9499f33d1c0f2828d043633e45f38fa784d63e9612b86751f1b3d647d84cf983ca0a3418e825b04ae0cd41358c2084373d1c10d8e3087af052c78e421b84363d1c67c8d311c1a2d9c1eb8d6906de3ff464286b50bbf3e0467043d79c1a06940418e21190a03d41eb81e903ce07846d680551fde05d42ef81551c0a387c06f8545064e0772738c3df1c2d177e01c80f51c1a06941468ff30c3e18843278f1b0c7e057c10f81210afb122c2ef857d1c450f5e7108c850072036414680650432199c78186271ed601dc30983d71c2d38860298ff099f33d1c10d8e211ce22e346c086b50cca33e47c08ca48d0f096c7a286869ce307941468fb10cce19ac7a28f8704b60cd4690836f033e0d82710c1e5051a037c7108fb10cce3d1412b826704d2350c6e04e2181be07941468fb10cce3d1412d8257066a099c1348d291a87015431cc1950141086e7a38e310c723d1c10d8d691c1a3814698808301b6066c1b7828d00ca08f46d681e1043219ac781865f1ed611147e98e211f1a14b210dce710436350a7d1c0f50ca939c60f2828d1f62199c7a2825b04ae0cd473846399e8e18e4718ce311a6a37fc7cfc2951f330cd40f285e584b60c7633a8f5904310c5618a85e5063918e602580dd1e8e18e46988e0d1fca05d403f8f9907e20a340588eb91c26388c70b838d0afe3cf610f8f3d07d53e667fc8c8501ea38140d28083051a01947d386671e063c647b5815f1fa6140475d8e208c733d1c14681e51f62199c7a2825b04ae09a431c83351fc53d1e6968de31bae376419a8295034a3d1c601826b04b20d8e1b186769e8f34b46f181a51bae0a5419a8dd91f322d647cf8d5f06de0d7c3438f4504b6003c32b817501c63d1a7cfcd2d034a0cd47d18f9f032231f27cfcd2d066a06947cf8fa381be0a540ea8f4706da19dc7c3835e9f3f00e469680f501be03640d28295066a05d40ae86570ca60db47aa81dd00e605547cec5451be53e666968de31bae37647d28d5f032a3f92338c28b0ce13cce0408f329f2f02047e34f8d81123f1277fc0651dfd243e069890e9f13021c7cf4f41851a3e72308c0670c213c860ce8f208cab0a5432a4f3b851e3e2279bc0871e81088603382208d77112479b46b9833a3f3a35bc19d1f311ad60ce8f8c8d6702047d146b185263cea03bc06100ed01ce030807280f3018403c407580c201d20aec08302b9086603282188137020404d4257810a095a0afc08302bd058e041816287db019c1f643eb80ce0faa04bc081012d0fa603383e887df019c1f741618106058210ec0650439087e032821e8283018c0a0413d80c604f209fc063027d04ee031813a883b021c20e40998102026204ec0810139096e042825a883f021c20f4259810a096230ac6b70c291a9e35b86a68cc71adc33146418d6e1902357c6b91f2d183e35c860e8d3f1ae434f468f8d1e1aca356c68f0d5d1aae35686b08d231ad4355465f8d6a197a309c6bb0c25198635d86908c331aec33040158c32005230ac6150029184e30980148c1f183c00a4f7d81ae01847be4fff866a069414a835e9ffb01840cd80d902a200e40bb8f7c9f6301947d84f1d81ee018c78e4ff583363fd2242c08d09093b760468edc84fb023413e4425811e1092054c0890151029604480a4884f023c213442b811e10aa132c08d04c90976046825c84bf023412f4261811a0982758c08d1d61098e046826280ff01a403f40a38112028a050c0890141029e04480a69d57022c755416d811605b20b5c08b02d505c604581709ff717dc3044ec180a23b027fcc04b1fe306447f84ff785623d927a4c069088a03341588df9089e37aa338c67104ad199606d828d00ca05443328f489ce339c472446398c7239227becf7d00e53fd604180f502ee05727f9c0d91e913fc606f808901420d3c0ea4fef81be022414280a09fdb08f46d64fd3889a385a45cc04b01ba22e41a9812e8ce7019433a8fd30ce53fae07880fb0caa3fa67f4817902ee2f327f4cbf302f631aa33ec23d17f119a61478668843734ec0f28085051e08f469482690436095a334c0db06de0aea10dc6730d7619f433a86b70cd20194147821b1fd6036c7f44feb851e0aec1b78fe99b3215fc6c6467984ae19cc33c86bb0d5a19f431782bb012e0db47da4fe784d609a45fc4655810a069419a865502b9) (ReplayFast.packedGroup 6 0x190e3308078875f0ff471d411f852619840394047875a02e40238dd716ce047c642830119c2388435a8d68823f00e469880d9060233840a383e2808f038c6a183ad0172047c0238b2706021ad4664404781c6047c6a180b9008e0ebc18088b902963444180805301c6190c7f086b09b9b036c07181e500ca0a2c04282570d623d2c33a8f450b8e3d54319807300f6111401e83f107be12042208e7c9173038c18088b90b4932ae01e80729173014c32145a58336036c0f280650516021412b8fa10d6219d47a28d110c9218cc07b86b707ce3a3a1d7c3af1fa6015407181e5051616947d08267014a11047f28caa8cc33f8c30f45a58cca32e21d7c15102960c04623411f9a86079414583ad017217945938d2106fe0754710817518b20c0401c8cc9028e03cc7a48ff30c3e18847ad863f04b63d7c08f43ad875e37646ff82930096037403f8eb9047a0fc471b8e431b6638ec2b080490afe0e343588f2504ce199c0528661085e0eb21d7c04b01ba22e46eb828d00fe3ae411e83f1081e384c7118dad1c3e385c024856103c215fc1c68fc30cce19bc330869d0d1e0ebc1f684c70b4922e66a188b9047a353c6948d4b04d2370e2bf86b09a8701146964c77897a050245cc06f008d16d60168216808f038c023433782ea04ba023c0b9008a1794023833700a6036c0cd81e500ca0a2c04285b51ed63e0c12b864384ce18e60cb80a08b6b16d45a481971f2916d622281e504d21ac47a585770b8e16d45d5851b8562170a19bc19711723d8a18ec19b0cee3d1478f865f0c66057c0e284450a02146c2988527174d011e02380dd15ea18e41808f1d1625011e0f2828b008e0c7412b8269066e2bd431cc1451f4d0cde11e8c77028a3fba023c1e500ca0a2c042831d04ae096c1338269066e011c5a4805501420d541748854808f012c03f8eb91ec608f42078dc302ea31dc6e68dc5008e126c07a838d0242190c00a45e5808a079404280b906b6350c06c86390bca03b4803500980e600dc60c4fe383ca3f8a803c6391a86011405c81e50cf2401c60c837f060207745ec814f0a8a30ba803c1e50cf2401660c83011e3a2f627d0c0d903ca0a2c35882571e9619d42ca8fa08cf30364145808504d600dc33c46398c7235d40718639017201146a19005200e31ac1808cd1029e36541808cd101ee068c02980d903ca019414580851f62199c3358f031e323d147668f6b04ae05042228267014205d40af85010a3a365c29f8526a00f051c66883011ae9401631c804501723fb67f68d749ffb0e346c64fed86023c746684f95850a3e5231ccd43008a02e47f68ffd19f218e46dc500383da085a800cf091f613ff606f837f03ba07540c88ff186023fc40a381550a8a34327fccf5500ed3fc6623814f0a8a32d27f7c30119ad3fb67f78fec995703647f98073007a32aa7f6c1e5051638847f68c9a9e93036414582691e913fbe1bf80df032a07527e9c1e505163f4c1348c771fdb3fcc7f2c61f1fc73c6c10c4fd381b207941458f4904ae31dc33a8f551fe53f1e3588fc59cc215fc72a4fa786022c4a6a1c0451f4e03546a18adb1f8a08f460c4fa7808a02e46a18fa68bcb2fcc13585e49f4f07941458fc71f4e2b6a322c1e51fce0a2c12b86b10c8a3cd4618867300923ae46124fc786b63f1411e8c1904d6079404285e49f8b07941458fe71f4922e61a980dd00a6028c03f88b9027204042078eee9a8701146a18fc516753d2e1458f4b04ad3f167e28cf91aad3f1611e8d7499f30794145826919f1350e0228fc71a8518e602a80df050a18e26a1c0df1f8a099c1348d4316913f1e7e38267032a3d8a7e7c02d02853c767d8864b1e393f1e0228fc583ca0a2c67cc31d04ad19166e7857f1b890c760f2828b063915f63168649027501160228d5f01b602e43228b590afa300c1358179006e025c3168ddb1eaa01cc0a58cf88afb15f46ed4fa19eaa01ea6f3cf5500e519c60cd817700723df22bec67118fa0c0466e814b00a6036c2be82671f2a05d43118073007a379c7cec0e308820292311c0f70296066c30f864f0c46057a7cac0531ee3038c050457d8516066c06d814b0af93d260f1803b04ae3d1e7d080728ce3018406d819b051602140bb815101ea00e4039861f0c42189432786af0c7e197c0af8121038a122c282c51b0a0919160228d5f01b60a2c05c8671180609ac0bc86451e6b01040f18f33812e3dc412b46719abe036c0cd8ddb01ba02241458085047a0c046d48cdd04d2078c03182571e8a3d243194045817201143384e71860233740a38f1c99f30c0466e46719bb60d6c60186711b520dfc180823d19ba2d640768cf89c633c2c0394cf9806e035413581d503ba05d404b862d1eaa01cc0a78f9c8ce3035413581af010a078c2f2c3730ce1011605c80451bb50e5e1cb83950bd915f679a8f1d1f063b3412b8625000a01ca022c3011c42337463e804516b203640a3803907c701cc7858f1c85fb080410dc6630ce90116145823d1b5237dc13481e3008a095c33a86630406158475c8de681733d1c05c8e3083d30cd42f2412382f63e8a05cc21b1e8e02e467c8e0d1c0a30246b4836f1a6205e40918dad01aa069414681e916ce00dc35a8ffd1efa3ccc6708c8502ae099c035830705fa03ec02c82f51c3e04bc09a84a703da17b41a88fc5042d))) (q (ReplayFast.packedGroup 6 0x19243318f7b19a23fac11d812f1aae0b9c020826d04010b1614981e5058a19b4619c1e9171919b6149831d1f3e19b2162c29303ca05d46198b8d066a096c33b8f8719ad0b0e12c829303ca0214032804505860b142f28ce5171a2b6c19a8f850112096c5898f4500d618cc22280cd17360a942278baa99cb09640228c339f3e30ca162c2c304b20a4c0f282c5171a2b6c19a865504b603d433b8af51f0e064466bc62f03a90b1612c829303ca0b14614c1e918410b161618259008a08fc162819107bf39240f2865501ea326a161c04504b20b0c1ef8c29195708fc60c4c33847e3922614c1e5052605d47b18c1184ce3e92024c293047e36e47308e510ac2012410d48b985963d8a161c2c302ea096414981e5010a01941628b8d15b60cd40d2808904b619d47a286490c663dec2228b130cfb01ac06642c5808a0e1c76342c382ea096402282c505860f7e56d828307bd0b0e2f282a505260794042806505863084619833504b63d14319844f18510b0e0ba82c28bcb06940cd8d8087bf05d47b180a11676014c0bb8af4858b011416281d485870b0c7b142c5858a0e2460c8f63170109660228d2d1bae011c5ac83df1806096415185e5182219f407782971bf2034401b88b8984b10bc04c4c1186fa376a45cc0730c4218ac04b82670b9e0b5233ec0451bae011c1ef8c0304b234b433e8b5890db00dc039467d8bca034418e8da90472376a2f2c17502f2357c075862284b3011c5ac83df180603446eb8d2d1bc619f46968dd7008e2d641ef8c0301a200dc022807302f2357c07581751bc6069419a829501a20184041861f0c9e3d6c34286af04b60964007826702c614042f2862f05aa173c6fc84511bea19e62a181da8c5f0db47ff45e5888a0a946fc84511bea150c29343df808a0384044804716b234b46eb85e51abe035c33c867d1bc60a8c1ef803b007236a463e81971edd0f7e06b819b00c2020c039861f1eaa3c8c317806b019a11147a1829707be37e233ec67d0c3e01cc00180050ca919f619a82950c9e3d6c322800f04b519e6070817502ee31f4029866585060282317c3d719b917966ed862f008e2d642f2819118fa00e4332861f00f237ac1fe8df68ce708e46d446659a5a03d46eb8f230c9e19147388de28c8b0cd40d2815c8c5f05d42f2c5e50089188e1c081d48bcb376c0708696808f011c6ed425785463efa10dc1e304ae086c1014047847e011602380451c4d0f9e2268efe87bf01ac7fb43ad838a026408fc62b0cb5011602380451c0902e61588ec4808b011c69d804503ca0a3405c826b008e17940bc83df075a010c5c08eb91ca102e60238d3b008e30642f28045008e02e45c0811f02a2052c3118c9a823f047c1f386239f0233b22d2cf5703890f9e071811f00a6066c06d8dcd04ce028405281750882188c6558e5087cb1104728411f8cca326a05cc0890bca066c06d8045051a011c05c80dd013b01a404280651f623c0c7b58445019a0ac4731844f1ca9011e05c8047013a376469a8dff1822020c08f8d6d0336034c1f38b751a2200dc18083e519c90f9e6088dd9052634d46b6817901a60c7411e8db2863b09b479a411f9bfe34d4608837f063a2dd40688037023e323c1808ce50346350c0a78e4103263f7a08fc11f028e22e21d6c03701a23cca08fc03701a2047a18ecdff182208f46d9826d1c861ac42bf8e3a813b011c05c8045051a0eb406d809d1a622f9c0f2826b04ae19d47aa830119920c745938037029601ca18ec0db1a6207941468be704d6095c11e8d29008219cc6a7409d813a0c7418086b519c10c7614681e5063a00dc1ef431d8cca2f341808bd902963d245fc82f5051a036c041819b17b203dc18e803d184a19945e6814b1e922fe42d28c3104ce0f9c0ba862300f60ff461443e780b204bc09c802d0956085c61783bf080a21b218ec14b00ca01cc30f8f231e361abc35b8f2507ce30a204ec0db013a30245b38179047a0c740208dac863b0a3411e8e231b5a078413780970c5a18bc3318f590d06080c7e88fc2813b0c7433c809d0c8a3e9a04ec679006a079406d828d028a05343228adb15ea2e9413581791e6a010c12b8b4917223e0c17a84ab0c5e04d404e802f085e10241e746458c8a05e402180db04d6079414682571f0618bc219809c8c8b33e433e431d851a0c747d380db06022f6413581791e6a08f466b431d83ca036c1468065063a08f47f386450d6205e4614857f18610c7607b808301b62b6c1358179063a095a33cc1e501b60a341ef8adb0cfa0794146826904ae19cc61843df81b605e41358f32875b0114146804701720eb46988be71a42079413580d507be2c9c076867887bf08f47b08d2902ea3cd21d6c045008e02e42f28c091ad20eb45b38e1307be0dfc0a78f4f1c3d384e1d68b6701aa0ebc1efc30119c10ebe01b83e2875b0354146823d1ec236b40ba81e104de010404b862d0c5e198c7ac868304063f0c15e858d1c45011669680451bad011e05c83ad008e376469a8dff16ea0ebc6b68d1101ae066c04183df023d350e04183e581ee0f921efc0e3052607940328035007a38dc22080a504ce095c35886751e8a3d54319807b07be38ea1f2c29303ca0194039861f1e361abc30783e51e4934460a588b9860233921d7cdff060238846728c8f028e00e47218293075e) (q (ReplayFast.packedGroup 6 0xb0c0578445066a0a046358157196a1984232c53f0286149c07885011f210c7664d81511ae90b0e65281511b010a061408cd102a2311a140c147029631aa12bc09d008e0a4c01a804504ae0a0462c82c31a7603ac0ea8175032208e45f3831d1a510a0607581551a7607a46a64257808a03ac023846504ae0966151828084af011401a8047013a095c23280ab01d60a4c0ea817503223e7c12c436386c6096a232c29303ca0e041c4862f1c91095e075825707bf0a8c1c082818ca2075212bc61b07be03ac14981e500ca392419a81a5015e096c22286771e3e0f8c232828104ad186e07583890c363fc40ee46738ce6051c0aa8d0c8ce7311c0a78cb48c370e240f2806501d607540ee81750a8a150c30d8661994a32dc65681a5089a02ba232c0eb054a07540ee81750a8a150c232861b81ea055432a8e7688cb329465d8cb7034a114405743e383ca0a4c31743df828e326a12cc23904b10a0604481d5019a01ac7ee409d808e01141ef809d16762e04593829303363e7c5c6828106fa2ea414981e5010a119477f857b07c62eaa232c3e31756113c5cd43e3854603bc2e7828305a90a062328ada82c32cec57a8281028a32ac1f1409d808e01140b0823b052608fc055809d0112186a321cbf31aae36646c6826d1b850276073823f01390f9e6cc8d8d1b2e15fc0d383e681570a4c0f28fc51c923c9419a80ab0ccd188e64d8d7502a6397a04ec2931aea066c04e461b983235d46dc817906390f7e023829303ca00d402280eb07be012459386430ce501260238045047608fc7688eb90c460644330861b1f3e0124694826d17cd198607582a30702077423a82d504ce3f1a311c23b052633843118be71a5235246a7804104da335a1efc0eb03ca0f7c5938af50cc205d41f1838103ba15145d28149195519863308b8087cb05245d243df82c20f940ba823f17f20f7a1f2c0eb047e07541c088b907c919ce0ea817503222b6c18e8b4904722e02321c381171a18be19a86870c5d188e11d80eb19c23e7c311861b9842370473c826d0c361ac231ec23f164d0966610831d1b81011e01a804716b209646af8151029631f47c08cdc84b3011c5ac8035008a18f40688c0304b20c2c63e463d9bb6011401a804716b2096463e80eb07120c2c601866102ea190c6f183010c7a0772321c295063a19ca31ec54519ba053c6f9425981d605546ed8df303d30e247a64195810a0a5478b40af810a0a5419a8f5c81573d1412d4035808a096401a80af015606545b380d701a235a4604830b03d236b411c8e0483d3321401c81e11c2e388c1fe857f00f23c247e14195808a03e4055c035019e01140f480d701a202ac690819517cd0c2e1418ef2832b065469d430381e63ec4325813a815700d40f480d1015e09640558f99200a3082055c03503d2035c05780cf04b20114055830b19f235d411c8d5700760c0a185c0ab006a07a406b825903ca02bc067804505f6360419a825b0cea19243318f7b19a203ec0cb80531ede02840978d5704ce0b9c01d820085f707946088ef2815700d40f48259008a02ac06b82fb1fd90c0e6cc864307fa363217dc0af019e0bec64d80af1fc6187c01c807907e203d431e830302ea3c740908ced1caa12641fb8311061634d472843038702033c0ea42fb87023f8c31e861f060234c401c80791f6a0fc401c80f51e3a0484682849907ee33f418182fb1a6b015c22083db872e0f3a055c03503d2035c12c81e5015602bc0328d351b0231ac19a80f50072096c33a8f551eb2185403c8f2507b6363269ac03503d202ac0578259008a34d464d80f5007239240f28065066a096c33a8f551eb2185403c8f2507b6395269ac0cf032b065434b4d319e3a311a0f4c04503d20b1267cc3811e71335e2b0821a83d300d412c804519ae07a2670c283032e3d8a66bcce119ae08fc67c8d109a5b034c60c4d119832034c6ba4cf985460e043288ec699c3335c06780af047e022415181e519c219f4608804b05460294231837905a9338678e8cec97f30e04151865083d3096401a80af008a07a40f28c3283d308fc72481e5015e07a21f2ce4903ca095a1f1cb8d1f462bd2140caf502ee2cea01ac045006a0a041f28e051a620c0467082391b5a00ec1f143e5806a381401a8259050201141f28e0c8cc303ac34b43e5853208e46d681e11fca3e3a140c035008a2d9c07cc23f1c0900d612c804501f200d414082931fc6187c804428184720a4c3308f8f00e600dc5fc4035a0023e3c039807b006a00f467c80e11b720a041f280a499f308e46e283fd1b9d33962a181dc84af30640918c9a81f3096402280f9058a03bc12b8cd79e3a32ae5898301170111960bc831d04722d2212bc25719560a4c11f846502f235d2655c293070208fc763817508cb0c7411d8db884af119465580690112335c0cd81a704ae365a66bc0690546022406684450a0919b60cd81a319a111962328caa8ca30d2c1b544658702077403482a30112012c066846500fd141614981e5010a3c1207cc04501de011407c82c582c22c9a161c3891a75058611f8d3a81f3096414981e5010a019402282c3058a17943368cd7171a2cec19a86550ca2096c07c81c50cee3d1478f86330a0a058266bc293063a08ec11f8db88cdb024414981e502ea05e47f48b3b1b02013419a825b0cea) (ReplayFast.packedGroup 6 0x8400b8e5182620d5409a4e499c92052c0a88c429c9331940a38ccc9c873f0c32581408e3f1d941aa871e9c83052c6bc4e3b817a38de0ee835103ad2cfe0358069162e2cfc0a28af8865b0cb409a4e238656300a710c2b3048930fe036806b0296054461f8c450afe313270fc7e1037e1e4270bc6ef1c2737fc3754e0d80d601a46758b7f029635ca702c06d00d60b6c18d4dff80da15442c441e9833e07a26fcc28d06bd37de1468efe8c2318447e14df583c2037614d8fc28097012c06e807e9be703040ee4de381ea05ec0af4ddb869602826ecc50302c5375e0d180f7028126161cd85ec91e70f2c02c85728eb3063409c47118e221d6441d811b11e51d6608a811d10f11c4642888cb022e2612381c7590e06046c3884759822e04543ac4dcf812a06126e6c5f10bfd37161d48dc38a9a158a6e0c5651b73174c3004db38aa215b26d6c591171b152c2b143c38ade15b402e8b8c87670ecc1e180329b53382460e826b1c59366e08b8d34980b09bc6024d99811e022c2894d978dca14643744d8589c21bca6c0c2130add35b66328c5302f22f126b4c4ed0959357e10782869aaf105420b8f149a9f15342b24c6384a62fbe0468bef1a9e05e40bd8c629a9f2fbc044808d178205dc5f54d4d89b218f26a4c4190b513146047808b18a1350e6a18d490d9a047436e4d49822e04543ad4d438d8e1c1408d87129a7730ec5db8179187934d624484c9093d34c612984191b5934762a68253083216ba633c11b093d3146247851497df0224046808b17be34640be8c50850300dc223828097c72f8c6988c6702f62fba5f1cbe31a3931561e2821697c731540be8be29a6305dc0bc8bc697eb05ec5fa4d2d9e1604ea0fac057014907ce0f981f50bd934a65d483570145107e223839107de3ebc20f460f80ca07843074d1188960e442c083ee9a1f021c22486ae9a1b035406d8ace9a0b0d040b54cfd8a223ada67cc0eb019933b614f827919c307ac12e4cdd809e01fa516c59d0b3228b2512c5930b2e163c5124cd78b2e3a7c6fd85811d2533462a6856699930ae41b8410b82160fa265dcbcf029e2eda5ffc28b051a2ffa65bc059026932ae0d180f702b930966f3862c858b034401b82c50a8611fc0ba8c24994b023415480cc990b0364039463580c618d263ec26b03ca0952635c1e304da0952623c557186717ec2f64c2f85160aec79782549853113c2bc83ea827f0674795813e9843025421c4c198a961592608c4890986127a601c5f90c1504e607e816a826704e400d813297f317e43044bd98bce15b25d5c48f1ddd0f5624784ac879b0f3400f83d49753038c0524b8d87260f3a5acc5e10add22e624784ae8d63123c2594697878a12ca349c2d10ba11a1e26c86028cf30efc25a43958bce15bc2b6805d072a0f3a33bc2db05f119ce1e285728cdb145c28846658b321802331c4c7093d198627386028cab059c28846438aaa00ca31ec49f0baa180a317c1bf0a79188e09484b28c3715542a980328bcb123c28745df8be6180a0e7c1cf0199142e26086028a0b04740c14465898e180a1f3c35b06e50f96043808506c50f8e2f7860287bf06ec0c043638a9a16ba1afc0650d363cfc7818f4300163f0a185c08708961aba17dc05701450b16076867885030e441fe825987d61a4c03b425781da3ef210dc063097a1aec7678140840300fc03180d303da1ae4791862883db05f404b41e9851e0dbc1af4161807a03642018076823f0a3c1b78f6b0d1a0d7a085c69300e903e6081816a815f142c75540ab812e047c0e2409d8bda07b40198553042d01c60d4813a809303f40c3816a808f05ac0b7810b0a1d011613481e31e9500d60228035008e03e45b380491ad205440a585df19090126702804901d6064c34b404981f22d9c64281551c3e03ac0f44047806a0114023809d019e012406b807101a202ac5f98d750526079403280af00a60a4c11c8d991aae065c05080a304ce110410d85611b0902be690828118d602bc1808d80815f03d404283350caa096c0ba81150cea3dbc33186151aae080413380a100ae3ff46c240ab815634ec05580af06163062057c0ab07be392405783e31e9902be64d81551cbd02ae1c480ab17ce02bc62c81551e9a3532055c3890526079405580af02c22f641808c2882c3053c7a68c2e815f0a4c17d40ab815607742a2829306023e6465281551ced02ae7a68672809301141628049013a011c01a8045015602bc5c0809d008e011411d81611a5a190a0b0cce1008902be067823f1676034c56d8053032e1992055c1e502c208fc055840f0c4502ae067807f00963442024c0491a76012404e80cf008e01141ef80aa8093011c14981e5008a18f40248301047e30ca024c09d015a033c0238035008a0e24057804904b20d8a057c38904ae3d3411f83e5015d0d8e14981e5171a0cd41b14257847e2c4a057c23f15e9027601a809d04ae02bc6908151029631647c08cc8815f095c04e8047006a011405784651f0219b41f3814b1a1e179428243e78526079404283e688cb3e042328cd1029e0b0c6ca45e5889a3412232c15702960b0c686431d8a02149a161c53f0247115429640af85020c74180829303ca01942f282c3015e111419a80ef050201ac30d815102aa048c6ca8bf308ca02246cb80cd08a20a946cd461b8bca)))) (q (q (ReplayFast.packedGroup 6 0x2042a1806b00d2017c58c8b41097605340ce80d30d32173c5da829b089e1604008469980d201ac58c84bb16f21a643b28ad196da09ac39c4765818e008c12f469980d2150c5a0806b163212ec1a483570eb22cb40bc8714802318d434c801107dd1d0e03480bd07e2032424086bf15ba2ebc1798021002e2d1c036806916b62e742bf8543167a034c040806b162a067462a8ad10b9e161c5d882390e861d9414d844f169607ec77f4c5580da01a45ad8b9d01a602040358b15033a031c011828d18aa09ac12f8b6898ab171c02f8d091ded1afe05e80171a510fce5be80690d7e0fcc5a7cb9d165f2e4c1fa8bae8c7302f400b863887e71afc03483f3171e0ffc5d043f380d20fcc1fc8b968d7f330417986bf0042005c0118e7118aa04ba35fc1c119821f445be8d87085e10ec22086bf05e611bc06380bd0042005c5978ad116930b545a3c357025d2b460348ad0965f01b40348e208d7f150c1a28b2f0d7e2d0e17a8021002e335a597c06907062b465bc8b7307f22dda35fc36d069e2b440348d0d018e01ac02f802304ba1afc5a18b4f1b922d1c5818b4b165e2d240ce8bff088e3c426e4c0411e62026a5ffc14d033a07225a7c06d00d20a341458b4e968701a4686806d00d6017c56c8acf15b62b2c5ff819d088e3be2568c0c700d2008c133825d16862b441348ad2968709ac1378b4296bf09b45af4d8780d22eb45cf83f917652df63e88cc100d22df429f8b9f17660fd467f8b9496c7031c0348021002e008c1798e71025e12ac1ab834b04ba2d8a684c3dd0e712df63e88b7d07ee100c29f8e9696fb1f440e08cc10a7e2df467f85451b0d33fe2558e7096fb2df40358021002e035c71c8e811cb23424255819d026a04c417a817519fe372271cc3fd1ce212ac7444cff8b4a3e3a5bec021002e2df42558e5096fb01ac29f854519fe052c6c347d19e2e1f42402cb8707ea2df23e8c7d1100a0ff471c4805838203243f0852d1d891f460e08e23101e01a44028f150fa213747798b9d1cfe3e162018e929e2b3c5c40280c91f0e3a4478a84ac900b0704711880f07e220143e884dd09ea3e12402c1c11982388c4078f9909560f14402859d1f0e3a4a7cfc5d705d53e1e0e08e231f0e203a7ccc3f11ec3032405e847e998333047b04f4998ae31a40cc8f4917953e1e26887e09ec301a45798cb1019232cc2028caf1e3b14fc2964cc19e3a0ff41fd8cbd197e14fc7b04c3f9982173c649828d187d3cbe0bc8f2e9e9305e43624f1d80d22be41f88f1d1c461e9c27e8af69e3b01a40358ae10a862b94763853f15ed3b1e0a6858b89761b7a0e0c0690a62162c0e08f6115f11a6634c8f3f1d9a3d0c004813c83833d242988e230b160fc403481c109fa2e726f4c021002e0d3466bc351025d07067118f1d03811e5e2d8806d0af2161c37781bf0d261e5a0e0c58b0382335c1f88e2309fa37a2709cbb507ea2e626f4c3f1019202f40348021002e008c5a58baf08fe0bd465b83f5025e2e4c62ac35718a9335e711858b07e201a427e8b828a771be43018eeb0c0a17bc377859d1c25070671181c11e3a14ea0e0c1f90b160fc406480bd00da01a424181c10b9e09123a6c5510add07061f880c9017a11fc24181f900da01a47c3824700da161c21781f907e2388c034805f0042005c0e08ec70aea0bcc09782cd031a065c3a6881116ba2ed45968adf089e0a6c0418041121d20462cb859d10210706036858700d601a41c18de909c6335c5d88b1516b61b043cb844f053606740f081c11dfd3e1e03681f91f0701a41224f6f8d42199a74ec0871e4137a640d83e10fd5162e2c58e231f063e1c6f48e391e3a3e1271cc3fb1d3937a67c3806d0b0e0fc471180c9017a01ac2608ec71f320fdc7b78de90906173c71d8e390d6a36227ccc06d0b0e032405e806b1bde342c24185cf1c7638fc35a8d909f2b06747864f8787e2388c20283fd09fa3e16064852d1d213e0e2c583f11f063e1420284031f0e3e5471d8d8e9f2b388c7638f919c76360a7c3c40307e2388c0358f911d8e3e1c67d4f91880a388c0358d071f0f052c37c85970ddd3e167118f1d00d6342c7118e3b1b22052c3778dcd0df13e0e1f88e2307ee0ff41fd8f8309fa3a1a7c1c3fb1c460fc42c58ec707fa3a76064852d1d393dbe68a8ec71a01162e2c583fd1ec232fa61fcc3f1c7631c261fc05f187e067477a4f61819214b22c5c0c90a5a32c22c3c58b0bc2161a7aec0bd03b93d3664c8f4b87fa32827a4ce231e393ce679c840507f6396a79cce5707fa399a79acf3508060fdc72d4f359c9e0ff47294f338042005c0c68759068e04da797c037184a026268fc50f02d92f965f28d1f02f62fc25f2c17d02ee2f92795c06b199e051c634413f853204fa78ec4e309961faa78bc3f11e153c5624785269e17388c27e4f0583c237da779c3f11c4613d2763c4ab09fd2056010816d069605ca3a6c74d0eda07f440a4b1d9d8e2b3c0bd8b1c9d8f05f40bb8acc9cef02f40ee8d6084b3004c0028258897f122425f4d6180d601a473b4cdf80d22ec42c08b9c8f5b01b4035806916b6337c0a58d608f4f3b1c3d687e109ca1e9a3d6c4cf09a61eb2763c6e70da6132c36f4ec580d601a45d68b1709762e7a755cb83029a2c2a73bce491cee2bb403580691cf305145854e7780d639240348b349ce3) (q (ReplayFast.packedGroup 6 0xcb609f86c91c9e09ec654806b19f6008400b85451b06052c3e787d10df213bc19647d18b2e16743778db30dd51f3e09f8e830d9309ec3e785450d920ff41fb813f075a052c6c447cf8d920ff41fb813f00d61f3c0a58d008f9f38ec6c446c9802204fc1fb83fd075a1a5625e86de875b01ac680413f84f600441f880c9017a01ac0128017075a04fc1e784ab0d2a0ff462684bd08fe151436f814b18e11a5603483f1004a005c1e784ab07a201b40358ae115ce2bec25e857f0fce10fe2fd8dfe827f09ec67f813e85eb01ac03481a103562c0209fc42f00220eb422687cf04f6145c06380bd00da017c34a86c9035612f421f83fd18fe10ec220846f0a8a32e45e98c71010e03440a582f5066e04fc62f8c93194e0cec1c182d506ae011a21fc1ab089a0324063806d00d2017c573843f15f610ec220846f0a8a15fc57a8ac915ca1aec0698f3f1e860a6c2e08afc8d9301a403586c48d2b01a41d6801100d61a5425e86c595c21ace1fe8c4c8d2b00441d683f10d8a0ff4362842f089a032405e806d00d631fc626843b0882120c0d58cb917a6021c1c8803701a21a541f78d11187d1a56068808700da31fc063805f00461a5479f862b1e861acc149826704be3222362c069085e1134036806b00be2b84573843b15ea0e4457d857f0d761a54350841d0a02140c40a8ae2887f02040438ac9087e2bd21d6c27b00221f4467f80690a8a14c405e806b0042005c5798c4518d206ac0a583ad1a522f2c7a486d70fbe1b140b5809506921b223efc06915e601ac622814b01ae01b463d80c7004605d41a58357038a097432e8f8d19050eb60348af300d631140a580d7035614c428b842f087611042378cad1796021c224803705ea315c3ef804702ea0eb23efc06915e6035c06380bd00be0cc41a2834906760b54651811f19190bd60a582f48fa309ec1f880110a2e032405e847f19fe10ec27b84a50a1e11040358c4500d22bcc40a8e3b1e92052c63447cf87e20e7c13d84c10022009400b87d1079e10ec3ef8c991e66395428b8d390a26140c25187ce8fbf0fc401280170fa20f3c21d80690022145c03587df15da2c2c5c084bd1e662c8c200c51308011f7e13d8cff1e951f46034827b09563d3457644018a061f7a1f9c1bb0a790bd606b8f2e84f70044200827b0fa20bd45a483fd07f6145c1f98cbc969309ec0358b4916fb341c2028d0a96db38f42028e3e96930044200827b0fa20bd428b8b6d029e2d225b6c27b002210043e882f50a2e2d2425c86de96930fcc657433781b20a3435786350c3e000c03942f596920fc406480bd08fe10bc036806b00d2017c010801716da0ff40e08cbd1c8e37ec68a843b0882036414681ab1d3630dc6878037048a18a404c82f5066d2db65a483f1019202f423f842f0906171c036806b00be008400b8caf1c7a341c6f6820301b206ac146843b08823a3461580870892343c01b8ef70c52026413781751d96371a5a4c3f10f4d1f4679c827b80d209ec200801107e21f443d383f1019202f423f806d00d601a402f8b77173a2c545ad844d03562ebc1fa857f172610ec2208ba515ba1aec06a8df88fa3004428b87d107e70fcc2a347d180d21f42228c3850a8d1006034840108a21f4657986bf95ee0fe457d445188021144299c3fd07f632f2228ccaf080a32ca200c01108023ce428b83f1019202f4036806b04720fcc2a3848308fe173c2c3845107fa0fec6fd8d151d3e12f42c087e688a301b40358203087614cc2028dc71b1e341c6f68e9508a23a32299c06d00d63a646e58def1a163644747845188a20a6c74e44018a2e0fc406480bd00d601a420083f30a8e120c2e786bf173a2c4459c84b90a661f8235fc06d0b0e01ac03486bf162a2d6c66f84bd0fcd1afe03484b707f21f842998b40880301a413dcb7f17060fe45c34203840639fc2028e82840710047c241c187ee0ff41fd8e868023070466087d116fa004410186bf07f60ff413d8b491e712d1e010801706a62d1a5a4c0c7017a01b40358383047237446cf8dfb1a2a00ec06b814b033a01cc30f86251e36197c0e28b4905aa173c74f85811be92d261a482830eb230dc0bc8d528e87079477f46bf99821f445be801104060fec13d83fd00da01ac6cf86199bf6345435a8e4684f7150c1f98e6484071f445be80110d7e01b403585430e86395c6838ded1b1e035c0a58e9304061ad471e4203870608e46e3803b00da37b406380bd00e6187c3108f1b0c32080c16a85cf1d2a15ec6fa420383c2099c13d82031c3216443b2c2931e491d0e5be80111e72004420287d119822df435f85431b2201ac685819d0296035c0368def018e02f401080170d6a38fc3a182f307062d223a1c06b1a1601b46f785cf1d320a6c78646bf9d22101474b43f38042005c1798193025d00463e88b7d1b0e01ac034854300222dfc5858b831d8e2cd2008c7d119822df46c3854303820fc406480bd00da01ac03483f309021d0c00883f916222d5c59c86bf029a2b643b285cf0b0e2e8c2bd86ee96972c945a1c34902d51d9603482f30a862ce401080170d322d0c3b28b25031a04ba3b2c0d300d201ac588819d00da2d5c0638179038a197432d86491e323dec6558b8b06620daa34cc06d1f05004600880690d7e2b7a008c06d00d22d743a1806917420fc405e80c90902) (ReplayFast.packedGroup 6 0x3a4231cc025002e10ec75b88b9079d18b661684051855189e0d58d0e897f01ac5be448387420292225c0a5007a0e84101440785720dd21d0c5451c750e3e06c806d00d6341c6f68e73051a3f5a142c10f07e2009400b838f050a080c1e783d1095e179c11c856e871f0e2405e81d506ae0e2406380bd05aa11bc71d4285871215147ae41bd8882080a052c03d002206f46b9838f1ad60a1414180bd002e02942038d90850b01ac66780f300da35740878f2b00720fc402f8025002e2fc404080d108960a143168099085e08e46aa8f8f03c21884309863f074204846c18499079d0a165f880d1021e3cac142444b97e203440358ccf00da35740878f2b007205d45f2844b1afe06a47c9444b804205ac1988d051ace112c13682391aa9112e0368d5d03ca0a4c0688f4704a90e3e008806b037a333c079806d1aba043c01e8f2b00423fcc146861f1eb63c8c0388d7f071e05d42258bf117ca34140b58d67066231f2225c011007a06f41c7817500d6333c079810f1e5601b46ae8ff30c3e3c8c03886270d060a3406c80bd002e028413383730575101e20184411b050e3e0358ccf01e6043c795806d1aba3fcc310863f0c56036401c83f1024212641c78d83080636421c7c025002e0f3c217844101322fc219dc19d1ef90c2e0ce80d70f9d063e05e8021002e063c5a180a0837b031c03581bd033a066c0cf8ceb198e33dc1bb833b06d50a1601c8de684f7309425c41bd837a0fc406480bd04f611fc217803d0022054406b803900d6017c039861f0c423c8c31584b90d722f5a0dec0c9017a0fc413d848308fe00f4008815101ae00e4063806d00d6017c00b8023088210f40de80730c3e18847918f1b0c7e0c2c1428ddb04ba3cd4101823909820e3c67d8de51c6a39f470880f30d6e0a346878f25097e04821c7c03900da01ac02f84031bde342c7478e1b01e618e2185c0d7018e02f402f801700461a6416685cf1bb609741c7840708960c2c73e84031d1d112e74284031d31101e14d82931c390e3e036806b19b637ac6ea8da71be2021c14b844b1e4109ee01e801102a2035c01c827b0607379c32e427b8a6200f4008815101ae01b40358021038a05d40be827b18022f945eb816b067e0c0c603427b82ea02f400b80a3088210f40dec0bd02ea005c050817702a2035c01c806d00d6017c010827f050a0d240b58d4b1a4e34bc6a38d2b198e0e3c7c780f30a3a188201ec0690022031c05e801716fe06f42038b39007a09ec06980db15b22dcc1c182831a5211bc16a427b8a6201a40358b11028a09ea31cc38f0a3912e60be84b88a3b02140f286128973034c04c44079c7601a420385451739101e034806b1622052436f432d807e05ec09042f38042062419d816a84f701a40358b11033a017c13d81c50cba192435c427b80d205f456c80bd00d2008400b817502ee2d2c05041bd807a01a40358b110022043c0de8b39028a09ec03484c117422dfc17986f90c0e13bc196846f0dea16542cd8e16865b1b6c1f88069004a005c36b83cf074a2e3a179c06917421f441cf840684f701a45ce84d1098a1be436d86090bc612ba0dec06900d62c442a18545173e12e45ce413f8bce12ca021c3c517b212ca01ec06907e21e9c7858b9c80230fc406480c7017a01b4035806900be008400b8023002204fc01e827b08fe10bc19681bd171e2c445ab8af3035638ec59c86c105e618e45a3812f15b205d41a5818d0102034c021809904ba2c943148b6501ee193c149815f0a3a243a360c0691c762ce46f48e1f0dbd06f61f880c9017a120c036806b00d211340de8b55161e2e5c71d81ab097a15fc59b86c116e2173c2c38e130f2e2022360c57f051a036c1af83ef001a004c6fb41bd87e2113406480bd08fe10bc241806d00d601a402f8021002e0e341fa8afb163212f471d81ab16822d740de85cf16f20a341798639025e2b7c0c680810086243c59641bd80da01a42c38e1300be0a6c2c088090dde1b041f78f3f037a3d0a196c03d027e01a4364427b807a04fc13d8069065a1d642a28b388eb301a43ac8545166d1d6603483f50a8a2d0239cc081051a035431d432d807a04fc034832d0d9320145bf432d865a00f409f80690d922e3c57980690e722b6431ccb470c711ce6034806b1622031c02f80230102034c02182f3168e2d240ba834b031a09745928b6501ee0a4c0f282190cce18ac30983a101311b26008827b027e00f4364832c8dc70fd458c46c9889a068403580690dc61b2458c46e380d215fc1fa8af105e62d245b18197010a0a4c56b80d30c2d1b2625e80c700d2008c36482f10dc62bec56f8b4904722d1c1a58b7904ba2b42371c069050a18e457d46c9897a01a457d8b4d0aea0bcc5a387390eba07f43f1432d807a04fc036806916ae2d541fa8b5c807b0cb401e84030d9209ec008806b0dc614c42a28d9101ae068457e8c9919d61f7c5a4834706a61d6431c87cf1a7205e460b4b498042005c09747df80d633ac06b87de95fb035c298806b0042005c6598d0b05e604bc3efc1750f9d1b8e19684030d921b8c71d8d908dc70cb420186c9027e09ec0088f351966145c0358021002e342c0a586e71ce2129c36f82f30a3204bc371818d0a211f3e0a585a58b4a01ca196c13f0d92393c0358cfb065a1f3c0a58f908f9f3a0c3e8832b0df1))) (q (q (ReplayFast.packedGroup 6 0x111c79b4221852e0882241c103028511462c68c1888970a9c758443f80aa085a21ec58104b110762a785ae880b114c213416782ce0372200c2dd062d042e08d8d34800318c4000800d02150fb606c825887b317ac18d43ad871a0fb21d0c0e3014d0dfe1348668867f116c15585be84b30964308431d8756334217acea711a9026e04d8bf51a450a1637d86dd098e1b8213fc5f50be62b0213dc59b0b2a167c55841ed8bf615442c141db94d20eac52441c58b1a166c2cc8a2e831f289c5128a2282bb22c445b83ab1165037624785108157156401940a583e21212038c0391909017e2dd80cb0b7900f626484cf09aa2982011c5f10c0100562c080dc802301ac01e80150022008c1fd83fd1a29008e0358069162a0fe458c4011802a00f4035806900220fdc371401180e238ec0358069002a00f400883f10192031c05e806d00be008c0558b0516020294587847f050a10bc21d8acb162600fc0be8447072212e4314864f0d3e1074280881515fe03d40cd890f02ba0a4c1988265160d02ae1fe806b07420eb466a83f100d60a1406480bd08fe10bc1fe803901ae054413d8bda80e3005401e801100e20ff429f854500d602ac0c781a11a2d063e0358cd481570ff42a2806b19aa0ff41fb806b01563404035828517b502ae0a880d7007214c40be85a480e314fc2a2806b00d2005401e801116022c5c17a80ab03b601c456540ab889a01ac03480bd002e0a14694818f161e10bc21e8aff071a2c4c07a81770a061074789815e80e301ac0348015007a151429f8b1705ea2c042988011004200fc069817d16320fd4587807104ce0d5c1a4835303da02ac381816b0c52129457f864f19fa378c0dec503162501c6034801500d601b4582803d0afe113403880c7017a06f458181e11e0a3bfc584829b07060b542e78b1a837b01a400a806b00da2c1401e857f089a01c411c8b09051a185a052c0c700d601a401180850102020c5838acb15fe09fc19f825c802b00541d0801507e23c2c008831d028e00f41fe83f70072071400a80f30a6214fc6c480d7037a029218ec1c5002a004401e837f028a01a41d0831d07ea2cda1bfc01507e23c2c0e28015007a01a436f853f097a2e541fa8bb285e7122c24e41c587e20054038803d0022043c06480bd00da01a417986fd028e0c741bf8e23038a0e84598857f103620441e2847f0a7e1f9c25e8b3e838b0fc40128017038a10fc1e841c58aee0fc40a38e23021e01b4034805f09fa0e845988285087614fc2378acf16762cfc0e284470d7606ac599869d0e710e3e288842c86ff009400b83d306fe37fc30384fa86ff01b4034831d06fe15fc1d08b3086ff1f5408d81170e3d0c7603483a116810bce00881450df90b1629f831c8507067406d863483b7020c0408085018e01a4010802303b62b34569833f04ba0d5c0b541db8106021c05e8069002e063c694843d164d071606380bd00d200841c182d506ae0a0c1a4816b163a1ca438a8725097a167c5d940a5833a03cc05286490cba07140be8c26837b035c1428e31014b0294744409b82fa05dc5f440158136005400881471c461be204dc03d002a0fec1fe8604802b004400a803d0292162a00ac03d013600541ee86de802b026c0348011002a2cf4038803d0d7a067403480f300be06f479380d3058a2b720dec06d00d22d6c146829b16ee2ec42e78baf0dea0cac2cf86f8802b01c41c28069007a02f4008809b037a076c1f880c908fe0bcc56e8081007e05d421781af00da2d6c07980c700be008c1bf8bad1d7614040c4835706962ca412e81a31bc62da43298f1f03ca192400a83d902790dfe008803f01e600f425e80a50f22191c315809901aa0dd2179c069058b0a1459741bd80d2150c34a8bac813701a4038803d0022043c05e8145167a026c1c281dd03aa150c25a8bad097a1f2c08d83550eb9026e01e83f10022043c0388069028a2cf403480bd0c722e9471d8543175a114425e81d5031210045944071802201a4038809b037a051c0a48b82837b026c01e806b00d22c2c1fd8cee813701c4008810f07423582038c069037a00f4402801100d201ac0de8b0b01e600f41428ad5007e0e3c217843b17020e441bf8b350136191c03882c516f6068c1798b2281370204036806916a6031c02f80230c56184c28e81e116c22d1412f826704f2026c06a8b6e858b06f4034801100d62c2c1f8828515aa0e3c217803d08760dfc59a82c501e601c409e8b7b097612f45c18b851c463aec27a848f05e614521bfc03f01e606742be84b8858b0b140de803d00d20dfa1c7c1bd007a0fc406480bd00d211fc162837f8a8a150c5c18b85096e1b7a162c06900d606f4585803d166a3b1c36f8b83097a14fc5c24285817a005c2208d28837b00f41fd8e230a7502960d584bd027900f601e81bd1e6a0a1401e801100d606f46758147014a00e41f880c9017a00842a2847f085e110460b80d100e61884315809902ea05ec75f8d39068a05aa142c03d1e7206f6052803d00220a142418b6d0906112c0528011007a0b1405e8017037a34a2162c4bf01e6051c06c810f07e2032405e806d00be18b431c838f080a37bc747828d1fe6187c3108f230c5601c473a837f058a189c74b438f828e036406480bd00da017c6f6838f1d1a0a347f9837f0c3e188431582c50c4e) (ReplayFast.packedGroup 6 0xe6409b8217116211b42ee81fd19a20bb463a83a905ae15e46238a308bbb04742ee48b19a9e37140fe846d127122be0fe8d4e915b104c42dca9715423a8c54346e38126057408e86ab09420dc449546ab81261a1a24ec11710b5057637183450126127434388ed02ba11b44b1415d82ba11b4237896e8d0f114c214449d812626c41b8c6ef133d0bd6355869a81270bd4049834b11f5024e1b882f5011e0d240498acd08da189c2118643087615b42f385e90bc2085404e427786ea127413b46438aea15bc1e4864286e3024c2378370893b05f417743718692024c17a8370890f13344c04371931a29bc4a18a6714c607f46a78cd108da0d1450789e907fe0fca17ac09308de024c2368487012612741a5846d06e22434474892309ae1a1c3a681f905e90dc6049846f06e116f616e84f78bf60c6a1b8c345115a04741b889f5182227b21b8c8ad0692024c236841306e1121e2fc84f686e3121c553894f05ba0dc2243c5bd037604740bf8487093d22b61a28967012611b44d588b112e519c626384dd142114162fd8adc893b024c23786710a0a024c1a488af116a12741a588b5117622b40fe834508da236466848ad868a22b245dc345118122d61a5834511b522be338850501260d2445788b5093b0d2c46788bb123a07f424e83a908da239245ac34b122122be338850501260d24457834b0826184c427c84f03fa33441d4846d05de046c41a484f916a213c1d484d70946046c417461391923c042d885d10566184c1ba48af8696388c489484f88da22ba338c6710a0a024c237834b15a6131c26c88fc8ce31414338834b119d19c628280930ce223b41a5846d118519c61a588ca8a0b024c42785050ce224ea4a8c1fd0c5924ee237811d1c462a946088a8c8ce30474338863d098e11bc53e45d7868a27e2282c3490126213c2eb811d082614141a2893b12f2388c499493b85ba04741b885dd9c4611b449b83a90946135c237894c8a0b14141a28e2313ed141616e84130bba0dc608e82ef05d6176c2d7824d04da09a4282837102b20d6c1a145dd9c46254a2ebc093109e047449d84a185de0bac2ee85d709421584300493b8126213c495c46f12fd213e42789b8922f388c4db48f185a63ee2427c84f13621b8c1a2846d12c623b62ce8dc4909f104c4d88f010b62174423782b306ea06ec0da884e916306ec26b853c8dc7388c4df45d9898e26420aec4d907e5024e1a5809311f6024c1a4815c886b0154054415d882628f421a894281270d2c1a480931276057447688bb0bb224a448845d983fa0eac371891d093b159c2ec854b093a245c2608ffa8dc7159c2ec86e309390576494815c8d0f246c48685f10d0d05761a4834b0126057420988f1125624520aec41311620574219493b915624a420988cf118a232c495c3ab06c610dc136831c812724a41a480931256104c4bd811d082624ec21a8a4b05ba17e42298427128b0e644c2493b927625441d584a1091225124bdc5fd023a05d44bd89ad012a10dc1d58a82935b25e4521497b823a24ec4a883ab0946131c4a2492b882624a449540939252024a17ec1f90e99024e049834905f9121e24381590a210bf617e811d12f60254282815914490bf620982fc92ff19c4550497b948e25e60fe82ee85fb255417e893e8127024c494c6ef08090bf61d5843281270d242098979066224a44bf83ab1e020a5c21b831d012a024c0f182fd18d524a6209892892f30d8c494c979125210d604a8434880317ec20046118c22097a13ac09504e924ae49589ad12f60eac04a843695e3163c6e64add8452162256bc1590a092b5607180a295a7180c2ea86051d4e12742b0891495a30e6c2ad4acf98c231cc0bc8bd4959b125c0b485108b17162c25048ff8bbe23fa565c489093d2a0e55a8a830cc62442517c48907561272516c2dd188d289628883990809236646d83a911b127c64f88ea313d9288e21d8453095a1244247842c934b11b427e499f88a610b2487c1b70a791f2e04787cb00652406231842c916f023c25684af07263f2a40dc43b0959204600f87cb87261f2a404c01f07261f7a402c32706291f7e25980fd025d1f561dd87cf01fa12ca3e8c0110f711f3e1dd87cb825e12ca3d3c9b706c626ba3d1c10f093d1e5e27086028e53009439447918be62a1a3acc2290b0d1ce6017801f02691ca6064842c8e4b0e6c216471f823a3b52377c39b0ddd184614f86108e2b0ef46d94703820605b237dc5190a6d1bbe1c9856c8dc7131c48046dd8b32181236bcf9f0c011b260dd81848d83152c2c6856284f3092413c82468d7b047408d88428b7b136c2de46bb953a2b0451b8a9307c2146474846b9837614da331c4890cc51ade4cf89a51d46264a34fc4cd0bbd1a662f9899c8d2b031c0194663823a198a338c11d1a9919a626385de8c9f176c175463f92420474538463983f20bba318c43b0ae918b608e82ee8c53083c2ba462780221e8a310c1bb02fd184e0df88308c230aac2e8460983e20a9c13245f589ae13642618a168b7b135c261886489ef13dc30445bb899a21d22d2c49f0b171774175458389ae13644b8457d89b2136c42c4195834a0652011c58f00450cb61d38dac843706ac10d420381ea0cb20e0c1c1040514ee0d38dd88a3b163c51644bf854633e225cc1510ce1122e06d8f3a890b)) (q (ReplayFast.packedGroup 6 0x3fc08085ec934f0b8418b499f82e606624cec1dd0331266e035836b0629266624b8510930b17c4545497f898e134426a847510c525ae4b584c709c222324bdc4d510f925ae44084d514b513164b584c509be132450b497989a22a3a4b7c4dd09d221d24b5ca5910fe134c50644c590de131444549678492337412149638b222afa4adc419147d2556301894f8be62a4249dc3ab1275252e4ae81fd1375250e060852e92770ea4503454d8b1a16cc2a6493989aa29e249ac54f0b55195e5438eaf1139155e07a86568157155c055492b89aa226248fc3b5096524460fe82ef05d2043c2ed89110965240610382110065172e2fd82290aae16222a6cd4f0b9609a42a6460b898628ba2fcc51912010c962fc83250c15246608d82ee92230e7c2b34901899e14da2a6c54d0b5523fe0fe82e891fb139450648ed842615c2472c2b90b95236e1cf85748ceb116421345358a2e14d212ac1e30c2a19d412a48d989c21772467c0510489232e2a88c32919308542ba45838b06230a338c4d90ce1160e26d84df143d135e2c189711352135c4c545839192160c271896a919325bc26e89829187225c43784d710fd17d646185f5101221fc01e8a589187232433888c29193294453084d11415230e50f84c514fd22fe0a18314916b26dc4be8419134122be4d185191339220e4cc8eaf10ad219e42484cf128d0b9617284d509d22842172c86709a2220a171c2e305ca00ca456c4191d4522964cf844290b708542b8439d873a00ca408c51508b214b2404c4cd09c628623efc4e711191f2e26084b48e531064219470b878a36ca13bc2b904ed1a1e15c885a8c0f15442b845f784de0bba2ebc393085516be25a8429898218120c0c5f30c01059e02980a08127024c2d780930302123c566816708de20420c0c345030226e40c08093091e14440b3891f154e28040ac8621022a2292202c39308090cf616482408303024c0c0833d09de114c5118429084e123c1c984ac867b0cf404985af8e520d2c229842d006200bc00f83990f950cf60498167091e144440484050126123c2888181067a108404784130b5e17dc2f685490b5216c42c385d108e63eaa2d7c0930302059c24785110b5e1a1c2eb843b08263c042d8848f0842023c3ef84b3095a22d402686070ba211cc7d582468baf2a8421d81590966043c2eb862112291a1e19e85ed15a2007421d87de8b5f123c1e28575116a1f7a0c0c1810852060434385af0e1626a40c089a108263a8c4cd470b86961c2a3eac5fb0ab217b2385c0930b5e06043858349115e1f541cf8cd103fa257a3eac345095a13043ea481b80a6038405047d58826281455683f3120e3a8c48145af830216bc34346b78aaa15b22d7c34b0826024c1a285af030210a41b886b708a6288c21684c1073228b457889ab12ce0fcc46645af868a060445687d50b5e0d2c40d48b78be629da40dc3490126206c45f470b83021c2a457c491120116be0c085af115b10ac1c98399115e024a2d7c1810852024c3ea81810692104c45689f1082615342d7824d02ea3b841ad88b7087622ba45bc5eb092605b41a148af895a12cc260810f0f4d22b640d88ce8fab06043ea485b83760dd23eac4290e17104c1b8885a83030d140c04225891e12b445c839300b60f420c0c1811252024c112818102ce281449183c5091e12cc237810f0a2205643108aac8c3b1554104856e844b060404982250e160f146d9848f0c3a12b2385c093091e0f14259810f095a130438587a79f3e180a385c093078a36cc24784b3021e12b426081670a2211b40ac846f0e1618844618eeb11991c2e4d38eeb12dd18764fe85d38be2142a112c9290301082e2aa820b0add060604981670692123c5668511044a0604209861d11b211b42e988e7115a3c042c885b10eb224622e9ca05091e14442378159119225340fe848f0ba518761128aba83030564209892d102211bc46989af12ca26a43d381bb02fe0604087826d09660e7c66845d399a21f5417743c78bf608a418f42258692024c46588d90ba6024c0b3848f0a22104c38588af117e0d8c01184c1049a12b41cf83c719a222dc0fc861d05c608942ac81f6915f23fc40dc4c11445174e23685d313f224d4457859d13c5174e24784130ba6236c260881a91b73a9c30281fd0b3a24e22e9c46f091e14440ac88db021e12bc26085d291b7060c31082ef05d6252c2ed826d0b5d174e30189551542174c0dd83df0b5e09ac1ba48bf9d4e07f445f48d98126123c0b38acd1021233e75381fd129d232e049816711aa024c0b3848f159a20444b388cb08de26aa428c8511d5e264a465c48f0a220564464c1bb0c42043c25784c10a7920462298811084d1f561cf810f09651c2e00b80110faa1c2a460c4c1095922ee26084ae916b123c427c05d02bb01642594093812610a40ae8093109d22c616e8342909f104c309ca5f14c63a8c52d415d8c2605741a5891e8c270574049834906e210a42098687069624544278613117522b645e88af12251b8e02e83d28d5717c4301440184521002327c1fd1d4d18f62638a808bbb046c31e415d81260dc40ae442988a611bc214415d82ba0d244dc811d156e25e44ad415d81260dc40ae42ed8c9e16a20aec6e30d560d240ae809305da11bc45642ed823a05d42098f0108c610b4018802f003e) (ReplayFast.packedGroup 6 0xd4418883c5021215d42b685e70bd217842598125067200cc03580c706d6135a19cc089011e110a188c05706a205cc27f8311004201a403580bd026a077431387d1002219c4369431180ae05cc30e83110ada179c2a9833906e200cc091899886e3022c047851486730c446d98370838307045a7431180ae0d440b9861d076e0ce418885e70aa215ac1b881650c6214521b8c5f509fe23f435d43118622015c30e817306a20edc19c849702ca10ec28a43118ade07e41a583c90a0a0d2c30e826306e2015c0b98351076e0ce427f852907b6041c082843b0bda0c1c18883131a7a399c7038e651cae392c72f8ddd066a140c2bf89d487b7015c1db861d06e215bc0b983510672009c1cf89b107b6178c26b84e3047208b451244e38ca2137615885d089af3d9c18c43db821a043c47e880886e315bc0fc834b06e20f2626b85831ebe270a1b8c34b02b20f6c28288fc867300cc4c2808b011202ec4ce41e784620c6a0b9c3c91191015e1ab80568213154c1dc856c80af18741a5805702e607bc19c8db30e9a15441dc81f9021217442db85b908f6291c0f384dd021e0dc430c84e305de1b3427487548c331dbc7af878889c73a9c3b844dd8c3a07bc6d983b90ba216dc2dc847b148e079c2a884af0bc62b72140c0d10501079e25284ab0a7e151451681990116205406641098672015c6d983b90aa207bc0b9861d0212079c1b8c9f900da16220f3c0bb141d042619c83710b6e36cc02b84ab094a05cc1dc81ef0c3a283c7b08ba903ce02ec01981990212232a1b8c1730ba10ce602b81ef02e6187419c85d108d20dc42b685e70aa612cc2e2812501861a521b8c33902e611a42e8805703de18741dc83710b8a030c06389f886e305cc19c8057077211ec0f7834b148e01fc23485d10c3a130425284ab0a8a06640ac85c515160abc1b88245021215ac2f685ef0c060f6a1e1c151028a2c2219cc173150507be1e588c88313062427184e70da9062637484e90f5d05ce1a58a9702e61554104822305be07da0b9c34b05a20b2419c805702e60f2c1dc8189024a12ac25481ef1516064c0c685470a2a14ba0fac09d0dfd06261a582d105920ce40b982d303ea015c1e583b903120f0c013802108d203321e1c1ef15160dc20c4c4af0bc6179c2f581890add0dc62a2853f03321794045881500650ce62ba856d045a08e4578417386962a5c169805708fe0f2c1dc80c5019226c40b980c907720f2c06284fd13f1073e2f485e1063105ce2aa8209044607da04ec4d509d21ea202bc39500ae1adc4648db30aea15b42f485e10aa6073c19c85d108d2171406180c7013a28f44cf84c512fe05cc43a84e914110ce602b8db31506073e02b856d0bc217a42ba834b05a20b240c4c22d0472280202bcedb130a0f0c1a581cf08d2174427a85c5044e3ae412281f900ae13144bf817313023d7c4e5417389c21374432405789ea0dc41ca8057031214544cf4057839e0d2c1e184690ba213d42e2822700ae3ae476d819902b205cc552853f0286186453783391142165c43843db941627a20e7c3db07863b6c1a582d3136e07d42608985039d0f6e00b8025079d073e16482d113e20dac45f856f0bd217841ed801908d2073a45fcedb045a08e445f49b785a20d2c57e899b1db626141e182d303ea13d416489b695fb3b6c4c283c305a20b4c0fa84f5059208e42b785e90bc20f6c00b89b785662bf40d78375136d2bf627d89f18a8e3f340cc499f93e223f613f8602878713d4541834b05a607d454b83c289eb154428243c391fa15ac11d822d04720f0c27a85f51cce395c7038c1b1706397c6ee844707fa15fc068829304b123f616982d11db60e542b785e90bc20f6c02d847f133e23f4287845308fd16262fd858895e317a42f08a0095a716e4132499f9be6267a4c2c05b026909fe13f898495a336f460e826d1c112b367248b351cf22bb255fcf0702412ade1dc849109652a9e6fe8c051b5527167038e2904d6306a377c08f13890dc61b886ef0cea2a961ca89290a1d2a865508e01182609b46da4aa1954209a41378c0a95432fec1358dae933305944cc4a97853e0982289c52d0a252a2e377842694eb0a7c12e49f193e229d2541ca0f0182174253ec0c1141d29d653982f3153927360f582628673217445188591092094c19c495b94ea256c54646d394de1b4a4e2c3930065270e4e189c509ba27324e1c4d9138529be5378c6d15ee052c62449f193e2293a537ca67162a05446694a67828a051c59e4425855209921ccc399084929860a1831a8aaf0a542ab4a4788de2ea22abc3350aad290e15885c48c33367c30c8bae9417282c4af4a3f9b3a39ec1b78e44947b125c0b28a2d0cea1452516c50f0a22109c0b281ee8d7714a435d4a0f941e1742404c4a314e50b9640482e49387138c4e14a258636288e08385ec942302fc1b54a0b958a094c4ef49b185be282a4cdc06d018e266a02bc0571f3924be69e89b11c0e24bc72540c1817e03042e24a0f88ae11fa505c2e1006523f622a847e866f019419b48c38a32296a2c1c583118623f45304a0186d60c5a4fccea90066049425746bb8d762ab24f8ca37074a29ca4f4c9df067226fa4dcc5eb062d26de50289fd1dd6278a4d8ce4b1c520dbc6bb49af91221464446400180ce00024d6c05b079e04d416d839681ff))))) (q (q (q (ReplayFast.packedGroup 6 0x71c32e865b0cb218ac68780970512099c090861503be093c58f834504b90486088832111a902be0698eb9027a0d440b6803f093214c41b68145039206bc0e5865d0cb61904315812104060264078842f015e129429f814313aa2bfa057c547015e0f7457f41c98a620db4069816d007e04f40a88303039505b675c8351027a05b40e4803706160fe40cd81a103e2120c62e43f981a63ae409e835102da072401b836d0a62071c7fc865c86170db418581af0a7e0f740578c491876055c0cd81c2861706740a581c2839306bc0e4853f07ba197c57941c98a8e2be427684a511c22bcc25e8ae109062b8c06e8cfd09de238a0b6c1af01a63ae41a8813d06da14c40b68483015e14fc18581f1038e072432c8ae115f21aa422684bd0a45072618583fd0906072441b8399829631320e4c3fd09060724626430b89062bcc6228037061505b60698eb906a204f4040836d0a6220240cd81c70cba196c32c8f190c561aa41fc8af3006e026404b839901ba32c475b8cad089205b21ccc267085e01840cd853f08aa0f7425788b9195e31141cc8157195603dc65688390662105c20a86150d5e077c127828904ba320a1fcc36d01a604f42988eb91012066c0e3865b1e32147c1fc465f95ee2b840a684bb106d0fe636280f702be140475b83f90a7e14cc35f451f827a3ae4404835107ba037475b890907f30fe41fe8af909df140c57a43f9997e140c65c43dd8a7e12bc249814282db140c290413d835e05d40bc817d09de0fe409e816d015e316c1fd8c5682db04f427783f902f205f4298853f0cbe05f4241816d03e306840ce8c4a82db05f40b641c9997e12f4659416d89060db40b686b3188905b601b80d312e504f61fc81af01a63ae41ee817502f205f41b6853115e62b8c2418ae1033a02bc29f8af9089a12f40f887e10392197432c86490d5204f428f80f10a0205b20f8caf30a7e2be42268067010214c41be8aeb03e218ec356852283e30a24145828d15d22b9c1a081f104c90fe61a283f890db09ac14582ba87f313bc75c817502f20f74255813906ee2c8c0bc896907f634e21eec4ef1d720f741a2886d02ea04e4255817907f234e2436c1af07ba05f40bc80d31d7202441b685310fc221b45718be3006e067c312486d82ea06bc43680af8a8e02bc257486d89de0d140ba853f10da05ac1f8801b005e0f4421d804690db05d41a2853f078a101402343dd870606bc1ee85470a62034c75c84ef095621b4241817502fa0db41a28931033e24945798c45006e25ce0a58624924b034c040897315c22be4575844d051e24924b9c067033e034c04083fd197e3134649844d02960a3c787493195de328c1fe8ca6924b019c0cf86af0c6e196434881c902962be425e851f1ea214047bf486d82f205f4404cae30cbf315c1fe8c5e8c4b0c0c0e443dd89de05f40bc81751d7214fc1ee84af015e315c57183fb18b50f760ba83450272016c2778eb902ea05e41c1834d06da0f7409743f98c4a0fec1fc8b2c8c4b2ca41fe8d5287bb14fc29880f101f618941ee814b029a2ca21eec0d301021894031819d0392197432f8f550c9204f440484bb07ba351469b828f0c6d20264368b248c4b2bfc66583fb198d13ae25d84ea89df13bc255805b02f205d40698eb906da14c424c834502720d344928931101218945ff865d1eaa1a9c03a84eb09762c92498c1751db118961b6892502f205d40698aff00ea189432f81c9033e24c4661492582f205d409780fb124a20224b4c175130924c61bb8ed9198901d601b8074924b055c0a68afe9013034c5948ccb006e06740a58809039113be0be89cb095e130427684ef068a0d3c1a68925078a24c449b89711222289a498c7a712e524960be892513823b544b44925812a24c476a892493ab101468f49cb835e034c75c817d02f205d4048836d0a6212942498547015e2b8c62d803702ae01d4312865f17fe050c69d49c389de18324dbc4bb10c9267e0b5890d803624323f0c99f0906314a1e1c7e107862baa4cfc1af1599078e0f18269185d05160798144921b00bc1e84145833a05140be803f157e072246fc04d0269218607281dc802715ec6fa866f0d1e168a006c00d00263bfa421c84313ea21840db88de9087210c48681b51131210e0df81bb108526761c986748a4b1494229850e930b05f40bc8c9d027234f24bfc05d042d0e6e2f385110a2a0e6c33a48fd9d5212b2205c2d10e9a17442ba84570b8a0304157824500a2102c03f43ed851a0fb245fc0611f3521d607480691f790fa6223839107d103d607a819b02bd216e0d58c768fc305440a58c40875f1f843f8869f0d29034606883ae902b33c47208b84901f056c7bc47e380461f8a0e1c0d7038620267ab80748fc3388c41547a9877e15b234ac6950fc11bfe2fd83231c09051e0a3814516811ba62c986008dcf17a42f0831a8da713042ef46bb881212ca34ace23101e1b9c26a85f31c46180c407431f8bf616242f4831e8ce317ec702465180da161a318c3bf1b65189e0438d56823f067c08f45f78bee0dd230cc05b1db604c22fac04d00fd16e62b6861d07650f3e02d83ce8b6f03b47b2458385b2045417544e3822e127a26bc5511b010f6e17082df0bf637fc2a885cb0766216c4d843c9993a2e0c0a38cee86230d541ab805708de015c0b9861d0696) (q (ReplayFast.packedGroup 6 0xbac16c82ef0f060bf435640bb88821bdc1768029006a0224045810f033216aa01ac7a7088100a6014803508821bdc75787e8806b00d432d81af088216642cf859301761bb43d887e509aa11ac29e88068177185436a87b50f5615442b6839f078a0bcc3d2405788821dac2cc859f0b261d8c3aa87150ecd00d601486bf0cb606bc220808f0112009c00c8057006a1dac3af87570b32167c2c987630eaa1d9c2a887690406106439780bb03a204bc382852b012a350c5e640bb8ea60ae4354403580ae00a432d81af088202ec27781d5006a043c1a58357022216642cf8119080e1b443ca878b023614ac3c74119821e1b2c32f8735023614ac39b4111811e022404686c30f3a1bdc40087c70f0e1d241ba811902223d7c15a82b706e609a413781fb06ba189c6044035805213bc05d81d5006a0bac16c834b0d5900d6220802909de196c0d780350326147c3c687c70b261f0c2a88203080e24fa28fc44108321e6c412859310320dd42a882b904061d1a0c9c4410f2620042c987fd0aa2080c203873c806b147c27784410052023c046808b0326209401a8593045220620c9c4410052064c3d382ed89aa1fa20c9c441005202ec0ea81af0186023c2c982ed06ea1e642a8820305aa064c64742ed8b920bb228fc02909de196c0d786d10dee1b9436c86f308320bac1ba85db0b9216a2277c05703a213bc28f8019004e1afc09780290882350c29585ab0b3e1b5408a870c8b571bdc08a87268a5713b433c451f8032009c35f805703a204bc32d8327070e02245e2808f193602346408c8b0a3e09ac3a3873d083224fa277c019004e1afc02b81d1025e00a432d808f011613bc37b88010e4e04541938c531936140c75d8c9e89df015c0e8865b035e11042cc86ed0e3a1fe408a8ee9068a1e0202bc0bb1c6d00a635f80bb0052075c1a5877100ae0acc05d802903ba0d3c2208089011a0c9c277877f0e7e3d7c0fc8269154d13be34f87f480af02ec01481dd069e196c062808f0112023404582d1064e14ac6fe8e271a6638ac60785030e7a1df41368f5e80531afc32d81af017611bc02b86c503aa13bc159802906ae0d2c35483750b561e32354c3750ea516ae047808d06ea1e4c3ca87330ee61e6c0fe8d308053006401485aa89df02ec36281d500ae1afc00c802909de0d5c10b44ef81761b140ea819301761b140ea805709de11d435482448e8313b425746c585a2006435f805700520d3c10b80bb08ea01fc193824a80af015c16880c50186174427a85c480af02ec0ea846f0d7e11042fe847500ad0bce27082f28d7f02ec1a686b386aa0752356c4410f0216643c346a98452205c220859d0b1e1ed2353c4411052166440b465f88821d242cc87408cbb135427087cc8cb736642a185128c83314401380191ca116ae16682168a270314047808b0a25153e2a785b304a616aa315cd71029633a230ac3bd0671183e3be82530ffd158e11e85239d7215d228fc089011a357a277c019017601fc044808b033211d443044eb977a15845e44481859a0a1a220ce23105910f63a4882504a61e1a217c229059a091402582870ba203a4569801d00fd04fe1e2813f0ce5105e0178495080b05ac28a43f9898212d41dd82e4843b140c4d041e183c208721eec5db05d10bee6dc856281c7038c22082fa878721640fe889a86fb23e408d88d286430b241138248861713844424303935e226214cc31b144a050a128c1390a29093e0fe8dc08153014c0544203841e15ba0f9c3c50959072601b88be8133016c25640978392025c04c41f181fa040428841df811a072e15585b6839305f404c41c79512227c2648a68837b178c4dc41798afe0a6479e416d889e10f209ec2ab04c903de1938229048503d60768546815f2f3c62d817918d902665f6817717c1025e0bd8d1a81031d6c39b81fd0fa5010615885c0807f3ae401f84ab015e010419380759d56055c0a58cee80830d340d780d31d7204f401f80af06da14c40e5865d0cb618ac0a2807502da0d44255854708aa19647aa8345027201044198f5f1061019e016812e80830d140208099085e019c07782d10901019e020809704ce3f5404081bd01ea019c5908b7516e6112c07b83910c1e2d420decce716120fec67141a188aa250c240416d827a01d41a8883480eb0db4298813d01a6072c32e8f55015e00fc2558eb907e20efc03a84990a620db40e5865d0d4e0fc40b6847506a220ec41f85990c1a21020b6cb19175e13ac5d0414588761012090c0ff025d03d60208072815f3e0401f406780823f545af8096808f07cc12e403f9d7206bc0b680af02a600fc2a383dd14dd00fe29f84a502da02bc0698eb9027a0d4401f84990a620db40a281c9035e02040908b1716222b340d08067089a071c32d86591e3218ac3578099012e10bc07a8aff080a06f45838047161a0a3c1c183c2808f0d0402341bd852a09ac586837d078503d658b815901ea33f40de4121894a05b40698eb9027a00fc298836d039202042418cfd0242066c0e3865b0cb23c6431580f51fea026404b81f10406019c35781df1702140c5c24203973e140c5cd41f1882a2e9c2268b9a83bf099c198828904a2077c5b5850316cd077e12e830703e504860698eb9090605b405781c9007e0d4409e808106da14c45958b2516462c9c0d080670722) (ReplayFast.packedGroup 6 0x13c764401397a6172411f400f977a13ac009400b8352018c0058f431ea23d640078fc2801700240058e4285130a241508bbf03ca13fe7e1864b1bad04160828a2280ef3c2403b44ef87fa2f4a250c2b717791276198817502d512060cf828f0d5d1106146829317863eb45e0443d88ae3c721fcc0e50a823f6c1a88860871315fc5e942d3889a0b4c5e8437587122f1211fcbc3047e2f121aec2650692097a15ec26905790c061828bc485eb15e45e484eb07ea30a417a85a285ff0bfc5e242fd810a1d0a179ced7043d0bb600c8bd285a7111c5e6808f10e90ade11e8bc4856b0c045e2422f8a8614b2101c22f1789005600a8bca83f716041c6844f07dd07b616980e90495025e04b8d6c83b735dc59a814f199907460a7815502ae30f20c9c0d71ea5062604088808307060c0c488b3023622aa0c4c115022e249a0c1c847105e04744224111954224ba05dc1db1561027641e88f502362332040c6bd093a235202bc0e90be90146073803580a201fa014c229049100662208089011600a401a808103da006402b809d0ebe1dac3b486410b2606643b387050aa22fbc10182530e5d027600c81ed0102110404e8641030620042c9874d0ff902760f6835300ae0cc404080290222110202bc01900ae0d1c3be8355069a1c1c15b877280af0064040803500520314061808901161d7c3a8876918a219041a58d430e0a064c5f785a70b822b3a00cc035004e0064280809d01761d4402b834b025d02ee04e81ed010211041a387870b26135c3c1409d8a0202ec0c48057805202240458199010200d402b809c831300a405d833103da02042208353022306242c984d70112022c0cc87211032318c3a240bb810200d405d81110ed60d543934111817607b401a8441004e00642cf8593022239420c1c21303d9044608887670c621d52088c12b0e1a1c8410983bf0c0d02ee087833103da02042208027003205d40ad812f02620d4c08c80bb0b263ba40c181110db202543654111823214040e881b703f60d3408841fb86a61d1439f87330aa200fc47640bb8e9210f405d87c683db020435341d1836a05fa0c4c08901160664393843d17dd020604083550052022404580810332190401a802700321d7c1ab81350e5e0d2c3a8876904a606243b181190eae10642d6841d0b6207b43b341898ed211042ce8d1d0eaa11b43ab4081810200d43b8408180520204320818903f6074415b82b506a61b2c12986f2856b00a4044808b036a0ad41918096856b00a432082b4856f00a41a3864118a21de43678117036a0ad61918c6483a3074404041fb805202043208bef03a3314438984410cd21c5a0c4c34d0e122fbc1a3877306a60624129879a82231e6c3c9878d0ee602be12980ba8103020401a8029004e0064057812f013902be040802906a602bc39683470052023c0458111127e1d1c36587310832056c69081b503130d343994111868e00a404780890222062404a81d10d9e1e1420c8bf3036a0d343b941d180520224045815b04a62f7437981b5069a1e6a0c4c77704a61f12088c347011a022c05d87770db2056c68c81b5069a1e3205dc08f01120234045809518122f7c20c815b0f0902be1a38089011a1b9438c87bf0e7a02543078beb036a0d343c9409d8ebe1c143ab876908320742040c035005211042fe8089004e0064045846f01021b34382812f0ec2139c04d809d0ec6046423684fe813b00d4220859d08da1d52040c44108de11b40408189013a1b54487870c813b1104237846d0102062401485fd0b2e167404e871d121e1bb204ec46f0112009c00c808b023204c427f809b09ae1c8204dc09b015d020622087af0b2e167440584d7100d00d605d82e70052110401380190102314401a8175025e074404e81fb023211b4376859d0da9027601a8115088202ec0408019004e0b9c0ba812f005207443d38c51088204440fd84e7013a1fdc40684190f81027623a809c83f71b9436c84190de50746047808901163fa40c98d2102fa2f9a088c46f07f100d601484410112022c01a81110332043c1a581d11daa1b3a0e8c0bb088200a401a8111069602240458199021e139c27481d11daa1dfa0e8c4751daa1dd2088c6c709aa1c5a01ac029088202240458111006a066475386ab03f21d343904111817600a4044808b0222066401ac10f006904462208089011a1c743278ea70e0207e4240408185ce0064013813503f600a4044808b0332350c220811103a20bac16c84a10ef20bbc1a4808083f70444220802905ce006401381350112022c0cc8d43056a07ec36384e10e250ad66c287d683f7064c5f780c50186022404585a7159e0bbc0fc874d0b89044622080290221064e047808901163fa462c40bb805211040c980bb02230b9c00c8027026a022404581991a861e9a05dc4410176167c2c9819303f6044462882e7004e006409782b50f4e0adc08a86f30daa1bc438a852b0dc21b646cb8fc0856f1c3439187210e2a14ac387871b08323a8c38b42b58e321b94142c1150f4d07ee0c984410176166401486ed0f4e0224045810f022a066438e4193888217f40c9865d0509074637684e10fa5064e22080bb0b3e166417380270032044409781930dda13543f24193898219e404e86d482330f1419c4111888202ec2c980290112022c0cc810f0696))) (q (q (ReplayFast.packedGroup 6 0xe241fc80010c2e2efa0e5c001177e2f2c1fc85810c2e058c5e88013177200bc0438bcd08b2072a0dcc16317a2004c5dc802f019606e404381e3979a072e286842c837300045df8015176e018c1fc8f431eb2072c5ea82ab0371072e5e583f90b02087a000c16317a200041538bc1055e2f5404283f905422f0c1ff8015176e018c1568bc7035218ec35281a5019614ba0d2c01317722f2c280850d090a2f32000c16317a206540098bb9179600545db806307f20084013825708aa2eec066819d01d22b240a5800109762f3c29f85270a1a2f3404386af0c3e11045e9400182c62f440098bb9179600545db83f901e218d4000808707ee2f345e4850d1d6d06560108027019e3ef20b1c163177e2f2c0108027032a033c1ff8bc300f20a845ea85a3039506565e580f1002a2edc0d584bd07f21fcc7a84163834a2f0c5e581e317aa16040b18bcb002a2edc078829f1782065442d41638396058a0f1c1a5178600545db81ab179612f41fc80f1054a0d747a8810380262ee4017802d010a021c5e081031799069e2c0800c834b0ffc0b1c015176e06ac5e584bd07f20e24006410388b609940b4842c801b0d7c00683ee8027004c0b18bd50042009c1528fb302c6115c5ea40139786040c0098bbf179600545db8021004e069c22282d3034a03320d3cbc307fe058c5ea8015176e068c0418bcb07f203c47a884bd09762f4421e8bce834b03b456486b51775040e1ff816317aa004c5df8015176e068c5e583f901e200bc06582b105562f1c5e08335020616b40d2416382c62f0c1ff81a682c7078c0658bcb00262efc2c08015176e068c078829f05462f045e381e505120cd41f584bb04422f445e786671e320b140b141a79796113c00a8bb703460fe40418013034e2efa0f1cbcb089e004c5df8581002a2edc0d1808307f2185c0e5cbcb002a2edc0788021004e033c066845508a62f4410d8bcc80272f2c00a8bb701e200840138013019e0ffc5e182a11f5601e47df845317aa2f445e68bd30af2086a009c159039600545db81a301062f2c1fc801317aa2f1411b8bd3159215e43454013810600545db81a307f2018c0ac81cb0c6e3b345e580f110b62f4422e801283972f2c00a8021004e1114227844d17aa2f4415780cd05c2043424b8942834b2f2c00a8bb70106068c07883f91ea212ec5e784bd17a2018c7b5868d0c663c6432283351ffe05d408f836d1fb22eea0cac64b0ec9057e17a8bbe8207194c7ac81e5043100565e5815f002a2f541578bbf05562f040f283f902060e247e1410382be00545ea82af177e01940818bb905622f1c1558bc1066a0a945e183ff034a032c04183f901e200bc3338f591e3216b47a140158396199c0af819517860a845df829f1782079400a41cb82062ee40af819517860a8c5e3829f17820cd41508bbf03ca069406583f901e200bc7a28f1904b6058c2d385aa832b2f2c15a8bbf03c62b2403081031772057c1568bc7054e2f041ff81a5017e020c1fc80f1089e3dac0ca868302ea072c1b6836f03aa2eea0e5c3ff03962f4a0f1c1031772057c15a8bbf055a2f1c1538bc1066a2f1c0078bbb06de0ffc0f1823117790ad61d683ff034a040c5dc808307f22f2c0d3c5810c2d06960af80bf02062ee41fc8021004e02b40d3819b034a2f445dd8bc70172003c1568bd515922efc5e584ef02d906e67d88bc082bf057c15a8bc682bf040c5dc80f1005a057c25b8f1f0372117422d852117a106e625b8f1f02be0d740818bb906022efc016853b0aee2f2c0dc81a507f203c4017833505fa16b60b184470b5714042168bcc8a7717140af4521979a14ec19a81b8896f057c0818bb9034a020c1fc8301177e01941ae8637004e008422280cd096e2f44340866b005a03b47df8bbb17860dbc16085c70b7e15dc3b281b886bb008401380cf1ec9057e0818bb9034a03c40108027005a2f542d580cf019a11542298bcb17a22f34281815f0d4612140dcc35d1781057e22a8bd108a62f3428180b11e3e1a440af852102ea14c40dc8ed3177516ae5ea8301177e16ac2bd8bd28b57040c5dc81a506022efc1fc802d06ba2f041d682fc8b4715e45e9401390b604ec0a08bd1097614b45e7854100262eea220c0ed01d22eec564814b07fa01ea1fcc44105ea2f0c14783f887d3050476783e88b430b84081830d069202941a1444180422efc14d8bd508ae110227fc1ab034e2edc2418bb887d70a6c25e858109fd01e61528f64800f19bc78d869d0c3e0fac00380788a3f3c0c3b244eb8afe2f2a25bc44d17950ffe06d80d91776003c56441cb8522072a1fcc2ff178d0eb62278bca8027052c0098ac885eb08cc5e241cb8b920b020bcc0eb0cf903965e4838d05e9003e0078013846e2f12007cbcb00262f3c1fc8bd11d822f240078bbf17a60064034857f07ea0e3422683eb0d363c0c3b281cb1781004e0078bbf17a6006407280691d722f241ff845717960e340098bc1194a0aac5e3825717a211340bc4013977e2f4c5e5857f001e3ae45e483ff0032039403485b705622f1c0098765176e19bc34e83ad096e120c5e88bb919ca0db434440139f6219bc34e84bb0759003e75c8bd3177e2f545e4801309d62f3c1ff82b7001d13ae5ea801317a62efc2bd851f177a13ac0078df507e219bc34785450b4214ae2fe84fc8a3f) (ReplayFast.packedGroup 6 0xd820f1c5e307b102ae0948125015507862788bf88397072c48b41df844e08a42df41db82b6141a0e5c9970be6180c26a8854838b154433941b9845220120d3c48909c5069608b8dce832b382c60f826b1c5d064e5608ac70b662b120c7c62b16f505b66be8cf502962e220b1c287069204f20b0c16109a225ba0b0c16109aa1384504416190c6131c43240b5895602d20afc3230265055602d84ab1db604d20a7cd5b19b2052c5a94141845a174209dc3dd0ac9047e09484ab0739040e00887bc81e3117452140eb82960cea072c5e905c20b7c1d9856c819f01bc2ad8edf003a04ba05bc3bd0ae902d602d873907a502ce05f81d4813b02740598117023a214a059c87b022a261a058cbf708623622056c05315a901ee06f805301450016002827b00f616742cb8aae80f709ec55c855d04f6258a03cc5b90c3a186c1d988c880ef393470483351a8101be017801f025d00f601e81170236234201ec8f7022a2622013c03d004e13842738a50800f001c60a8bfd04d23032022c921022a26ea013c03d14fe00f426d8a58804b146454840138026225c43f84c3111500561e48015188605545854015829e05245764013802618f443b401389b216ea007c5e30bd60c62006c07503b5002e35d84ae801317a42f08316800f001c701826d1b6d001e137826b1b6100160c7851d038a28d2000c001000e057a000cbc300020a3c5e3828d05fe2efa000c0050001001e00a8bb7000e003c56480ed01de2eec35a8bc2800b2f2c00a8bb7000e003c227844d01da2f540058bd0800300145df82ff0001001600a8bb7000e003c5648013002a2edc0038025000a0674006400580122f0c00a8bb7000e033c0078ac900c21abc7a18ef5066e187c7ac800500f63f0c1f08bca804b00545db8007019e003c56480b31e19002600a8bb7000e033c0078ac901d63e545dd4001978e001c00080ef1785000601280831772002400a8bb70352001c0078ac9000203b45dd814b06de04ec7ba864d02ea1a340134025802a2edc0d48007019e003c56480610d5e3d0c32c8649002a2edc0d48007019e003c5648061000203b40778bbb17860f5c1b7811f177212740c94013829600360768bba800f2f2c0008007016a050c0094007801e2b2400383ff001a2efc146838900f22f4a009c007001a2efc146800f15920ffc5db80130aee00945ea8bd308ae01e42268bd1045e002a012c00f1592001c0068bbf176e0a341ff816d089e069c1fd84bd179e0b0c5e84013800e00345df828d07fe004c5ea8581089e208430b4013976e001c0068bbf051a003c56483ff17a6115c2bf83fd10420fb47c48f41179a2f44005854300262f043b28f1b0c3e01ec0b08cbb1792102421d847e8027077c19f80250f6611b433a400d80260a9c5e082af17aa001c1ff800f15922f4c2e48203177a011400685a70cfe2f347aa814502c22f22009c06d1e5a2f345e5806d00262f4422a82ed0199004e0368bd3000e003c5648019019a115c5ea8579052213fc7c4400d85160af2003cbc317a6057c2758007001e2b245e583fd00da2efc0358013001a2ef411c8bc4801b078401d8076800f057c0068bd50032003c564829b00de03340038bcb089e01e2037c29b001e2b24222806f179601e61fe825880df003c56480150025003600c800c801f003c11f4027804e05aa007c0e917a600640078bbb00d22f2c037807917aa115c06682af05560ac45df8bc1178e1d947ac867f06fe128203ccbcb17a6172415b8eb901c901be0748bd3003201a42bf8579177e2f541578f64804f0cc40f4401380262edc00c806f000e2f2c1fe80d71776033c0138ce503ba2f4425e86df08ee2192013c3ff1786035c1ba8bba8027035c5dd83ff178632ec1ba8f4e800f2b2406b8bbb07fe2f0c05880cf0002032c15282a1053e2f545df8bc10af61d94337869d17960ff4009800707220e345e68bc9028610ec65d8545081211fa00ac0010285004e1fe8c28801b03bc03c400b97762b240a580b1016a02dc005806d1e1a2efa005c2ed00160a947df400b97862eec5648445001614b45dd8ac9029614fc23b8bcf179614cc4db400b855e1ad45df4001805e2f2c0098bb900021114226844703c62f42000c013177200545db83f901e20084013816317a206e4005800117aa040c22e80cd01da3f340748bbb17862b240a5828280032f2c0008bbf0b02058c5e8800b032a06e400a8bb707f20084013800d033a095c5dd400b837200045df8bcb002a2edc1fc81a5015a072c5ea858100162f1c1548bc10eca19bc34e8d1103f62f3475b8bc8815b06e40008bbf179600545db80f1015a0ffc5e182a5053e05045ea8bc10c9a160428f41cb837200545db83f901e20ac41558bc7178206a47db41a58372058c5e88013177200545db83f901e214345e68087034a072c5ea82b1178e06a47a841cb834a004c5dc816317a214345e68501037200045df8bcb002a2edc1fc85810016107c5e385a705522f020d2c1b902c62f4400a8bb701e202b41ff8bc3054a0a7c0a08bd51782191c35081a4837300045df816317a22f2c00a8bb709762f3c0dc83ff032a2f0c065853f054a0a7c2938bd5178216043b28f6f034906e65e58015176e12ec5e7816317a2008401381b9033a2eec12b80cb1ee506e65e58001177e06e40e58bd50206)) (q (ReplayFast.packedGroup 6 0x22547578a7a85fb0f5c17e83d90be20f5c330889c87b30f5c0558ab287af02ac2c788a11546139c1e9c21f0c050f4627384cd110d05161d8814486ff0064349845706fd03b600c832705a217441c5845701da11d406482af12cd0f26514859715650ef606e845907390ece7c083148243033c09043ad8d62267c06e439d891e09421c8c36707110e3624785ec8713119c1ce436986d203220c7c133108635e46b98ccd1aea063c632435f825a0d7a1bfc47b01910df623d82cd88d2032204cc099095d0ad675c824483f707ec259405d80ba233a055c3750bfa0dfc1d680ab056a0e441c684d105990ad611485fb06f902ae17383ad06ea0dfc1c485fd071a13040558161056a12bc256806f00b611bc1e840ab898200640b082b5095e02ac28243af89d228621c6c3ad0bbe0e321d6c37506fe11d41c4437f864e0b441a780f70052013c19382290bf60d341bf8216873b11e4064437d85b60c8c1be439192da16744c94389871227b434f89f4871b2a1c2ce8a1887130e241c687df15010e36266892a8713177c446862f15010dfe01682df14c10df61a3831714223ddc4b3417181fa05c21bac65706ea166454843758cae16642ef84d5114d0dbe1e0862286c33abc52b435f824e00ca0e9c1d3064e0b3c1c5435d89aa131c43c433f89aa227219dc36b05621d6219bc367018d08ae1158588865710342594301824a004217fc365064e100217eca791d5e224a17ac5f703090bb61cf86c085c70e7c08787ca85a7146429c42cd92e2213426a896c8587289c43484d51425039e12380e70485014612380510485039e073807e856b179c282418f835603cc15a40e1859e063a013c0e1014d004600880268557004416142a980220aaa134c011055107ee00881fa841b004410640ab802202aa11bc011046d099600888f0823f004408f40e5802203920eec0111e590646008861a831f00447dd416d802223f203cc01100f1053e00886ee828b00444fc413b802226c209ac011120104ae00882e2820b004432140f1802212fa05cc011017103360088fbe8193004406640c7802211da019c011006502f60088ea880f70474565407583fa04ea036c3ab0d8101ae506893b144d01a6134826480470ed4256402180f60644097813302023bba00bc10502850046008835100d20044036806b0042005c03a812f00461bf46b08381062901d61a6801080d301b4034824900470c9c008c075002202f401184c1025501d601185d300230044011814f00ea04d437c80c70fb6046c191876c818f004401182ed0fb6008c3f584890982127a008c0bd00221ecc0118e230022174c3dc40bd817a03c41d780bd0046130427984ed0fd61f6c24486ff0fb61be4633876c817b1fc43698023804602f403685870192031c2e040238046207a095c5df0fcd02f6011801100d204ac3de881f0dfa104423a86510b9e051405e81dd0d2a008c008879f037e05b427384cf0fd505b603487ad167a363c6ca8d6f088e0fb2095c0111ff604ac3d94023804604d619580748047008c415412b88ea0eba081c39f171903c671187d0804717c401181030dd203c2081c0230be201a4301810308220b3423a869509ce1bac1df86da81e3004403486f50f6e204c20883bf0f2e1f6203ac6fd180601ac0348021002e03c403a8499026a00545668e770a8204ac3b687eb0236310c64c84bd193d04ae0358069002e008424c8135002a13042ee8eaf0eb901d60818c030f3e01ac034812b0fb6053c03a82f48257040c03580690fba04ac006814f89da0eba095c0bd00d6040c0ee84ed00da078c4cd84ad0b7a0efc10f860309aa1f8c3f340f182561f7417e806900d60bfc40a8e0d00da053c169818f0ce2207c2c080f102d90b4e036806b05a50bfe035806905fa00340958c0309f2040c23a851705fe0084095801705fa3584098810f1c1a01ac0368069029e032418a81e30ce2266c28d86551eda05b42c087fa85ff300c09587db05fa35840878d350fd50bf605e86b28257040c05e806b00d20bf40ee81d509da04ac00a42fd8206300c3cf80c900d601a40068e0d09da1a540df8ccd05fa1fac25e852d10290bf60358069001a13041f18e0485eb01b403583e706290bb627983ae859b136416642d386b60c52166c4750d290b161de856c8587022c06642bd915e26aa15bc34706d50ad625e83e8855b13b425a40279d5212ca009c02700250aae2f682a9892e125401942a79b4a36442c08d62854b13f411242a1895604ca14ec44b1dfa0c5a14dc4c712f50a2604482870e750a0e04985e484ff0004643826b192109ee01e883f023a215a137cac1158e163455d40738072035c0a8807284d30b9450f84cf10dd0996172888b142e139453f420b83e6179c33941898446091a071c2cd0ba20d5c10780e30c51058e10782cd0aea1744071c20b01c6058a0a6c14d15c10206040818911f604544c64137805e007c09b425b800a399a106c205041a00ca12cc0f503aa151a08bc25906fa045c08a898a84b321fc420811d10b1095e638814719a908fe1cd857284730564336423781da3fda0f2c1ad03c908be2118416844303544364219805a086210fc5fd04fd01ee0c8807a84373b6c4d64219803628f20a4c14914cd05860b084c484070b7c3ea41fb80b23b8a0f4c12f0266016c1ea41e5853a) (ReplayFast.packedGroup 6 0x2a4c4548a730992069e0d388a884e70254139425787620d7a0d2c8a91246257c50281b50349051e12b814715f5126654b85d0892f11ec66e4495825a05b2244c1390a7e0372055c0ab0495121e4ed825312a50eb62eb899d075912167808ac4890307e42b244778ad22aea1d2c477074a299223fccd114da292c5178a8c88f32ab45498a4f0c1629ca1d2c3a50752291223bc3a7075228ea239c74f04a61e220d3ca9314e6069c4914467836e06d44f9437f817a0dfa232ce0f1c6609ac6114225844a0e72231cd4f08a22af222cc8a3111e217444d88731a3a212222ac58d12ad114e5618d4f157111360c98e6c888f055c6bd41a5949e29cc0d28922832b06544af443d8a5210f2137c09d04dd11064088510887b1024732443b92be248c2008dcf149d06560c98194885b2e1c6bd814b19e510265568a9d0a322a4a1ccc4ab0c31095e12b81510731098613081f6828f051c58c406980d20b94204441f805e007c09840bf817e075a20bce991d1e169c70d440988121394265888a8813225c2698a7e804b0094555440191522ab40db8922804b009454d43f983260fe214fc3bf053d0f963bd84d50d9d0cfe19f8a8686c713a4268888486770b74117813a852f22e419d86b084ab10641f28f0106c60a5c12a40ef81de12ba11cc6b9047218821ffc1910add0fee2f9836084f704a40928190807b09ec01e887c87f3017c73443ef80ae0fdc5c343eb812a094c606413f87c2386a068c6730232034409f4289811a0a2210cc02f04310ede2a983b687b3124448f411f894e047a06dc0db0901071e1ec81c6877b0e742138139077904d62f58493092204d417c437f86fe35a21e7c4fd1ccd0cee1dd84fc856f030c15b431785b617ec1918229062e0d341a3833a8797004c27c8e66879313041ba437f87820ec41af80bd0e810dd604e860486c302743004341841e0b2c125418389da0f545d5848f0a4a060c1d8842685370a6c52b84e111110c1e1a0830713050d0626c8486860f13642ec4305860a139c49c4305910a133444942c9877e15d212fc059096907ee0978033076200420c1c39d11710446099800081df15ac0c140ab81de0b5204ec1fb015602741df84f5060a0064088825f0959027604e859f0b2602ac27a8a30813b0274164894f0c06135454842c9813a229a14fc4ed1ad2044412fc491047b124c0f341fb84be07ec055829f0b2608f416484d71d5e2952164c4f5130d08f612f80ab09c208f414f859303f60dd44da429f81560a7c19182db069a084c1a3867706aa15bc5ac8ebd00b604c407d81cf05630c6c113836a853f02740fd89bc84bf02741ba825f10fa164c43d425f86ea02ac0fd825f0b26214c1ec88870646084c33b84890f4507ee158829f0b260dd41ec81fa85630ac414f859306ea21ea158c29f06ea087c2328593110d0a7e14f809d06c2097a14fc8d904bf027443e809d04be131c444425f813a255211ec323042619dc08788db094507ee2ee8a6a83cf08541048032822315c42f384ac81a3154c2aa835e813b027423a80ab01c60342076c01b0796079c08840d1815602742fe831101da11bc164810901a207bc00c861d017a13d410f803303f6142c25741fb88d207ec23d801901fa08f41b48358847b22c41ac41fb84be3f2414f85d083cf042400c856d0bce17840fd40ed815617f427a80e5843e058430140d18d2603b4158837e813b02ac00c809d0c3a01e400d80d1077e02f4072812509650396068809d0156006403c801b0c3a02f41df80e51d7a057c25884c10c620f4a072c0d1013a02ac00c80e50c620efc18281e681a30dd42fe801307a50036006830301a1079e2ba8411047a15b42ba84110bc2079a068cc35175a344c0688d50860b13041e9418f8be6296a04ec0ab0bfa0c441ba809d03820b941e4818f10e228c451085f10cc10b2630e801906460b6c1098ebd0ade0be42a9835f079d07061688a7d0d25063e2cb891b07e62a8a0c1c4a50bd9057e07d812f00b2044600c85750ade04161e58190813b0dd42fe80ab062214ac17283e90c3a05cc1f781d9020a0b8404e832302be063c2b18a6f0906041c18283070bda0444122820f0ad6070423980a1013623a2088c019021b0b241ee409d86ea02ac30e8173020a17f4188852b07d20fbc0ec82e5013a03ec0868213031e0fb42398cdc821b02ac30e8173020a03ec24183e90aea01441f585a1061a063c30483ed009608d41438110813b02ac30e8173020a0b842fe831106ea14ac1f483ef03b20b9404e8213041e04cc0c78acd0096337411d8231017e0c540f1836b021a0d0464e89c50305063e0c78597107a21ec4298663110d063e41a884d10ca198c431410580320f9a04ec0ab06ea0fbc2ba856f00a2073c11382b7015615bc0e7857500a2089c2f485e706ea04142fe83110a560fa41f781d905ca04cc086836b02d214a464e8093013a165c0c743ef82e60c9c349845708e601fc19085c487db2e0c64e81511aed0fae08280fb0ced0fa61e28bd903e50f9e0198191076f0edc2b64105803215d41db810487bb11cc23180c8879327f42cb89e286eb13d4055435d82860c6217ecedf01fd02ae1ae82fd06ea02ac23a83c886bb16742c782fd01560dd410f8475142a3ab4435430b86ba0c2c52943d987b2295426a887a87b31384263888687af)))) (q (q (ReplayFast.packedGroup 6 0xa12057c09d015e181207bc2d101ed00f638886dd0079008e248802281f3049408f40e582be04ca068c007200500860298020819713d414d40bb82c60d62057c0af09aa134443840af875e2232055c5e704f612ca03bc98f02b6231a036c06f077901ae4e4841913ad015e447841910e500be4f289ff083227ba003c317000d00ae07d8a60800f0c941a38355005600bc035800708de004c0d3402b80560bdc015832300d60504017820700ee0f642ad846d05b60a642f181c680570d4c035802f08da0b6c191834d0cee04b401585e100ae01b40738313015608bc628835e815711b40b8846f1ee2076403484fd001901b6111810280d701ac003849c80d701b40fc802f00ee001c035406d805e01b416d832306a60d34055822f18a212941af40ab80da001c0c9805f069a00bc055846b03b214a420484011b4502ae096832306a60d340738227015501de10980d080db0c8c003867703f2084c035cabb04de0ada015c2db005e049c17b8a6101a2088c015405b9cb60fbc729402f86aa0d1c711800700b60b6c017806b03ea0d4c1a681a480d7016c01785e300da01ac20f406d84a219d409c851080d700bc02d800706a6043c0358183087500be035805b06460b6c003867703f2081c109821101ca02ec23a8141005e144c18d8077055100be1918677000e07e4109805b00d6039405d814108ea178c01780af062900be2f183230cee084c02d806b01ca001c1a9834d06d6032c07c802f084e143c296847500da257c0c9826f11ca2b1a07cc5e3080a05ac209844108ea064c242813481cb001c1a6848f18a203942598741081a07640578acd115102be07c844080ef03e41cd406b9c46001c057816109f601dc1e6806b0262043c73f84a314b229a41f08a0c826302bc1918353000e01dc03583cd09f6058433b81f9139a11fc10f8e1480ef02bc19182db04260be430c8076815f016c057839d0262089424482a4826b2ad4558821f083904c6096812700b6084c1de83b9047d02be02d848f064619dc2598213075a2434202405b9c460d34003835300b60692054ceb9049501de2b985e10435016e0038353015e04c4087812d00b6081c03b837f087501de003805b042601da02dc131000e0d4c087805b015211d421d40a9800e0d4c0578131024e04b41ff80779576293c51b832d1581016e1918131025a001c1a980af021e0b6c1a6805b030a01dc252837e80ef2aec08780a9030a064c02f800501ce04d46e98c39014a12ac7128e8b04da157c4ac893d1a92252202dc34d025a049c0038353015e043c16d8079032215cc2558077026a088c0fb84090a520764034805b06163bf451f41319c460c8c1a98677042607e4003813104ae06fc23a8479053906fe0fc81bf00d70e940354257864619dc0038353015e084c108820703f200441cf81bf84c22aea098c3230cee084c0fc8007026202ee05d8aba82630d34003832306a619dc10981310326017c0578211040e07e400882c306fe102429481d904ae06fc6d142c3873e001423b42b788c6114a11fc23f0ae6022c0c842b1950a29946088a9e853b29144898953043e09d205dc261017611445618a4d063a29c210fc487156907d61de89450739061622c8131037e087c0fa8185012a293452489c90a9e292a057c8270e561e243a787c9015e200a10dc21b1d790a261f0841684c3159c668854b1579095e439888b111e225c45688a2843f06fc481890b0bf2241a0fac947129225340d0c8670df501b60368a028263280c4fb849f13f5016e02d893280db27dc4fd89e500da279a02dc8dd13ca119c6e7400786a6001c75e800704260c8c33b805b05b60d541a3834d034204c407d8b5905620c620d0c00704260c8c33b805b05b60d34093856f0bc2064415b835c826b068412c407787720d7a003c317068e01dc003846d026a11bc172413580ee001c2378077000e0c8c236809d0bfa0f3a081c33d04c1039609a84ae805704b409383b4800f0f4c03b80e5098200ac23a81f5058602740038207042202f4081400787a601dc07284c1005611d4161809d000e178c081c4ad073e2e346e18979145500ae1e9809d060a0f442a5848101ca0f4c26083d1060a027400385e3020612b2003c0e5064619dc09383d305b60a7453084c104460c8c1aa809d05b619dc0548397005607d42ad85ed0952104411a80070d9613541444141844e3bc40a040e58bfa039410f80770bfa11d40098602838f12bc23784fc829f1034257400d8a52003203bc31706ea0274191834d029e022c046834707ca0adc03b414f829e084410381f906ea071c260809d017a12bc460839f04ae15a4161c5fd06c60b0a0a7c375069a0c8c0e3835509820b6c33b8347025a049c0a784a505aa031425382b7028614bc0078259095a0c14176882285ab0c8c1ba84c1038e0d5433b8347025a049c0a7834d092a095c17280e700ae089c12582d5128609620a7c48f07aa10141c9814f077a088c1dd80e687a30f441eb44a78fd2135437b4397824e04b401983970929071e18b81c6894b088c121830b952e3ddc00481f68537027410f8600838f0dd42fe830b0536071c2f886648157015c05543b5876a156c01985ed09520ce21dac3b5128a3dc422141bf837e06d4485446790be119c46e44a19466281c20c8a1a893f27fc2a68932893b) (q (ReplayFast.packedGroup 6 0x92010c3270075006e00682cb1e520ca4193801b02e20a5c2478acd00ee212444d891110b1006e193836d017e012a006c327001a0922007c5e303050036006836506ce0014194832706da088c186800f002613e47148b8319de006c09981750042000c6bb402181b20fc40248021039a34f460d80c90106068c01b8445117e0a441458e69027a381a00dce2919de006c0d581231cc9003e1a88327001e0034187822300de092c02c82fd0419003e006800f06ca0c34187830906520d441938acd06da012c1c68549049607e4454809d0aca081a025c16f027d00ee02f852908121132007c37b001b0c9c12483270716001419483f1044e0034007801309f2392c7148b8319de036414781a9003604cc0e681871a7a03240108083088a072460d401b99de2e0c00a8c9d00e203cc696400f800a0d3c193800d001e088c0ae824a801b0c9c19483f109063e040a18107088214a4006801309f239947258e29170634f464e81ad06060af406c828f010600e408d88bf0892184a006c143020e3e040054005864e0014114800d00760b3c03f801b02861b9c282403b801a00141148064801b02d40028379064e00a2002c0b506ca00341948327019a0d3c031804b00760b44167823b000a01fc6bd8c1d003a006c0268edd02863284568820119e500ee031803b00cb0c9c074896680c700ec1b2832704920b440708005088a377c1238b871af6019467680d71c1202147d882931eb23d0c0ce819b19e6120c6a0403b864e0d3c1b2836706da0c34225803b009608d4118806303da0b32031c005183a35ec70480d51c5a33cc6de828b00c606747cb403b86ca0c9c1a7844b061a088c1b3853101a60db4168822d000a35ec5c38cf3085a36f406b803b033a1892069c37d000a092c216843f1b52212a066c37b016b003419380b501a60e2c16380cd0a8d034e1938135001a02d40e98329064e034c768807f0036050c18a800f044e12bc064816108ae1a4c12d40d3801a02d41948387064e0d3c0e980d301bf0c541208143005a006c10b40d3864e088c11380c908d2096c0b0824b042e25fc12f40b5801a0c9c19480d3016a08a40048504816b0c9c1c582c705a20d1427d834f03a600146bd80d5016a337411a81bd00a102d61938e4d058e0db405a8315048e377c241827d1a821a2470440d5888a170c72d844f1cdd02d62258e09052a02145c3822d1b7a00ec06b819f117e3e2c0a880b51941034e2a2800c817f0c4c0dc400d86a20032039c19d033633bc2418d3c801b0ca403484fd064e0db4006804b183601cc1b383651d8635dc06980bf0aee17ec114812d1bba035413382cb1c520a3409840d5864e0db412e8e070eca3d6433f82211c5208ec6dd8e6704da02740c840bf89fa01a405f825a80e70c9c03484fd0096306c108825b0b8e0b4471480d500e50036194806909fa0c9c5c1800d04b6171c1688e2901b201cc1b380bf87ba0702039ce2906da392c1c5828f017e3b4c77d82c11cca19ec34281e50b8a39a2006c3270bf608a417f812d0422003470382791db9003619382291bba0bfc5c1836d1f623d6478d867f0c3e037c6bb8073193a05147c08139025e07a4029800c81bf3ca40eb80df1c52088460d4211864e04d209fc529159a0c0c5c28d791a7e12e464f408d8032023440e87ed0f76084409f42138032023c0468827103a1fb414487ba842311cc4134207860a081a075c3bf015615b2001cf75000603aa105c20d050d081e3c885fe804f0a7c1a88329022e04cc235895f1246293c04a80011ec6009c21a824a840b388c27a83c5068a1adc0c9805f04c628dc5498ac114160f8470e40c18182069e1c88351034d07fe2fd83db0452154414c41f789ea0d140fac19303df2b1450589351581030627a80c082e718740b983e681830b4434984570b8a0304113896683c7123c08481ef0276232c0e040238046082c11e81f2820b0414055415d842e25fc0ae402b8bf600aa0e3c941023a22f20dfc45512b906e600b8edf028506de03783d8834f0b4409a838b017e3b4c2e285d0834b0cac2574191929a21240db88bc831f1024556892311522a4c2678eec81a30dbc06882428313085c12141858bce1b9c24184408083010422e845b0a1e26640a181e28307179c2f5829882e3120c0ad416d845217ec00d807d0782298412385eb02b9051617080fb028905ae4dd858d1365015602a8f7082bf26a42be898a82b7123c2204145845213da0a0c8b90d6213f41e083b1081a0624019405980b2085a015c02b09ed039e111820504850146028824701ce01342594135845217ec0dc89a7028504c617982ba825b00b416f822314c1049e0a2816c816b02d402d411f99da091a089c39f05f5040e02c85b5025d01de00380cb0206001c03b8113013a047c092c60505f60b8c36b411f813a06044bb4113800e01dc04e82fb0226047c36b811d0c0217cc51c411f92ea19a44bb4113918a23ac36b849b0c0901de0038077013a049c08f809d0662093c6e086d705f607fc087839f07461ac430085f3120a1fbc5478a770226095203bc12d013a072c092809d1b861804302839f0baa17cc26083d512c2263c03b8508824b04946e1412d813a0bec36b839f021e16bc093c09d05f60eac0c78600824b18041d585f31301047e34c86008207214448a889d067e) (ReplayFast.packedGroup 6 0x16671183108097005c07a846906960d24059804b00b1018e234847501ea388c00b82f1070a187407183110c220d640598059855622c200bce23002d01462a98572802f0164028874d08ea11a42e780cb0ade0c4410980b301e205e400b405985a201460288385015215d202ac0c3018a1712028c475062211ec0ea401f8696007a026c3691161012e0f58610803f012c0268349068e014400f8093050611b43718055088501461a4804d0412184410a805104d211bc2894051876e013410a8371025605cc0b485150686108413284dd07b901362378513021a0d241a5804d08de144c2e883dd055e09147b182b5088501361a38093009711bc0914049940a2ab40dd8922808f045c088404380a603f40c5812e8083179c2b584b2803f00c400f8216807b122c06d867a80770c1c0af4039813a2b0201bc133025e0404256402d9d661262015c4750621009e0758310803b00740334023838e24b2010c0070005006e30085f31431005e2f085e91ed2073a00ac09d045216242f38113085212b2004c00907ea100c59c400f83fa3342006ca6f03a200340a48153160100360e8814d15c900266c183fd166d001676a89c680070c9c0018005001207fc1a7829b064e009a004c3270012069c19383290796027427c801303fe0fe2004c3bf0c6218a400a4005800a032c0014005864e00140078329001a002402880e919b9003627d816106a204cc08b8c9c80130c9c0018005068a0ca41a78249048e0b44167821509ea0d44050820512460024037806d00be064c2158b891bc239bc60f8e5d1cc615fc140400986f20e1c18a8483012d00160018005046208a41a780a5064e0d3c1a283290536102c02f81931416382a002c003000a00240068327068208a414f8015802e0a6c00a4017864e069a00ac32903ed00260028009001b0d44099400984520a6c1a88327069e0d142258329000a08a400482d1045a206c02f81931c1636fc60f826d12bd00260018009044e0df4193834f068a112c1948229040a0e8402f819480130ca419384fd00d2008c21e81e308f900161148003064e00141a08009001a08a414d400d864e009c1948327002613e406083f88013000c002822905360efc358829f04520ca4193800905a200ea004c223064e092c10a8010800b000c1948327000a13ec0b08c9d00120c9c01040098652058427d8229064e045c18883f8800b08a414d8351064e000c1a78345089608a4111832900120014184830f0496085405e80ef00210026168822d00860e8402f8193171239bc6df8e5d183e382c1fe826d126d00161938003000a088c1c5824b042a02f42a284ae800b0ca419384fd00d222e400b4003864e0014001800d00120cdc1d940098006001419b8015064e00341a28009000a0ca41b68351069e006c1688081062a120c0de8ca1005629d4101826e803701f4193834f062a050c0168188802b00340048003000a0cdc193836d06a20c54241801500360204015cc79192a314c3448c8080370c9c1a2811e802b0c9c1a780de80130c9c001800509da0d44004800d001e026409780fb066e0c52006c003000a089c06340098e820ab42f18493078204b40fd400386520c9c001800d002613e400488df020203f400a4017804210f200ace67013a110421e4009864e0014194800d09f2004c64e800300fa00241938329002613e400b85fb0b9608a4096813b030a0aa2004c327000a0ca400684f900260054004836707120ca4009832709f2006c010c09d1ccd006e193801309f20fe200bc5291cca0c0c15e811b14be230c5314009801e0c5400484830882005c1f1843c802b0c9c0028329001a13e400982271cce02741c483f8801b0014001807d064e00542e58229027600ac0064015800a000c193800d002a08d47c083790629005619380050006003400a83b306ce0e241938005000600dc03e802101ce006a010c037002a0c9c00280030652003c121800d07660d9c1a280d119c217bc010815b0082062c14d819480430d840104037802a0c9c0028003065200347c086e7068a01f4097813901fe056c2f78361031d005619380050006003403e8223017a0054184830f0bda006c06740258536064a00ac22300fa005400dc40f024d00561938ec30715003603e800d0446003c0d2400d817a053c0084003800a0ca41f88327000617ec1148029025a0b2c168824700b2085c0b680248007001419483f1064e0db400682cb05a2005400d801309f22e0c012813302ea0ecc1c08f811aee000c6774025802613e45c1834506da327401c8025070235dc1f68073038605d401e8116804b377418a8e4b090634f43448e071f9e29d200dc327002a0034165800f00360d44081824680370de41658327062a050c259802d12fe091a00ac00d05a20b2c1948327045a0054087801b002613e47338dbb013a0ac40df81fd02d5006e1a28015001a08b411182cb000a112c00d83790252049c16382cf064e3e040e781dd01f1006e16782cb02ce0ca41688f2905360c9c1378d7b15a2064200ac00d045a0b1c1658329064e0db400d801309f2399c6dd8c9d013a045c0ba802507da00541c084830626050c7258d3d020e155c1a280471c0d00961e1884880370d14006822d05a20ca4193801b006e0acc012403782b605940a040258a5200ec04e8e6b0b9a))) (q (q (ReplayFast.packedGroup 6 0x1c29b8064803b001c008846b036e078445483bb067205c4001804903b200742f085fb058a26fc01c846d00ed00e61dd86b1091e00e407e815a80730eec19c80070f9e083403e846d00be064c6ac8da500ae158455d401d800e004423583bb0672000c0ec81e10092123c358801f04a2108400e8171036e00fc314846d0086013401c8ee7084a0dac0f882a304150136114860903be064c17e820b046635f201cc31f1582017c0c982a71b2600e46b24043800e000c0b8804300a6037419d81211dce0f1a01fc007002211ac1dd833900060784024846d03c2001c03c401188da11ac1dd80110d6206340ad401188d6078400f83bb06720d5c026809f00ba12cc00885e30bce088c034803f00bd01a62c281f480bb11ac1ab8197009b07842048529000e0eec22188a508be1c942e583d9058a017c0c9810f15763a840268068803f0d2423581e1003e013c00383bb0672000c1a581b7114a02442368049115201fc0418407008a0172041c94d0342251a03fc9eb0bf227ca00fc1e1000e0eec19c80031756007c276834b009201e603b892d005e00f44b2868711a501de0f08bab09da0eec358810f0982123c03c8077140617dc02e4079929a24cc11c88bc80ef0784488840713ee18e405b406980d200f2037c06f156d01ce2ca801a80e30e9c23a801a80db0ea400d406b802a22a2026c58d009900e62bf803880d3252c17740678ce60f1410a82090602079a032c02b121600347748a94801b00340174063802a2b02030c0151c46279a028c3b900a1016616b834280ab0fa400089a4809f016454e8055143a013c0f08a5e80b3027445b860080ab388c54e83751122134c53b404f809e001c4d1404f9122042c53b402980aa00a402c834f009e03da02cceb91b65013e02785fb00b100a602a82d10051015600180550d2501765018aa90d92248200ac09d0c0a032c19f8015000e072c4b5809d0249016e003803c802b25ac260809d1b8618041cf85f30be212d408786d7000e00544ca4059842e0c9c09640579a062e640a58d8a809b166456040478236162a01bc037096900fe2ac822a807b220c4dd401b9c4628dc04e801a805f26441fd8e23135100b60fe8276805700ac04e818113a100ae71189d8804717dc3644017822a0bd2006c115121500261e484f111510016279860c800311d42378001000a0024000837108de005c1688693064e11ec494838b0172143a004c00108de00141b880090196001c30e80e31c46019c30883a108f611a4494804d0a1e05a429f80c904ca089c006839f00ba00cc08481370046045c262827e804724b44a080230b1500362ba856d0aa6079a004c05900120004237821900f100260008017011602243208198800b123c1ca40019c4611d4188806d000e11bc002805700e2000408a88b4800311bc23a806d000a128423d802b001a03b405180171f52151c0038065000200b457282a1001100b60158005001a11d400b8fa908f611bc07680a30002151c036807100ae06d4017802d073200fa016c46f08ea01b400284a1001a256c23d802b01da028c0328db315820f841a7806315b10006237847500da12847d480170a8e015c0038065000203940aa840307fa00240a58cfa800311bc036800102c6018a006c46f00da00140388057000e019423a8fa9002e04cc08b802d007a13ec636800d036a1c0c017809b069e0e8201ec06903a2055c3818c6f0a06313a016c06d000e045c099846f000a01c402b808700ca3ea400b8ae515f206d40d881b3089200bc099811715da11ec23785c7069e0d141bb8383014e00b45778aeb008e2ba414a826b0e960afa002c46f125201b40038475000a045c0b0805a800b019423789291f52001400b8b3b005611ec036847501da151c0518b9b15b600f41fa8b9107322bd40be8922807b21bc4738a07036a02544f0834f126d0016015846f125201b423a8017000a36341fe8a36800b11bc7d48475000e01b40158929007a005c0a8806111ce06d44f08971068a0012030c40307fa151c73e83991959016e09984fb196900f643788a310e6223c2018728805711bc494803d005611ec0368163014e018c618403d88ea0c44032803d002e2d04237806d00ae01c40da802f00b62bec056834f00c62b7a02dcb41021e05dc0a38703165900f6237806d00ae001c0328fa9002e00f40878151028e3684015870300e2349408a821c807b11d41888017007a31c4036800708ea3ea423780ad0a8e0a840588d89140e0fdc6c8403d88de01b402b805b08f600ac03881b5005e0d141bb8383069e01c403080870b8e029c016806b127a292c52089c904a6119420d803d1c0501ae030808700d62a644ac8415012a119401e8c1480d701ac20c83eb129101c648e8907083223ba02dc06508de24a4036800708ea3ea400b8b871af6398402b842d088e05447338ca102aa016c07d85751b6615b41a58357196e0234055405780ae228a02dc0ad183a151c0aa8e5300b610c4503403f807e0002036c475015d01a64478a5d09be286a033c0070175019623a84970a45018e491895f012a293a025c0070101005e2a28543002e012c11b837b06b606bc1b987a08097005c1bd85d105460dac1a58258802f018c23a846901ea005c66e804b070e174419080290b89012e00b820f009611d402c800706b1) (ReplayFast.packedGroup 6 0xfc00a8019000a002401380cd00bd002e021800b069600aa00ac48d0012000406e8014802f0034021808d001202fc06e80011d4a025a00ac08f01250036007800d0085003e004805500090036005800d069600a4052400d9d4a0014001800900e6033a005c009000a024400580010162023406e8027091a076c03b400b801213d40124009802e0084002808d0126003401680890092002400a82d300860d240038091003e00fa004c02d0112003403b8005011a003c01e802300860d24048880f0072002c01b84ad021e002400e862080170014010802300860d24048800d00ee00b4044808d101e00e4024800f005e05fc087800a805f00f400b8093001a01dc01680890042008c021834901220014046880f00720e7c017804906e605ec19982eb019500be1ef80b3086d008e133800d004200b40248077002e024c01e837300463082016c00f08ea003403b801500860d240038091017a00fa00ac00d0059003e007802f00a6005406b83490076032401980968077005c049402f802e00ea007c04300ae032c00b801501260324007402d805a00f200bc005011a000c00b808901b20034010807707e6026200bc017000e00fc0068349005d00f60108098802f001c021801700d600340028003002a07f4237807505de035c0224017804201ac0068065014601a40268016801b032c1a582e7002a00341ab88ff008500ee00a80930192030a019c0e3085d00be0708076805b001c015c077005301ac00bc1b5080e005c01e402380ee010c04980950046008404c835b002a01c40448275049a0f7c0ac8335000e024402c80c48047010c00a81fd019500860588020802700cc068804e802300e406a4005800e00fc00880770026021c002811d18220222009c011010e001402f811d00250046011834f0021008e014834b09ea008c2e38025804a02e2014c34b005201ac48c8f5f010500a600a81fd0085008e01183270021001600280108047004401480968023008c008805b005600ec0118011016a3b541a480848057008c01d8011014a016c04e80cd0159004604380110076021c01580cb00ee1c7c048402b807601dc0158093000e0d240178015007e00b4021402f800e00ec0438047016e07e4235802e808f023401f816100f500be316802e8057021c01d8046802300ec03e802b0021011e03b804701221c7c065404781320d2402182b9012a09cc12682dd19920d6c1a3834315ae00fa01dc35700ae001c023803b0086094c01f804b013202ec138404b80c6015a023c34b012100ee0118096805f00bc03281bb0075008e0438007004600fa015cd9b00d5008e02380070046028c030807f0021008e065802306ae001c011804306960e7c01581f903fa15d400a402b801a0ba2011c02b009601b41cf8043000e017401f802300ed01b60258001002a0eac036802b000e020403c8001002a0bbc23780c680f311b4054405d800e00bc053809b12a218b400a81f90ae9012e0158007013e017406680a08057021c1a48007007e00ac03c804b182202ba03cc007007e3b54003807880570d24003803f005601e476a402b8056000400a847500d9008e08e80228027004c2d240d58272013a00fc01f1da902ce0ac841301a9007e087801e811f3ad402b407f821601aa00fc01f00fd00760ac85170039007e087803901be12cc260839f087210cc0be8413014e14d400f407f8a7a0b4c03f404f81aa19d4027407f807222ea03cc0eb010d018e2a78062809701e408e8082808f011c0354035811e035200dc0250b51001600380050042012c05983451daa01fa002c351000a270c1978007009604cc65080db192e326400d8aed01d200d206dc0db1931012e0728351009503ae01f811d00ed03964e18351000e00fc072806a81cf00fc072c11500ed038e0fc8cd100ad038605e809081bf00e4257405380c6014c00a40dd81121464046404d800211bc23a8015009a02a201dc02f007614f200dc3fd0035036e1fa801a81b3132c00d40d78b36006a027c511009d035628a804e81a7108c02740d182d2013a02ace2300a900a60038028804f388c01340cf8e16018a066c01700d5032e003803e81930e9c00d40c7815207f449f40c585d200fa061cdc300ad00262608ee5001102fe05f80568183059402740bf891a3ad404940bd8b0601aa05dc1fd09ea0052011c1bb0045005600a8aba801b00540064049802a012205cc01503dd02d600a863e808b005402240b3802a1dba058c015105902be00a89d2815b005450140a9802a25f2053c0151215029600a8920814700544b240a1802a262a04fc0151281027600a895c813700544a64099802a281204bc015158d024e00a8a4e812300544ef408d802a2a4a044c0151559021e00a8a72810b00544ee4083802a273a03fc0150f1101f600a88dc80f3005446b4077802a248a034c0151259019600a88d280bf0054481405d802a23e202bc0151589014e2c8801a809b025400d83a70871010e00a895e807f00544df4039891e013a01bc6b1009d007e287804e803b03740274017836a005a008ce23002a27aa006c9bf05b2277a001c01507760ce40038003000e004423581e1003a102429488a9077601240ec801f096a31bc26085370019007e003801108d6078400e8049077606dc452801f1152014c01b84c10812)) (q (ReplayFast.packedGroup 3 0xfca002c0050072003400487a9059215542a98041109e004c008400f8016003c00280090072003400a80c1020a15ba00ac00b0006003c002800900720144027400f800a00240078ab7021e07e4177803e801f001400580390006003c060804e801f0014004800b0072079c006c08b0069000e002800b00120f1408c80030156019c004800502320f1405580390d2e07cc01880d301f1000e0058009000a00e40f9800309fa002c006800f001200141e2805700721a5c0f9806f002a110c230853f08260e3c068812f109e23cc0e28549003500560048005001600e434b847102cd003601083588017003402180170016) (ReplayFast.packedGroup 1 0x711800700d6000401f83490122000c0738ed480070d5c000c0070042026400480030002003c01580428007002c001800f000a0234044807701b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26170 : (runProg 6 (evenMask 217) (s26170,get4 s26170 0) p26170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h79 h84 h91 h94 h99 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4640,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R Z6964 u99 99),Z1833,Z1833⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7639,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2079 104),(R Z7108 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3548,(R Z7800 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5025 u107 107) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),Z6749,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,(R Z7270 u116 116),Z2295,Z2295⟩,Z4056⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5373 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1640,(R Z6842 u28 28),Z1640,Z1640⟩,⟨Z2632,Z7455,Z2632,Z2632⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4707 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),(R (R Z5692 u63 63) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1899,Z7003,Z1899,Z1899⟩,⟨Z3352,Z7675,Z3352,Z3352⟩⟩,⟨⟨Z294,(R (R (R Z4897 u63 63) u76 76) u127 127),Z294,Z294⟩,⟨(R u71 Z1161 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7135 u28 28) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3663,(R Z7852 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z462,Z5054,Z462,Z462⟩,⟨(R u91 Z1421 91),Z6768,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2425 u63 63),Z7301,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z4104⟩,⟨⟨(R u7 Z714 7),Z5395,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1713,(R (R Z6867 u99 99) u116 116),Z1713,Z1713⟩,⟨(R Z2688 u20 20),(R Z7486 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4749 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5730,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1963 104),Z7042,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3415,Z7719,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z322 71),Z4939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R (R Z5868 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,(R Z7172 u116 116),Z2242,Z2242⟩,Z3955⟩,⟨⟨(R Z519 u27 27),Z5275,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,(R Z6791 u116 116),Z1487,Z1487⟩,⟨Z2487,(R (R Z7360 u28 28) u116 116),Z2487,Z2487⟩,Z4232⟩,⟨⟨Z778,Z5521,Z778,Z778⟩,⟨Z1753,Z6889,Z1753,Z1753⟩,⟨(R (R Z2875 u117 117) u127 127),Z7533,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),Z5772,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2058 104),Z7067,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3489,(R (R Z7757 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z363 71),(R Z4993 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6731,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2258,Z7232,Z2258,Z2258⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z623,(R Z5331 u107 107),Z623,Z623⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6819 u28 28),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2576,Z7419,Z2576,Z2576⟩,Z4288⟩,⟨⟨(R u1 Z814 1),Z5596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z6922 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2955 121),(R Z7596 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4654,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R Z5663 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1855 104),Z6976,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7650 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4873 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5809 u107 107),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z7116 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3609,(R Z7815 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5035 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),Z6753,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7275 u99 99),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4072⟩,⟨⟨(R u94 Z681 94),Z5379,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1649,(R Z6847 u28 28),Z1649,Z1649⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7466 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4728 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5697 u63 63) u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1921 u117 117),(R Z7016 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3372,(R Z7693 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z298,(R (R (R Z4903 u63 63) u76 76) u127 127),Z298,Z298⟩,⟨(R u71 Z1169 71),Z5850,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z7145 u99 99),Z2171,Z2171⟩,Z3750⟩,⟨⟨Z484,Z5202,Z484,Z484⟩,⟨(R u91 Z1427 91),Z6775,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z7314,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z4114⟩,⟨⟨(R u7 Z722 7),Z5401,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z6872 u116 116),Z1726,Z1726⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7495,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4782 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5745,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z7049,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3425,(R Z7735 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z329 71),Z4945,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1215 84),Z6713,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2246,Z7182,Z2246,Z2246⟩,(R Z3982 u76 76)⟩,⟨⟨Z550,Z5290,Z550,Z550⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6800,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2507,Z7371,Z2507,Z2507⟩,Z4244⟩,⟨⟨Z783,Z5540,Z783,Z783⟩,⟨Z1757,Z6893,Z1757,Z1757⟩,⟨Z2885,(R Z7549 u99 99),Z2885,Z2885⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4843 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z5781,Z1077,Z1077⟩,⟨(R u104 Z2064 104),(R Z7075 u99 99),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3501,(R Z7765 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5001 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6736,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2262,(R Z7248 u28 28),Z2262,Z2262⟩,(R Z4024 u76 76)⟩,⟨⟨Z644,Z5352,Z644,Z644⟩,⟨(R u91 Z1590 91),Z6825,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7428,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u1 Z827 1),(R (R Z5616 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,Z6928,Z1787,Z1787⟩,⟨(R u121 Z2962 121),(R Z7610 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4612 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R Z5673 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6986,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z3318,(R Z7660 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z247,(R (R (R Z4882 u63 63) u76 76) u127 127),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z7124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3633,(R Z7827 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z443,(R Z5043 u117 117),Z443,Z443⟩,⟨(R u91 Z1386 91),(R Z6757 u99 99),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7281 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4082⟩,⟨⟨Z689,(R Z5383 u107 107),Z689,Z689⟩,⟨(R u1 Z1672 1),Z6857,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,(R (R Z7472 u99 99) u116 116),Z2669,Z2669⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4735 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R (R Z5701 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,(R Z7025 u116 116),Z1931,Z1931⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z306 7),Z4926,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5855,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),(R Z7155 u99 99),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3799⟩,⟨⟨(R Z488 u76 76),Z5223,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z6780,Z1447,Z1447⟩,⟨Z2454,Z7337,Z2454,Z2454⟩,Z4200⟩,⟨⟨Z759,(R (R Z5407 u63 63) u127 127),Z759,Z759⟩,⟨Z1740,Z6880,Z1740,Z1740⟩,⟨Z2825,(R Z7510 u116 116),Z2825,Z2825⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4793 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z5754 u107 107),Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z7056,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3443,(R Z7742 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z335 7),Z4949,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z6717,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2250,Z7196,Z2250,Z2250⟩,(R Z4000 u76 76)⟩,⟨⟨Z557,(R Z5299 u117 117),Z557,Z557⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6807,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u121 Z2535 121),Z7392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4260⟩,⟨⟨Z800,(R Z5552 u107 107),Z800,Z800⟩,⟨Z1761,Z6898,Z1761,Z1761⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7562 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4562⟩⟩,⟨⟨⟨Z152,(R (R (R Z4848 u63 63) u76 76) u127 127),Z152,Z152⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5786,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),(R Z7080 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3517,(R Z7776 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z387,(R (R Z5011 u63 63) u127 127),Z387,Z387⟩,⟨(R u94 Z1325 94),Z6740,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2282,(R Z7254 u28 28),Z2282,Z2282⟩,(R Z4032 u76 76)⟩,⟨⟨Z650,Z5361,Z650,Z650⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6831,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7444 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5631 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z6939 u99 99),Z1818,Z1818⟩,⟨(R u57 Z3020 57),(R Z7617 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4696 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1879,(R Z6995 u28 28),Z1879,Z1879⟩,⟨Z3323,(R Z7669 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z269,(R (R (R Z4888 u63 63) u76 76) u127 127),Z269,Z269⟩,⟨(R u7 Z1146 7),(R Z5833 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z7130 u28 28) u99 99),Z2136,Z2136⟩,⟨Z3647,(R (R Z7832 u99 99) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z454,Z5049,Z454,Z454⟩,⟨(R u91 Z1390 91),(R Z6762 u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2402,Z7295,Z2402,Z2402⟩,Z4092⟩,⟨⟨(R Z700 u110 110),(R Z5387 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),Z6862,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R Z7477 u116 116),Z2677,Z2677⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4743 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5708 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7036 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3388,(R Z7710 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z317 7),Z4932,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,Z5860,Z1197,Z1197⟩,⟨Z2196,(R Z7161 u116 116),Z2196,Z2196⟩,Z3866⟩,⟨⟨(R Z492 u76 76),(R (R Z5257 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6786 u99 99),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z7355 u28 28) u99 99),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4218 u107 107)⟩,⟨⟨Z773,(R (R (R Z5414 u63 63) u117 117) u127 127),Z773,Z773⟩,⟨Z1746,Z6885,Z1746,Z1746⟩,⟨Z2858,(R Z7525 u28 28),Z2858,Z2858⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4797 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R Z5759 u107 107),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z7062,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3469,(R (R Z7751 u28 28) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z340 7),Z4979,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z6724 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z7217 u28 28),Z2254,Z2254⟩,(R Z4008 u76 76)⟩,⟨⟨Z599,(R Z5308 u117 117),Z599,Z599⟩,⟨(R u94 Z1547 94),Z6812,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2548 121),Z7410,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4274⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5570,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1767,Z6911,Z1767,Z1767⟩,⟨(R u57 Z2945 57),Z7582,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4578⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4862 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1103,(R Z5796 u107 107),Z1103,Z1103⟩,⟨(R u104 Z2075 104),(R Z7097 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3524,(R Z7785 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z405 1),Z5019,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1338 u122 122),Z6745,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7259,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R Z4042 u76 76)⟩,⟨⟨Z654,Z5367,Z654,Z654⟩,⟨(R u94 Z1634 94),(R Z6837 u116 116),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2619,(R Z7450 u28 28),Z2619,Z2619⟩,Z4384⟩,⟨⟨Z864,(R (R Z5642 u63 63) u127 127),Z864,Z864⟩,⟨Z1826,Z6953,Z1826,Z1826⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7622,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z5650,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z6965,Z1834,Z1834⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7641 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1116 94),(R (R Z5803 u107 107) u117 117),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u104 Z2081 104),(R Z7111 u99 99),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3550,(R (R Z7801 u99 99) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z424 65),(R Z5027 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1374 91),Z6750,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2310,Z7271,Z2310,Z2310⟩,Z4058⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5375,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1643 94),(R Z6844 u28 28),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7461 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4708 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5693,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1902,(R Z7007 u116 116),Z1902,Z1902⟩,⟨Z3353,(R Z7676 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z295,(R (R Z4899 u76 76) u117 117),Z295,Z295⟩,⟨(R u71 Z1163 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7138 u99 99),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3666⟩,⟨⟨Z465,(R (R Z5056 u63 63) u127 127),Z465,Z465⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6769 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2426 u63 63),Z7303,(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5396 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z6868 u99 99),Z1718,Z1718⟩,⟨(R Z2689 u20 20),Z7487,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5739 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7043 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3417,(R Z7721 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z325 71),Z4940,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z5869 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2243,(R Z7178 u28 28),Z2243,Z2243⟩,Z3962⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5276 u63 63) u127 127),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1499 u125 125),Z6794,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u104 Z2489 104),Z7364,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4234⟩,⟨⟨Z779,Z5522,Z779,Z779⟩,⟨Z1754,Z6890,Z1754,Z1754⟩,⟨(R Z2876 u127 127),Z7540,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4536⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5773 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2059 104),Z7070,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3491,(R Z7758 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4994,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),Z6732,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z7241 u99 99),Z2259,Z2259⟩,(R Z4018 u76 76)⟩,⟨⟨Z625,Z5340,Z625,Z625⟩,⟨(R (R Z1579 u27 27) u63 63),Z6821,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7421 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4292⟩,⟨⟨(R u1 Z817 1),(R (R Z5597 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1776,Z6923,Z1776,Z1776⟩,⟨(R u121 Z2956 121),Z7599,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4656,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5665,Z897,Z897⟩,⟨(R u104 Z1857 104),Z6978,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7651 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4874 u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z7118 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3610,(R Z7817 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z431 65),Z5040,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),(R Z6754 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2334,(R (R Z7276 u99 99) u116 116),Z2334,Z2334⟩,Z4074⟩,⟨⟨Z683,Z5380,Z683,Z683⟩,⟨(R Z1657 u128 128),(R Z6849 u99 99),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7467,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4730 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R Z5698 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1922 u117 117),(R Z7018 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3373,(R Z7694 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z302 7),Z4921,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z7146,Z2177,Z2177⟩,Z3754⟩,⟨⟨Z485,(R Z5204 u117 117),Z485,Z485⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6776,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7325 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z4116⟩,⟨⟨(R u7 Z723 7),(R (R Z5402 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z6873,Z1729,Z1729⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7502 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5748 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z7050,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3427,(R Z7737 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z332 71),Z4946,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z6714,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2247,Z7184,Z2247,Z2247⟩,(R Z3984 u76 76)⟩,⟨⟨Z551,Z5292,Z551,Z551⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6802,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u57 Z2509 57),(R Z7377 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4245⟩,⟨⟨Z784,(R Z5542 u107 107),Z784,Z784⟩,⟨Z1758,(R Z6894 u99 99),Z1758,Z1758⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7550 u99 99) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z5782 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2067 104),Z7076,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3503,(R (R Z7766 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z368 71),Z5002,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6737,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2264,(R (R Z7250 u28 28) u99 99),Z2264,Z2264⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z646 u79 79),Z5353,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6826,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2596,(R Z7437 u99 99),Z2596,Z2596⟩,Z4304⟩,⟨⟨(R u65 Z843 65),(R Z5623 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6934,Z1788,Z1788⟩,⟨(R u121 Z2963 121),(R Z7612 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4682,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R Z5674 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6988,Z1871,Z1871⟩,⟨Z3319,Z7661,Z3319,Z3319⟩⟩,⟨⟨Z265,(R Z4883 u76 76),Z265,Z265⟩,⟨(R u7 Z1141 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z7126 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3642,(R (R Z7828 u99 99) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z446,Z5045,Z446,Z446⟩,⟨(R u91 Z1387 91),Z6758,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7287,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4084⟩,⟨⟨(R u94 Z690 94),(R Z5384 u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1692 65),Z6859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z7473 u99 99),Z2671,Z2671⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4737 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R Z5703 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z7026,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3384,(R Z7703 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z308 7),Z4927,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R (R Z5856 u63 63) u127 127),Z1182,Z1182⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7156 u99 99) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3800⟩,⟨⟨(R Z489 u76 76),Z5245,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1459,Z6782,Z1459,Z1459⟩,⟨Z2461,(R Z7343 u28 28),Z2461,Z2461⟩,Z4204⟩,⟨⟨Z769,Z5410,Z769,Z769⟩,⟨Z1741,(R Z6881 u116 116),Z1741,Z1741⟩,⟨Z2826,Z7516,Z2826,Z2826⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4794 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5755 u107 107),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7058 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3445,(R (R Z7746 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z336 7),Z4950,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),Z6719,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2251,Z7198,Z2251,Z2251⟩,(R Z4002 u76 76)⟩,⟨⟨Z559,Z5301,Z559,Z559⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6808 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2541 121),(R Z7393 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4264⟩,⟨⟨Z804,(R Z5557 u107 107),Z804,Z804⟩,⟨Z1762,(R Z6899 u116 116),Z1762,Z1762⟩,⟨(R u57 Z2939 57),(R Z7566 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4568⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4857 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5788 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2072 104),Z7081,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3519,(R Z7778 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z389 1),Z5015,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1326 94),(R Z6741 u99 99),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2285,(R (R Z7255 u28 28) u116 116),Z2285,Z2285⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R Z651 u79 79),(R (R Z5362 u63 63) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6832 u99 99),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7446 u28 28) u99 99),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4372⟩,⟨⟨(R u65 Z854 65),Z5636,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6940,Z1820,Z1820⟩,⟨(R u57 Z3021 57),Z7619,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4702,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5685,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z6997 u28 28),Z1885,Z1885⟩,⟨Z3325,(R (R Z7671 u99 99) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z270,(R Z4892 u76 76),Z270,Z270⟩,⟨(R u7 Z1148 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z7131 u28 28),Z2151,Z2151⟩,⟨Z3649,(R Z7838 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z456,(R (R Z5050 u63 63) u127 127),Z456,Z456⟩,⟨(R u91 Z1391 91),Z6763,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,(R Z7297 u28 28),Z2403,Z2403⟩,Z4096⟩,⟨⟨(R u7 Z707 7),(R Z5388 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z6863 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,Z7478,Z2678,Z2678⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4745 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5715,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1951 104),Z7037,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3390,(R Z7712 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z318 71),(R Z4933 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R (R Z5862 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2198,Z7162,Z2198,Z2198⟩,Z3868⟩,⟨⟨(R Z514 u27 27),(R Z5264 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u94 Z1476 94),Z6787,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z7356 u28 28),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R Z4220 u107 107)⟩,⟨⟨Z774,Z5415,Z774,Z774⟩,⟨Z1749,Z6886,Z1749,Z1749⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7527 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z7064,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3470,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z342 7),Z4985,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6725,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2255,(R Z7220 u99 99),Z2255,Z2255⟩,(R Z4010 u76 76)⟩,⟨⟨Z609,(R (R (R Z5309 u63 63) u117 117) u127 127),Z609,Z609⟩,⟨Z1553,Z6814,Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z7413 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4276⟩,⟨⟨(R Z808 u79 79),Z5575,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1768,(R Z6915 u116 116),Z1768,Z1768⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4582⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4863 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u94 Z1104 94),(R Z5797 u107 107),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u104 Z2076 104),(R Z7100 u99 99),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3545,Z7791,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5020 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),(R Z6746 u116 116),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7265 u99 99),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R Z4044 u76 76)⟩,⟨⟨Z657,(R Z5369 u117 117),Z657,Z657⟩,⟨(R u94 Z1635 94),(R Z6839 u28 28),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2620,(R (R Z7451 u28 28) u116 116),Z2620,Z2620⟩,(R Z4388 u107 107)⟩,⟨⟨Z869,Z5645,Z869,Z869⟩,⟨Z1827,Z6955,Z1827,Z1827⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7628 u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4650,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R (R Z5652 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,(R Z6972 u28 28),Z1838,Z1838⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7646 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4870 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1119 94),(R Z5805 u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z2082 104),Z7112,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3606,(R Z7802 u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1375 91),Z6751,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7272 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4060⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5376,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1644 94),(R Z6845 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2661 u116 116),Z7462,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4712 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),Z5695,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1919,Z7010,Z1919,Z1919⟩,⟨Z3355,(R Z7687 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z296,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z296,Z296⟩,⟨(R u71 Z1165 71),(R Z5848 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,Z7139,Z2164,Z2164⟩,Z3670⟩,⟨⟨Z473,Z5196,Z473,Z473⟩,⟨(R u91 Z1424 91),(R Z6772 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z7305 u116 116),Z2429,Z2429⟩,Z4110⟩,⟨⟨(R u7 Z719 7),Z5397,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z6870,Z1723,Z1723⟩,⟨(R Z2690 u20 20),(R Z7488 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4768 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5741,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z7046 u99 99),Z1977,Z1977⟩,⟨Z3422,Z7727,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z326 71),Z4941,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1210,Z1210⟩,⟨Z2244,Z7179,Z2244,Z2244⟩,(R Z3974 u76 76)⟩,⟨⟨Z547,(R (R Z5281 u107 107) u117 117),Z547,Z547⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6796 u28 28),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u104 Z2498 104),Z7366,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4236⟩,⟨⟨Z780,Z5525,Z780,Z780⟩,⟨Z1755,(R Z6891 u28 28),Z1755,Z1755⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7546 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4840 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),Z5777,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2061 104),(R Z7072 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3498,(R Z7763 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z365 71),(R Z4998 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z6733,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,Z7242,Z2260,Z2260⟩,(R Z4020 u76 76)⟩,⟨⟨Z632,Z5350,Z632,Z632⟩,⟨(R u91 Z1580 91),(R Z6822 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7422,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4294⟩,⟨⟨(R u1 Z823 1),Z5606,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,(R Z6925 u99 99),Z1777,Z1777⟩,⟨(R u121 Z2957 121),(R Z7605 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4660 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),Z5670,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1859,(R Z6980 u116 116),Z1859,Z1859⟩,⟨(R (R Z3120 u122 122) u128 128),Z7654,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z7121 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3611,(R Z7819 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z436,(R (R Z5041 u63 63) u127 127),Z436,Z436⟩,⟨(R u91 Z1384 91),Z6755,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,Z7279,Z2336,Z2336⟩,Z4076⟩,⟨⟨(R u94 Z684 94),(R (R Z5381 u63 63) u127 127),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1663 1),Z6850,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z7468 u99 99),Z2667,Z2667⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4732 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5699,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u117 117),(R (R Z7020 u99 99) u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3375,(R (R Z7695 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z304 7),Z4924,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7152 u99 99),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3756⟩,⟨⟨Z486,Z5206,Z486,Z486⟩,⟨(R u84 Z1435 84),(R Z6777 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z7326,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5404 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z6878,Z1735,Z1735⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7506,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4787 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5750,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z7051 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3428,(R (R Z7739 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4947,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1221 84),Z6715,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,(R Z7192 u28 28),Z2248,Z2248⟩,(R Z3988 u76 76)⟩,⟨⟨Z553,Z5296,Z553,Z553⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6804 u116 116),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u57 Z2512 57),Z7384,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4246⟩,⟨⟨Z798,Z5544,Z798,Z798⟩,⟨Z1759,Z6895,Z1759,Z1759⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7553,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4845 u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5784 u117 117),Z1082,Z1082⟩,⟨(R u104 Z2068 104),Z7078,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3505,(R Z7767 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5008 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6738 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2279,(R Z7251 u28 28),Z2279,Z2279⟩,(R Z4028 u76 76)⟩,⟨⟨(R Z647 u79 79),(R Z5354 u107 107),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1606,(R Z6827 u116 116),Z1606,Z1606⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7438,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4306⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z6936 u28 28),Z1789,Z1789⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7614 u99 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z5675 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R Z6990 u116 116),Z1873,Z1873⟩,⟨Z3321,Z7663,Z3321,Z3321⟩⟩,⟨⟨Z267,(R Z4884 u76 76),Z267,Z267⟩,⟨(R u7 Z1143 7),Z5821,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z7128 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3644,(R Z7829 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z452,(R (R Z5046 u63 63) u127 127),Z452,Z452⟩,⟨(R u91 Z1388 91),Z6760,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7288 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u94 Z692 94),(R Z5385 u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1694 65),Z6860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z7475,Z2672,Z2672⟩,Z4448⟩⟩,⟨⟨⟨Z35,(R Z4739 u76 76),Z35,Z35⟩,⟨(R u84 Z1002 84),Z5705,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7031,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3385,(R Z7705 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z315 7),Z4930,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R Z5858 u117 117),Z1184,Z1184⟩,⟨(R (R Z2188 u110 110) u122 122),Z7159,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3823⟩,⟨⟨(R Z490 u76 76),(R (R Z5246 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1461,(R Z6783 u28 28),Z1461,Z1461⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7347,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4208⟩,⟨⟨Z770,(R (R Z5411 u63 63) u127 127),Z770,Z770⟩,⟨Z1743,(R Z6883 u116 116),Z1743,Z1743⟩,⟨Z2831,Z7518,Z2831,Z2831⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4795 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5756 u107 107),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7059,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3446,(R (R Z7748 u28 28) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4951 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,(R Z6721 u28 28),Z1232,Z1232⟩,⟨Z2252,(R Z7200 u116 116),Z2252,Z2252⟩,(R Z4004 u76 76)⟩,⟨⟨Z561,(R (R Z5302 u63 63) u127 127),Z561,Z561⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6810,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2542 121),(R Z7404 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4268⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5561,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1764,Z6900,Z1764,Z1764⟩,⟨(R u57 Z2940 57),(R Z7571 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4570⟩⟩,⟨⟨⟨Z163,(R (R Z4859 u76 76) u107 107),Z163,Z163⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5794 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2073 104),(R Z7088 u99 99),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3521,(R (R Z7780 u99 99) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z392 1),Z5016,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z6742,Z1328,Z1328⟩,⟨(R Z2289 u107 107),(R Z7256 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R Z4038 u76 76)⟩,⟨⟨Z652,Z5363,Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6833,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7447 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4376⟩,⟨⟨(R u65 Z856 65),(R (R Z5637 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6942,Z1821,Z1821⟩,⟨(R u57 Z3032 57),Z7620,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5686 u63 63) u127 127),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1893,(R (R Z6999 u28 28) u116 116),Z1893,Z1893⟩,⟨Z3326,(R Z7672 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z271,(R (R (R Z4893 u63 63) u76 76) u127 127),Z271,Z271⟩,⟨(R u7 Z1149 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7133 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3651,(R Z7849 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z459,(R Z5052 u117 117),Z459,Z459⟩,⟨(R u91 Z1392 91),Z6764,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,Z7298,Z2412,Z2412⟩,Z4100⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1706 u99 99),(R Z6865 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2680,Z7483,Z2680,Z2680⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4746 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1954 104),Z7038,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3412,(R Z7714 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R Z5864 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R Z7168 u116 116),Z2207,Z2207⟩,(R Z3895 u76 76)⟩,⟨⟨Z515,Z5266,Z515,Z515⟩,⟨(R u94 Z1479 94),Z6789,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7358 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4224⟩,⟨⟨Z776,(R (R Z5416 u63 63) u127 127),Z776,Z776⟩,⟨Z1750,Z6887,Z1750,Z1750⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7529 u28 28) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4824 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5766,Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z7065,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3471,(R (R Z7753 u28 28) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z361 71),Z4989,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6727,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2256,Z7221,Z2256,Z2256⟩,(R Z4012 u76 76)⟩,⟨⟨Z620,Z5310,Z620,Z620⟩,⟨Z1556,(R Z6816 u116 116),Z1556,Z1556⟩,⟨Z2560,(R Z7416 u99 99),Z2560,Z2560⟩,(R Z4278 u107 107)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5584,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1770,Z6917,Z1770,Z1770⟩,⟨(R u57 Z2947 57),(R Z7593 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4865 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u94 Z1107 94),(R (R Z5798 u107 107) u117 117),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u104 Z2077 104),Z7101,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3546,(R Z7797 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z418 65),(R Z5022 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),Z6747,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7266,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z663,Z5371,Z663,Z663⟩,⟨Z1637,(R Z6840 u28 28),Z1637,Z1637⟩,⟨Z2622,(R Z7452 u28 28),Z2622,Z2622⟩,Z4392⟩,⟨⟨Z882,(R (R Z5646 u63 63) u127 127),Z882,Z882⟩,⟨Z1828,(R Z6957 u116 116),Z1828,Z1828⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4652,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5661,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1840 u40 40) u164 164),(R Z6975 u99 99),(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨Z3107,(R Z7648 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4871 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,Z7114,Z2083,Z2083⟩,⟨Z3608,(R Z7813 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z428 65),Z5034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1377 91),Z6752,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7274 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4068⟩,⟨⟨Z679,Z5377,Z679,Z679⟩,⟨(R u94 Z1646 94),(R (R Z6846 u28 28) u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7465,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4716 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5696,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1920 u117 117),(R Z7014 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3357,(R Z7691 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z297,(R (R (R Z4902 u63 63) u76 76) u127 127),Z297,Z297⟩,⟨(R u71 Z1167 71),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,(R Z7143 u116 116),Z2166,Z2166⟩,Z3727⟩,⟨⟨Z476,Z5198,Z476,Z476⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6773,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z7313 u99 99),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z4112⟩,⟨⟨(R u7 Z720 7),Z5398,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z6871,Z1724,Z1724⟩,⟨Z2735,(R Z7494 u99 99),Z2735,Z2735⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5742 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z7047,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3424,(R Z7728 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z328 71),(R Z4943 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2245,(R Z7181 u99 99),Z2245,Z2245⟩,(R Z3976 u76 76)⟩,⟨⟨Z548,(R Z5283 u107 107),Z548,Z548⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6799 u99 99),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7370 u99 99),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4240 u117 117)⟩,⟨⟨Z782,Z5530,Z782,Z782⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,⟨Z2878,(R Z7548 u99 99),Z2878,Z2878⟩,Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4842 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5778 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u104 Z2062 104),Z7073,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3500,(R (R Z7764 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z366 71),Z5000,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z6735,Z1288,Z1288⟩,⟨Z2261,Z7244,Z2261,Z2261⟩,(R Z4022 u76 76)⟩,⟨⟨Z635,(R (R Z5351 u63 63) u127 127),Z635,Z635⟩,⟨(R u91 Z1584 91),Z6823,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7427 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4296⟩,⟨⟨(R u1 Z825 1),Z5615,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,Z6926,Z1782,Z1782⟩,⟨(R u121 Z2961 121),Z7606,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R (R Z5671 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1862 104),(R Z6982 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3317,(R Z7658 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4881 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z7122,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3613,(R (R Z7821 u99 99) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z440,Z5042,Z440,Z440⟩,⟨(R u91 Z1385 91),Z6756,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7280,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4080⟩,⟨⟨(R u94 Z686 94),(R Z5382 u107 107),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1666 1),(R Z6856 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R Z7470 u99 99),Z2668,Z2668⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4734 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5700,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z7023,Z1924,Z1924⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z305 7),Z4925,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5854,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7154 u99 99),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3757⟩,⟨⟨(R Z487 u76 76),Z5222,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1438 84),Z6779,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z7336 u99 99),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z4192⟩,⟨⟨Z758,Z5406,Z758,Z758⟩,⟨Z1736,(R Z6879 u116 116),Z1736,Z1736⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7508,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4792 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R (R Z5752 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u7 Z1996 7),Z7053,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3441,(R (R Z7741 u28 28) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z334,(R Z4948 u117 117),Z334,Z334⟩,⟨(R u84 Z1225 84),Z6716,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2249,(R Z7195 u99 99),Z2249,Z2249⟩,(R Z3996 u76 76)⟩,⟨⟨Z555,(R (R Z5297 u63 63) u127 127),Z555,Z555⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6806,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u57 Z2518 57),(R Z7386 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4248⟩,⟨⟨Z799,Z5549,Z799,Z799⟩,⟨Z1760,Z6897,Z1760,Z1760⟩,⟨(R u104 Z2914 104),(R Z7555 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4558⟩⟩,⟨⟨⟨Z141,(R Z4847 u76 76),Z141,Z141⟩,⟨Z1088,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1088,Z1088⟩,⟨(R u104 Z2070 104),Z7079,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3506,(R (R Z7768 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5010,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6739,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2280,(R Z7253 u28 28),Z2280,Z2280⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z649 u79 79),Z5356,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1614,(R Z6829 u28 28),Z1614,Z1614⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7440,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4308⟩,⟨⟨(R u65 Z847 65),Z5630,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6937,Z1791,Z1791⟩,⟨Z3018,(R (R Z7616 u99 99) u116 116),Z3018,Z3018⟩,(R (R (R Z4617 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4692 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z5678 u107 107),Z915,Z915⟩,⟨Z1876,(R (R Z6994 u28 28) u99 99),Z1876,Z1876⟩,⟨Z3322,(R Z7667 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z268,(R Z4887 u76 76),Z268,Z268⟩,⟨(R u7 Z1145 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z7129 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3645,(R (R Z7830 u99 99) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z453,(R Z5047 u117 117),Z453,Z453⟩,⟨(R u91 Z1389 91),Z6761,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R Z7290 u116 116),Z2401,Z2401⟩,(R Z4088 u107 107)⟩,⟨⟨(R u94 Z695 94),(R (R Z5386 u107 107) u117 117),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1695 65),(R Z6861 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z7476,Z2674,Z2674⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4742 u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7032 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3386,Z7706,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),Z4931,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1196,Z1196⟩,⟨Z2194,Z7160,Z2194,Z2194⟩,Z3854⟩,⟨⟨Z491,Z5256,Z491,Z491⟩,⟨Z1464,Z6785,Z1464,Z1464⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7349,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4216⟩,⟨⟨Z771,(R Z5413 u117 117),Z771,Z771⟩,⟨Z1744,Z6884,Z1744,Z1744⟩,⟨Z2857,(R Z7520 u116 116),Z2857,Z2857⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4796 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5758 u107 107),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7061 u99 99),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3447,(R (R Z7750 u28 28) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z339 7),Z4977,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z6723,Z1235,Z1235⟩,⟨Z2253,Z7209,Z2253,Z2253⟩,(R Z4006 u76 76)⟩,⟨⟨Z564,Z5305,Z564,Z564⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6811 u99 99),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2547 121),Z7405,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4272⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5564,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1766,(R Z6910 u99 99),Z1766,Z1766⟩,⟨(R u57 Z2941 57),Z7572,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4861 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2074 104),Z7089,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3522,Z7783,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z398 1),Z5018,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1331 94),Z6744,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7258 u99 99),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R Z4040 u76 76)⟩,⟨⟨Z653,(R Z5364 u107 107),Z653,Z653⟩,⟨(R u94 Z1633 94),Z6835,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩,Z4380⟩,⟨⟨Z859,Z5641,Z859,Z859⟩,⟨Z1822,(R Z6944 u116 116),Z1822,Z1822⟩,⟨(R u121 Z3046 121),(R Z7621 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4706 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5691,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1897,(R Z7000 u28 28),Z1897,Z1897⟩,⟨Z3351,Z7674,Z3351,Z3351⟩⟩,⟨⟨Z291,(R Z4896 u76 76),Z291,Z291⟩,⟨(R u71 Z1158 71),Z5841,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7134 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3661,(R Z7851 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z461,(R (R (R Z5053 u63 63) u117 117) u127 127),Z461,Z461⟩,⟨(R u91 Z1393 91),Z6767,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2423,(R Z7300 u99 99),Z2423,Z2423⟩,Z4102⟩,⟨⟨(R u7 Z713 7),Z5391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R Z6866 u99 99),Z1712,Z1712⟩,⟨Z2683,(R Z7484 u116 116),Z2683,Z2683⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4748 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),(R Z5723 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,Z7040,Z1957,Z1957⟩,⟨Z3413,(R (R Z7716 u99 99) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4936 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,Z5866,Z1206,Z1206⟩,⟨(R Z2210 u171 171),(R Z7170 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3907⟩,⟨⟨(R Z518 u27 27),(R (R Z5267 u63 63) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u94 Z1481 94),Z6790,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u104 Z2485 104),(R Z7359 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4228⟩,⟨⟨Z777,(R (R Z5417 u63 63) u127 127),Z777,Z777⟩,⟨Z1752,Z6888,Z1752,Z1752⟩,⟨(R Z2874 u117 117),(R Z7530 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4524⟩⟩,⟨⟨⟨Z88,(R Z4836 u76 76),Z88,Z88⟩,⟨(R Z1072 u117 117),(R (R Z5767 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2057 104),(R Z7066 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3472,(R Z7755 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4990 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6729 u116 116),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2257,Z7223,Z2257,Z2257⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z621,(R (R Z5312 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1574 u27 27),Z6818,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2570,Z7417,Z2570,Z2570⟩,Z4284⟩,⟨⟨Z811,(R (R Z5586 u63 63) u127 127),Z811,Z811⟩,⟨Z1771,Z6920,Z1771,Z1771⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7595 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4866 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u94 Z1110 94),(R Z5800 u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u104 Z2078 104),(R Z7105 u116 116),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3547,(R Z7799 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z421 65),(R Z5023 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1372 91),Z6748,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2294 u76 76),Z7269,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5372 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1638,(R (R Z6841 u28 28) u99 99),Z1638,Z1638⟩,⟨Z2623,(R Z7454 u99 99),Z2623,Z2623⟩,Z4396⟩,⟨⟨Z884,(R Z5648 u117 117),Z884,Z884⟩,⟨Z1832,Z6959,Z1832,Z1832⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7637,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4636 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26170 ok26170)
