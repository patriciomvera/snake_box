import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116561923440716) (lf 155653) (lf 155653)) (node (lf 102816082649251) (lf 720650714149552136) (lf 102816082649251) (lf 102816082649251)) (lf 129756131049668) (lf 3211529)) (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 7231979437793722482700) (lf 11879686289) (lf 11879686289)) (lf 136903762026697) (lf 3342697)) (node (node (lf 10404369013426501156891) (lf 1130507970141470742) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105565935583406) (lf 8781442900588476366880) (lf 105565935583406) (lf 105565935583406)) (lf 1099004218327990436) (lf 7379535393577343860780)) (node (node (lf 1008894837821505680) (lf 1130534359763107882) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 8781532989073698357310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856913457) (lf 8855473082258443518004))) (node (node (node (lf 1409359877) (lf 9150621000632472748108) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 7453367386077380771848) (lf 97318390292621) (lf 97318390292621)) (lf 14966972619) (lf 3162395)) (node (node (lf 401425) (lf 1130512367248523272) (lf 401425) (lf 401425)) (node (lf 12148170915) (lf 87967909806100) (lf 12148170915) (lf 12148170915)) (lf 122610245001371) (lf 98966515908636)) (node (node (lf 15944730714125) (lf 1130514567479771162) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 792723701350400036) (lf 106115624272032) (lf 106115624272032)) (lf 135805726941351) (lf 8265096202707324796972)) (node (node (lf 15235080355) (lf 1130514569895690302) (lf 15235080355) (lf 15235080355)) (lf 4899528773) (lf 2056437) (lf 119859250413626))) (node (node (node (lf 1122313) (lf 9150666041026793046100) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 101164465160204) (lf 7449485359) (lf 7449485359)) (lf 12396716473472743178256) (lf 3162411)) (node (node (lf 945853788618670227) (lf 1130512367516958732) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228177943) (lf 130849266532372) (lf 4228177943) (lf 4228177943)) (lf 123160269275294) (lf 8265042150715703230492)) (node (node (lf 2080595991) (lf 1130525562998865952) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1071957877524906022) (lf 15235375299) (lf 15235375299)) (lf 66528037642313) (lf 131952938975276)) (node (node (lf 11611185285) (lf 1130534363252768862) (lf 11611185285) (lf 11611185285)) (lf 119310502125765) (lf 2007269) (lf 9150503900445091135552))) (node (node (node (lf 95118293049477) (lf 131956831289446) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 6272613637970259607564) (lf 16040583343) (lf 16040583343)) (lf 1098997070630109380) (lf 3211591)) (node (node (lf 5972877333) (lf 16845832212) (lf 5972877333) (lf 5972877333)) (node (lf 105015911211163) (lf 7010483408616565243930) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 8412724189696705167388)) (node (node (lf 8191210140627843104918) (lf 138001058676774) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 8191210149419573297200) (lf 125907840311491) (lf 125907840311491)) (lf 15906480301) (lf 8855392017465150701620)) (node (node (lf 11879637129) (lf 972852292208459784) (lf 11879637129) (lf 11879637129)) (lf 120410416455883) (lf 2056411) (lf 116561655005256)))) (node (node (node (node (lf 548883) (lf 119860458373196) (lf 548883) (lf 548883)) (node (lf 102266125508770) (lf 828753600028393480) (lf 102266125508770) (lf 102266125508770)) (lf 1695823) (lf 3178765)) (node (node (lf 1695919) (lf 136355548954736) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 720658405899026452) (lf 12953460881) (lf 12953460881)) (lf 136354006204616) (lf 3252619)) (node (node (lf 102814874558611) (lf 1130525562327777302) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 882793494874718240) (lf 105015844126878) (lf 105015844126878)) (lf 61029942616135) (lf 102266124582956)) (node (node (lf 1008911880453062800) (lf 1130514568956166192) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106405347394) (lf 8191327254005001420868) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 132507192107185) (lf 7822284280641524072506))) (node (node (node (lf 2483134469) (lf 136353133035596) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 891787499989942280) (lf 130304007577765) (lf 130304007577765)) (lf 16040845519) (lf 3293467)) (node (node (lf 10805715081) (lf 134699569807372) (lf 10805715081) (lf 10805715081)) (node (lf 837768498751226002) (lf 891802890870751252) (lf 837768498751226002) (lf 837768498751226002)) (lf 1126020317460381850) (lf 98966515908636)) (node (node (lf 15944663597068) (lf 1130534358689366042) (lf 15944663597068) (lf 15944663597068)) (node (lf 1597507) (lf 855774096133701668) (lf 1597507) (lf 1597507)) (lf 1108016365720846502) (lf 123156845821996)) (node (node (lf 1351717) (lf 1130512371275055172) (lf 1351717) (lf 1351717)) (lf 5973286983) (lf 2056439) (lf 8486484160886587736122))) (node (node (node (lf 109960827576452) (lf 125358956118106) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 909804095509004300) (lf 4228243495) (lf 4228243495)) (lf 6107586579) (lf 3178801)) (node (node (lf 5704491029) (lf 137998105378828) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184565) (lf 7231844335302459260950) (lf 136902151184565) (lf 136902151184565)) (lf 6510338081) (lf 9150503880653881835548)) (node (node (lf 6375596055) (lf 1130496975964553252) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 882796793409601574) (lf 55530505183301) (lf 55530505183301)) (lf 7449894955) (lf 9150449850652492824628)) (node (node (lf 15369281669) (lf 5903588682303826657288) (lf 15369281669) (lf 15369281669)) (lf 118760746303684) (lf 991351) (lf 136352327729216))) (node (node (node (lf 774704907479523460) (lf 9150593986731289870426) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62126769446957) (lf 7010501415318493364236) (lf 62126769446957) (lf 62126769446957)) (lf 1777753) (lf 3195211)) (node (node (lf 2214764553) (lf 138002265882644) (lf 2214764553) (lf 2214764553)) (node (lf 1126004372998013082) (lf 891813891624452122) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15369789603) (lf 8855464061865049227292)) (node (node (lf 53330676293661) (lf 1130525563401519142) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 891820490707484740) (lf 112713432342661) (lf 112713432342661)) (lf 7584211023) (lf 123157382692916)) (node (node (lf 12416491657) (lf 7231799291609604079624) (lf 12416491657) (lf 12416491657)) (lf 119860593524939) (lf 3162371) (lf 123158724870216)))) (node (node (node (node (lf 1335429) (lf 119860458373196) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 909828288926007304) (lf 26941055131661) (lf 26941055131661)) (lf 909391) (lf 3293453)) (node (node (lf 2214731789) (lf 1130488177992351752) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 855768595756695572) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 52232909905947) (lf 7084324429206577840156)) (node (node (lf 120409073868947) (lf 1130493676758532122) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362584096) (lf 1071944679627227168) (lf 4362584096) (lf 4362584096)) (lf 61029808365607) (lf 105564659515436)) (node (node (lf 2886000675) (lf 138001461477438) (lf 2886000675) (lf 2886000675)) (lf 127007486189767) (lf 16175186096) (lf 105565599039546))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 1071931485487693832) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510190665) (lf 3178789)) (node (node (lf 1204243) (lf 1103469879031496716) (lf 1204243) (lf 1204243)) (node (lf 29140413874196) (lf 96764002959380) (lf 29140413874196) (lf 29140413874196)) (lf 12913153249393756454942) (lf 8412553052910864777244)) (node (node (lf 87971467575436) (lf 1130496975696117792) (lf 87971467575436) (lf 87971467575436)) (node (lf 13356277955) (lf 828759099599880230) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 8265123224305089069100)) (node (node (lf 10773132750418740527108) (lf 1130514570432561222) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5973286981) (lf 2056419) (lf 123157785346106))) (node (node (node (lf 9887652997286160605188) (lf 125359358771296) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879702695) (lf 1071933684510261260) (lf 11879702695) (lf 11879702695)) (lf 14698569923) (lf 3326257)) (node (node (lf 1237015) (lf 134700912082964) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 6493992586751244533782) (lf 1531963) (lf 1531963)) (lf 15101313240) (lf 8855392004271011168284)) (node (node (lf 12819112095) (lf 1130512369127571492) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 792726999885283370) (lf 55531042021381) (lf 55531042021381)) (lf 7382777898) (lf 109963242962996)) (node (node (lf 1324114368627269666) (lf 7231754255613330292744) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1663051) (lf 2039929) (lf 8412724209487914467392))) (node (node (node (lf 918828892453707908) (lf 8855473103149164445786) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333678096) (lf 828755799320117260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 66526426865737) (lf 3342673)) (node (node (lf 48380659269640) (lf 138004682096660) (lf 48380659269640) (lf 48380659269640)) (node (lf 4362592315) (lf 738678306798600224) (lf 4362592315) (lf 4362592315)) (lf 57731139018789) (lf 9150666010240467468316)) (node (node (lf 106113677910173) (lf 138001058709546) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 108864000032838) (lf 125908377247941) (lf 125908377247941)) (lf 131957436235982) (lf 1474612)) (node (node (lf 101166211170440) (lf 5903651732698609958920) (lf 101166211170440) (lf 101166211170440)) (lf 5167996997) (lf 3227907) (lf 136352864600136)))) (node (node (node (node (lf 1597603) (lf 8855464088253328293964) (lf 1597603) (lf 1597603)) (node (lf 26391299309580) (lf 7231979435594699227144) (lf 26391299309580) (lf 26391299309580)) (lf 6375989319) (lf 3244303)) (node (node (lf 3288473609) (lf 1130496974085505032) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 882793492458504212) (lf 3557187619) (lf 3557187619)) (lf 51683154083866) (lf 8412490002516081475612)) (node (node (lf 981886983952621714) (lf 138001058578458) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691389089) (lf 7305676355290286866468) (lf 106115691389089) (lf 106115691389089)) (lf 131407143526599) (lf 112161729380396)) (node (node (lf 12013838499) (lf 16845832296) (lf 12013838499) (lf 12013838499)) (lf 126457260597442) (lf 811091) (lf 112162668904506))) (node (node (node (lf 11074117765) (lf 119860995244116) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 738667307118788620) (lf 1433647) (lf 1433647)) (lf 12396644405983100600336) (lf 3211559)) (node (node (lf 12013723795) (lf 1130496974353940492) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 118759604551700) (lf 134152566751396) (lf 134152566751396)) (lf 123160269373646) (lf 8043645193033766928412)) (node (node (lf 2214846491) (lf 1130507970812559392) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 909828290939273254) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 9150611975841031946284)) (node (node (lf 12148056227) (lf 1130525565817438282) (lf 12148056227) (lf 12148056227)) (lf 57729259970569) (lf 1859763) (lf 126456320278586))) (node (node (node (lf 86321394720901) (lf 126459138850916) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226795) (lf 7231799293808627335180) (lf 12819226795) (lf 12819226795)) (lf 48384216547396) (lf 3195205)) (node (node (lf 1237138) (lf 137999849668628) (lf 1237138) (lf 1237138)) (node (lf 34088820293658) (lf 8191210135125922136086) (lf 34088820293658) (lf 34088820293658)) (lf 6913040483) (lf 125354795368476)) (node (node (lf 14966579355) (lf 1130534359360454692) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 972878686393663536) (lf 112713432342723) (lf 112713432342723)) (lf 16175177933) (lf 112162266251316)) (node (node (lf 11879637157) (lf 720650709317615624) (lf 11879637157) (lf 11879637157)) (lf 6107553867) (lf 136905708437720) (lf 126456722931776))) (node (node (node (lf 647199) (lf 136354072559706) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 7010555458514021908492) (lf 12953460911) (lf 12953460911)) (lf 8120967257) (lf 3318163)) (node (node (lf 50031738740763) (lf 1130494776001740822) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 747685506053357600) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 125909316706469) (lf 98967589650476)) (node (node (lf 123705863938193) (lf 1130514568553513002) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167502018) (lf 1071975470918910040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1080995317645164718) (lf 9150593965840568942644)) (node (node (lf 3959791659) (lf 828750301493461000) (lf 3959791659) (lf 3959791659)) (lf 130305886871749) (lf 3318163) (lf 123158724870216))))) (node (node (node (node (node (lf 286725) (lf 8043735291414593568844) (lf 286725) (lf 286725)) (node (lf 837765199746654370) (lf 6272631650169745866760) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713499443340) (lf 3227913)) (node (node (lf 1695889) (lf 136354743648356) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 7453340366678639755276) (lf 16174686381) (lf 16174686381)) (lf 136904298930377) (lf 3285391)) (node (node (lf 10404369013426501148690) (lf 1130511268676403222) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105565935583390) (lf 972878685319921696) (lf 105565935583390) (lf 105565935583390)) (lf 9003074083391570215076) (lf 7527109346167288709164)) (node (node (lf 1008911880453079196) (lf 138001058758704) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670172896167501956) (lf 891817186803892286) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7584210993) (lf 126455917625396))) (node (node (node (lf 2483101701) (lf 126457528238156) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8191237149027105013768) (lf 95119232770189) (lf 95119232770189)) (lf 16040714443) (lf 3195163)) (node (node (lf 9731940489) (lf 1130514566271811592) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 765702099425329172) (lf 12148170899) (lf 12148170899)) (lf 1126021967331868874) (lf 8412526031313100505116)) (node (node (lf 18143888187405) (lf 1130522264061280282) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 972878685588357156) (lf 106115624206496) (lf 106115624206496)) (lf 131407143297191) (lf 9150539918246993887276)) (node (node (lf 12013887651) (lf 1130525565012131902) (lf 12013887651) (lf 12013887651)) (lf 48933166964805) (lf 2007267) (lf 123157785346106))) (node (node (node (lf 1188989885118226436) (lf 131955623329876) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3154468903) (lf 855760899175251980) (lf 3154468903) (lf 3154468903)) (lf 1728595) (lf 3195179)) (node (node (lf 29139004465171) (lf 1130514566540247052) (lf 29139004465171) (lf 29139004465171)) (node (lf 7986470951) (lf 7010456384819777716246) (lf 7986470951) (lf 7986470951)) (lf 122610177917086) (lf 8265060165114212745244)) (node (node (lf 4228112411) (lf 137999447556128) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 7231979452087373643814) (lf 1613893) (lf 1613893)) (lf 13282160193960349040712) (lf 136350985551916)) (node (node (lf 15369347237) (lf 138004682096744) (lf 15369347237) (lf 15369347237)) (lf 110514274869385) (lf 2007253) (lf 112163071557696))) (node (node (node (lf 112710479093893) (lf 1884262) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 7010483400919983849484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 134154915848402) (lf 3227975)) (node (node (lf 2214780937) (lf 134702925594644) (lf 2214780937) (lf 2214780937)) (node (lf 102816351084699) (lf 7305631313796454940698) (lf 102816351084699) (lf 102816351084699)) (lf 811075) (lf 8855446047466539712540)) (node (node (lf 1318945) (lf 1130507971215212582) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 855780693203468336) (lf 125908377182403) (lf 125908377182403)) (lf 1080994217999302828) (lf 9150539922645040398388)) (node (node (lf 12416508041) (lf 74773770174472) (lf 12416508041) (lf 12416508041)) (lf 120410282221763) (lf 2056379) (lf 8043735289215570313288)))) (node (node (node (node (lf 548899) (lf 136353133035596) (lf 548899) (lf 548899)) (node (lf 102266259726498) (lf 6494019600652427411464) (lf 102266259726498) (lf 102266259726498)) (lf 647243) (lf 3195149)) (node (node (lf 113261375897744) (lf 1130480481410842632) (lf 113261375897744) (lf 113261375897744)) (node (lf 16174817457) (lf 101165136265236) (lf 16174817457) (lf 16174817457)) (lf 136354476007624) (lf 3187075)) (node (node (lf 120407060603027) (lf 137998776467478) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 7453376406470775062560) (lf 1581121) (lf 1581121)) (lf 61029942616103) (lf 8043645201829859950636)) (node (node (lf 1335331) (lf 1130525564072607792) (lf 1335331) (lf 1335331)) (node (lf 1468229558850879559) (lf 999906876395864132) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 16175186156) (lf 105565599039546))) (node (node (node (lf 4630618117) (lf 119860995244116) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 909801898499457032) (lf 130304007577741) (lf 130304007577741)) (lf 1071978770998051014) (lf 3326235)) (node (node (lf 11879456905) (lf 137998104690700) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 999889283538255892) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 7527109337371195686940)) (node (node (lf 88521223397517) (lf 1130493677161185312) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 882795693897973796) (lf 4765294659) (lf 4765294659)) (lf 1071983720075411622) (lf 131952938975276)) (node (node (lf 29140078338083) (lf 1130514570298343492) (lf 29140078338083) (lf 29140078338083)) (lf 7047028807) (lf 2023651) (lf 8855419042361449857082))) (node (node (node (lf 1155085) (lf 131956025983066) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 972854491231715340) (lf 7449468967) (lf 7449468967)) (lf 14698586323) (lf 3211569)) (node (node (lf 5704687637) (lf 1130534357749841932) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 7969714098252183502870) (lf 16711622837) (lf 16711622837)) (lf 6510288929) (lf 112160655638556)) (node (node (lf 6375858207) (lf 1130500274499485732) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 828759099868315690) (lf 55531042054213) (lf 55531042054213)) (lf 7449698347) (lf 105565196386356)) (node (node (lf 125906229436549) (lf 6051162634893771505672) (lf 125906229436549) (lf 125906229436549)) (lf 110514207752328) (lf 974951) (lf 1572928))) (node (node (node (lf 918820095555379332) (lf 123159932829786) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681342992) (lf 7305649320498383061004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332287332425) (lf 3178833)) (node (node (lf 5972959253) (lf 134705073340436) (lf 5972959253) (lf 5972959253)) (node (lf 1126002723126591642) (lf 8191210137324945391642) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15504007363) (lf 125354795368476)) (node (node (lf 4362346513) (lf 137999850209318) (lf 4362346513) (lf 4362346513)) (node (lf 125908377215173) (lf 107764488405060) (lf 125908377215173) (lf 125908377215173)) (lf 13503521126143398363182) (lf 125356405981236)) (node (node (lf 12416589961) (lf 7305586267904576503816) (lf 12416589961) (lf 12416589961)) (lf 119860459299010) (lf 3187075) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 9150593979034708475980) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 972878683709308936) (lf 24741897609229) (lf 24741897609229)) (lf 5302214727) (lf 3326221)) (node (node (lf 3288473613) (lf 1130491476527284232) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 891797393312530452) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 7527046286976412385308)) (node (node (lf 837756402579759250) (lf 1130494776270176282) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738289045536) (lf 828753601907441700) (lf 35738289045536) (lf 35738289045536)) (lf 65428391780423) (lf 109962706092076)) (node (node (lf 3615787041520735256611) (lf 138001998348358) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 127007486173379) (lf 16175169712) (lf 8043681238323460374586))) (node (node (node (lf 9463472261) (lf 131955623329876) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 675616911396077580) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 7583932489) (lf 3195173)) (node (node (lf 1812111379) (lf 1130491476795719692) (lf 1812111379) (lf 1812111379)) (node (lf 3557064724) (lf 107764488110100) (lf 3557064724) (lf 3557064724)) (lf 1576312102422429726) (lf 102265050841116)) (node (node (lf 10537353356) (lf 1130500274231050272) (lf 10537353356) (lf 10537353356)) (node (lf 13624713411) (lf 855785095410728998) (lf 13624713411) (lf 13624713411)) (lf 62129454243941) (lf 119858310889516)) (node (node (lf 10773348923200854310916) (lf 1130525565549002822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7047028805) (lf 2056403) (lf 9150611983537613340730))) (node (node (node (lf 9887797112474236461060) (lf 131956428636256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819243183) (lf 6051207673089068548108) (lf 12819243183) (lf 12819243183)) (lf 14698569875) (lf 3277119)) (node (node (lf 253975) (lf 137999446966292) (lf 253975) (lf 253975)) (node (lf 34638576115739) (lf 828753600967917590) (lf 34638576115739) (lf 34638576115739)) (lf 15101313184) (lf 9150539909450900865052)) (node (node (lf 14966595743) (lf 1130514568150859812) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 972878685991010346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7382581290) (lf 112162266251316)) (node (node (lf 15503515811) (lf 7453115184498247565320) (lf 15503515811) (lf 15503515811)) (lf 50032947060803) (lf 8121139304) (lf 8855446067257749012544))) (node (node (node (lf 253969) (lf 126458467762266) (lf 253969) (lf 253969)) (node (lf 11216124835161333661712) (lf 7010528436916257636364) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 5973385289) (lf 3162463)) (node (node (lf 1269787) (lf 1130488178931875862) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 828753601639006240) (lf 35738356244511) (lf 35738356244511)) (lf 57181383442500) (lf 131951865233436)) (node (node (lf 123705863954589) (lf 1130507971483648042) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 1071965575314260038) (lf 117111747289221) (lf 117111747289221)) (lf 131957436235950) (lf 8265123228703135580212)) (node (node (lf 101166882275464) (lf 828747002958528520) (lf 101166882275464) (lf 101166882275464)) (lf 5167996941) (lf 3252619) (lf 1638472)))) (node (node (node (node (lf 106663500726404) (lf 9150611993433217990732) (lf 106663500726404) (lf 106663500726404)) (node (lf 24741830492172) (lf 7305766411889671651336) (lf 24741830492172) (lf 24741830492172)) (lf 7449731143) (lf 3260687)) (node (node (lf 139273) (lf 1130500272620437512) (lf 139273) (lf 139273)) (node (lf 3557187603) (lf 891800691847462932) (lf 3557187603) (lf 3557187603)) (lf 50033282596890) (lf 8855211860285916020764)) (node (node (lf 1286173) (lf 1130507970409906202) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 765702103586127908) (lf 106115691323553) (lf 106115691323553)) (lf 131407143526567) (lf 112161729380396)) (node (node (lf 15235063971) (lf 138004682702958) (lf 15235063971) (lf 15235063971)) (lf 126457663258823) (lf 811059) (lf 8265096210403906191418))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 747674506507747340) (lf 3288719403) (lf 3288719403)) (lf 12396716463577138528272) (lf 3227943)) (node (node (lf 14161207443) (lf 1130500272888872972) (lf 14161207443) (lf 14161207443)) (node (lf 134152768102564) (lf 12348882964) (lf 134152768102564) (lf 134152768102564)) (lf 1008928926708908190) (lf 8412580074508629049372)) (node (node (lf 2214846487) (lf 1130512368859136032) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 972878685722574886) (lf 14161600707) (lf 14161600707)) (lf 62129454243913) (lf 125355869110316)) (node (node (lf 15369281699) (lf 138002266128458) (lf 15369281699) (lf 15369281699)) (lf 7047159881) (lf 1728691) (lf 131953878499386))) (node (node (node (lf 95118293082253) (lf 131956697071716) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 7453160222693544607756) (lf 16040452267) (lf 16040452267)) (lf 48384216547348) (lf 3227973)) (node (node (lf 1294487) (lf 138000118136852) (lf 1294487) (lf 1294487)) (node (lf 32438948806682) (lf 7453367393773962166294) (lf 32438948806682) (lf 32438948806682)) (lf 827491) (lf 131951865233436)) (node (node (lf 12819095703) (lf 1130496976098770982) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 101166881767472) (lf 117111478853827) (lf 117111478853827)) (lf 16175177901) (lf 116560312827956)) (node (node (lf 12416508069) (lf 101164196724744) (lf 12416508069) (lf 12416508069)) (lf 6107521091) (lf 136905708437688) (lf 131954281152576))) (node (node (node (lf 647215) (lf 131956428636256) (lf 647215) (lf 647215)) (node (lf 16174686383) (lf 7305703363693911605260) (lf 16174686383) (lf 16174686383)) (lf 8120901705) (lf 3342687)) (node (node (lf 50031738707987) (lf 1130496975025029142) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 7305676353091263610912) (lf 106115691405487) (lf 106115691405487)) (lf 130307497435301) (lf 8412526040109193527340)) (node (node (lf 123708011454621) (lf 1130522265135022122) (lf 123708011454621) (lf 123708011454621)) (node (lf 7822338331541218279556) (lf 130854232637544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407076245678) (lf 123157382692916)) (node (node (lf 10994520702001000833058) (lf 7231844327605877866504) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713566560397) (lf 3326211) (lf 126457259802696))))) (node (node (node (node (node (lf 548869) (lf 8265096220299510841420) (lf 548869) (lf 548869)) (node (lf 95669055742114) (lf 6493992579054663139336) (lf 95669055742114) (lf 95669055742114)) (lf 129756131049612) (lf 3293449)) (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 855760901994168332) (lf 132504104607917) (lf 132504104607917)) (lf 123159866671304) (lf 3309935)) (node (node (lf 102815008792731) (lf 1130512368188047382) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 7969876233336327274528) (lf 864796144299262110) (lf 864796144299262110)) (lf 1099008066820014244) (lf 7822257251347178405932)) (node (node (lf 8265006124671624773776) (lf 1130507971886301232) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 891820485338775620) (lf 1630279) (lf 1630279)) (lf 7584161841) (lf 9150666023434607001652))) (node (node (node (lf 4630585349) (lf 9150666036628746534988) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 882780300735184904) (lf 130303739125901) (lf 130303739125901)) (lf 14966972615) (lf 3244315)) (node (node (lf 10805715085) (lf 1130525561388253192) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 792723697592205332) (lf 12550824099) (lf 12550824099)) (lf 1126021967331868826) (lf 8855247889082935050268)) (node (node (lf 17594132414484) (lf 1130525562596212762) (lf 17594132414484) (lf 17594132414484)) (node (lf 869299194036617376) (lf 101166076461092) (lf 869299194036617376) (lf 869299194036617376)) (lf 135805189808295) (lf 116559775957036)) (node (node (lf 15235113123) (lf 138001460822078) (lf 15235113123) (lf 15235113123)) (lf 57729259987013) (lf 2007251) (lf 1523770))) (node (node (node (lf 13490004101) (lf 136353669906516) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 882782497342128140) (lf 4228243499) (lf 4228243499)) (lf 6107603027) (lf 3244331)) (node (node (lf 46732801122323) (lf 1103503963892465676) (lf 46732801122323) (lf 46732801122323)) (node (lf 7986470935) (lf 8191048005539336503318) (lf 7986470935) (lf 7986470935)) (lf 1843297) (lf 8412634117704157593628)) (node (node (lf 6375596059) (lf 1130534359092019232) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 855775195645329446) (lf 55530505150531) (lf 55530505150531)) (lf 13282196226605860044872) (lf 8412553066105004310580)) (node (node (lf 12148056197) (lf 630578715964833800) (lf 12148056197) (lf 12148056197)) (lf 119310502125705) (lf 2007221) (lf 116561118134336))) (node (node (node (lf 112711552835717) (lf 1966192) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 7305631306099873546252) (lf 1450033) (lf 1450033)) (lf 134154714497220) (lf 3293511)) (node (node (lf 5972959255) (lf 138001460477972) (lf 5972959255) (lf 5972959255)) (node (lf 1126004372998078634) (lf 828753601236353050) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15504023779) (lf 123155772080156)) (node (node (lf 4362346525) (lf 1130512369261789222) (lf 4362346525) (lf 4362346525)) (node (lf 117111747322053) (lf 882802290967740464) (lf 117111747322053) (lf 117111747322053)) (lf 1957999) (lf 116560312827956)) (node (node (lf 12416589989) (lf 5903633718300100444168) (lf 12416589989) (lf 12416589989)) (lf 981897982156300482) (lf 2056429) (lf 116561655005256)))) (node (node (node (node (lf 1161964990027153412) (lf 1671244) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1417261) (lf 792708308187611144) (lf 1417261) (lf 1417261)) (lf 647239) (lf 3244301)) (node (node (lf 1187857) (lf 137997836255240) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 972859988789870612) (lf 16174686353) (lf 16174686353)) (lf 1794139) (lf 3219847)) (node (node (lf 120409073885339) (lf 1130534358420930582) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 891800694129475616) (lf 35738356162593) (lf 35738356162593)) (lf 57731273252903) (lf 8265006130714777223212)) (node (node (lf 2617548835) (lf 138000521297968) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850871362) (lf 1071964470836527172) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 132507124990128) (lf 8043645209526441345082))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 972852293282758664) (lf 130303739076749) (lf 130303739076749)) (lf 5302231113) (lf 3178785)) (node (node (lf 11879587985) (lf 1130485979237498892) (lf 11879587985) (lf 11879587985)) (node (lf 3557179428) (lf 101166210138132) (lf 3557179428) (lf 3557179428)) (lf 53332690034719) (lf 8043618171436002656284)) (node (node (lf 87971467575436) (lf 1103473178908606496) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 891802893152731172) (lf 5033730115) (lf 5033730115)) (lf 1108012517094375590) (lf 136350985551916)) (node (node (lf 29140078338053) (lf 1130525565414785092) (lf 29140078338053) (lf 29140078338053)) (lf 4899528713) (lf 2023635) (lf 119859250413626))) (node (node (node (lf 42333143932933) (lf 136354072559706) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 999876089398591500) (lf 7449600047) (lf 7449600047)) (lf 14295916739) (lf 3244337)) (node (node (lf 29139004465157) (lf 137998775795732) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 720658410730946582) (lf 16711688377) (lf 16711688377)) (lf 53332622901280) (lf 116558702215196)) (node (node (lf 10805829787) (lf 138001058660388) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 7010555475006696325162) (lf 55531042086981) (lf 55531042086981)) (lf 6644391979) (lf 7527172400960118521908)) (node (node (lf 8412526040113556504708) (lf 6272523563778688778248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118760746303624) (lf 16712130791) (lf 8265123235300205346880))) (node (node (node (lf 918828891648401540) (lf 8486529214475047567450) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795126800) (lf 738667311682322444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526963769429) (lf 3211601)) (node (node (lf 5972860937) (lf 138003608223764) (lf 5972860937) (lf 5972860937)) (node (lf 9224227823600260169882) (lf 882790196339834906) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15504007331) (lf 8855473069064303984668)) (node (node (lf 6510092321) (lf 1130534359494672422) (lf 6510092321) (lf 6510092321)) (node (lf 117111478853765) (lf 909835988728627270) (lf 117111478853765) (lf 117111478853765)) (lf 132507192058063) (lf 131953475846196)) (node (node (lf 101166882275492) (lf 7969669054559328321544) (lf 101166882275492) (lf 101166882275492)) (lf 119860593516738) (lf 3195139) (lf 126457259802696)))) (node (node (node (node (lf 1335443) (lf 123158993305676) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 999900281473581064) (lf 26941055082509) (lf 26941055082509)) (lf 6375989323) (lf 3162383)) (node (node (lf 139277) (lf 1130493675550572552) (lf 139277) (lf 139277)) (node (lf 434227) (lf 101165807435796) (lf 434227) (lf 434227)) (lf 50033349713947) (lf 94568469331996)) (node (node (lf 981871590655615122) (lf 1130496975293464602) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362469408) (lf 828755800930730020) (lf 4362469408) (lf 4362469408)) (lf 65428391780391) (lf 9150485875051465343020)) (node (node (lf 11208532131) (lf 138002266783818) (lf 11208532131) (lf 11208532131)) (lf 113263121064130) (lf 974931) (lf 9150485882748046737466))) (node (node (node (lf 11074084997) (lf 136353669906516) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 693631310173995020) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7584096333) (lf 3227941)) (node (node (lf 1812127763) (lf 1130493675819008012) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 108863999754260) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025195727) (lf 7379562406379015110684)) (node (node (lf 10738704524) (lf 138001058627616) (lf 10738704524) (lf 10738704524)) (node (lf 14161584323) (lf 882806693175001126) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 9150593961442522431532)) (node (node (lf 10773348927598900822020) (lf 138001997692998) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 4899512329) (lf 2056371) (lf 125356808634426))) (node (node (node (lf 9887797121270329483268) (lf 136354475212896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040468655) (lf 6272568601973985820684) (lf 16040468655) (lf 16040468655)) (lf 981901281160872082) (lf 3350935)) (node (node (lf 10604437650) (lf 137999715434516) (lf 10604437650) (lf 10604437650)) (node (lf 34638576050203) (lf 6494019608349008805910) (lf 34638576050203) (lf 34638576050203)) (lf 123709958062240) (lf 116558702215196)) (node (node (lf 10671579287) (lf 1130525563267301412) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 101166479114282) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6577274922) (lf 8412634130898297126964)) (node (node (lf 15503581351) (lf 675614712372822024) (lf 15503581351) (lf 15503581351)) (lf 6107537483) (lf 8121139288) (lf 123158187999296))) (node (node (node (lf 647185) (lf 9150666044325327929434) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 7305676342096147333132) (lf 11879702701) (lf 11879702701)) (lf 8120901717) (lf 3211615)) (node (node (lf 50029725442067) (lf 1130491477466808342) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592303) (lf 7305658338692754096160) (lf 4362592303) (lf 4362592303)) (lf 57181383442468) (lf 7527082324569524437036)) (node (node (lf 123708011454623) (lf 1130511270018580522) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 972888582535184458) (lf 125907840311429) (lf 125907840311429)) (lf 1080995317645164718) (lf 119858847760436)) (node (node (lf 101166882259080) (lf 7231817306008113594376) (lf 101166882259080) (lf 101166882259080)) (lf 5167947789) (lf 3260675) (lf 9150566955237920948296)))) (node (node (node (node (lf 1089541) (lf 125358016593996) (lf 1089541) (lf 1089541)) (node (lf 26391299260428) (lf 855758702970912776) (lf 26391299260428) (lf 26391299260428)) (lf 7449862223) (lf 3293455)) (node (node (lf 3288604689) (lf 138001058430984) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 972865486348091412) (lf 3959840803) (lf 3959840803)) (lf 122610245066955) (lf 9150359765465805717532)) (node (node (lf 18143888236565) (lf 1130511268944838682) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 7010555471708161441828) (lf 106115288670369) (lf 106115288670369)) (lf 127008828350631) (lf 116559775957036)) (node (node (lf 11476983971) (lf 1130511271360757822) (lf 11476983971) (lf 11476983971)) (lf 126457663250626) (lf 679987) (lf 9150539925943575281722))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 765688905285664780) (lf 3288719399) (lf 3288719399)) (lf 12396716473472877428752) (lf 3309863)) (node (node (lf 12013756563) (lf 138001058463756) (lf 12013756563) (lf 12013756563)) (node (lf 4228276263) (lf 909834881834975252) (lf 4228276263) (lf 4228276263)) (lf 123160269373598) (lf 8855301932278463594524)) (node (node (lf 4228128799) (lf 1130514567882424352) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 999900283486847014) (lf 15235342531) (lf 15235342531)) (lf 66528037642341) (lf 8855473077860397006892)) (node (node (lf 125906229436579) (lf 1130534361910591562) (lf 125906229436579) (lf 125906229436579)) (lf 5973286921) (lf 9224480056518695862450) (lf 109964048269376))) (node (node (node (lf 112710479126669) (lf 136354743648356) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 7010456379322219577356) (lf 12819226791) (lf 12819226791)) (lf 46734747664404) (lf 3342661)) (node (node (lf 2214780949) (lf 134701985955860) (lf 2214780949) (lf 2214780949)) (node (lf 105015911276715) (lf 882787997316579350) (lf 105015911276715) (lf 105015911276715)) (lf 6778806339) (lf 136349911810076)) (node (node (lf 14966579351) (lf 1130500274633703462) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 7231979457584931782704) (lf 125907571876035) (lf 125907571876035)) (lf 15906676941) (lf 8265096207105371308084)) (node (node (lf 11208532105) (lf 882780298318872584) (lf 11208532105) (lf 11208532105)) (lf 12175256455500821782594) (lf 1121531563521802424) (lf 136352327729216))) (node (node (node (lf 1216014783430770704) (lf 136354475212896) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 132504104607919) (lf 792710507210866700) (lf 132504104607919) (lf 132504104607919)) (lf 123709622493385) (lf 3228009)) (node (node (lf 10404224882845128286226) (lf 1130500273559961622) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691405471) (lf 7305703374689027883040) (lf 106115691405471) (lf 106115691405471)) (lf 1099008066820260036) (lf 9150395803058917769260)) (node (node (lf 123708011454609) (lf 1130525563669954602) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 7305793463174249873470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974385) (lf 9150611980239078457396)) (node (node (lf 102816082665643) (lf 7305631303900850290696) (lf 102816082665643) (lf 102816082665643)) (lf 130305886871693) (lf 3350935) (lf 131954818023496))))) (node (node (node (node (node (lf 286739) (lf 116561923440716) (lf 286739) (lf 286739)) (node (lf 102266259734699) (lf 738665112659066888) (lf 102266259734699) (lf 102266259734699)) (lf 129756131000460) (lf 3326217)) (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 882782499758440460) (lf 132503030833297) (lf 132503030833297)) (lf 136354476007636) (lf 3342703)) (node (node (lf 120407194837147) (lf 1130514567211335702) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935485086) (lf 8191237162221244547104) (lf 105565935485086) (lf 105565935485086)) (lf 1892455) (lf 8043618180232095678508)) (node (node (lf 1008911880453079184) (lf 1130512369932877872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1468216364308684866) (lf 909834883848290372) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 62129789796400) (lf 136351522422836))) (node (node (node (lf 1409392645) (lf 131955086458956) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 7969885227341442498568) (lf 97318390243469) (lf 97318390243469)) (lf 16040714439) (lf 3277083)) (node (node (lf 11879456909) (lf 1130534357481406472) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 882795691481792532) (lf 12550824083) (lf 12550824083)) (lf 1126021967331803290) (lf 9150395794262824747036)) (node (node (lf 17594132414476) (lf 137999044902938) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115221553312) (lf 7231979450987862016036) (lf 106115221553312) (lf 106115221553312)) (lf 1108016365720846534) (lf 119858310889516)) (node (node (lf 8338730055520019054755) (lf 1130534361105285182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 40136939708425) (lf 2007219) (lf 8265123232001670463546))) (node (node (node (lf 13490069641) (lf 123159932829786) (lf 13490069641) (lf 13490069641)) (node (lf 7449468971) (lf 891789696731086860) (lf 7449468971) (lf 7449468971)) (lf 6107586627) (lf 3309867)) (node (node (lf 3557007381) (lf 1130525561656688652) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 828750302432985110) (lf 12953526453) (lf 12953526453)) (lf 6510338137) (lf 8855355975473992138780)) (node (node (lf 4228112407) (lf 1130494776941264932) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 7305793449980110340134) (lf 46734412161093) (lf 46734412161093)) (lf 13282196226605860028488) (lf 102266661453876)) (node (node (lf 15369412773) (lf 5682227753418909384712) (lf 15369412773) (lf 15369412773)) (lf 119310502109321) (lf 8121147495) (lf 116561118134336))) (node (node (node (lf 112711552966797) (lf 2031736) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446959) (lf 720652913172807692) (lf 62126769446959) (lf 62126769446959)) (lf 134154915848388) (lf 3342663)) (node (node (lf 5972877321) (lf 138001997414420) (lf 5972877321) (lf 5972877321)) (node (lf 1126004372998078618) (lf 7010555466210603302938) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369789635) (lf 8486529180390187106332)) (node (node (lf 6509830173) (lf 1130514568285077542) (lf 6509830173) (lf 6509830173)) (node (lf 125907840344261) (lf 972881985465417790) (lf 125907840344261) (lf 125907840344261)) (lf 7584211047) (lf 119858847760436)) (node (node (lf 11879620745) (lf 828744803935240200) (lf 11879620745) (lf 11879620745)) (lf 113263389532354) (lf 16779215084) (lf 119860189937736)))) (node (node (node (node (lf 1204357) (lf 9150566957436944203852) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 891813890416492552) (lf 26941055131685) (lf 26941055131685)) (lf 778319) (lf 3260685)) (node (node (lf 1140957193) (lf 1130485978969063432) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 82470351585300) (lf 132504104607889) (lf 132504104607889)) (lf 52232909905995) (lf 6641602571436743295004)) (node (node (lf 120409073901723) (lf 1130491477735243802) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362584112) (lf 8781541979780278698016) (lf 4362584112) (lf 4362584112)) (lf 61029808365639) (lf 9150449846254446313516)) (node (node (lf 2885984291) (lf 1130534360165761072) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 972886378143219782) (lf 127007083520195) (lf 127007083520195)) (lf 132507124990128) (lf 8855301948771138011194))) (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 999873891047030792) (lf 792728653582860428) (lf 792728653582860428)) (lf 7584096335) (lf 3277089)) (node (node (lf 792721505079361672) (lf 1130488178260787212) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557179412) (lf 792726996127137812) (lf 3557179412) (lf 3557179412)) (lf 12913153249393756454942) (lf 8264979100320919928860)) (node (node (lf 10738704538) (lf 1130494776672829472) (lf 10738704538) (lf 10738704538)) (node (lf 5033746499) (lf 828755801064947750) (lf 5033746499) (lf 5033746499)) (lf 1108016365720617126) (lf 1409068)) (node (node (lf 55528894341157) (lf 1130534361507938372) (lf 55528894341157) (lf 55528894341157)) (lf 57729259986953) (lf 2023603) (lf 8412724206189379584058))) (node (node (node (lf 42334217805837) (lf 1785946) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 76972793430028) (lf 11879702699) (lf 11879702699)) (lf 14295916691) (lf 3309873)) (node (node (lf 46732801187861) (lf 137999044263956) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261812) (lf 6272631657866327261206) (lf 136352328261812) (lf 136352328261812)) (lf 123710025179297) (lf 8412670146501176623132)) (node (node (lf 10805829783) (lf 1130507971080994852) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 7305703380186586021930) (lf 46734412128261) (lf 46734412128261)) (lf 7382777930) (lf 109963242962996)) (node (node (lf 6912598055) (lf 6493884492663606050824) (lf 6912598055) (lf 6912598055)) (lf 118760746287240) (lf 16645021926) (lf 119859653066816))) (node (node (node (lf 918828892453732493) (lf 125358956118106) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 91882494649641645491191824) (lf 828753600296828940) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6510288981) (lf 3244369)) (node (node (lf 5972959241) (lf 134706147213332) (lf 5972959241) (lf 5972959241)) (node (lf 1564735) (lf 7305649331493499338784) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 126454307012636)) (node (node (lf 87046201075363972919820304) (lf 1130500274902138922) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 999907981276201030) (lf 125907571875973) (lf 125907571875973)) (lf 132507192058031) (lf 136351522422836)) (node (node (lf 96768164659336) (lf 675614717875765256) (lf 96768164659336) (lf 96768164659336)) (lf 1679437) (lf 3219847) (lf 131954818023496)))) (node (node (node (node (lf 1597587) (lf 8486529206778466173004) (lf 1597587) (lf 1597587)) (node (lf 26391299309604) (lf 101164197412872) (lf 26391299309604) (lf 26391299309604)) (lf 7449731147) (lf 3211535)) (node (node (lf 2214731785) (lf 1130494775062216712) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 855771894291628052) (lf 3959857203) (lf 3959857203)) (lf 51683154083914) (lf 8264916049926136627228)) (node (node (lf 981886983952629915) (lf 1130500273828397082) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691389105) (lf 7010528450110397169700) (lf 106115691389105) (lf 106115691389105)) (lf 61029808136231) (lf 109962706092076)) (node (node (lf 11476967587) (lf 138003608961118) (lf 11476967587) (lf 11476967587)) (lf 1035941177416278210) (lf 974899) (lf 8043699252721969889338))) (node (node (node (lf 13221568645) (lf 1736788) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 720652908340871180) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 7584096329) (lf 3162407)) (node (node (lf 10403111059) (lf 1130494775330652172) (lf 10403111059) (lf 10403111059)) (node (lf 134152768102578) (lf 111063023042580) (lf 134152768102578) (lf 134152768102578)) (lf 123710025195679) (lf 105563585773596)) (node (node (lf 1302559) (lf 1103486373048336416) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 891813892429758502) (lf 15235326147) (lf 15235326147)) (lf 57731273498697) (lf 123156845821996)) (node (node (lf 11611185315) (lf 1130534361642156102) (lf 11611185315) (lf 11611185315)) (lf 57730333745221) (lf 1859795) (lf 8855473085556978401338))) (node (node (node (lf 9887797121271134814221) (lf 1835104) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11745452199) (lf 6493929530858903093260) (lf 11745452199) (lf 11745452199)) (lf 48933972254741) (lf 3178821)) (node (node (lf 10604437650) (lf 134701314785300) (lf 10604437650) (lf 10604437650)) (node (lf 32439015923739) (lf 972878684648833046) (lf 32439015923739) (lf 32439015923739)) (lf 15101264032) (lf 123155772080156)) (node (node (lf 12819095707) (lf 137999715991588) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 855777394668585002) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16175177957) (lf 9150503893848021368884)) (node (node (lf 126455515504802) (lf 693629111150739464) (lf 126455515504802) (lf 126455515504802)) (lf 5302214723) (lf 8121024600) (lf 125357211287616))) (node (node (node (lf 385055) (lf 131956025983066) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 765688909446594572) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769417) (lf 3277151)) (node (node (lf 50031738724379) (lf 1130493676490096662) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 7453232291282698944544) (lf 4228341807) (lf 4228341807)) (lf 55531914428452) (lf 7822230229749414133804)) (node (node (lf 106113677893777) (lf 1130512369530224682) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 118759604682840) (lf 125908377182341) (lf 125908377182341)) (lf 131957436039342) (lf 8412724202890844700724)) (node (node (lf 1400875) (lf 693629116385280008) (lf 1400875) (lf 1400875)) (lf 42336164282380) (lf 3293443) (lf 119860189937736)))) (node (node (node (node (lf 872488965) (lf 8855473095452583051340) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 7305793433487435923464) (lf 97318390292645) (lf 97318390292645)) (lf 13893198023) (lf 3326223)) (node (node (lf 270353) (lf 1130507969201946632) (lf 270353) (lf 270353)) (node (lf 12550840499) (lf 999887084514967572) (lf 12550840499) (lf 12550840499)) (lf 122610245066907) (lf 94568469331996)) (node (node (lf 18143888236557) (lf 1130512368456482842) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 7305703376888051138596) (lf 106115624272048) (lf 106115624272048)) (lf 135805726941383) (lf 8043735273822407524396)) (node (node (lf 12013854883) (lf 1130512370872401982) (lf 12013854883) (lf 12013854883)) (lf 1646665) (lf 64877763379250) (lf 116560715481146))) (node (node (node (lf 882795696314450053) (lf 126458065109076) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 4228259887) (lf 792710503452540940) (lf 4228259887) (lf 4228259887)) (lf 12396716473472877395984) (lf 3326247)) (node (node (lf 14161240211) (lf 1130507969470382092) (lf 14161240211) (lf 14161240211)) (node (lf 4228276247) (lf 108858631045140) (lf 4228276247) (lf 4228276247)) (lf 1008928926708908190) (lf 105563585773596)) (node (node (lf 6375612447) (lf 1103503965234642976) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 101166210678822) (lf 14161633475) (lf 14161633475)) (lf 62129454227529) (lf 126455380754476)) (node (node (lf 12148121765) (lf 138003608305758) (lf 12148121765) (lf 12148121765)) (lf 7047028745) (lf 2040053) (lf 8265060184905422045248))) (node (node (node (lf 112711552868493) (lf 1867876) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 7305604284502109274124) (lf 16040452263) (lf 16040452263)) (lf 119311307530437) (lf 3162439)) (node (node (lf 1543675913) (lf 138000520839188) (lf 1543675913) (lf 1543675913)) (node (lf 105015911276699) (lf 891795196571336726) (lf 105015911276699) (lf 105015911276699)) (lf 6778806307) (lf 9150566931048665137180)) (node (node (lf 14966841503) (lf 134702523793446) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 7453340386469849055280) (lf 117111747289283) (lf 117111747289283)) (lf 15906676909) (lf 8412670159695316156468)) (node (node (lf 12416589991) (lf 891787497707831304) (lf 12416589991) (lf 12416589991)) (lf 113813212455107) (lf 136905573990584) (lf 112163608428616))) (node (node (node (lf 1302673) (lf 8855473108646722584676) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 101164465848332) (lf 12953460909) (lf 12953460909)) (lf 136904298930389) (lf 3309929)) (node (node (lf 10404368998033204142098) (lf 138001058545686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864796144299262110) (lf 792721502327144480) (lf 864796144299262110) (lf 864796144299262110)) (lf 1099008066820260004) (lf 7084387488397454164012)) (node (node (lf 864779649745649808) (lf 138000118644778) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670170696942895236) (lf 882809987549134910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584211049) (lf 125356405981236)) (node (node (lf 102815948431523) (lf 7969714090555602108424) (lf 102815948431523) (lf 102815948431523)) (lf 130305886822541) (lf 3178761) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p28239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3132643c61900f9321605082410bc6178448a89771132106c2c188710f6e03e4641c07d0c2a18642f585f30bfe198c626cc4d00853206344866298ff088c1034c7d8c7a19e43324c7b8482178c2f084110b0621c43db81f904da19242f586150c6e01f463280f9122531e60e88c778316082a636c94117fa265a632c19103a131260ad80da8e7b312439e889b012e3194499473d981e2ffc6368c3d130625744b785e50bc616c42d481e90b1a14a44c682310a1615fc39e8c7583f21eda636cc4902a231ae04f893298ab178c62a4c63865e0e32624cbff18c2303c4ae824b0bc63124042813700fa18642f9863b131a142c0e8818b0322082c4b74c4998c6303c4ae8bff187a25bc605808918d631246364c6b8322092c6358bf9122e3184125863b0be6186403e81451842262a61ec5e3187931c628b838898df00541054c6d98c2092c2f1807d0c3217cc31d830904b225bc0c88c6a98cb178c6328300989331c46248c67982224ca631cbff18c2303c4ae824b0bc6178461888bb180225bc1808c6718da318c03e8309011231c44998c6f11fa31240a48c17131631ce0bd84be98e304e409d891717f223f2637c5e117f2245c0a284c3131531b60c8824b0c3217cc31d8c6b83a231a6285898c98cf178c18088bb012224cc632c3191305318e09b815100fa02444994c618bc2105c20d8c45931220844c34c218bc2130a607c5e304ba303c09b8308981f2ffc6228c0f04ba178c6108c5f82a20c22610c5e318aa09742f181db03c60c04184830b02be056c6108c5f18b622cc45680e31115317e499889b18bb038c47e4c5b8422024c6254c218bc2105c20e841b1842316641089b2988b303c6188c0104ba2ffc2f18c450611315e05880b5182a2452628cc5100f9314e305868d0c95303e60781db0bc6314c0a88c55864e0c02629c25d1815314630e826f189f17e43274c4d800a0e22625c24117ed303e12e85e3181e0c22624c917028223f2623c915028223ea61fc94d041e25c2609c11d11a9303e5ff825d181e304c622815102be04dc2f185e10b6216a418081d70616149c4108c3e988b05440af813712de25f44988241083a027403e86150bd6192412085e306020c2c1388c438b0225fa313c6830c4d304e00a8c15003200442f2825d181e08c45ff85e30bc20c045f48309061601a4043813702be056c0a8811b07da30fc6094c418a96241a61fc54b1841304e60988fa9843091c4c48953127a26e4107809d083a2fda609c93112de24544be8979013a090405a841d09263082607c5e3187d2ffe2f285e318262ffc5fd825d181e08c461fc19d041530ee283838c9837178c60d4bfb97fe304c2f285e3187604dc5fd8945183a08c461ec259061130ee61d898f181f178c607830098772ffc4b68c13041a1794132823104b230ec61c809d128a30644cd4c3b84b22fa42048bed0116057c4e04c39847a178c5fb830b060130de12e8308982304ac60b4bff97fe304445381e9133530d6345863698671a343114c318bca178c119823704b230be0cb820a985b178441083fb136e26bc19583a1184e2704615c421098530a6345865e984f10340a28c2580fa18642f98663070d308e311868d0c2d308607f86230bde307e30b807c983b05442f1825306360c12609cc131335305e2f185e1022d304e2f18c131832305c4c78c1b862e0c0260cc5e302a20c641824c1798022604397820f12b2304c4a281e9114e302c0ad80e3121930560ab8be498271cbc60089810bc6094c4c7820f12b20c0418c8945182207a44534c1181d223c2607c317133530062f18c00981b02242614c0b8bc60c22604c5f90c79301e26d854e980b18f403e85f90c39300e2f1830097f3178c2f08bf8980309641034bff928a266c5fec5e306320c025fdc1370bc6178409c813b125224345fcc0b702312fde1358bf580fa2fce324868b0c292fc62f080a104d619242f5861500fa102c2068bea97df04744784bed8bc2106420a8beb936e20844de4be98bc62f9e03f80810611206e0e3881a97cb178c2f0811897c7109426143038b6216a429443018606021418041a18b860d94230419f833e06842de45db8b7e0b342ed4be18b7e12042ec4bdf8b7e176a5eec16d06212f6e18b859097b316fc2ec4bd782f6135a5eac5e305ce0ba4152820484fb0a3c13e808a97a701740bc813097a3069412d82048b4716c42d185e6979f09641014bcd84ae08120ccc199032e0baa5e5c2e705d6065c5d5c2590409209619c8baa9043107c19c83ec9037171416382b49033206440d85330a7a208240dc8250a6a207a40cc81b103214e440b4a2787760eac5134bc984da2f1e31b868b0c910bae2f182ea978b020c043818087770eec1d48a28978702a4024419b8332066c2de4bc1883e0e525dfc42107d92ef62ec85cd07392eee214808a9773054c25d45dd8b9a17725dbc40b087919ce05483c70091062634586728307062403f81828bbf120c2ef4bb58b7e177a5d9c0ad05212ec632f8baf8d1619aa5d6c2550af12eae20f83e4897b228c24988a4897312f404384b89753072c0de801a974f172423c85d4974b0f5424b4ba3833a080a5d0c5610bcd2e7e1ea849a973b148c5c84b9b817e04525ccc85308da20ca5cbc5c90ba92e56226844f00352e4e2ea859705592e460ce825703ad) (q (ReplayFast.packedGroup 6 0x24ec19483af070d348e6798d17029a348c2a58d2781c624c2692c95903b6266a691cd17029a021c0428d230af6141c631852301c624ea691c0e3128934861d383889a3f132421f4c7798ee24c268ecc7712f9346e20e8bec9a3324f4410893a9a23344468bcbf9029a23d407488cc9a2b340c4564d138bc2105420c890710422412688c14d02ae0b04687c0e3127130be4c282c111f9191e33c86469297178c4a58c2f12dd343612a857a9a1334244944cfb832e33ea685c15d01ad342616a89809a0f0fb44c4465b8d12196a682c6550ccd340e2f18221040d340664c807c98470b5403e8c2301f92ebe03e843f175e185267fc2550b1533f64b782d513092ea61ae8ba899f7178c10f820899f30b5407e4cf785aa07ea40bc86d07aa205a67ac24f041533ce2f18cea99e319c4677c6550c2533b632386790c21089e0538227194517f62fe867099d7067412b820a8bef19e42fb4ce98d06186a673c44508ea116a672c61d00f9338e48d8bf9120133861f689a099bf179463a4cdd8b062fd266dc583134d33664c285e10bc60c2c191814d0232045c6088015023622fc4728093004e0144305868d0c9609ac11c823b19af082c4b94cd58bc60c0418b891899a705ec1914cd19322076c0ef894f041e2612667c9a1082e269a665c5e3199533360ab8308999708241038015010a2f925fcc15517f13316207807c8e7b33242f18157198a1cf41824cc984c2331e12985ea8e7b055c2f1873d04f20c2239ec1570e7a09846054cc582ae178c13285eb198709841844cc1922a152c4904cbf888a167a25ec4bd112132f62f2842918e932ee2d885a9197314b42bd4cb5847608f44ad4c5f98be0c9a659c32f001932be13285e50bd609846058c9d810e31d62c9857698e7106420a85ee91a7028c64948cf91a6233c455811d115d233e091811f119d234e469890f024222ca46ac8d501ba23da62bc15b01a931562b9857b0afa10246284c4784ca17aa61cc319015205fa5f4c137126204e409d891517f223ea320c68b0c811d063a08cb3117125262f08979104225da438c30b04e11ede344863a8f030264049888a8e83085410889488c071a2430145f98a96259a2f9c5e1082e106c2f7c967104225922f5c5e3060217cc60785ef12ce2ffc39e8c490bd621c44ad85e11042259420d85a90b6214c405088f90bca178c1858319125e04ec625858d12d607e42c085090f6d17ae2f0882112ca106c47c80a10482178c62a830102a232b4185808918e601f430a85eb0b06192413845f398922ffc39e82410bc21d0462a8be9195a022412c878110420fb4009801706520ccc60a85f3120a240c47d841b0a2e319431e85f90cca0e241cf83a70092223a2f9c5e1104209044b889931232064420d85170282074431d85f30c322ff6050807c8f031d042f789948e8317bc6248bff0e7a090460785e50b6216a43a081e90b1a14a43c08907114626ec2c0850b01c624f460c825912f231d464e478183d206a42f185e11042329c5fe873f037e160c3db878118630a5c1564bfd8bc22084653887117fa160464881f912fd2ff663a889912af23ec43fc0df11b51d062f7873d181e2ffc2f285b10b521634294874112a6255c43885810a1608c44a48c750e7d1d062d885a10bca13fc0f78c3117fa21c411887410b02159c4bf820f0e7d1d063a0820f042a25dc45c897f0a2e028c019887f00da13c41fd897490e3178c2f0887097fb063412085e5195626ec5fe81d10e7e160431b82310bd609643248cad04da027449e4c318bc220844dd8bfd0b02142c3a0887f186213c4051803313560f0c0244bfd841a083c600897890e30964105801907da207e04383088ddb027404c88928bdf2ffc2a58cb9196a32bc5ff84170e7a09043768c01014217bc498813b00fa18642f9863b01c622640f4897f1292142c0c681d08bdf2ffc39e8c49082e32d465c86ed0142207c6008c570482054460c8319010202240bf811b0bde304445c88db042a25240f480df113117be2f08c47122a01f430b85ef0c4603fc24984c312f9207e600881f02762ff4498481f8482310c5fa46ed997232d45ff841718921cf412085e5041a30c4376823103d225fc44c858101322fd409b813b188e304449846ed9862083465c8caf17fe105c39e8c0f0bca178c2f085b10b5209641058cad002a305465d8c39013a243c2c685291286160428588710dda0f54033881e997704ec0a0890e997332bc5ff841718921cf42f1854b11f60964103820b195a083400a88f5182a02744798139187132de08d80fe996b2ffc62a8cad04b2152c4b84cb3841e22d2639c5e102820524489896918e6305a657cbff181e1cf46248caf1963152c4ad4caf91f2105c12085e304b2081c105820d002a30544898141195a24bc04e8bf50b0225aa656c5e318bd32ae4b38517136132a6346860a97eb2fd41364ca78a2e142c4da4ca58bc2244c49085171042247a651c03900d132860bd8326993f10946104c758bc631d264ec9671146319404c8bc8993701f40298c998c2a1a2c3044c97807601b264ac093042a09b2649c03300d132462f187b88ddb178c2f088710f6e03dc3764c8f806604ca646c01f189a010c0e885ff001617ac32f83889917105c20d89b09913199c2fec07d0bfa187a626c6370c7a17ac2fc85ff0cca) (ReplayFast.packedGroup 6 0x8c20b8c0500fa141c28b861513661a2c6ab4c03813603440a7815b026e178420e8d37064631c46ad807d0c321a243318d4b180624bc4b189671aba2572601cc0302b6053c19180850bc2178c0c5818d19ae082c4a5893112f2357618684930f9d300e20e813702b6053c1918c050a2e357c6ae8c03127a124c6a24d5f8a0e021c04285e3133e25cc105801907393576601830d1aba3512601c41d0bc21f3c6018d5d892626226adc0d102b6053c20e8d11026e02142f189131236243c48b8915061a082c0c58c0298e303440ad814f1a6e1074688813718e2244c48d890f122e06441868c029a6f107404d8d11026e021c2f08d371226356c48a8cc100fa152c41083ed0c32329448f832906661a2448e86631a41356e6888137010e02142f1820b1a0600640c588af003e01f460286150a0e145c345891f1aaf17fc6ab4d3781a2053c04285e318e234dc498820b002a036269bc41d013604dc03e86190d12198c6388d4b0c361a0c33b86150d16182404285e31ab6124c4bc82071a06083469b88c29ab704dc6a9c4c90961353e24984b29a9b17844bc849310e5352e04380850bc2178c1e883ed00320ca4199820b12ea256c689894898e3026c6384d158a2e3192689c5171a4131c604385e101a2056c0a7841d026e01f468983ed0652208430c86890cc63454497893b075a31c268acbc701a2053c26985e1010e056c20e813700fa344c1f483ef10421854345866b0bc6345416a8d4189921ec268ac99f09920eb421c4d13994632b62a589a0994717842f182d50f5a124c248854912ce0b0e1618c01857a167a385c54b127903465e380d1026e02142f188f912121c2c6898c0111f6082c00c8ca3121a092c6568c050132023c68a88fc995b021c2838517073a2412651c0d1178e242404385e3010a300447d88f9040e344c38581370af615dc283809b180a08f414188fc980b30140e84c0181a22f1c4848d1311f21c2c09b8087010a090c600890d0af6141c0e8863d0cf2187463bc09b00f9300606888f9178e24246898c410e16344447980870bc220841f6890506520ccc28b8903004a0e9c1c486610d1a17b400680b311992f1e068815d11f21c2c0af89010492054c47a80970b5204dc04380850bc216c45e3890d0af6141c0e8852d0c7a208433c89070c3a102c03e4bc78e16092404b8137178e18f433c861d082201f25e3c24903a2142c485470b810a178c0c58191041623ea068cd4105820342326c5e1082e106c68c40d19a22193448d80e31272350466b80d1010a35546a68d4b1322300463b89a70e1630bc04c8bc68e17021c04285770af617842d885a90bc614b441089a109261e3414182070e1607e44b94c7799ae034409b8085049610746018c2f1aa2074431e86790c3a199403e8d53011e268445f8d0318b7152c4b94c038496026403e86150c321a2c34486490c7609c42b381d09803335c09b807f010a178c0b8831d185e026411e8bc7134e10745fb820d040e25cc62d820f117e328c4a74bc7847a021c042857b0aee141c2be81d1178e09c2326c08501c6352c6a08087195a300c326823d0486092c4998931128a300414285768c9b021c04285e3126a0c5c49980991a9e25142bd85770a0e15f4138864d0d1218ec0e88c6518ed356610589309a9f15942f54d4b81c634440428d4b1aaa353c48d8cad121d35560a9815f1271353e04280d101c6352c6a6830b1a82021c2f18c031aaa08f4121824b1a9e30ba6aaccd7016a04dc04380850bc2026c207807d0c2a185c30c868b0d1a1a242ff85ed0c4619a431d81d10a0e15ec4d38517133e20844d0849301fe046c6aa8329000a355e1cb839f0085355603f800d07ba007400f83ef00d622fa6a9c0870bc220841f6899f065210641c64d518a1626926a7c973134e081c14185769a9b268c65689409a970b046a04d4383220b5410681fa9a83038c6888087010a17842f18913125e32b40a9896312d235046a2849312ce0fb400c820b1a8535162f085e305e21eb26a0c0e3125e054c4b48c73010a32b44b18d11122604dc04385e10bc635044b685770afa35144ad820b040e006410683ed12ce124c6a4828512ba026411f8c509a9317843e74d4581c624bc0428cad12c6344448985e305aa1e2c04280e3125e32b44b18245010e35044b685770afa054c4b48c7302e235144ae8d47863a25826a2c13700fe0264628820d0422083c45b8ca3128d3506071892f010a32b44b18d111226178c6a08d4392b60b543d24d4181c624bc0a98969010a32b44b1824d18e634444898137010e17842f1820b040e006410683ed12ce124c3e78961063a257404c8bf69a7f180c3264cd7810a178c0c5819119ad34f619883949a77131425c4d37803e34da69cc5070af534de08f80509a6b260467d89589a6715ec4c74d17848a08ec4c24d119a2e05340ac8d111a63038c4a04d2f810e0214209841713662704693c5230af5348e2a589b89a23345c688814d1a46038c4974c738bc231ca691c40f1a2e05340ab8d0f19e6345c0a68d231a4d34b612689809a47348c33186890c32053409b8041048a34b403e80970dda077c4994d2d848a24d404b807c9a570c341384d298bca164a61dc087010a17844d0882107da267c00c83291876075a691cd231a2e053404385e101c624f441083ed1286))) (q (q (ReplayFast.packedGroup 6 0x1a2c2ff80429adf0bdc68880870bc235ac1f68cd506662472495c0d119e6103409b82f719ae01f430d86830cee24ac4988d6f1aca35c66a9897c925703445f682d5125535be0688cf3081a04dc17b8cd700fa1854345866b010e178449883ad1aca25f424984c912f210e46b6c3ef07d1152601d8068857f152415f4c13823a038c466492b92560ebc4ccc1df133124ae0688cf3081a04dc17b8cd700fa185c34686230c2a1a2c2ff8bed03b2010c000802301fa304c4954d6b81a233cc6888d69998224a26b2c0d119e6057469bc0e311f534ce09b81531a5b353c4be4cd7848a34b266ac6150d1617fc32fc025074e010a17bc40d010e02142bb857d0af6141c0688cf3026e178432f82f712fe09141d6807d196e186421d868907de198c1f48389065e26ea17bc65f010e02142bb857d0af6141c68880d119e604dc1d78cb719aa0e2c09b80870bc2178c33186890c3201f4122891508760fbc1f4897905ee124c3d64cd5810e04dc0688cf3010a15ec283865f075e32dc2bb857d19aa054c66b897c99ab3354043813701a233cc042857b0a0e197c1d78cb70aee15f44988cd7848a10fc03e84c50c3e341466b4cd5810e04dc0688cf3010a15ec283865f075e32dc2bb857d0bc2335421f84c519ae198c344861900fa091425c897c99af17841c4832f0972335a66ac087026e034467980850af6141c32f83af196e15dc2be8d1e996f178433786710d121954331861f071201f4194832f048a0fb44bc4c5d89922eba32fcbed1a22197c66a891a8cbf197c4d2815102b6250c071890a8cbf2fb404380850aee15f42bd8507026e17841d78c5d1a6634dc49c814f120202d41c5865f0cc21a2c346866b0c4610ec21f83ef098a0fa44c889a1063a124c65b81829a6f2fb460d8151126934ce6aa89a302a2250262ecc5d0956057c683c0e31a6d31765f68c5d1346338660d899698bb0ebc04380850aee15f42bd850719c2056c0718c5c99c3021c2f084c9087e19bc344866307120ca41978ce098bb058c5f68d1102c2306c47f4c4b8c0619ba5f6cbed189626140a8815b18ba24ca625cbed010e02142f28c4b18c231d44c74c4b81a233cc5f6896f010e02142f08c4b130e20844c48d2719a3152c4c743db85aa00241ed8102989703446798bed12de091409b807d0c321a2433180870bc226341d78c4b07120ca41978d069897021c04285070a1234ca5f6c087010a179463a8bec98870ebc6414c3b99120e2a5f6cc4301a233cc6078bc7187633440688cf3181e2f1c6218d110bc62fb46928c4b121e24c419182d50f21349620b8d64989734440688cf3181e2f1c09b807d0c361a0c329814f19a20be462588fb05aa23ca625c0d119e6303c5e3813700fa186c341865319a20be46218bed10fe04dc0fc8c4a97db03446798137128a26040a989c117da01f430a868b0c923494107826a9acf0e1c1d389ae99a303446218c0f19e62f1c6b38cd099af021c2f089b910420fb44d983290666335a6b2c5e10c9a10746b242c58bc61e9215fc2c5057e167a6b3c5e305e21e926b2c41b02a6316266dc821137133466798c3b9aaa269c4b989a30a9604dc207807d0c321a243318c3a9887034404380851a5215dc6078cd118860c3466d4c439a52034404380850aee303c0b1832319a2310c6798bc7026e2fc409b856917ed310e04380850aee336c13485e30f22021c04285771a2203446798d0903f2310a668c16301a2021c0428d290aee303c1918d650fb633cc1868cd112e535960688cf3010e02146948577181e2f1c0b183230fb60c344d38411026e2fd2645cc8b136e104c4de4d37934605744804d19841e25ca639c61500f9300e00180428dff0c3416a86fe978f345c11f897281a303440a78d19125e025c69b8137178e25a4639807d0c2a1a2c3358087010a300c2bb857d12d6347626483bf087d346669b8087010a300c2bd850701a2053c5e38d191282025c68e8d63810e02142bd85e10b6216a42968821081626e268ec13700fa1864344863b010a178c6028c651a39346669b8087010a300c2bd850701a2053c68881370bc634644878097081e35646b0c20b1abf062c6024d59922a352e0c88c049a3334dc0438085180615ec28380d1029e04dc2f08d4b1ab2026c6028415083234626acc0850bc6062c0c88d589a9734dc0438085180615ec28381370b6216a42f180970a5a0e146a5818b000e06441058949082a124c03e86170c361a3434186230cee03fc6aec16709612fce03e830d17e609c26adc3ad087d352e2078c049a6f021c0428c030aee03440ad85e31a6e092411e824312e634844c24d37810e0214601857701a2056c2f18963048a08fc4ad895d1a430a0c1034c0381a2056c6018c7198e2092c126896298e325b412489a69807026c068814f02b62f1c09b80850bc6300c4b68945134e27045f6807d0c2a1a2c2ff863118e2260410582070316065c10689590046301402181b30a6e270a638cd11125204dc5f6807d0c2e1a3431180870bc20b545f780fd0202002424989bd10420fb44db8333135e0e9c6134c0381362f1c2f08c0312d231c420b841b18b331644dc4c7198e225f409b80870bc201f430c86890cc6152c4dc882107da26cc19483330a2e335e69089ac98e304dc04380850bc2178c10580190316065c1f689551372) (ReplayFast.packedGroup 6 0x84437f4cb381f603442f085e517da09146598d318846343e1f483ed01160ccc68784069967124c0a2809b081e01f430c86890cc618ec659857b0a0e34b44d88d2718ca259a696c40f1a4b0eb41c54cb38926026c0a2840f00fa185c34686430c46185434585ff01a2020c21389b1075a300c0fd8c2701fa02c406b4c27823617941068c2700d201bc01d8400984f17942f184051186013c3cc4bed892605145f68c410e171c2c4a44bed8bc625e42078cf304160b140c58c2681f703e407d8bed1a4a098465989a29a4b03442f18cb31a230c244d14d07861226825f6cbed0bc2341c21183ed0652344411c82611256240a688c5e51a0e178421183e907da0ccc20380d10116343e0538cde9a0f2fb424980d10bc6330c4d04cb38bc60b544be8cf304b6310410589691372062c0cb824912aa008c04d840b180a01f428386170af61a3421385ed196626ca66dc0a70b252fb624980f90bc60b545f682f719e6096c105818b184e31062f1825b041600642f0842307d9309e4d88967084e026c20782490af62fbe2838c0497db0b5407c870b8832124c06885e10bca1c2c162c5e312f233cc12d809b05891c2e21183e907da00641948333080e1c2c495c09b075a309a385c5e3047208fc045820b014e25ba162c20b075a259c0cb824912a60afe03e80231ae5034604d80d11a22021c04285e1058a0afc48f88211a4e35aa15fc2c501a233cc09b8087010a0afc385814f02a2054c67c8cdb00fa185c30d868d0d06188c33b8bed1a4e17845f6882117de24ac62080b502060b54656492b921a24ac4d34bef9a5a25225f6c90512ee267c495c0b505aa040a385c2bf058a034409b8087010a17842f1870b02be057467c892b17da341c4108d2517de188c34686171a6201f25f7c0ff020202d416a890097db24ac385815f057e0b142f085e317da2fbc68788211a6333546674d0f882226da5f7cbed1256021404380d1058a1c2c0af8cf902ba0afc09b85e100fa185c346862317de34c44108c41016a040c16a8d0e97db3494385492b810a021c068870b1a4e341a385c0d119e624ac3858085010e0b1467c8bff048e2fb44cccc1b12e124ae38580d117da0b1466d82bf19e604dc03e892b1836056c699492b8c361a0c33b86170d1a188c09b85e1125604044cc82d51a5f267c4d388211959266630d86830cee35c4498492b826e26644958d1d8bc2178c66ac2d50f592fbe5f78944933324c46ae897c8e1703441628cdb026e021c0428d1d133219c40ad865519f20be630f807c857f0b145f680d119e6178417c814f02a2054c48182f70e1633544108d2f1aaa152c4dc8491057d35564848493120d34be4e0849317d533560ef89928e1703440428087058a0be40a88cf9026e054c66d807d0c2a1a2c33585e10aee349c2be89b513660efc249843b1ada26c217cc2c501a2021c04285e105f2057c0ae8cf90e16341c4108d271a5e038c66a4d2f921a105c4834d0782ba35ba67cccf9048a091c4cf8d27134d33e6679897312ee349c66b470b8e160be40ae815f058a03446798137010e02142f0807d0c2e1a343118cf91042349c6928d0701fa02d4620890c9a0f0be4692815f09560b5468389389a4b03446798d65126133e64828977133e02d467c4cd59a4a25122f8c6890be1304e66b8d548e170be40ae8d2f058a178466a8d311042304c3858944982705746094d31927604744734cd581a233cc66a4d2f858a034404380851a4e34ba17cc2f91af634c44844d7b85f217842498d6f104224f407189069adf0b14697c93b01c624124cccbed01a234440b08c1b058a021c0428d2713250be606882c519b633cc17b81370bc2056c48182d5048a01f46b786150c2e1a2c346866b0c46190c68e80fd0002001c0fd820d05f226cc329c9c11042348a17cc0d1026e01f430e86790d0a186c34186530c2a1a2c2ff82c517da01fc04285a10b6217942f1849317d60be4185829103b226642be804309fe15ac29b87b499b7021c04285e11af6346c4d98d2f19b535ee693840f136535be0688cf3058a0bdc0ad8903048a04dc03e86150c361a2c341866b0ca634746b78941023a23b26b7c903048a0b542f0849317d60be40b2893b10421c2a5f5c5e117d5347616280d1010e02142bb8d270afa26cc49d8d1d1369240e2f0899f1346208424989a085ef2524249897c858b34440688cf3026e0bdc20682c5125224546b7824700f90b1648182c505ee034467981511af5240e4818d378bc2213a481cd7d058a103417b80d119e604dc481807d1a6e057c6aac973048e269a69bc0d119e634440b08bff048e335669b893092070b1448184ab02be341c6aa49039afa2fb46888161183624d40718d7d010e17844848493120e0fb466a8333120535f616282f701a233cc0ad8d7b92e6269c65680d119e6103409b82c505ee269c4b9824700fa021c2f08d7987da3354199899c9a6724d407188fe925724e408e88e4858b103417b80d119e604dc66b807d0c2e186430d868d0d121a0c31186630cee35bc495814f02a635e41628d3301fa02cc05a88cc9a67034467980870bc20b546998979075a0fb419483869af317842f187ad05aa12cc4be42c581a233cc206813705ee335c03e8d6f01ee0b126bbc08700fe17842f2806900de004c01d83ed080135d603e8d738c2a)) (q (ReplayFast.packedGroup 6 0x10ec1f7838706520faa5f6c14505aa026c5f68251048a346c03e8cc70c321a243318d1297db026c1228bec9a27178c2f088211a3617942c787bb0ace160c6928986998f17942f1898f0b1e1eec651c58513852fb668d807d0c3a19e434285e1104217942f18bed1946159c2c587ba994715ac2be8ca297db346c03e86150d1617fc2f08821136e0eb43dc850703ae06544ac802300851ee61d68c8284c7026c07d82c312562fb413185e101120fb419983290472346c0a2807d0c321a243318cc701f6269c48189631a262672131c5e101120fb41998329047220840fb8d1b028a0bbc16a826318ee16a42d885310bc634543dc856704f61eea68ac6190d12198c68d8d67136d2fb604d892b01f62fb42f082c3104234c46ae8d1b028a269c123807d0c321a2431d8d150bd6258a6aec5eb133d34c607d8d1b028a24ac5f689a7048e01f430a868b0cd616a42f082c3104216c429885e31a621ee42b38d5d1a83267c60e893b09a635026aec3ad0a2e347c4b18c1d125d34c60a2824700fa03dc6988d5c9327267c1828317132534c630a868b0c5a03446988c2d933e30b460e84c91275357606885e312c635741824d318c321a243318d30985b178c4cf8305183a0c2c0b7893a97db03ec161892b05aa30b45f64cb3866630de0538406985b178c2d485e1104216c429887b90ace1eec2f2858a97db25b42d485e1104216c429885e1104226dc2f187b90a1a270a495c0d10bc624ac5f68cf3186e25ca5f6c0fb1256269c1618d1b028a17845f68c2d011208e412c824f07da240c4b189850666145c04c8cb3133930b65f680fb1256269c16180d10bc6026c6168c710482092c182895d1abb0c5c4b04c2d8bc2178c105801907d60fbc103820d0b5220842d885311a36051403e86150d1618246bf8d7b07f6340c6be49a797fe269a5f6c92b12e6357407d898112b6092c17b82c30bc202245f6492b858603ec68d81450bc230b4044823907da0ccc4958cf304a20bdc4ba896f004a0e9c04c8d7492570b0c2f08c2d01120fb400c82390bc624ac1278209013603ec2d485e1058620842d8853107da0ccc1f48d1b028a01f430a868b0bfe197c6bec5e50bc6101c2c780670de603dc3dc85670f75197e4db865f135d24ae16185e1185a02241f68329047224ac17b4c2d81f6026c6168cf31afa0bda6c0c5e1104217942c58ca29afb33cc68d814519ae01f430c86890cc626046928d578a1225fa616c0fb05de31c42d485e1058620842d885311a3605142f285e300fa18543458609185a355c103820b041a00641f583ef1afa03dc3dc85670f76163c6818d7b1aff007c02a4d7d87de083403e86150d1618242d485b10a62179402b8d7b1a06019c2c786f38de6159c3774d7b916e23041d68d6b8a2e320a6abc0fb1a3605141778c7100fa1864344866305ee256c698c5171a4930b606885e10bc62604103820b041a00640cb83eb12b20fbc616802300aa232a683c5091375328e2f185b10b521eec2b385270f710b4e4de85b10b52178c68342c381f6124c24882c305a625e46518cc91341328e24989bd0bca178c16a8ca304a234c2651c493194626f2683c53119561ee2169cd1b028a026c11c807d0c3a19e434289bd0bca178c12c8cf3049e26844b3858f1312160c3dd856b05a62ec628a85110b3d0b0e249809b01f626f468d814501a2178c16189ad12f2341c4de85e50bc60b540458bb1015a34c62c789890b061eea5d8c5e309a6350449e49ad8bc633cc10589670032062c0cb824b12a601f40118615180a1a2c2838d5719550b0e24980fb01a2178c2158385058625e44d68309120526b624989bd0bca0b542c585e30f7615fc4dd42c3892603442f18cf30416259c00a80d50612355416089a081f7178407d82c31042108c1f483ed13660fbc1948333135a00941d3809b081a2ec411c82611346050c6ba4bb1881a026c2bb857b0afa141c21d8bb11add344604c841318850b0e07d89b9092a344412f826104b625a44d1897d0a9a0b0a688c0fb01a2178c6988d6b12fa35ec0a18d109af703ec4dc80d10bc635c46884d7388160cbc6b74d718af6141c205809b048a01f430b86190d1a1a2431186630c760f6c6b789b31a4e31944b44d6f875a0e226b5c57701a217942f1820701160a1c2c94d3181f626e46988d5d1345359618b89969abb03446054d3181f6109c4d983ad065e102c04d81431a6225f4122807d0c2a186434586890cd6198c1c485070ae615f41ea843a9a67083464b4d318bc633cc1058969032e092415f89549807026404788ba8e17026420c850d188503ee07d82610472022424985e10e16240c4d08bed87da0ca4495470b81f6097c11c80890922124c0a285e10e162fb441083e907da0fbc19483331806141c2b8857d028a026c207892b00fa26a430a83b50d16343e335843a99670e9c6414c03828a026c207892b1a9625925f6c9670136103c0c88c0509c20b0a385c0fb04b6124c0a2870a81f703442f085e517da343c5f6857701f6124c06885e313420c1413e8d2897db03ec24980d10bc6108c68340fb81a217842f28d3117da09146598493028a03ec6aa80b50136103c03e86150c2e1864345868d0d1217fc31186430cc603f4601857b0a0e34b44d88d27184f0b044b34c038136020c21389b1075a300c61381fa8dff) (ReplayFast.packedGroup 6 0x32ac4de42c5875a103416289a312c6051463d89a718e2145c61d4c7b881a03d421189a1065e31ec6b9850d134931ee33086630d1a1a24334861907ba01f41f982430ccf22fc2888972858b10341c28143058a31c4215807d0c321a2433186170d1a188c30a868b0cd6050c04183ad081a03d406885e1070e0e2c194800907d6040c07f83ef05aa046c21c8c3d098a059c28b8181125d0b16211814301120eb420685e318ea01f41228249058a256c1978511040e0e1c45b820d0cce0fcc6778d7e98eb185c30c868d0d12188c33183871837050c07a8009065e040c16a82c481eb026c07a40fb84c231d207ac0fb0bc2034407a84c297d301f430a86190d161a242ff8663198e0e1a4c9c5e302720c2449c48b58bc20fb207ac8b501f6109421480f5133e17ac06880890bc622d407d8425132603d645a80fb0852269c21080f517d2306c6078cac983703ec21485e517d2163c45a89a701ea108421280f30b6216a4298854b131232ac63d4be9916a03ec2108be91342306c4ca4be9916a03ec21489a70a9603d607d8429116a03d45f48cf3181e25ca5f4c0fb0852179407a858f075a22d44d38421084a102404480f30b6216a42f18531060a081c10682c301f2324428b87bb12b90b0e4cc82c319ba26224ccc24104962572182c04112de256c28b8c8481eb22d407a8cf3133225ca07ac8b501f610a44d38421084a10242d885a90a620c146928d1501ea14444b9895b183a092c6418be9191103d645a88bf01ea307409c88b29a2b179402583f3080a3452692ccab192134562f18798860b22d407d8409011203442f180f901ee349468a80f50a2225cc182831712e103d645a80fb0852269c2108409117203d445b4d25916a03ec21489a7084210244bc896701eb092c07a4d15803e0fcc029860b0d1a19b460648b5813622d2689c2510115341e4c08511119531fe2d885a918fd22d62f080fb01a230ac45a4c378bc20fb419983e90bca094461b808a916b03ec06885e1116a10242614c7984be349a4a9c5b10b5209542bd8c9f0a5922d645a80fb01a2178463c8d070a96254a683cc7901f603442f08d03098532f62f080d1097e131412f8cbd136b094469385770afa10fc1df89b49a07109421489b698f322d41228c790a960eb40a1807d0c321a2433186150d1617fc6638d071add331e0028042997332ac6a54c7981f6179465c8cc718f226f42148ce184be31d2663c8b5048a050c03e86190d1218ec63c896718ca14344dd4cb9916a09140a1807d0c2a1a2c33580fb01a2178465c825118f226f42148577097e15f42628d5a99730e1407d85b10b5231e44de842918ff095465c4c79916a09140a1807d0c2a1a2c33580fb07aa30362f083ad1a7610e245ac0fb181a22d235ac30d0d6930362f080d1185522d607d80d10a1e31fc63c824d028603ec06885e100fa18643448663116a33cc4bc8951198d2ec60688c2092a333cc6ab8d72916b31e407d80d10bc2338445a895112a72f8c4d8495181f6050c4a9849512a1254e06885e117c625924a8c24d00fa03442f08c0d01a217842f18207041608340c5819717c61864344863b0c2a1a2c318824d12a2008c0d881d1052a2ec245ac24d0286034416189670582036c48342c380fa03442f0832f0586303430b868d0bda178c105818b032e251c011800d01662362161c0d10bc2178c28b84c30112358207ac07d01f603442f1824f19f61444103820b041a062c07a8c9f1362185c34685ed0c2a1a2c30489511182008c16140f580fa185c34685ed0c2a1a2c30488b5004624ac4b388b7065e03d245ac6170d1a17b430a868b0c12254c45a832f003e03d607a805099c309340a1807d0c321a2433180d10bc225e44ad8c83198f2f8c4bb4c838a2e35ca63cc0fb0a1e034463c8c7f993e322a63cc98119e60bbc638814301a2178403e86150d1617fc6368be3136d31b61d680d10bc2178c021801f0046130c4658959011231fa61ec98119e625b406885e3049e082c00a82c1185b03544864c01847e09244ae4bed8bca096c63a45138bc625944bb825b18f1143e2f080d104c50b5e2f082638852130a07dc5e101f6098c16b88211366143c04d85151346144c09c8c6c8a272704289824708360644495c5171809145616a85148f7717942f185830b1e1eea28acd811381143e07d82631382178416b88211366106c4be8cf312d2092c28b809b0a1e268c0a185150bc2208464189b28a2b178441083ad13650b5e04d82d68a23093c68142d784c626e416b85111345144e4b48ce1181d144607d82630bd603442f182531aca0c12287c0d118790b5e07d826313820b5c679850e85af03ec13189c105ae143e2a5897c85af098c4b480fb1382105c0a1824d00fa125416b898b07a70f4c2c089be87a709342f18bf5041a08240c58c050a2a144460042d78c2e1a342f686150d16182413185e3049e340c103820b118e08340c5801f058735fc02883d301eb03d40064263813624ac07d82c304c62fb44d382471a36051403e86150c321a2c344866b0cc60b5c607849112050b5e07d8d1b028a24ac161826317da269c123807d0c321a2433186150d1619ac16b85e11042178c6a084918bc20eb46928567198d0b5e0a28247092203dc16b825100fa1854345862d0bc220840688c2d0f72144c287859e998f)))) (q (q (q (ReplayFast.packedGroup 6 0x141c33585730afa10ec63a83ef134226141f983f117ea22fc699899c8967108c162896f12e608fc63a807c858b034416284b308121034208840b17d631e461b89b089670b1412880d10bc212cc28a8143132630743c9c4c31875145628a82c501a20944605451589660b14128851519f201f430a868b0cd61e4c49d8cf301a2178426186538bc226cc329897c927731e465e89b28f2712cc16282510a2a33e403e86150d1619ac67985e10f26306c641479389660b1412880d118f226d426489ad1275145625982c519e6034460687930a2a25cc4d3854b186e268228ac2c519e603442f084c3138225f428a8d228f270eb41c282c504a233cc5d889a301ea01042f085e312fa35c416a87931371303625982c519e617846068c1300fa306c4b989a70a9635e44d04c1b89660b1412880d1135a186c3418677058a33cc07a85e10bc61eb425882d5099224c2606c4b3058a094407a80d1183630344d68938981b12ac6064c1b858a0944259857b0a0e15dc2be8cf301a226b41d6838501ea01042f085e3185a306c498807d05aa1ea43c9c79307d20fb41ac83ca985b32dc68f44b3858a094406885e3061212ca3d0c5e10bc61e82259c4b3185a050c61d8425133d30b625982c519e630b42f08c5b190734bc4b94c5b858a33cc6168c1300fa186c3418677096603d42f085e312a233544be842512ed254667985e10bc61eb416a8d4f129112ce16284b30286316a259c2c519e630b460980f500fa12cc30b868d0cd225444d189a7084226841978cee92a30b146798c2d182601f430b868d0c46185434585ff09660eb407a895105aa30f6081800100852546679897d08421864344866319e630f44a8897898b7077c4c844b380fa186c341867701ea12ca616c2c519e603d42f085e30852109c61d8c2d18b3267c66a89769877050c0a289a2985b30ec03e8c2d18b209144c84c59858a33cc6168970981b058c26484d3181930ee6168423075a31d44c84c2d83be0b1260dc939048a24c2606c5e110d51ea630c86890cc6185c34686231ae635bc60d89a0858b0b14068825318150b1616287a908122ec23d4c7a912c60b1406885e1098603d421284290842267c4d389a10a2e0cbc6b98cef0cc226a634686688f530b1406887a908121034208840b12a62faa3d4c2c501a217843d484c292eb093c04548c1875a30ea3d4c143058a1094214842118e201f430a868b0cd61ea44b2896712da320c60647a9828601f430b868d0cd2190c30a868b0c121084212808901ea178c3d483ad1a0626c44d483dd0a96001446047a9828601f430b868d0cd2190c30a868b0bfe16a421485b1084a14c421080f50f5226c44d487f7998e0f723d4c14300fa185c346862301ea03442f085e30fee0b5408187a9016202d428b8c2c8fef050c6b58c3c858b03d42f082c518b623243fb89a312c6267c0a288211342316463889a700fa185430b868b0d1a17fc3348cef0652002c663839f12e9316606882550aee15ec6a18507134a25cc1df82431a6123262f0840f081631623fbc14318b60b1407a80d10bc2178c4648c7100fa186c3418677190a1fdc4b487ad09620b54264895b125e093c4d6c0ad01151fde2f08821028601f407a85e30fee26b466a861b0d0619dc30b868d0cd2050c07a8d40935b0e7c0a18329001625d65f783968fef178407a85e31a2a33542f088210c361a0c33b86170d1a19a40a180f501a230f469d84b10fee131c4ba824f135a350c1ee897b886a21da4bac94912f60f741e083f112e932162f085b10b52178c4db853110e61eb42b382d510ee25dc1278d42919303d406885e10bc631fc12a85770af620842be85071a8632144648cd512b523260a180f501a2092403e86170d1a19a469883bf13760f741f988c9014e022a698c07d0c2a1a2c2ff804300063012642c143001232144b4896b077e256c698824500f9350e2f18207050f0a1c0454d3181ea034430a86170d161a343358623087e347c07f84c5125e046c693c0ad0301321600581430492301262dc2c501ea17840448409190a268c4cf81451042109c4d08c71134e01f430a86170d161a34304866919de001462d85e30a22081c45f820d07e60152677c54b07ba25cc1f98511117d321620482c501ea17842f18143190a31c403e86170c361a3434186690cee33bc4108d271a6233546a0c5e10bca34ec258843107ba20444a48511080934ee4dc897d07ba14441f988c69a630b1407a8c850812050c638807d19de186c34186770bc220846988d27073e1864344863b0652002c1cc850703a134c60a1840912d2353c4b34d278bc203d42f28d151a4e1fdc1c888730ace162c43b4d278c2e1a3433486230286102404180f517d630f41ee82d507de0fc41f98101135e232c08d8d25807601aa68ac6150d1617fc6634cef811203d42f085b10b52178c4db85310f5a21cc16a856712ee348443b4c858286102404485e30846109c4d88965049201f430a86170d161a3430486230c8619a44d483dd000a0f6c460c9770a22081c460820d00a926a6124808307de0fc41f989a91182144401d89771a8601b2162c385081a0eb41628c7f18e233bc4d18145190933be1c282c518fe31c41d6840d0286321603e86190d12198c61d4c838a960fcc63dc95b0a2222da61dc385070e0e2c194832f116a) (ReplayFast.packedGroup 6 0x1f430a868b0cd626b44b389bb077e34c24d6c57d01360f545db843b077e26fc26489428cd3095404d89990aee15f42bd85070f56091400485e1081a0eb45d8865f00fa19a430a86190d161a2433586631a5a10ec6b689b893330024214865f084e108c20487ab048a09544cc8009123e2fe4473c90501be239a4ccc0090cd224845fc8951920e037c47448bf8582241a3d5c7ab19e622fa4a5cd131293029c0568134917f002448a887797f2255a3fbcc290bfd1eae04d8255001203443d58c7f0af615dc1c285071a8625244ad897f081609241df8c9f0cbe34c23d5c09b04aa00242118429084e1fdc3c987ab0cbe092420482550cd11e4e00480d10bc2178c48f879312ed1fde00480d10bc2178c489879312b51eae00480d10bc2178c49089790f2731bc08c466987aa194a32fc147029624245fc89248ca70eb42fc807d0a0e18542b9868b0afa343a2fccc891ae5002604d80088a2b30cc3304513861a1e32287cd451a9112ce1868d4887b731844c742c588122fb215fc58110ed04062fc896c81f714a4439400980121034208840b1192143c5f540f58bc23112004c2c5001217ac16285e50012163c07a8101133a002415f8cf3182603d407d82c50bca163c32f814300fa185c34686690c46185434585ff01e617842f183da857f144c06885e10f26002408082c50bca163c07a82bf133a269a15fc00902020b142f2858f01ea1784259800918e201f430a868b0bfe03d407d82c50bca163c08082bf0a262fac28a8043073e0ed469e89ae8a2b01f430b868d0cd2188c07a801d000a000400f83dd01fe145446583ef0236083403845138202002407d851319e6304c32f81430ca5197e2f08c828ca701f430d86830cee33cc16285e50012163c07d80f50cbe10944a886528cbf17842f189b712ee160c16a87aa8a27040416285e50012163c07d80f5057e109461d85e101ea03ec00482c50bca163c08082bf104231c404485e30a26269c4d0858317ea152c10685ef840e25ca289c0890bc6144c103820d0a2b03d46a28bf68a2701f430b868d0cd2188c30a868b0bfe0b142f280090b1e03ec07a80f30bc2178c4ce83db97d6260468483db13321eac21983dc857f26744db4101858a1794004858f01f603d42f08985130e263c4a5882113120afc5d8898b0202050c126807d0c3a19e4342861b0d0619dc30b868d0cd2185434585ff01ea12c42b58437086a1fda15fc2c519e62574126814301ea17842f180890416062c60281018ace21da004c0d10bc6330c07d82c501ea17842f1800919e61ea42138c58801303ec15f80d10bc2144c3c980fb057e144c16280f50012258c5f6823d12e601f40c8861717de1a342bd85710c4602042be8bf5041a084410788bf129e00e4034811b03f20402004c2c50bca164c07d82bf047e01f430b868d0cd2188c30a868b0bfe144c07a85e10bc615c428a82d51332040c3d58009000e10cc5f783dd0bdd145607d82bf0a2615dc12d865f077e25fa289c0f5011210a42138c3b12ca267c124807d0c2a186434586890c9218ec28985070ae615f46a282708a2725946328512857f0b142f28985130e050c2138bed18f225bc4ae8c0103222fbc2c9857081f70b1407a85e10b6216a42f2838501f6163c15f8c0f17f614c44ce82c312b90afe15f80d10bc21e4c07d89ad19e6304c07a82c512960afc1d685e100fa1854345866b0a2a269c4b985830a9610ec6b689a08a2b03ec4d68cf3182601f430b868d0c46185434585ff01ea0b142f2858f12960eb428a82d5133114562f08514935b0b142f280fb0b1e0afc07a8c71118201f40a189a7133a2612460c6190d12198c460499d8b060c12161c51710e503ee15f82c50bca03ec16282bf0f5203442f0879305851ea62f28ce085870eb416282c31a2e2fa2161c2c505861ea4600823d12c51ea616182bf075a01f432f8c4104b634e43d4465f80fa185c34686230c2a1a2c32485ff01ea256c4b98d310086141c0008571020615f4178827085870b144c2896f1882096c4d642bf858a0afc67982c3181e197c0a18c3b134e25cc2108cac8cbf03d416282bf19e60b0c60785e50b1e252c60983ad0bc201f430a86170d161a342ff86230cbe266416a84b3134d266607a8c3c929717842f18cfd0f59197e2f2858f0bc225bc28ac9810967160c43b42c3811203442f184290a2a022406885e30612108c04482c50bca0b0c68b899c8587108c15f8cf301120b142f2897312de08fc4ce42bf858a03d42f282bf0b1e0b0c0a189a7060a160c2598984860b178443b42c3858a0afc2f582c5057e0c1416183ad03ee0b1418280f50cbe34744b1465f80fa185c34686230c2a1a2c2ff80f501e634c402185170002269c6848102860b31c44cc8bfa8587179416280890bc603cc1d682bf060a081c1058197046e083400c838500fa185434585ff0cd6252c32f842b058631b232fc3ad070a17841f583ef07f610ec2c1865e860b0e142d485b10a6217942c783051301252e4ae894b131e063449542bf811203442f18429057e14561848c3a857f022406885e306120afa259c0d10112302a15fc42301120eb416285e30a2a12cc1058197135a258c4c2894f047a0afa4d6c2c50bca30044cec07d0f52264e283893b8b2615ca28ac423010602241d682c51a2e01f430a87a90d16)) (q (ReplayFast.packedGroup 6 0x152c4e084931a39194e29685728bf3027c6024491813e24f2215c5b10b5225dc29889b51a990e9e1d382450486258a1d3c95312e50af644881eb12310406004850f097a07ac4ca80f58926265a068c1fb000e06440818967092625a2010c42918fd00260048cc90bc603441848009801200844a4409788521ea2010c42b001203442f08021020233cc33483a7057a0f442f2809717d603d42c7858310c9025e2f080d10bc617e42488119012e005c1f683eb08120fbc3298c3700fa1854345866b075a198e2c1843a8ca723f406f88de8923002424845f980122fe4248c9171252026420d807d0c2a186434586890cd6198c00489290836245c04c8490874f108c3d441018bc2008400480d102020af6615865e8203178401088210012040448f896517f23072080c42b0042300415e85e101a2178c1d38119002e04041f643a798020af41e880091252245c4898ca5083602643dc88b5066624741d38d30857b1784410800901a2108c62088b5002e0ccc5f2891d122e247c4898915004a0e9c04c80430bfe1a2c31b894b18c9008615e802119e61e4c5fc8951057a0084679879317f233cc2fc402180420af4215800901a21784638865317f21eac0a3865f17c624123d5c42b057a0084638865317f2303415e8c710856008432987ad0816332c04b8bf917d221dc3d5807d0c2a1a2c3248609041a09b45fb85671a8a30141ea8003031a0b0402a88f7044622b243bc8fd058225723d6cbf912ae2fa2329c00901a224a43c989171242247c48984170ca6327c32f46538132002403e86150d161924329870b858223ca329c0990bc6194c00a8209041a160c136465381a2035a010c2bd004233cc3c98bf912a217e62a6887f0a9623c22a6cc0f1219123e4c48cd112dd008615e842b091e0084080887680430af4215848f17f21eac15e842b18e2123c5fc8097070a322c0108c2f199608341c285a90b6214c44cc8bf70a2e0bc46484021891e2fe404b8385191600844d78cb91331123e1c285a90b6214c400485e51252245c48985170b1e160c44242bd885617e43d485f910ee17e406885e1098610ac2fc82bd17f21eac21585f90ca60af45fc80d1012e17842f1811919be096c00b8c01135a30741ce88bf03222fbc20a8908857b300400480d10bc2248448984c300122fb448a81910a9a245c04c85e10bc6197c492840f180a2fbc2b8857d17ea07e42e582bd0f5a123c2cf46538bf210ac3d485f90e162fe443b842b012e194c12d8021181921de00480d10bc2130c32f409781a2025c04c8c6718050086197841318022fe403e86170d1a17b443b80210f5723e406f88d8804317842f180d1023202c45fc8191001a008416088cc8e1717e421587a90856002448b80d10bc2130c0048913047e197c492870b124d194e1c28cba8bf310ac21385f917f2239c21585e30112178406885f902320054105866917f20024214865f0ca6141c5fd46699a2e2f1c4b746538bca24ea2fcc0090852197c04d84270812020c04480d1122e2484492891f047e194c2fc83ad00fa0fbc1f883f30a0e185448e88af0ae61a2c01d806d0afa19ac106843f1a3e3154262890f0616061a215c009129219a406885e10bca10ac4608cf304a21eac3c983e907da32cc68948c18856002406885e10bc6230460d882107da247c00b8118983719a421580d118361eac1278bf9133230344abcbf90a96255a60dc0d10bc61e4c127820718270a0404548c1885603442f084c30cd231c4215800901a2178432f88c107a20fb400b832906662f9448e8929194a0e9c20d83890cc61a2430c8c7693332fe45f448c18cd20e1464580090cbe31c4215809b118201f23c9c0091ad110ae0448669001203442f085b10b52178c4cc87930cbe306c6798cd718262fe408c801503ae10ac41085268857141c6798cd70012197c04d840908560e44616807d0c3a19e43428c370a9626ec2bf856a986f2434478c0df11e130b62f2858b130225fc2bf83bf0ff9306e00489990f26197c3348c7118351e4e04480d11a06327c21087930a9626c260dc08901a217842f18c1317f2046400a820b183620844b28c1d8582241260dc9af17d2152c6064c138136102404480090bc2178c48f8929104233044908cfb0a22081c48888af041a01f401183f3193201525fdc09b081217e44a849998b5219a44cc81010bc2178c0688119002a16c41c280890a4e075a080c5e3011217840688119002a082c5fc8bfb084204040a3890d120e303e2a588fa8203335c60789b50202145c160890c981f026c20485f9181b22fc4b34bfb97f20e142f180890bc2034408c801504161024004865f17f610aa484c2c112112fee66b809b00fa185430c868b0d1219ac331849117d324345d8c2c112d926d64c0851712b526be4ad89ad858223ea4ccc09b08120024494824d133233cc66084210cbe01f430a86190d161a243358663092126660048929049a0eb404d84091226145c4cc8cc10f7310843dc49998012144464688ae8f73002449489130a2e093404d84090cbe1ee2334c6691a6d254e124895a9297143449346698cd200244a4cce301be23923d5cc171292022a334c09b1332002406886690f5631e448f894b182d1eae2f0809b133231fc410866904aa15dc2bd85070f56091400480d112a6022c32f88c9015a) (ReplayFast.packedGroup 6 0x178c44c889b112612f416a851281eb00842f280f50202256c16a8263092210a42888303046207a44b0451192ba256c2f285e30466101445b83f304221c0a248c95b05ef0b54248896884c704044ad82d5004225742f085e3064624bc186878d0926098c4b44101804203d408082d705ed10ae2058bfc860700cc05485b10b521794036840100920f0c2c9852d0ae10bde600814305ee0c0c16a81910922102c215449189261e82215c0a91316028403e86170d1a188c32181fb041a324c08d88ed070b02cc07e4303806602a460081430bca25bc4be80a1082a124c03e83850c2a07a43458049046219ac1cf806d12fe0fbc2c2843a85ef1794119840505ee0b5418185e5046617842f188bb118e124c383874103d20e1618f850e860717842f183f30e061e5c108849313150bde2f088b9129625f2080c02101ea30042f083230202098c15ec14302e20b540c882c30c2e1a3432181fb041a0af2161c40b00fa028463542bd814604bc649417189a617844b7893112fa0586186849309921f32080c021064617842f284050262098c2f282330bc2178c269810105aa10ac24986ad0f2e1e9c3c68707009e05a4459410189a625bc45c893112fa0fcc18684c90f7d03d660081430012225c44c889b0142102c16a819100fa185c34686230c8607ec1068211041e222c44a803901ea029444680690166046c07e40f585aa178413182c28043178c0108085026e03d448d8921122609240808d69125233ec2888207082e2444457820d00520fcc4788091121e053c3854101922609244908137010e02142f1857b0a0e102c0b08511041622bc0c5810082c324842058085010e15ec2838c7f12260024448813700fe16d42d885b302e2025404f88af121e00cc0a7816082e309246ac40f581ea0af20b0c04903ce03041c781a70035040604a8c0481eb03d400488a303d6265207ac5e300420214080820b0032081c106817102a6144467d85a902c203d409b80870b4216c42f288f3080a162c29484ff072e0f142ec82f70262233c37942f78bca162c46589c307e62062080c10102c20b4e4d7854b17d105c6080816102e2144448e417191b226ba080c02102ba053c0b881eb064204020b8c4d30012178425e88a50a9a224a0b0c0f50042021c04285770afa05844b389bb049222fc1c28137010e053c0ae893d092226e4464807d0c2a1a2c3358d1f073e0ecc69e89aa82c3008404380850aee178c69082f7004202140438577026e0e9c0b0815302e226bc16a82d311f224bc05a840b013e01f430b868d0c4603f408d82831aed0b4e00482c111ce223a0b8c5e50bc6101409889af05aa05c4160892f05a622da0b8c5e311ea0b4c456416185ee00840b0830302e221fc2874171810e02142bb8171050a35da181c91510fe0b0418142f78042021c04285770bc63484010815d029e03d41c283a705ee0b5416185f912d206442f845f9829e124c28781eb064117c60ae814f010a021c2bd8507026e358c2fc894085ef134c2f0893105ee25f42a6c4c910d510ae2f188c712820b4e08f83f30d550b0e26980090bc2178c25e88a5112613243d340f581ea0af600487b881eb008407a8967117e021c63f89bd195616a42d885310bc2053c169887305aa03dc4bc86ef0a2204c207ac021010e31fc6388c8b026e02142f180f5057a054c5f482c303ee33ec2888207041608340c5842b12ca23e44978c7b128e0cbc05a811f0052024400685f100a110ae160890511ea22b428b809118090b0e2a68cb0857b03d4010808718fe02142f18793057a247c10340f58042021c63f814f02ba0b0c0f5832101ea143a181cd470a1d0af6215897c8043008400482bc804300842f28303134e199c1c28c9f1206162c4d2857f0609199e3d681f70606199c67d894f0052258c0108ccf134e26842f1824f0416062c4cf832f0a2e228448080b5001a17b4346866118c50c0e01087ad0a2217944848c9f11420c0c2c5891d1376259c4de89518afe25262858884923b17942c58915176221fc16083050afe25aa479c009114e105c479490980421eb44508c0d0a2233ec12785e3040e08341058143121216a42d88531031607dc48e894903d625824a4c5e5080a0b04456890507e6145c411491d921a341c69a89b7016a247248fc87f12912426645800911e6228a450c5e30f5a093c484820a858716a42d885310012178444b88a7114212f416140218bc61eb4127820b0042246c48989090e1500863d6891f084e10a42f28511080a07dc2f080211342199c4d1894b87e6124c404491f849e350c2bb40218f5a093c2f1820b1212303401085110bc6093c105818b040e083467d8915016a247c249894984fe143a48fc9b312aa231c48ec32f00520fcc04a8055001a17c62f8860c922b179420285e11aaa22b41f988109213005406a48f38012225c44a888b049200a41f9809511e3340402a48e783d623fa46cc87f1a391eb600487ad0f73236444f47ad81b630343d687b901b615342a5896c8a9b0b042a648c18012225c160888e8f5b036c3d647b981b61ee448d870b12251ee606d87ad1182109c12a87b911bf02ac04548c18f72230446cc1eb1321230601082d50f423554613887f9aaa124c43bc2c112d11ee60048897111e0b0444f47ad935e25ca3d5c27901151ea613d808a8f27))) (q (q (ReplayFast.packedGroup 6 0x1f407a82d71252163c2c18929122616c42d485291292249a07ac07d01a2008448d8c010cbe249407a89291242245c00488910bca163c4ce80a1070a160c1ea8615104e1a2c20284010cd600cc3398bb7098e248a07ac925081e246c32f89131802245c00488910bca02841c286150d1619ac07a891903d224442c98927031a161460282d301f3141c042857281eb246c32f8917124a0e1430a868b0c92028418580f504e101f606889131242008448d8c01122e178c191890f027a0c3404e80f901f635a4494841700fa1854345864917ee34ac10685671abe082207dc91b01f60f6425940fb82d6027409e8bf281f30084068891b0646300448b890f013a04f4492840f00fa1854345866b061a2494487809d1242178426984c90f9a0f545db80f58b0a249a068c0210bca03444d08963130a03d415f89a7199e03ec0a9858f014203e4182899081f3269c4b185b10b52327c298899f133a145c07c8c90860b002444f81e9129e063411e8d51180903ee07d82bf857e0b5e0a982d685ef0634050840b047a10ac60286150a0e1a2c2b8857b0c9215f412d8d1904d90afe4b18c3b134610544c889850012227c0f4894f031a08f42f280a1180a141c15f825b12750afe4c280a1129e25cc1078bf50b0a269207ac0d10042268407a89a7130a258c2d885a90bca163429483d3134903ee4d18493134e26142f2858d134a160418240f59322261449c809d12c608f4004889f0bc603d421481e9129e063407d857d184202142bd850703a218dc345864904da083410785ee81f710a42f080fa82d710a42f0857d01f715dc04284c281eb24e409c8985013a08f44d1841500fa186c34186770926354a068c0210012050c60080d101ea03ec0a9816b114626244de84110142160c03e86150d16192433582bf05a702a40bf8187191e131416942bf90e226220b5c02101a203d407d815302d60bdc15f84171802050c00483db112e0284054858302fe061c64784c500920e7c21f86710caa187c21543db8042034407a80fb0bca163c0b5815305ee0afc2d885a90a52160c64f8ca711090bde6008143131e102c050807d0c2a1a2c33580a10012229c054817f030e270c64784c50b0a0b4e024839f087d05ae600814306160c7c0b582bf0b060284138864f0cf2187421542bf8bca163c2d885a912ba14a44a8898c82d70c2c2f081530012229c4c780a903d2102c050895902d62fdc465820d041e324c4c0817b057e12fa07dc0d1004216c42d485e501f6259c4c489bd0b1a14a41e989ba81f7008407a80d10b6216a42f282d301f625a42c6852905ed03ee16980fb0b6216a42f2858d0a520bdc4df83d38b02252217bc5e109260c142b3887285a725b4160890d058b053c06d416b92b2024c10a8bf681f7262c249898f12ba17842d885a918d203ea0b0c20f0e0d03d6068802118020c8c0b080f512ce262449e830d013a0b144dc815d117d03d60b0808500420c8c06885e301ea0574169820702d608342878c0102860af4186809d07b22fda15ecc2f12b905ae49782c111e903d6010832301a203d415e893307b605ac4c5416180420c8c0688c01028617840b08989127a0c3404e8511058a26e4261840905ed0b1649e81430bc2178c68d807d0f9e1e4430a80f70d1618b4131c4c902dd058601080d11802050c2f0816104c60af41628945098619342f18089040e08340508cdc858b300404e830d02861784162841709860bde2f18089040e08345fb42c5861a050c2f084c3057f178c0448207041a2fc215ec0210646034415f82bd12da17cc0b58968857f17842f289451282124c2c682bf12850af619185e1061a0af43e7809d082e0c8c0b58495082e050c1e942bd9382124c2594263864630040a185e112ba24cc1ed898f02d6262c26189330bc60224212820b130e062c04f892a82d730040a185e109261f3c0b6816b096201f4674867682c3008419180d10bca123c2c7816105aa178c2a58945061a328c3c74161930224c418685830fb50406453854b113103d6010832301ea098c0808c01057a0bda068c0210bca178c068825b040e082c0cb823702c2029416285e50042034412d8c9c858b022c161c4270b6216a42f285930ca5058606885e304b6081c10680211802050c0b08989127a0c3404e8171858a2fda0b0c02101a2096c0b0808719bd05862f2825b0bc6081c1058197046e062c1068c010286002416281610852022c051842d1135058619185e102e2134c161892f02c225a2161c14318020b0c30c86890c7617944c981d0885b002444986ed06070c345fb41718bc224cc4c5849309a61532068c0d1010e02142bb80211a5103d6010832302e103460108c01028600242f280f51146259c4bc819105aa144421680d108520c0c11881e91329034616a89891802050c4dc80d10d1a185c1c2c0a11989034600488a30152188c32180d1041a324c08d838511d110b64bc89890012228c2f285e30466230c108809303f6190c346861700fa10142068703136210b41fa8701078626aa288c97905aa2624191893d061a178c3c544918c3601f2131c5e50bc608cc098826305aa1244288849312821bfc46345118bc2178c3c68707061a084445944918bc2178c49988bb1316047c24986ac84c717844b788b9126225f408f830d09261ae2080c0090bc2) (ReplayFast.packedGroup 6 0x2e242648b0491cf029c110806c91cb02b4470c15101150fe61fc85e691b702b446cc15301152356213839a919f093c10f81970405233601a80489197111424c48c989b613da463c3f307e22912461c269061d230652580e7146522fe20683ad0d731ae41c548bd841e07ea45dc21100a233b40fd48b98a46075a45bc141016a03f244fc029113d22ce625843a915f096404548ad866200ec1ff806d0abe0e02453c18f042607ea452c083010215da451c05f0465228620d85090711227e1f9821500aa2276629826c82ab055444dc0b701ad21fe20f887e9133055c170825905fd225e11580a700d9225613f832691270b2c15b4891859a2ed2447c5b709f9068622581a0911b0964183488b896a0f9a43fc339072d0e0e2ab859286f30de4009838290ef16c42f34871852a0ab23fbc44b08c51f6e08681328f9f071c15d47cd8376006a3dfc46909a10c860bd83208f77043425247b989d2006a3d6c28b064d0a1e27484e7003509de13b82868f4f134c3d0c17902e6022a094c0cf02511e5e0e382b48f270a5c16d4791832e08123c7c2c705751e3613f831e8f1705a4093478189b615523a0c44509351c2e12c82e119991c1e052808a8e070cc41e083948e030fa41f68333080d1bfe38081410dfd1c063808ac302922baa380c1470286052c56246ff828a050c56c46f3865e0ebc377c3890d731fdc02146ad806601aa06ac0b701a91aae0a881868a33146428f85bc8d1b170c2f3433d867a0cec2de468b848a308a344c40f0c151a1e13f88d28d0b02140bf46838ab2179a340c2d5028603f233fc2fd011519f60af86768cf7132c21c467986560e1a33bc261177519ce212839a8ce30cc4334c4250729199e1fa80528cbf0cc41bd465d80320df232cc5bf0bcd195611e850b0b022f240e846538c16343a327c4cf17b1193616880fc8337066c0e646438c06010a311c50d0c46319231ec40d161518ee1308637884e022a31ac3650801168e1b3855d0b4613f219bc337066a16f2319c1450c1508b611685e68c5f06c430a86448c4731f41c44621881e347a30fc23f1a55187620a8c628c3716fc5de46198bc62f2a161c08905850eee1de83ba8bbf16fc2ef46178d1219f230ac6890c69182e3458c728a9b1a2c2a645fb8caa1a1a2fcc6550d0117de32a867a8beb195433845f38caa19722f8c6790d0917be33c867e8bdb1a0c31745a18d1a16822f4c68d0cb117763468632801b17ec00645d98bea00322d0c5ed001915362f4800c8a63054461c45139992302a288c5cd17c1143e2df85dc89ff170427f42b98b8a0ae2173c5e305cd118e2e18462894b178425244a78bc2129a254c5e10951128e2f084a289fb170427e45058b821412280c5c10a01140e2e0850288cf170c23344618b861182232c5c308c90ade2e282b68577171415d42b58b8a0ad2176c5e305d90ba62f182e885cb178c17244bf8286197a25ec5cd17b112ce19c8bc0892b00dc33940098012229a247c009114910b600488a28857002444d4417801222621edc009112d0f5e004889287a7002444743a7801222421c2c009113d0c162ae85e685af191416b864285ef158420042d382a6133c0c042bf82a6130a0b5c4cf02c3054c26040d1978a130204bc68b0c4100860b08995004205844c84021857e00840a68c1117f2058404b831f02d6143c1ec83d501a233cc33488ff028e0b4c0ee8741129a238445e802d012623c2169c09702c2260a15fc1611322008404b816101ea0c7c28783d901a233cc0ee8669057e19a44c18935028e02741868c3f17ed03460108bf901a2058604b802117f200240b088a31342241c0f18c26857b024c10a802900a105865fc85a10bc216d42f285e302c2078c0f482d3029a30440548c17023208dc08d800f19960ae402483a705ee0af43a08305061605ec66c85e1028e02845fb8409082a12fc43b43058b4216a40c382cf0906176217bc8f911fa242c47b88ad119a1d040c68093004e0144306860b05af1a2434686350c76192c0d981d10a6609b2169c0f305a6338c4b18939130a26944a7813b047a02740c682d717ca021404381591346103c60285070a1615ec4d342d7831a08f405888e5005a0bdc60281d107ae0b5a17bc50b0a1a269c4cf842705ed0b4e191850f07b2300415f82d3058224ba16bc00d0bee18f2169c14718022fe415e809d061a2fdc1068ccb01ba235410788da857f2fe447a88fd11ee04f404e830d17ee08341078ccb11f50586004889f02c205ae0a68c17023630445fc80091136223c3c0888b111a08fc0a3802702d60144305868d0c2e10aa0b5c009041a0844665889882c32fe4004888f1126037444640978012025c0ef81e1113904062f18cf481eb002444e409780121ee4010809703d600845fc80d191fe0b044b0409797f22302010c0090042025c44881e31231025e010800901a2008467985e501ea05ac16a810103c60774118899502c2025c24787bb1335058616a85e10bc6260c4cb84930e0e083c4a6410182d60b5407a802119e6002408082bf02c2076c44e41618012226c2f085e50bc62254118816081ab053c06a42bf8012025c25e410180120404451416b804233cc004889903c625c207ac02103c203d207dc14f011503d600481df1139034644f81e3132101f62138c788043179401080d1122e)) (q (ReplayFast.packedGroup 6 0x19c09983e107c6042c083806711d608dc140897491d7065c0e0c1c1003523a6042818691c7159c41f48dd832e140a0c2c1851189235e24184d091a3065c27f48c5894a1694458c5e10bcd1e4e3c0885e8d63033c48542db90a2217436c846d019e116a0c2c2db0309166e2cd82ae85b70b6c35885e107a207dc07985e70b821e043c987b48f5f053404542db87a207dc2f085e70d62170407982da8d630f841f1811103fe296400d805f09a6101c05686b08eef0dd420346b1807a08da0c2c1850bc21ac418183d103ee03cc3bb87810f261eba3c4c1c30a051aa629f892e824b05a409241858d621aa43c481848f37096c2c647898022003c105808502251aa6040807f0416005408941858bc20614181c5c10bcd06161f08185080e1ac41f185e107de0d0c07981f70bce0c0c3548a5c8d5f0a0c2c946a98d52093c045814d01961aba354ca6906fe0e7c11b8593032e28b41058239019623ac47188a911de237420780950296160c32943038bce0834181824f046e27c40d488c90ebd0c0e534820b033a022c09b814d0d5e0c0c013878902461aa23c4c93f126e24b404a840f049223c2358c18507c20f8c08881ff14b2006c203803d050208da357c8eb09922342181c8c5099222c20c2c3e107c608841fd806500be1ac407985e103ee0f4410685e70b8229643bb81850f261e6a0c2c0f303ee1e240c280cf0f261aba0c2ca6911ae021411c825b030a23bc47588e311ba234420e814b01420c0a46bca690416022c0ce8137029a235c46888eb11c62374124809f081e0c0a3c4ca6913191dde3c087768d630884111804b0d6223a428281f707a21e2452f4a5d8f261e7a3c4ca6901e607dc5318a5d0f261e2c3c44a6984b2055c0454a6381e607dc1918163024e297252fc7810ebd23a608881ff00351ac6111850500961ac44744a5d8f261aca358c0f303ee0f4452c81290f261e043584a5983fa043c0454a2d84b615da4c6c98d064523a62f089f08e8b11a426384cb11d2115c54f42db8aaa166c26d82db0e8927c62f385bf13e2289e5cb878693e311b43c3498d829a060249ec09b1279000611f80008d17050c345497f81362632483c53512fd2416483890493af0d2426c48bf813622fa2fec0290bf924e60a2893891ef106c47b4667812a199a472c25311c927262ac85928c43027c310461f813a187a1eec40b07b9024601380909173097c45c47cf858e1f3a4e3c08f1afd270e14f82e4800f056400349c184ae2e8a4dbc55b0ab226ac4db808300de01b44d7801307d526de2ad855913560fa41f389af002601c24d5c9ab136e01b24dfc20504b6093c2c849bd87d20f9c22589bb866611924dcc1eb0b2126de0088013040a02241f349b58a2e000a4d9c599093526c608684a6935f04344d6c4a50b760baa4d5c0810106081400c83e6934f10a412d808a934b109438149a388fa13424d0c17b09a5267e086898a933b17342ed499b8b7214b24ccc0990005265e14f82e6928f108c12d85748007000c4a34995869a23224c9c3ad12b926462b387fa92b7256c513498f85d6087c30c43bb92b60eec516495b875a256a003c0bf000d19de0518676931b0ef4265843e8d5b028c356498b889612924c4c5bd066e261e276801a87bb0cb41f883dc930b06745e6498380620ecc2788352816f02dc62b4573832a075a2b8c571011215ca4c0c23f014216145d7497f8b8e174a4bec2950b3d250628b894092f3183430a81b280d704ac0354977888a11624b9c4a507d925c6134831492bb0ed44ae409182460244029496f97b225b62d6846292d716dc2324969911e11922fec21500a910f62fe843c92cf090c63249658bba192a4b1c55b0bcd25761df8b8492b70ef41df8b8e8a5f139427f452b8a5e16ac295495992b22b8c0908a6492b3048c08e8a5e92af1584033840692ab06344a446ef8dde27644e2811f13ad1bbe37789c9024227c2377c123023a271a001c00b00061bba2e5c2950b95254e2ab84fc92a3157c2f3494f81ba279a4a6c94d01c603a4545494d952a037c563494b89ca14b24a4c23d1809251e62681d0928b02f409743a386560e8c1c34943831a250612581d0927b10e4321c6430cdd24ee01980a3009122ee21383968c8f021c0418186893f020c040857a85ab0ccc1f24007893e0462000c2d50422191c07e8001000e22ea323c6290c4e191c3078cf70006014249cc493020522ee11d88ba926b05246724933814a04ac03446cf8176035a351c6a3018e032c36746a38d4603243af49318bc6179a497c34b09b613ca495c151115d24a627284fc89b314dc26c84f289c3159c270854e924f1584033823286bb0d741b7801a924b00ec03841bf837e0aea491cb5514fe08445ad45cb8b9613842cf49218ab2101248fc21514e124761f983f114b1246e2e68bde9233155c2f349178516164a48ac0cb055d244e23e8460922314f4487c5c90ba5243614a80c7055d242e14a82ae92132a141098b28920f084c1078a78920b29a41088b1c89eb136c27a48fd888a11bc065845a8de7104c37948fb91fa23ec54b812114c523f647e8ae0920717142f3490188da2e5a47fc44508b523f6548812314b923ee08e811f148523e60d181a50b7923de28b838a91eb105430548f38492052c64348ed87e20fd454148e991d2131c2658b0691d3) (ReplayFast.packedGroup 6 0x13422586f5107a0f442cb87c10eaa1c3a2cbc04d0896267c252810f0eb21bd441e804f07a2165c39a87551025165e22584a501e61b7a093c83d10b9013e07983d10dfa013c09381698ab2165c26941278d4e1df43a48779127e05a4093821311a1013e353874901e61d643ab8779009e1e2a468c6fb1191165e2cb817e907b013422587cd88c61dfe2348b968eb31d644dd83e68eb3020c52e4755809e0fdc37dc34308c91bd62ad8a7100991b7e06381248dab02744aa469988d2118a314c03d08c916762ab88d087c720f4362872486a3155c2c5430386a20812026c04d106d0a662c8852b03c20f32140c1af0e49033e2ac858a80d3156432c404d809a01a4181859d0ab20fac00988210ab600642ab81cd06660ca44db83d109a211a406783e3088a0a0406582988b3b15642ab84d108d21672140c2810e35033e437844508b61d0406780f302661baa2cec7590efe1dd42a7c34d12ed0c0e02680690ab20fac1f484230ab6022400c8205002e021c04189b70d1e0c0c0c38134892f172c411446b89b625f21f1c7330aa620421a8c4e911b90a061a6845881ef1c5c39f89d70e3501a649b8068818b1dfc3ac878313ae1d42034c0f7018a0134269884907da1c0400980a5126224cc03485a705d60a0417340c5809a0f8c06242db868e11ac4bb40c581ee153c02683d105b60d44062888308bb2a0c3a140c5888a15f4168885f180e1e0422e8247018a125c3a0841d028a03f431485f1120e15aa1a8c86b10f221bc399846d035e2e4a16dc6d50f0d0ac61838bd481ef013407b88ef07d103de16d80f70506249a14cc1af15522a9c555840f06a20ac42ce829b0532116c2d086610745166e09083f68a9f1a6406783d10b1615942cd854e8d8b06bc27a46a3814a01a234fc92d0dbd1a661e887550d310c0e08a83028d3301343b583e391a221241f64303860e0ba2094c21d0d32153a026c3e30252156c2ac8303009a155c3518a830ab61c921f1c765009b0f441f1869f0aa604a42ab855b0ab20c0c02686a3852a1a8c15746b18bde199234fc3e3009a04a42ad855906061a7c2ab85590d8a06bc06582b28d3f01341f181290ab2155c06789aa87c704a42ad855906060f8c34f46938aca1a3a1f1c3e30d260134067834d13591a4e094855b0ab20c0c02686b10d250f8e09485570ab61cea026c12907a20f8c026468f851616421f1c68f0aa60f8a347c5590eb10f8e2ab877e809b04a42ad8559060604a42ad83d105a2155c2ac868f0df6013437a43038fb626ba094c12906062a7c366422783be2f7a094ca9502521e241f187b90236164c11387cd080d1ee628284ff06ea1ee254ac3d106062a5254bc28b063d2a563aa883c925b33fc2c945038b1634342c9405d87c204344d784a50b6e16ec30c82e70a060fec098805d1255228e2dc86188b2f02b42c943038606165a3e6c3750f991ea614589c88b2f165c1e88a9f0eaa1baa36ac9010ef5174e146859080bb017409945978d621b5222ec2b3055e16742cb845d09e2174a3afc16306291b56496877e8d970a343d4462f89062f62094ca97135e04a436a862f02521abc3654071807201c2365c3d10d961d543af46cb900e1c9441e804f035e301c10e86998aca09942c841298c5e1abc54b89af02521a641e888a30d951a661e88698950706bc43848a38aa61b6234cc7550d31154e1a6878107ee084c4ca41298c5e04a210cc1a90a5d04a610c86af1146033c4d5804f0aa604a2451c3d1114526ae40e81af05651efe3df85d491471d5439d4219843218be46888a2809b01343c042198d5e0b441e882190efe1d64026c34d180e091c1fb8995009e01340c7862f114d24b61e88755925a301a2a9c0f3152908663c085530eaa1bec2b2804f150608623edc9ab0fb52a7e08689310b4a129254bc6af10920f9c00c879b8f36081254ac4a5067e228a541c2650b1926b6157859d08b924b62b2858a91470f9c424c4230b150c3e177830e8f13114c08884a48e8b0ce420f83e68dbf108c2bd42db85b626b4541808707da0d04199878885b703dc16d84d312621b7c2d382e5125a228a16dc83701ee2a0c36f89ad010e0fb419983d10ee20b6c42b46df829a054417442db8bc61964203874500961b7c0ab82eb05262a5416d844510912a5626d8a91088a167c2e4886695232e5c43c46df85d203cc36f81290dad1b7e3a281290e822e5c36f4a8381ee2a0c17585a712612a0e4d68115002e23bc1f649ad81ee0f844d6810f02220f8c54148a384ee228c1308590950709dc118823300ca06dc00d4285850a164a451c2771146022a496c423125929e65ca846294e3170c4984a6982ce1aea531c087060d297e1b9846494bb05fc26947938e0614aa083c5e10d1903de08380f700ce1e4c4c6c98d14ba04640994a5d802a005c105808907d9263604280871319296623a85d493e3032c673495b8b3a0ab249fc7810ef903de083879303ee0f444f8895b0f0224fc4d980f70f6927c60fb83d112b61e0443749b3936615524adc1a5041602241f688d18682256a3cdc24f0f3506960d288d0931b082c00c83ec8f271e4c181c5e30605256e19984fc8f2707dc1e88792927f1e0437549378b7e24c2496c2830b1d23be21182830b210eee4ad83ba91d7028432941858846163a083c10703090a0612c87a6820f))))) (q (q (q (ReplayFast.packedGroup 6 0xaac23b80fd101e10d40e5887488ef06641fb8766834b069423b80fd053e206a23bc1a503321dc414f82c9056d06962e382ab019a11dc07e87dd0e8621143a080f3132e069417788c3111111de0cc877107ef0a7c23b41cb853e072c2748557034a254c1fb84fe892f10841f4447785961e5a1fbc10917510d460e385008557171c15542db81e6232a155c80d019a0aac416884f088a1fa41a3847308b10aae06682ab08621f92155c0cd07de0664155829f126e03cc49684310fcd072e0e582b885571dec3b3875105b61d920ccc2ab0332171c1a8810d00ba1f7c08683f686a3125c06682ab06a2066423b84e111a2176c16688910b5e186427b82eb0a0206741e381f089c3171c079855509c220aa2aac0f30b3111de06685c70aaa0aac1a885e30e7611da2cec2cd0f5911de07980cd05560d440cc85c7092e16644ce84768b3324b44274497819a0aac1a881990b8e267424b437b8a5e0dec5ef4497900e204422284968aab234449b8293055a06a428084e3926606f601d8132833306f4086805d0dbe06641ba83f78b7612a4210831587ce004c49941bd90ae033427183f7037a0c5441c8505852a245218ac865086a1f0c38d8269062a03cc27043f789c6215c06683f708ee141422285cb110a208c39f87d9125a09a4349450592f620421fbc1990a0a0d84084855d0eee0fda282c7770aba2372271c3030bc61cea1bdc03d09ca0dec19881db0a591386406892d106d13362d78bde837b13942ae8777037a13f223bc807107220fc42183d509c111c617387c106eb0bac44682e686df0dbc28041998aba14141ba819888932054496886a87ef1f6c3be4303819a171c07e830306a20fdc3ab8779086a1e121fbc0cd06a20fdc224446d81061302224c76906a3219c06680fd00ba12ac2e3830308920434066847108da0d442664471900e10d45cc8b96889303f408685c70892234414a8b97127e0ab423882a5054e06a43fc835d0a011126066883a860704342ab81a500ba0c0c2dd84a90b3a111e21083e686070bac173825906050176086805d094d03f607e876f01fa1da406683f792021d6a0d2c557034a141415282a706b903f607e8866835b074c29640fd81fa211c48080cd107103f62e3847713e203f20d5c5570a5d03f65d380cd073e046c27782d10e4220141ea82950b920abc15681ad035603f42cc8447089215542a682130cae0d541fb40fd974a167c5cf814509c602cc07e44778b8e033423b887d120220a43fa8431101d20a641482db0ffd21f6066847711de21f207ec0fd0bb3189c2ec44779076211423b8b96927f13dc0088932926f234430c84f7002200641bd8500926704bc09980a500d91d063a083d5105124b62228b9e86070c0c1028919802200641bd4907806e07ba477c7f910d623bc238897691df20541a387f891bb13f4274c4e909ce1df20dec36103790666468855d09fa13fc1b081990ef906f60de84fe8eef1574031877688ef11dc3f248d18b7213a427b488f8eaa0b92100c1a70402022a3edc1bb0f7106f60dd877c819b1f6c1b18377019a0a7c15c81bd0ef903363ed837106d6178c447873b019a229e3b4876d086a10dc3a641a589ee0694175488f911e0a7c451c1c70571223e0668a2710261dba424c421098120f6296852703aa15da409c4790ed11f7e27b812f026600440bb806c8fb711942db81070a011bae37582e70f83054409741078392041a3c5c75505cd1df63aa801b0eb3042427b4755854a0a9c00d46eb825e04cc05281868baf0b945e885bc8b2b170448c40cd819a112c4cf810d043312a421086df0981049e19983e6819b215c066812704321d222a0c1db17bd08662f1873b10cd049e066855d0bc6196443340cd824e0d0c1b8836b043203341b5821906e2150421a84310ff9150641387df0a82175a10cc4770fe503362e880cd15220f541fb804b026603cc2ea8595093503362ab80cd04322e4a093c6eb024e1d26406843510c9033606685d48e77155c32c470f8b5a117c5ec450589fa228c28246fb8a5a14a437ac42707291bae2ab89688dbf02140af8bd48d9315741b889288d3b06bc10d804b02651a4e07983148b8f17042ae8930879b13942804315862a0d460b1812e80bb26bc3ed855d00b9089e2f1801b054a26220b4c33307d5049e232855d111d041e0dd8b9481ef157427e40c58ab624c2027c57b0b2101360b4804d009e112c4dd81270e8a0f9c21180c50b9a14ac1138590818b0134225804f024e1d144dd83e708460d441e688490ab60f44225899f020e031426d844b025203da1e6c481176a26e41e64107820e1baa2cbc1af119113de1758bab05cd013e0278169824e05a2123c5c710c505a61f58333067e11940264127809a170c092c5591261013e027804d024e0492094c1af0df613da092c5c31262155c4cf81250dd5049e027804d0896170c49885590aae156c1e88107024b0f443498c06820f20743aa873a809f013c0268557020d03362e38822809f01344cf86f508961294087883d009e049c09480cd15061a72066c7c907a2267c22584a5021e05a41f780f305a2033439a81af08962342066cc070f02091c3c58125019a11941a188c9012a06bc4538ced00a904a609384db009a267c37a844b094a043c41e804f07a2165c364869d035e04a41fa88c88b2f) (q (ReplayFast.packedGroup 6 0x23241a4880a887b10f43ff444980ba112422e443d887a1d0a224c47f0e5a170c092847d08fe1fc421ec44911110a4e126845d00ba01a4149843c88bb2f5c02e443d88fe1dba126cb970499101e0b184d687d70d94233424d80d211dc22e824c86e70434254424d80d2093423b829309361dbc349805d0b8604941b9843d02e60b3c23184671646113401e83eb06fa07344d18197098610a4203443d89ae01721b9c05d0896043427b8019093109362f180690b860a4c23b849b0b3e017426c84db0aaa0fbc2628373059e13541f184c301ae0224041840908520c1c1488b6716b22b5c5818b79049a051c04e85830879135602e837309a9136e086899f07c60dd21b9c2cf06e513662dd846114be0d7c3aa437380ba138456b817908ce2ae41b983650092037c509449b80d211dc4b74499933e222c254447780d2017423f82930bad11c6040807f060d11ae02e83750dbe05cc269445d8b76118a203c2cf16a62de42a58b7487a3119418ac33107310c0e0f988cd03d90a4e03482930bc601742e1829f057218640868105056e155416581db07aa113423283370662173c295856d0ade130c3d34293852601a2155c29f0572155422e42938b86178c2f38563053e0ae42aa87370372101c1ea428182f6072e16387ac80d32e5c03441a587aa0ad2034c069034a0a7c149876f122a20d20d2c2ab00ba178c32c856309320aac02e85e30cb2158c0e58281062a16bc317829f06060692140c28101e604bc02e817308d50a0602e85af0c5e0c541e8829f08e1072e02e82ab0b5e18bc18a829f050206942228459069a072a235c2b104f61644130825b05d10c562dd805d021a1eec25484b506290aae02e829f0b5e0a0423584770c5e0aac181c30312ee0d2c38942ab85561d3a140c29f050111ae2f186590b5e16ec08687bb09520ff4327813080d301a423584db09b201a424d44db80d211ac41a44d9909a153c405449b821a24fa235c05d0bc619642b1846b093305ec2ce447190021c743ad81af12b62e7a0d2c82b0e4e20240d2876688d711c4086884f106e153c406406980d2219a1f1c1050dbd08762ac805d021a2a7c17382eb17a612d425b88ae81fb1734317406980ba11ac07e817b0b0e178c03483e3088a087435487f287c71f9442184d90a7e17341f184db0ec908763fe834b08b103f62f1805d00d211ac41b80fd043a111446b85870956054c1ba826981e6126210ec2ab0fdd03f641b805d0d5203f42e6872f02521fec3ec858704d21d7a07ec837091a16fc02e80fd01e618bc3548717088a1aa410e88d70956126210ec4450f7a126c10e81a9035e0ae43a844d98e4a04a441f446b8bc601a426c846b09d2212a2c3c48309ad13a6399812909d113d604184c289b70b245ef446b821a0b9c17d82fd08d513661fb884e88d701740868bd301160f8425a89b087ef0174086837502e604ba1e8c71f10061f8c0d7834911910c3e1a584d88433111438e41f7888a20d2094c5330ace13d202ec1290b322e9c02e858702530c3c2dd81f70d322e5c09441f787ee07dc1e8821915061c8439885c9088a11aa1fbc1f709b60f44187829f05261d742e48219197e1dca10cc219061d0c0e149830287a32e9c094c3f70e5a0f440fb84db061e16ec09443d1861e0a7c1e845658b6e113437d44ed89d6261a256c5590c690ace0d782b2835b13b40d6445d88c611341ea4407972a0f661af8464861f215c1878479172e0c3e1fb830f08ba0f42187c30f05720fdc2aa81c503720f545ca846508c60d6c24543d58372071400d430f974e07da10dc30704c2097429541f78e760fdc0fb873504362a0c3bc41f783ee0fdc39641f7843607dc1fb829306061e1a0fbc6c504360fdc0fb830e87a30fdc3b741f7821a0bac0fb869d0edd0c3e3c388fd10f108662dd821885eb1564203421b8b96086c16dc29f058e0ada10dc3f70e860fdc36283d10e9a265c4e180f303ee0a7c08d87dd10f20f544d983d9119612b416d82f5057206a410d82171192024c0158c9a85b70c3c2b287410352085c13282da8e9b0f4414f82ef0e821864082830704c2094c16dc7dd10f20b6c2c888888e830a7c15c43d1853e0434175837503ee1b7c25383d10f011cee02e858787ee2172189ccf108710b6e134831302c604bc26482da89eb13d42c3820f061d1cde0e282b88e3702842c1824117e91b161fb88348567232422b82b28d2706bc39645d788ba1dba140c75b050221c22e5c3f710a9167e2b185e68b3301744284555802a1d622a9c46917b115461fe813289d3267443944e182aa036400a82a709ed0fde02e885f07ee1cbc541877088ef1ccc541877487ab0f542a9421d87a209a410e804b11920d0c2014219821a08643dd44498a7e1b121fbc29f11250c3e26d8550860706bc15642ab869625da0e5c34b0e9906960d789948333032c3a940fd8bc613dc17580150032115447c40cd8bc6175a02ec0fd019a043402e86df03320dd42dd88490951066602e8303021a1b7c260808908422f5409784a9063216b45ef40fd819a043414f8619057103362e381990ba203f415581cb019a06940cc85d101fa0a7c41d887b061e206c3ea430f8e6e09a422480f3061e265a0d2c5c70332174407e82ab039603340cc8901100e10d442141998332069423b877307ee21a223bc5c7034a) (ReplayFast.packedGroup 6 0x21de43b887994a220ac43a4877909a10341c3886981522134206866519023024337887710e628fc434886a90ef3204337884d081a10a452684c710d621d651f887383d62902435c0a10b0a10fa434c4c7149a054c045823904b6097c51e8a3b032214340e848519056293a426c3ad07520e844e28a4b092a2912425c25b0846251c1f38019041603141024849841e09b2358c509148a18741d288a10d62150a19fc421067d0b7616e898e908f128441040b78a9602dc52448458b02142c0c5c23d180a2fd40c58191041a2eac51e480b8a16202a41fc1e9148102de4158a47104220fc05b8a42907f052c0a18a4d094228d205bc137016e28d40a080db146502de2508a4d029202dc51946cf8a0e08f40208265115622a4698840d0822103c5238a51149a0f3c057867d14860b04519815d0d9d0f3e2838153084a148c51d8a4f047a20fc04580a9138a0efc41d8a49079e12ca41dc40b1a610f3e054842502d620ec1e7483f949e148c51d823d0a0e096c51e819112ce301431f85f5107e210e20584b3149120fe0a98425073e130426285850816110452483ef0e8920ee1988447115622a41fc46cf81ae1b3c05c85189073035c519482b8b06090428483ab081a0e2c33285f10ad520a651f824101420eb43d38a3b087b10f40ed8a40887b293c284843d14711f5e0aa8a348f6b1f5c17887b48e131c441788708904f039c07680ef1511208e4118213041e295a411ca5304222b4240dc3f507e22922321c09b0c861c9a40ac32b1141204620684cb075210fa407c03d07011c9e1f887269017092c698480985d6055c17247df81961f7a3e3c0bd02251e7e3cf82f10f8d1e963d282f10f95201601b804890070eb41d08a249003004400c837e8fff11f426b47fd88fa118a3fdc21304222a923fcc3af12b91e064ac87808f731ee43fc89cb041e273a3fcc211042628123fac1e30a591fa62d7899a8fcf083c51f461d947213c452245158c3a145449c47b9939a280c10a8a0a855f15743dc429b8032005c15440c38536030c15747e58442234a3f1c0a911991f7e06486a08fbb1b34063875a8fb706343ecc23d03a11b4e1f9893c8d4f1b4c06586a68f9311e441647c1858e2a5a3dec2cd0f190cfe19f849d07d91976008865c8f77157c27f465988521962274c15909d11d3e2e085e707fe157c64b45cf813216143a744f38032004444744dd8066173a0e1c55f03850d16214877a800b085400580050c7232a42ee85fd036613741a284f28e6b143439a47a7883626d2047c08f00851e5e12d820a8f1711fc5ec4781948e2a6c08f8a928efb00a410a89790bf91dee13085768ef323e4101477788420b523bac0e3151d045624681148ee7084411d826a8ecf34fc135476585922ed23aec00f0eb91d7e0ae80da8ebb005c1be43378032005c15483368eb3037452047518476083c5fb474f847609c23a6c0a9030d1d0e06d80d900fe003c024473b883e0ce41ce47378a16250c31f85f90a851cd664483890e67002c60247318dca1f540b386be8dcb05b40b286e48cf70ea433d472d8666111a393c40b08750ad601e81cc838f0b2c0e384cd05691c9621083e48ceb12bc07f8c330ce91c8605481808e3f02842078bf68e2f00f424d47138a2e142c5b84701847a266236fc2e70b4e24c42b08bd48cc7028433146c587e2260a1d1c40d0745104e209832f070d1a7632d83528d3306a40f84693852e0b6233fc36b12a519de06f80dd1401199e0af86768bfb024c2fe42d7847a0b5a0e1c1c30a5d196612a88da8c9f2ae450980df15ad18d604280870aed09ee13d856f0b2118662ab89168baf21dc27f45cf814601b22e5c17b0f59000604980008b2b079c0f280f50b29167e29085bc8b3b05ec09a4599810223a22cbc14d0231161e00d81090f1515564a689f9129e276a2a9ccaf085515460c280208a9f2d2c48f8b1489eb24145a68a73042a2c5a274c15f05cd0a4e085829289c3093c10344db807a13f226cc02b0ccd13560cb820889370ccc00d449989322a744f080e31519126623b89ed01d22b2a23bc0dd01be27fa239c259041511ae45a802088bb01fc27a444984c215ea0c2c18507d110f601188be87ef0f7c15b40bb817616f21f1c3ab077e283a1efc2a10546006a159c2470ba90ac612f81d6843b08743e442ab8ffa10c4413429388a61292126c2fb0cfd087623a87c4824b01a4234845d024907de41a84730fe10496034846900ba07dc2ac812509ae13442d38173043a0dd409584050e020f7c5df41f78e5e01a423481f7049a0aac23483eb052509360fb824d00d10a4e23d8a830e9d09a623a871c849b11d4488883283ef01a4126829308d207dc1f5843d0f0d07de234805d09a212ac1f182b30986213404481f704d20ac2159c5e3021a0dd42dd85a706e615442f3429380d211a4149896d0aa50a4e159806907ee0a4c02e862f11ae16bc255846b01e61c94465873287ef01741fb85af0c5e0a4e149871c856701a4234896f049a01a441b8449056611cc3a7444980ba18bc2c388d70b5e05cc255846b07ee03cc09584c30842100c1a1859711961dd2126c06908d20932149c4730e25093602e84d7053e01740b9837505720434126808909861342126c3070f22270a034cb97049a01740348293089205ec26b805d08fa11fc3f8872d035e))) (q (q (ReplayFast.packedGroup 6 0x90c51e8249148601ec05882d105c228d449c86251902221443e41cf827e226a0aec50b0496074431f85fb0d61056e00a80991072141c0ad81d31475056e0ad824b0822087c6af415b829204ec0a38a4d146e290c21288e481f308f430e8a37013a109c09d83c501aa141c1cb887f0ce60ca41988a49149a291447a88c70cae260c52740d5847a02740c681d10c7230242f480d5149a103c49a40d5884e12cc4d283951492291419486c5149d026606a89c501320e7c07c8679148d035604c80f9148e021c1de83b50c75026604c8a3b01aa103c526815f1486057445f40d5843e073c06a8a37065a271420e8a4302b621cc5194679810e01fc33c4873843e03e45238099147604dc03f80e50eb2292c1e288cd03d61d0e51c8955147d107619689c501f2291c043807f11d228cc20e83c50cf30e54324c0130091107620e8a4a87170394525432d843e073c04c8a3b026e34c412488d11485035610f81cf013228ec09b80d502a2271452182491a61087e04d809f1191073e28380f9148e073c4e2861d146e0e2c1e183c5149e291452584cb01f2291c39d8099147604dc0428a4910360cb421c866f0cd6196c30586c5048608f451c8a3d147e065c10f8204871703e452380870735073e28380f9148e04dc04381cf0c920e5c198838a839f02640e78a3a8c93230c07c8a47026e0f041c5ca45004a35d207cc099147621cc519815b148609240a78a37013e0e2c4e283ad081a000c28b8a5110e628cc0a78a37013e04dc04c8a3b02b6290c124815d149a0e2c4e283ad113615f407c438b90e628cc1c587428af30e8433c438b881a21cc5198137013228ec0a78a37013e056c5218249190e32040ae8a4d010e02141cf889b0afa0e2c47b85070af2294220ec649083a2942439c8d7146e027c206813711d621cc6438c81110a0e2a439c099147608f451f88d7146e038c43948eb813221ec51d48e9813223761608a3a91af026451d8151107d21ce43989c491a305440ad8a331177038c51b4099826e22ec51b861d02a605444e28a4d148629040ef81db149e28fc51c8099047e008c36ac3bf0da922ee45d813701c628cc520815b02ba077c5218a4d149e28fc46883bf081e2602468c0e3146605742648a4c9197027404c88c9946e18744e24271848209c236ac40f1ae9192646189c5026e021c042861d146e29040f181eb03d228ec51f8a390492063404e888d180a1924283861f0afa15d220ec14f146e290407789c502ba293409b841d149e078c0f581e9147628fc51c850b0da9230e52588c101de053c51b48bb876e2712434ca3f0e6f077c52042718b0209c231dca4b0e06291205bc08b115e09741298a3d147628fc0c8863b013202dc4a446b1849610242b54623813635d207dc0ad01f507860f08851147d187606a83b783c6290206aca4f015228ec1db86b11496125406a8a47078a230c5e188cd147a004c00e8a390c3a064439b40d58d62292c3118a4d092a29141db8a3b149e02a428683a5065610641c48665190230243378967147a096c06a8a3301f6108c5248873147e02843f3c5850e4d035651d8a4f0a1a1ac45258495148a0e941958623149a10641c486651812259c51e83b70582290452181e903d6054451c80d5147d1ac635883b71476293c0548869148e109c4618a3d0fce022c07d8151146620fe1608a428fcf0edc51d8a4f04aa28fc0508585107e06441218a4514721874018820f109225940d947379176141c4b386390bba29040d981eb0fcd0ede1db86b1892a292c01b8a4f015201241e18869148d0ede5278a3b14a2291446486b114960edc41f87368d6329444648a45149e28ec35883b30e6d1ac652780a9119a0f143588a469193293c2c088748e6f28e430e873687730e7c1dc839706622912461c427015224ac12d8a4301f622fe1608a3281ab096c05480d5011518ee286850b148e18ec528488984a228fc12f8a5104720284208858305f217ec2b545438b0623aa136c523148e293c046808300fe020413689c50152237c51b8a3f081a161411d820f11122fd2136c523148e293c0468023075e010c3028543189e28fc11d820f0b0a09b22a1c543081a1044523852314a1150e01185070a8622fc52340bb81ae02e405d4543815a28dc0418023149e0efc43b8507035217fc3028607186a17bc2fa88c31476148c5288a4f077e15fc2a1897f0c3a1c0c52548c3831e090c0e848a198522e745c88a470a0e0e2c1d78a4e9137103c62e48939482076c51c488d827a08fc30543cf848a321a03ac07500f21034205840f0822291c5248a4d14a21cec32c83cf147d222e03a8079015a1034205840f082228fc5238a49149a29441e7873a8c4702a424a8153099e29143a6888b148e0cac20683a1149e1ac4214808b0472096c12f8a3d0c4628ea445c3c50ce626742454889826e04ec09c8a33113628d2442c3ab149d03560c6823d081a02842148423149a292406a8a37027e21ec4a440d5881a21344428c81190e05240a28a3301aa28d2442c32f10fb0e2443dc50d149d1f5e0a481450fae28ca43cc0a9138a213401188778136010a358c86914961254522832b14a220ac2bf8a3f03ce1ac2434c0a9109a103443b832f149221e4434842310f6143451d825f011604dc0a98151149a290c263898110e921ee426840d0715) (ReplayFast.packedGroup 6 0x148c212841f14a2293452481d301ae07640e8424b8a0e102407c89c5077e056c2c288cb013220ac5288429084629345248d730cca3204627866f10d618842628a37030e0c2c2e78273147a08344c2421f847621220ecc1491465064601283b50c85056e0ad8a3e82bb0eb443b415b949e167c0ad80990a1614345288a4704aa18da0adc28d14a202640ad8a3b02ba022c12982b11485056e0c8828d14a20264689815b148e076451c821f0495056e20480d3084a0e4c1c88a4d05a600740ad801a85a703e44e283bf0afe087c43b86050c0e17bc2fa8545087e174426284c70916292a0c8c1910b3d092e07c89c5075e008c20486b883230a3452880f9138a0264125815d12ea28f410f8967186a17fc0c88a4708360b4a0c8c0f9138a0ee407c89c5008600941368a4511820cc41e0839682bb092c07c89c50812087c1698a47084a107c5268a490afe0efc41d815d028a052c0c88a35148628f417088cf031a28e2169c3af00050a3607c89c501320954045821f0812109c2118429148e29245268d730cca320460486f3004628e40ec8a3b11e6259c5218a3d119e0b8416e425980360cc419c8a4514920ecc39340f990ea0edc0698099107208f44658a4f0c3a28dc09d80f9148e10341d5873481f3187451b813b047a293c2c288cb0c4a292c1e2884319ca313c30f8a43148221140f48a5101f228e2128c33b08c906765288423149210a45268885065e087c204819d147a08ec3eb8c2483c3109c20f8a511492075c0ce854b147907461df82410812150c6ba88c7003a0cc400d410b8e6e109451f839d0662291401283391492042c52583bd0c861614527410b934a17ec522873b004a29245278737147e161432140d581a6026406a410391961b3a06ac0d71181034e0698a47081a087c06a8a3b01a6291c1368a3303a2042c51b813b0205042e0698a4701aa28ec426810b14a209445268659147e18744e2887b0e01042e0698a4701aa28ec28b821f04da28cc0e88259027628dc30e838881ab09b451980d5146e038c3ac81e31389035630e89c503c209b4044808104a2293406a8a350132230416984cf021612ea0f0c0d5146a02fc05e8015115622a414681e1138a034c21e8a46851b0cb452841e181a60784523425184a228ec1368a330292034c5238737147e290446581e303b60a344e28a39004618ea146c1e3149e0ebc4e24251843e09b4519814901a6291c0e8810390f6096206ac0d3148e09b451981d10282035451d8251147e107446585070206293420c825985f23414146410381a6291c206838d1486094451f82590132232c1c3808b04da28cc0a081d10162307c619830905a2040c246845c84a30944528826d1466026412a821f070e022c46f8515815a22ec4e2438784a229441368a330282034c52381d10812108c17c8a491a0a0e1a20ec25114a209b4519814101a6291c0e88a3f1196145417c8d05083a108c5248387865e22141c3441d8132094452882590839145612c825114a20264204841d893e022a1c6c0d5058328ec158c26d117d09661288a5101aa28ec1368a3304c220fa128c21f01a6291c20d80d51476145c1368a330282074467282f9181234144a0800b0719035600a80d504b2232c51f825103ad096606a825904da28cc0a080d3148e07441588a511482078c52789c50a12310a158c0d5002a0ac212cc0d3148e005420d82b114a1035652780d3148e103410f850704da28cc0a080d3148e074452081e318862712069c26d1466074445588a90a2a141c06a80d31476148c5288a4f04b228d40a0821f19ca17c439b8a3f0b0215aa12cc0bd017e090a069c26d1466034c1368a330582290c0e885150a0e035412c80991482107451f831705fe087c6a58a3d113230140c682dd1471107631f89c501aa145428381d1002e232c20e8427072a0e7c698441d919603541368a330582290c20e8a5084b3094c12c8a3f147a232c6a5463f876e145406a826d1466187451b813b043e141c52081eb03d21d0a1dbc3b714750e2e2078a4c81ab18fc4e2861d146e1454283826d14660e2c0728759149607ac0f181e9082228fc51d8a3901aa294231fc40904da28cc00a809901c6104451b8a51117228ec1608a4304c2222c0454515802e14541ce463b83a235d228ac26d1466005c00a80890812109421381d7149a294451d8149043e0e64519839f071614544e246258c3a039451b40b7816e29421c5c61d078a0e2c51b45fb877e293a2cfc7371475146e04481d68a2b202c527441d908a293a05bc0b7149d0e2642687a713890a36399838c84db026406d420b85ce082a121c51d0a4a16f20e8c1d10486294412088688487074411c801503ae090c2138a47084629241978429149a074403d80b1002e003c45588a90a0e293c1d583890cc230cc13682d10eaa24e419480bf146909b611c80150132082c51e82450612290a121c1d10472005404c808b0486082c51e823b147e0a341368892851b0a342ba42438472074400b800f002a22ac454875504860cb60eb83298a36167a121c01705a2074411c80b1002a026422980bf07da28d452481d70a0e148c5238515098629320e8c239002a026451d824b047a090c5288a3f147a074410282770aed074651d8249148608e404c8309049629442118a49084e291c1978429149a)) (q (ReplayFast.packedGroup 6 0x1bea358c36b08fa041e358810708c11afe0d486b08d7309fc65046b390420f22358c5010b6e1182281c2470a0610a43df46af88be16f2223c447009901a62f180688d4f1ffc23e856b0a2e1b2c3ff859103f615ea34fc475105d0f5623a8830819f033c2ac869f07a905f63ff817d134511b603f846c8d1315b4293417d82fa0c6c33e859086db0db423343bd83fe08c2061c55901860ef2342c03d120d19e63d084d688f311e442b466588f2214a331c35b12250a1e0be82868c9f0ae4231459f8eba167a321c55b0d5d19061c6805c8183030452f801a84eb09d460943f18fee118c227859684af095c1f883f513a518fe11d8b2e8b2f165c099463b83e207b4055804885370a6c10f4639927604d231bc2890f5501be053806e80d3258c0344631868a04920dfc2c7037d18965c58b8709262bb2310c92508c9165e2cb8134822f0b8408b425784ae274230fc78b08fe25b2302c0b50c09187624683e48c0b123407f410b80ce042a2ffc4650b760ada2fdc44b173517c62de82e30ef1107e4c9841f145117be1b380f68bbb02fc49942f785ee234a2ecc3310786020c1ca45cf8142027c57e459f972a1192229c5e10b7a114c228801a8497247412583f514b510fe2088583087d15e6056831b052115ae26b815309a101ee03d80208ad315fc2c18a0c8a9b108c1f3454381420ecc3f342df82ae0b7c3e344bb89761aca2a0c7fb00050f562c98405014e100215cc5bb089a113c1ea82b88a5f001c231442182b210845f28017116914862d785b90a51100620285490801145e041808702fd145623e846689df17f46298c948367153431881b2899b03944ea41c18fbe1f720dbc1b70381076619581d889770bc435f419f833e0aa412144878d4e0324063876288ef0bc43a34297852e2452237caa10cee2b32124c5850afe2c02122c249048a2cba224c0b918ad0bfe04380890eaa0bfa21ec09f1021107e1d58802883b024c3b943eb8822198a092c4ef024901a62778068828711f41f540018286000220cc40d0af10ef62ac8400811f007c0474201854a08021dcc4110e350ede049889e85e7038423b41f785e607da128c33104a101ae052806a86fb00ec19983fb06f90e9612d8790872f024c44e805087270e9440a438d8ab61a321c5c34500b90e261448177064d0e1e2e6852f03b6252a068c15301a10dbe2e684e50a5e150437d43458ac224c219ec5c112a10cbe23f889082d306ec0b441b185822e4417240c386f20dfc01d8404800b063410a80290c72001465485dd0b420af406181b0865b11d441b42f388f611d43f042398472208c52a42dd815a061a169c29b0679038e5798ad301c62822160c25d03ad0ac6206843a855f09f4191428d8a420ca40cf82a8850f0a2419342858262057c130842904e7130c086830884db0434261426b8852112212cc5890bcd095e1f98a208497247456d42398096208c567821515a9087e19e839483f7020434241e1802a006448c82af06fd07660c785d90d01074601c8132832b133415b418b867a0e620b4c2870a01056e2ad8284828f13941b7410b8ac208da081c1030192032c35241038da2031c3b040d581aa11d43e440f988422362012c02514fa29b41078a7681cf1bc4063878481ab2154237883481a7053439040b788ca121a04cc64f01322a2c07689e68133039c07089da80f70d145ff407984c2238203ac3fb02d100960128b5104262c82012c21504222c6a00ec09f0d11000e1368a3301f2271445d801d000602b451f823b147a0904528823d147601ec07c89c5004a22842ff4025800602b451f8025148e007411e8a3b10f2224a012c01d047628f41208a51047a2e7451d401d803a01d407c8025015e000a012c26d1466000c07c8514803b00741368a33000603e44e280e3148228dc18c8470803b09b4519800301f2271400e8a3f015a22ea00ec26d1466290c46e826d1466290c0a380f9138a000c046860b0bfe01e45228025003a008c51c81950006020407c89c501a6075c283801b09360cc45248a471a22293a012c26d1466290c0a38003011a182c2ff802480f303e40ce89c4804b03e44e28003011a17ec02140038006291c0128079084a1f5c526407981f22714012826d1466051c521807901320524526867d016d009603c815b021628ec11e80f9138a232c06a8a45004a0ed46ba40d580f2000c523815b021628ec11e88cb0662321c0018a4701aa0e5406a80790006291c0ad810b1476232c2138a510b060e6428381030316290a06ac0f9138a180c0ce8a450006291c1e080d4833b00941da88768207042c160407981f2271413688c10716000c52389a5148a03e44e280790006291c0ad810b1476102c1da8a4902061cea001c15b021628ec11e80f9138a232c1d6840d10f6000a085c15b04ca03e44e2819d04be29440858829148d042e085819d03aa21fc0e8410b833a097c528815b0b06104412b8a3d04ba290c11c88cb01f227140698099073e076451c819510a2291c52781e1149a042c28380d71466051c44441e181f22714069814b0daa182c00e866b04b10766011820f031e010c2ff86050c82313c0fd821f04d60bcc2b4860a83a3067412b8a3d04be29442a58a48833b056c04c8a4f011607440f08a47105606740eb41d181f22714527815b1196034c04c824b148e) (ReplayFast.packedGroup 6 0x67e0ca819e818308d4060428d832a0a320cdc195033509f666585f0839f027c0e7424d84fa093418f44538b82175a21fc27f0bd510a60558236800b0634002894083a30744499441f886e10cc361415d81ba27a2011c02302b9101e2a08aa287bf1b2c4e4416582da059434b43d3885213421dec1e50b210b2e0428205101106560ca82cb055d091e675824684af043c441424b8342095c06f824a8473074c0f741c78472037c3dc41bf838e06fc4f143bb92122d5a194c7b303f21ce2187c08914c505ae323816a832b0654157429184aa0a42163c0130032114c1f442c189d2130215dca1d075a2e0a15bc10f110d0abe0878866853f02243674289827204ec1d38bf907a509a62498a2a838f11bc0748774837317842a841a19036231c55e417d802e0dfa04cc2c703720c3c0be82c704d202620bec17d09120684245417d858e05f20dfc67713dd05f60be81b9877a0a2405483268357317c18f417d8576071c0d587c1051605f42a981f305161f040dc85c505820abc14f82c1065216420d5c1bf038e0eec01e82b70b6a0f7c0d5890306c6158a1ddc5ff038d07de0fb850b0a1a2dca0fbcb370a122d020e3c78f038e07dc0f482c98fc61eb20fbc2c703ee071c14581f30b220b241dd87f28593148c46a41f7838e1224164891b0531071e0e385d103ee122406782c716ed0fde040808503010986130863487e31b4420f43e383b61bea1ecc56914610ef646682ba86bf0f8c1de41ab86be06aa1eac18d000a1f621deca17075a2dc2187c2c90329071e0e384690eca07da0e3c1c70fe20c3c0e387cf077a14fc42e43bd906a24bc42e430f838e122416388410de2032455c41c785920c3c1de891b0ae226445bd82c91236071c3f585330fd90ef618782c9133a071c2b883bd07aa14fc29d885887ab2dec354856710b10ef62b8882f0a7e238c5bd430f8fde20cc4ce81c710c20c3c42d43918112207a1b6cb73168214345bd41c587c607121b2caf518c62bda0dbc019050606dc2ad83bc835706ac15b436182ce1c321adc16505ad0d665df804c86ab08fc38f435183f61c1a18ec0db0ebe053c26943098ce6134a16bc6bd02da1b8a135c26b02ca29a43e841ab8b7606aa167c5e30c810a06050843e84c7027c1404157813e098a08bc157022d094e12985788573139c1b04235889a0f62080c5e5046e040411a42b3828a19d2151c18d05ad078600881e0813b0274446401d827e0072150c0a50e9d0a06206867a84c704fc131426b8d7605b437041c596d60e845b841a18f9e0b1c0e28281034109a606c82a3056d091e3cb852a838b0ae41ec81c4843b018c01f41c989c207b20d5ca5f07bd06963fa83ca82fb0b1c2dd844f089a0692087c0cf121d041e2f285dd0b79033e067853d10be043c083847a821f043c1ac410786d61dfc083410f88f605f408781ab019e172435885d508d2070c2e8826917ae08742038970835711ec35880cf0a720f545cb417d88f605f445141a1858e05ec6508321038a09fc14480170026158c0368903182a04c20bec5b905420a8c1ae8350819f033c432410f88f605f40d0810f0d62172452c875a8343043c123826b021f043c0d0853d0a7206ac0be847b019e174435885150dce0d0c1b2890b0f9a2064221844b10da205c2cd8b9e821f06ac0be847b08fa0db42e885150f9a21c40878b9503520f0c0e981f103de0b3c18e84d68343033c0d041ab972e243423a86cc828f07240a3417d82fa1724359417d86b211ec0be836b035505f60be853d121a1b620bec17d172d09ae067876c848f14f43b5400d801a17cc1aa41ab972e0a5423486bf0559068648686da82fb033c332410f8b5a06b45ca40cf8c86033a06ac10f01aa129c2dd84e881ab043c25440cf8356033c2ab817d08f6033c06a867f06d625aa067c0cf035611ec15983f70342050c4d1847d048e0db42b584ab0c9e01b41f88467021a1ff413584430a6a20745d2886e84d711e439f41a1819e0acc0d5847b00ba0c2423481a107ee0e42123c17b13420a2c191826b0b21033e0d58247019e155c0bec5030b15033e123847b0566268c23e856b06da06ac06783f70a2a0d6c353828b02fa164421489a7111e14bc25a84c288f322045418782856706ac15983d50a6a1a7a123c1ab048e11e42ea43f7893e174a06ac5d101aa0c260d582b285330a2c0fa81f30ae6097418f41ab88f606ac18483f708fa0a62233c3750b76198c3aa43f788f22e5a1c8c467192e0fc2178c7c305e21e620e2c2bb038a0fda184c1ab06b211ec5cb8469053309ec33c856d07220a62157c28b152e0c9c0a8827b061105de040807f010605dc18482ae86b3174406a8b96865b0d6416dc38f0795072e276852c835706ac23d8b97065a11f425641ab839606ac34482db053e1cc418882ef05ca1d040dc89be8d13072c16d873106220bc45d387b085b7072c5d387d4839706ac0e587c102a209ec16d830883571dc434481ab035221c2344c6890ee11ace40985d48d13243436c890d15061a52256c7f70ffe268c2b587fd057e2f8c2d685b70d1106861b284ad03421aca23dc47b0fe51a362b0868c8da31fe41d583b3143d12d6225898b095212d44de447b88f62e5a31ac63506111abe276852889f3170427c86ae8d9f020c148436186c203da01cc03902691b16272894b0662)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c3028ae4814b02ac598809d01da2bcc5998325061a1ada04ec0ed013a03ec0518130813b03ec08d8051166a00740768af301ca0ea404680ab01462cc4537802b07ea1364058860f0c22184c2f68c4f0bea0fac5a084b916660c3411f816f04de10bc4784051803a03b457980e5011a03fc50480ab01462cc453780bb1676269459b840d00960294556812d004e02c40288609013a182c5998241050a2d02052c0ed15e603fc50480a314de02ec59d804b078e02ac00e83a9023e11240528ad2823f2cc45798b33064a1ad2072c13d02762ccc2248ad2817703b4579801d0b7216bc03f895f12c2039405d8ad281ff010407dc0ed003a16e42d7807f12be258405d80e281db007402bc5b90b5e01fc4af89610152015c50440b582422ab202bc0bb00ae2b4a058c01d0b7216bc2dd808112be0834108827d165d029604880a900862bca048ca0900af037c556404381ba2ab200ec01d1412010c59d80ed1559007605180a914de2bcc00e804b82462ab200ec0a314de007459a83f500862cec0548af3099602ac59883a9011a136430985f505f2110200ec01d0bb22cda00ec0a314de02a457980ab1662010c59d801d011a012c59a805707de0fcc59c83330eee101c2468ae5023e04e404880ff016202d46858ad281231034265862b0c4e025c2fa84910c5a10f4133816e80af02a457980431676098c3368ca9014629bc054809115e5012e0548af3014629bc1fa82630cde32041d14043811a012c59b80a514de010c05580a916622bcc07d8b3507ea2cfc2c28057056103ee02180a915e602ac59880a514de012c59b801d011a020c07d83ef07e62ce4199840715ca04e455683e505022d0207dc043014a29bc0258b37003a02a4579840d0752023423684c500ae10e2021c0a514de012c59b840d003a020c0408a09099a2bcc46d8b3100860fbc00e80a514de0fcc59c83f50e5a2cd2077cc290831012e025808f81f629ba025c083003a2cfc4d28b35075202341fa804b166202b40478117168203bc39d8b390e4e15f45d6411788220f8a077cb3507ea00741d4808d12be258428c833f1672102c21c84c508d9023e57980578cda32a4048404b803a269459a83f5009625844af8083167e0ea4132858500ae0f1450480af0086133c5dc819108222ce45a0873b093a146202bc673043e1fbc28f859080870ea40468b3f011e1614459401d803a2cf42648af3015202b40f9401d967a007459b80fb14de010c57980a900ae03bc59c40578152282400f840f075224f404183ef07ea049c59a40438752010c0e784c3141202ac17c8b308087052420783a9098628240558b31047e08ec5998b2f008619bc3368c811952015c2098b3880af023404082810bfa2c4c0cb87910f2e0834170811700ad0a061f783f50a9a0ccc59a414996820f7420783a9011a0904140866b0c1618cc0a484e085f3161459f40fb814e028c0f940239412008c589401d967a103c00e80fb16720ce41e18a6f0146029c5048b310482010c5a0866f0a9a180c1fd82f887872cf420783c30c2617d402183dd966202b405584d087872cf400e80fb16720ce41e18a09015602a45988af304822d042a683ef01210f0e20783c3166202b426a43c38752010c33783b18c06023a08bc11f15c903ee20780fb0cde19b430189a91952045c59880a7015a29bc57983f30121045e1d4823f04762ccc59780a514de045c59a808f0bb2282208bc3dd09b21234249811b022e2b92052c0a3014a134217cc19d166903ee1d4808d08720fcc53780a707622cc200ecb3d081e0ea400e8a6f0146029c0528b310762103c046866b0c66038c0aa8ae480870ea41d8401d967a103c1d4808d003a2b4c0a4860b05f219ac2fb843907de0fcc59c8825091a12ba00ecb3d081e0ea404680830102007457980a901f62824598801f0086181c2fa83b190d62cfa077ca09003e103c1d486d2803b2cf4207801d07520234041866b08720fd41f98b3516721c0c2598b3b078603bc50443a981060e7c2738b3b07620ea459a8d3d166d139e04184e7167e0ecc3818b3489cf2cdc1d58b3e89c32b940aa8ad2874b0e9459744d589862bca048c0911559134657984cd9412130e0748aac890f26740ad87bd0ae210fa22fc5290a5a109c51643d78b9a1222144c28907ad106e0878486880f128439243e58242009c059841b0482124460f8627195203fc029848d07de0f921bfc45f06fd071e0e380038006101a260c1950ed512e6333828487c715fc21d435b891a12e216bc4e50b9a0f8a0d8cbc3002206c4181425f8b5a2f642d6878b0c8e11342dd85b70b66170c24086fb043e149c12f85ad0f16191c0c1844f089604cc2cb87af059e22920b3c2d702ce0d6c3e944b580ba081a256ca11142a124c4f941cd832e06540e644ab8602008214dc29b07290c162e0830485630e84158449981422fd4329820d07de13720e8c22d03a10bce24c882709560bcc07589e48957209c26689d88917122c10f44a9877e0eac50d4071826a01c4099417d801e05f224dc39b0732020c32441c989aa0722245c42509a509261248b110b062bfa20fc6c1083e1b8a038c14d05b901be469806f00e207d2109c213169d11ee24d84048007000c2a08215155d11e64e4837907e106de0db801a88df07fc2794467832a1dc20b4c01102d1) (ReplayFast.packedGroup 6 0x17842ac8903009a12842f385a705d5010e2ac804b0086178425085e70b8a0132021c55900960f844628043096e0f7a021c04300961564462879b07c2068c160404b8ab222c42ac84050b4a0dcc021855919b61002021c5590086012c06a828300a208dc118805f134e163a028c04b0ab217842f3804300a2088c20240518506169c2ac823305ca017c33e858c8097010c2ac85e109420f8402885e70b4e0a0c27482e705d622bc02f804a80a3010c1f082a709d209dc4e4404380861e242518451124201940db404b8ab208cc11b82f503fe1c5a021c195009900d612a82590aed00ce0af8272806312a415d402f89ca13f43818386805b17341bd892880030004389836c80570ed43f94027877e1fca011c2e108e5007e24683ec803b08541208581072d00361ff837880170bdc2014001801a00040138af312be2584015800b005a2824017801d001a009c579802b001605fc00f807300ee0c2c4b0895f000200b40188b37041a179c116822b16621d9c011400b801a0004005893b0d5a177c0a1819508362ab2005c02700162bca00fc02b001a00040138af312be25840ba802d1412007c017c6a3155a003c06f80d715a5007e4b0895f000200340168a0901360c2c0188b37081a08b42f38b13044a08ac00f402d8d5a2e84469402b801a00040138af3003a06040c1813702a605441858b3d166600ac4698687041a0d54598402b804e2bcc00e800d0302002e0a7800a801b009c5798aad001a010a00fcb310ea22cba006c001004e2bcc556812b15ca02cc08d8031166e103400e895f12c224ec019839f00562b4c0708b3b003e2cd459f800d098a133c59e85e708320acc64084930cde2ce443583fd112e2cc2006c031166e0074000802715e62ab4016802b15a6038459d801f166a0cac019812b15ca050449d839f081a02cc006802f167e046c0c38151166610643308c330bd2168445b868113060d4c26f829d032500b6000893b073e00cc0138af3155a04ac57280b3023600c459b895f12c200d42f3831b03ce09fc13c889716662c4c36f83ff005a081c59a81d9165d00d659f8af306162cdc2068b310142161401a8b4103ee09c432885f9019e151201ac12b03da2cc40508aad15ca02cc08d895f12c20c7c0e8866707de2cf40a2804a806300040138af3006224ec1e28b3b155a038401a40439412037c01ac2c515a500c6015800b81222b4a000c02b15a600040058b3a8003000459a802b15a6007400f80908057009c1628af280170384556400180020ecc59f400194de0004005826514120fd40158095004e2bcc02a819d127a18043038603098a32a42fa84d9138e10ec08d820d0afa349c129813716660f3c34c8216801700045048b3114de0ec41fa860d0cde271c2fe83eb041a084458983a51681000653783f50056000401a8b13155a2cfc278805100622cc42fe877d0c1a002c34e403187ea00ac0138af300aa00c40218b370cb60f141ab84571675014659f84f107ea00ac0138af3003a0c0c02a80430c2a196c4c1805106ad010e1fa8095004e2bcc306866f09b210e408d8121098a034c572403187ea00ac195803106a5000600e804914de0fd40158095167e00040f38b1309e2010c5a0857f022e19bc640865b0c2e0e4c1ab8547166e11d41e28b3a8087009c5798b3f003a0124000805514de079c589804315ca13c402083f50056196459e805307ea0254306866f09b210e409084c701e10156208840f1682196459e4043804e2bcc00e814d0086102420882750d9618dc1488b4080872cfc27883f50056025402184d90c1a014e30a865b13060d5c55680518016032c0da4043804e2bcc0a6801d0236060426284390cde2ab432d80c906ad000659f819514de0fd40158343012a009c579801d166207b42c2800115ca0534021843b0cda32a426c8055023608341088181165e14540e6838302062ab2021c40d0816103c59b8b39108e2cf2000c58507ea02540138af3003a010c2a183eb088210ec59c8b41098a10242078079167a2ccc07c83f704b6046c0008b2e808719b465480b509b1009e0138042806303bc32b400d967e00741f7806d041a00c40f388e7001a2c4c597834d069e063c0d94031967e2cc40f685850932088c31f400d83ce239c5898b2f006213c40c7800c80972cfc59881ed0b0a126421d823f047619b45998b2f1866065c111864d179d009e0aa84c314122ab40758b3b0ebe007406c800f00920f1459b840d013e2cfc1cf8017002a007c59a8ae5155a02cc08e8139167a132404e8a6f004e3124599402785de26043458b31165e093c11087e50b0e080a00fc3c7006e18ec0f38302803b03b400e8a6f0146134200ecaad00a22cf40768af30992103c1d4808d004e048c04e8b35003a0c4c029401d803a020c1f783f305aa2ce200ec051003a16ec24684a5011e007402b811b017a01fc08982e305be2ccc1228051167a052c00f8a090152012a00fc051167a103c1d4801f0c45015e00e809700ae2bca04bc01d012e2ccc224804380862b4a04ec3f50626136204bc051167a058c00e807f012e055c1868b310156038c05c80d6812f014459e813f0992103c31681890961014602880fa8097012c579405181da2bcc0518a6f0096014459a80a314de027400e80ed15e6039426c8609012e029422482df08ba)) (q (ReplayFast.packedGroup 6 0x53c036808317ce0564136406982b2144a003c10702f6134c0518107065e013412b817b09ae11a4034812f0b3a056c00384650516334c0bb80b3192d028e0ce80a3020e16740bd893b025e05542aa40a381460cbc0ca80ce8147028c26940dd945e09a44fb40a38ebe028a05bc0b7031603ec50040b793fa009c58640a3833a067c23285ad0b6616ec0b780b701ba028c015818f13f9037607480dd13d2063c4f540b7833a067c23285b30b7616b40b785b7065e06540f4893b0b3a02dc28081a304ae03740b28add031e2b7a0d1c50104ae0594584818f1619067e0ce819f12761674083419f833a19c402bc1bf004e03ec02b419d88fa2f5c08340cf82f6033a083c32f032a033a047cab10b062b02029c08f0e1e13942e6837106c60ddc1b581c3124a041c09681c30b9a1b143aa89c103a6006c05e899d12360b5c0f181df00a60e5437a82ff033a009c3dc419d830602c4384824911f61a6a029c183033a014c34a41078bca0dba047c1c30e1e0dc4083899d033e13942e6808f0259067e3a280ec811f041c1b183770eaa16d44ce85cd06c60dac1ca86c50c8e251404741078b9a0dc41b1837706d606b400d8107017a138a083c4e50b9a041c1b740538f72014c0374111822204f20b3c26b02ca059a0cec6ef00a61e020cdc1bb0471065e2998862832712241eb8bde832301ac02d418f87421fca0c5c3ad0fe506161d987f282e310dc3f941658a7e1fca0aec48d08a904662468118824b129c42741118222213a086c10d109d0076014801c808f0654023412388f21fca083c00f020d039e1a0816480df039c0378a75041e29ea037c06f0425043e5af8ae709262d82085c3490fe5010e021892081eb119424240eb80060572073cb1914d6084458f40cf821e048a039c10f00e502de08780e68143043c3ce4095821e1e1a03cc10f024a171c42e40758526213a035c44b109d01862b1813880b7128c42740218fe617940bd80490c720252004c0090bca09fc1188cf3046e0184085818900b603ac243806b03da17842d98319004201d405b80ce80d709fc2f18323087e056c130405b8012179413f823119e608dc030810b041a0c2c21580f507b608f402d828906461bb40b88c4680b71784185831900d600841d383e9092e028461d818a801300240f381dd03d20c9c18f8389087e0b0c03c400981ea0c2c02d8385004209fc2f0820d085608fc050818507d2125c2048423097e31442c18008830b17842f18067131a249a02dc5e10bca08341858319026a0c5c0ed828900b6019c111842b196a311c376867d091e063c2be818518a21054216418f86161dec0c5c40917ed062635c8187859a0aba055c0150b3d025626980ab073e342c00b8094815706fc05583bf076627ea0aec1a10e31026e34281ef013605720c0c9f50926288201ec379007a05f42b0847a81f30fc43f940ef89061fcc00980958cd20fc2028c55f09ca0254494805101de197c1c3409f81f2027a0bac0f905a500d607c803482df03e4245416981f20a6a0b2c0f9058d057e07c818a820f03e4083415d81f2066a034c0f900d1055e07c8962811f03e4047415381f2087a0a7c0f90d05052607c828c828b03e4121414381f2212a0a0c0f9066d04fe07c8ba0819b03e406640c581f2031209ec0f9044d04ee07c8988827303e4498413781f20fe2096c0f90b79049e07c838a82471dbc06386dc824303e42f3411f81f218a40cd404981f2179c0bd8048823b10c43f9411781f218c2089c4330fe5040e1a587f281ff03e41a240fb87561fca07cc5bf055d03be2f185cd06c61d5416b84f90a1d038e31b8322819f1d141e44047859a011a05ac1e3011902ce269867d01dd01be1088215163101261ff8134808f0a2c02387ad152e0bf4024861902b6164402e81810e42127c0f981f503a6148c15a81c507961fca024c04700920a1c3d6828b12362f7c2ef82990b5e06c2024c047050e172c54b82fd0f5a0a2c0ad89c90b2201bc024841b15760934067856d08460f4c14c8ab7092a231c485875680930a2c2c880b5051616441438a9705fa0bec18180b300920934008856d03ad02ce1458591050e2a5c17e82990ada0932023c28b0b22011c145856f0355011e14c80b305161eb42c8831f008e03ea059c0e3056e0b2449d815b01f2038c145830b070603fc06780b30a9e0ca429b81f90f2903fe5ad8a7f16aa248c20e864b19522c9408782bd0dfa031c55d40e392360a2c071868f064e0c7c07dc39100f103e64c281c881df15642c740ed8bc612aa075c93b08520122072c46f00b9038e0408083051e013a070c3990736006428d40d584a20e52069c049006e119205dc35f0fe502e61178ceb03dd02d63ff89a30ffa11f41e9844b057d02ce38a85370e7102c60b283610d2102ae1df83b302ba2772052c40b0c79028e56489fb01be2a6204fc03d0335027611d818f11790196032812b0a2d0236272808c80cb053403240438086111a04dc33506fd025e05c80d8812b13943dd4091802a05a2047c525033d02362e686c50a0101de0e287f280e71bf4065872280cb04ac1a8404380860d6202fc4831121015e4fe80dd13d501561a387f280a70ebc3f9405189b613fa026c5570b261654026403186021fcc3d28030809b155c229404b810e01fc04281530f5e25ca021c04b0086) (ReplayFast.packedGroup 6 0x17bc0a3812f033a00bc2f2802d126601b40a681a280db00040a3804d01d2066c1ae82db003500b605e89328013013407784e502ee023c2678009039a00e441e4009800203bc0bb808f035600b42f280b501a20c740e184e508d205cc0bc800900da1bec0f081d5130a0f340ac80b306860a8406c406d8002157405a80d10386004c0368933021a028c1e6808d0686261406cc1c70432116438e40a38002157405a81db09f606d425980a18496201c0ca84450332116a016c02d0572079a004c001011e05dc0d58009038608240bc80b501a20c740b185e5014206d407c81db05420252050c0010bca00240e18209032a02d4068817702ea07841e688ad012b071c0d9831101ed023e00081c3032a139402680ef02ee04bc0ce802f0bca01740b4883c808f011c3b840798a0a1da203bc08f00ee037c1ec407780f227ba039c17f02de20b200cc6e500bd000600c80db010e037406c8017073a005404281d710c615ec000404189661c0c010c0bb02490066010804d003201cc0ca877110ae21940b8816f0a0a20da010c0190042010442b817110c9010600c802108ce01cc08384850b52217c541838d0e5d00860ca877100be0064039816f08d220dc42b88fd020e05b45ee85af012a0bbc0e880a1008204bc2aa40198326065403980f1003205fc0e08020803307d4051819300e605fc0fa801900ee05fc184401983ea01cc0c9817f01f200640ec839a803301cc0bc8173099e064c0bf810701f216b42d784b307320e6c07081bb0032005c044830303e202ec08c813905ca08a410241f580e605fc49d81f5092a04d20fac07302fe064c24d893b026a05e40fb81f4832701cc078817f032507de0c7818516e107d6020807302fe07d407d8b6a814701cc078817f0326028a0facb69100a283a053c19f014d06ee259867300b502fe0438114817b02fc05e812c836b05dc4a541ad88ee04a208ec41f023a05c436340918122215a004c1bb001104c60bb81ac820706c408181b480f704c4385822f00b9001e003807a82cf001c0b3405180a20aba0f9c00705e107b6003859880e3001c03840ed800e03b20f3c36f055d023604682ae80cb001c03240b1800e02c2017c02f055d00c60038030805b00b415741e5855e001c12f41e185ae0aba0eec00705b90766003830e83a3001c3d241cf800e09aa0e6c0070a2d07260038bb2838b0e1c15741b7800e07ea0dac0070f6906ce00387088363001c3cf41ab8f160aba0d1c0070e99067e0038470833b001c32341978c5e0aba07ec0fd055d0646003821a8313001c37541878e1e0aba0c1c00706e9060628882ae82ff120c157417b97b20aba0bbc5cd055d05be24082ae82d7001c3e2415b800e0c020acc007060d0546003817e825f001c0c14129800e1d2a083cbdf055d03de003871081e311fc15740ef897a0aba074c2af0b9a077c0f281c312960f3407183c1071e186a071c007053d02d615781e90169034615781df03ca0232064c00702d502ce08682e8814f001c355409987fe0482048c171055501a6338806880bf001c3e540598c3e0aba01ccd3d09660e54009833b178600e402d4007800e141402c8836808f23f441b400983c20242003c2af008e0abc0ca80070ea6026402f8769086a1db2003c2af00b2224400380a70f52168c00481950ed61be43b682af025226744314009801204fa053c0a7013213041b382af0bb616ac07b40a78f5206543b680a7030e065435082af123603240cb8aba814f065402c875a81330abc02c8891000f001c2424059855e0b3402c4053855e01340294059855e224424080b301ba0c54053832f0132038c346833d0eba22543c68bc5092a03440a889bd0322045402c40e3890e0aba06ec91b055d026604c80dd055e011c39540dd81320abc4488481065e05c43944099855e267444880b3014e120404c832f008e03741b8802101d2229c06380e281d31db406386da81bb0abc0238891090202644ce80a7065e008406e80e3018e05c43b440e382e21b5a06ec0dd0dd22a0c35240dd818e1db2059c2af0166176a067cb2b031e2cb201cc4b3072a02ec00b8038819b16dc06640a7855e0b3405340bb8176033c01381850301033e0138185144502ee06e802b0c49029e15780a717be02ce2d68464814f0abc16682af1122120448d8389100a028e18a80ba814304341734095819603c203dc79f09761c24064800280f3062c56f4049809213da039cbb5055d01a6259819080b312b40c58b6f15d2124c5b640498596045201cc14d022900ce0868124800f00cc0ca800712160252019c05f133a0b34003802195760614559831501f62ad2003c021032a001c0e0402182f6134c02c817b025e06242ce800702b20084190832301c60b340f580a717ae109424480690796012464b402182f604bc39e8121004205540c4859d00e61374179807b000e122426e812f00720bec0198083084a325c1e5403989ba2f9c666806d04ba00e40f74073824200840ca8189000e01cc182807904ae02540d780cb1862028203dc17b025e1cf4090802102aa05640c4859d0c6e0c5c1c8855500f21372010c1890b3a0b34448805f0712008449d806d192e03ba034cccb084201ec20b854b085901662ce817b13420a2c1938cd300d2016433e8bda80d316740c4817b025e26841458cd300d2))) (q (q (ReplayFast.packedGroup 6 0x4c10081a700f6021411284b4807b00cc00586388073000c230816f01e900d600184648067000c01583d1004300ac005802d000e312404b815505cd002e005801b805a006c0b780f10065002e001846301e204ba004c0d3000700b42f185ad0b76061c0d5817b02de002c001812f02be062408281a30011002e01a800b00d616b40d5835b02f605bc22781870b7600b42f180090966054c05f8020806b16b40d5817b02de00b4019c127059e0242005c5ad02f605bc49d8135006a16b40bd816f0066004c2b28085010e004402781ab0016047201ac033010e16b40bd816f030e01ac226800b0c3a24ec0ca8771101a031c0d0400b889a01ac0c3801f001500ce2d6817b02de24ec09a85fb0b76060c016403194ce2be457f83d515e100be00c80b6805b00b40e88bdd00bd001e02b8006805b016442b402b82de006a011c0f109ad007601280b08037118c2d6817a800301440004017838a0002009c1e3000100460f58000801f077c000400d83d20002004c3cb01f1001e00380fb004e277a003c00f13c5000e077800d036e04bc0bb81ab032e0024003817d092a0734267803902620044091883d000600ec276400386f20654001803d05690046000817701de003409781ab0012065c0038379039a133c01c81b703be02b4295852d02a215dc2db84eb0096030a001c195000603fc05c4003840a0704001872e801f062c55f4007800205dc077800d025e065c0e684cf007204c40d581b70a0e00bc07c81e303d607a429880a90a561fa43d7857704160bb4321800700650036000800901de05dc28380170356065c006801b12ae190c015893b03c607ac0f48bc3045e004c22f85b7001e12cc2a6852a801f000449d8133178600440f581e9045e008c00781e30c86255c10684cf02e6046c02d811903fa1e8400e84270062033c01a802d150e0f545b24033807e061407d8b7c803b00040f481eb03c624ec019803f030a2a045938b81003a2d7201fcb45150a2ca41ea8b62806700cc01ac80d00aa042c417403380622e2c5c68b6502960ee2018c031103a044c42d403182ca2192015c01b01de05dc00b8197099e003418e846901f212cc010812b02ee065c07c84b3005600cc4ab81ab014100ae0ad803f008206140158a1c803700040778177002e065c267800d063a0654004801b02b600d4076803101f205a42138089040e0084090812b007e100c020856311da0ef438c81850775010650c802716fd00fe201824b03e500c6000803501da005c00d815b001a05cc077831d099e05dc0cb81ab032a0024283893b03c607ac0f48bc308060044007801304121bec2db805b02321bfc01f862501d603ec0188169081201040d680cb036101060878b4315022c9c0498954807f056c08188ed09ea1c6201ac001002e006c0ad800d02ee065c0d58009096604c407c8247127607ac0f480350206063c0c28b82806b00c407d815b004a06cc5bf403182b601bc0d98b7c805b2d1c07d8b4880370004006801702e605dc0cb801b096603e40c881e30a5614b43f480cc803700340778017099e05dc0cb8033005a006c5e180ba805b000400b813902ee0034004812b0212100c2b1827b0f4215b44dc8591077a077c01f86ae801b005c0bb819703560024006880106f204fc033803d020100360bb8017035600240cb8379001a00b404c400d801a05dc00b81ab032e00240be880101de12540b98be500622614102824f013500c60008177002e06ac004819706f205f40b98be5029e03bc09b8495063a133c0b1803103be038c01a8792806305f40ca837910020ad41a18469006200cc04a4031823225dc08b882e801b05dc00b81ab0012065c018800d026500c60908133005b0df40764017802e03bc0ce8485005a032401781e508c900b600b802d000203bc0ce81ed092a1c0c00482c50aee14ac0ef885f10ca059403b402d81de005c242819d059e058401680ef090a067401781e501e900be032893b008203e2016c4950e0600c200dcc8f0175005e00b801b014e00b42ad8157050606e2016c01700361d2442b401b805a04fa00bc017003600b40a7401b800203bc0b78127033a058401781ed02ee058c0e4857700da011c022883d0a520f041e281db03a6087400d40458b6e13b40318369008a0f2c201851d12e607bc07981a900ba0a540ca81ad062204a202ec195055a06b416c8746808f06540238074805f0004016819502ee13ac0a0838f034900b6000819d03da05dc2d880ed183211ac19c852d03c60cb200bc001033a07b40bb80170b6a03b460c80e708d5005e0168017001e00540ca80ef02de067405381610b0e01d4023802e805b03bc0b7819d08d2058c01685b709d601741f3816100b601c40d8831102d501c60ca88ff01961dc2017c19500e61da414b87a2805b03bc162800902de11a40bb8121005a00440098045005e0d0c1e0880f007606f4293852d00e203cc2b189bf00ba0524221819508b2071c0d887050d261bda017c02d008a03bc0b78177005d01b60ca807900e500be0098011058a06540ce805d07ce0aa4096816102ba0494095806d007d00b60778121058a00240b781771266053409581dd034600b42c8805d005e0f2c03e874503de01b60d48195049621c43a9402f832a05041c0402d8ac6002600080ef02ee13940e1800901fa) (ReplayFast.packedGroup 5 0x8d4003800b027a0054102800d0036005c00980fb15dd005e00d8007000a0004364800308ca05dc01685e301fe027c0c080191276004411a8a5f027a00544028081040a0034007800b01f62bf2009c007000a0004364800308ca05dc01685e301fe027c0c080191276004411a8a5f027a00544028081040a00341f7800b05a2004c30686450bfa02745304013801e001c00280010d92000c2328177005a178c07f809f0302006449d8011046a297c09e80150eaa20140408205001a002c00b80db0182044400f80a50026141c64087b70fb60d9200dc02d0006000452f800502ee060411a8465027a005400c80070d92178c07f809f127600444028081040a00340098507001600c200cc00f00060004232800502ee1b2401685e301fe027c003801b0356060400580b7039e119c0b380b1035e2cb40c58a06802f003c001800108ca00140bb86c9005a178c07f809f14be060400d8235000e002c044808301c604f44028549002a02dc102800c801f000c0008465000a05dc364802d0bc603fc52f817b030208d40038d3d0106038c3aa8805028a026a000c005030205dc001802d0bc611940008331001e1b141bb87550289003e0028181000611940008d3d0106201400d8d2500d2001c3ae80d7022a006c002817703560604005811d037e009c377400180061194003801b000a05dc0c081ab001600b4007893b0c4200ec00080b70156059c06b81be801f000c232801b000a05dc0c081ab001600b42f1800f067a1d7400c802e801f005c007801d000a06044c2808c802f000c232800502ee00b42f1811f09f6005a007c00308ca007400d800502ee06040d5800b011a014c0078025002602c405b401d800e01840164019800a05dc001802d0bc600dc09d800500261fa2006c01b000a05dc0d5818102ce0072003c00d0032013400281770302002c001802d08ca03143ae865d000e008c2c8856d0ade035404580af006e004c0e54023800a060400d802d0b12003c2958521009201a2003c005001a00640c0804d000611943ae80d70016164c2c580110ada03540034019832a00b411a8042801b006c001802d001a03fc232855919b61522006c01b005a00d40628924800b002c0118033002200e400c8005006600ac006893b007a0e6c005802d05a203ec5328aef15fa173c01482150b0a004c57a82a3047a063404e84ef076e195457d83ef1616050c5874005806600ac006893b007a0e6c0058b0d15fe2bc4533818f16122014009808115f2013c0028575162100f601580330006020c06940398066002c0168a71007200dc01e816f14f205ec15280e50b5600440cf81d9001a)) (q (ReplayFast.packedGroup 1 0x1dc2000c0050302000404380d50042000403f800503020022000c00502ee0604001800108ca006440280811276004400786c9005a178c07f809f14be) (ReplayFast.packedGroup 0 0x32a00040018771019620da001c1951216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28239 : (runProg 6 (evenMask 217) (s28239,get4 s28239 0) p28239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u3 := (R (R (R (R Z4617 u43 43) u63 63) u107 107) u127 127)
  have u67 := (R (R (R (R Z4618 u43 43) u63 63) u107 107) u127 127)
  have u5 := (R (R (R (R Z4619 u43 43) u63 63) u107 107) u127 127)
  have u69 := (R (R (R (R Z4620 u43 43) u63 63) u107 107) u127 127)
  have u12 := (R (R (R (R (R Z4875 u43 43) u63 63) u76 76) u107 107) u127 127)
  have u27 := (R (R (R (R (R Z5480 u43 43) u63 63) u91 91) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5813 u43 43) u63 63) u107 107) u117 117) u127 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s28239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5708 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1060,(R Z6791 u116 116),Z1060,Z1060⟩,(R (R Z1971 u104 104) u110 110),Z3352⟩,⟨⟨(R u71 Z321 71),(R (R Z5856 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z7001,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2282,Z3800⟩,⟨⟨(R Z623 u5 5),Z6200,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R Z1601 u91 91) u127 127),Z7443,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R Z2610 u116 116),Z5223⟩,⟨⟨(R Z806 u76 76),Z6492,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,Z7775,Z1763,Z1763⟩,Z2885,Z5409⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5745,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z6857,Z1105,Z1105⟩,(R u71 Z2018 71),Z3441⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z6004,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1270 121),(R (R Z7080 u74 74) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2336,(R (R Z4943 u43 43) u107 107)⟩,⟨⟨Z657,Z6272,Z657,Z657⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7520 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2657,Z5270⟩,⟨⟨(R u65 Z853 65),Z6580,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u40 Z1819 40),(R u121 Z2950 121),(R (R Z5551 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,Z5786,Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z6891 u28 28) u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u40 Z2056 40),Z3517⟩,⟨⟨(R Z436 u74 74),Z6076,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u27 Z1358 27),(R (R Z7172 u74 74) u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z2452 u107 107) u127 127),Z4995⟩,⟨⟨(R u7 Z716 7),Z6340,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z7596 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2683,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),Z6708,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1846,(R u126 (R u121 Z2996 121) 126),Z5606⟩⟩,⟨⟨⟨Z290,(R (R Z5808 u43 43) u107 107),Z290,Z290⟩,⟨(R u71 Z1175 71),Z6934,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2183 u110 110),Z3644⟩,⟨⟨(R u12 Z550 12),(R (R Z6132 u28 28) u74 74),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1487,Z7298,Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z5036⟩,⟨⟨Z754,(R Z6412 u28 28),Z754,Z754⟩,⟨Z1744,Z7702,Z1744,Z1744⟩,(R u126 Z2818 126),Z5379⟩,⟨⟨(R u84 Z1002 84),(R Z6744 u74 74),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1899,(R u126 (R u121 Z3156 121) 126),(R (R Z5663 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5717 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6808 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z1977,Z3372⟩,⟨⟨(R u71 Z332 71),(R (R Z5872 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),(R Z7038 u74 74),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2292 u76 76) u107 107),Z3854⟩,⟨⟨Z631,Z6224,Z631,Z631⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7466 u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2619,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R Z810 u76 76),Z6512,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1788 u3 3),Z7812,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2908,Z5511⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5752 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R Z6867 u116 116),Z1115,Z1115⟩,(R u71 Z2023 71),Z3447⟩,⟨⟨(R u71 Z365 71),(R Z6030 u74 74),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u91 91),(R Z7088 u74 74),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2346 u110 110),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6292,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R Z7537 u116 116),Z1659,Z1659⟩,(R Z2661 u116 116),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨Z864,Z6604,Z864,Z864⟩,(R u40 Z1823 40),(R u121 Z2954 121),Z5561⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5790 u43 43) u107 107),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1146 7),(R Z6895 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2102 57),Z3545⟩,⟨⟨(R u12 Z453 12),(R Z6096 u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1433,Z7194,Z1433,Z1433⟩,(R u40 Z2463 40),Z5010⟩,⟨⟨(R u7 Z723 7),Z6356,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z7610 u116 116),Z1724,Z1724⟩,(R u53 Z2732 53),Z5350⟩,⟨⟨(R u84 Z906 84),Z6716,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1865 u104 104) u116 116),(R u57 (R u27 Z3022 27) 57),(R (R Z5623 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5821,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1197,Z6950,Z1197,Z1197⟩,Z2242,Z3663⟩,⟨⟨(R u12 Z557 12),(R Z6148 u74 74),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1497 u94 94),(R Z7355 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 Z2542 121),Z5044⟩,⟨⟨Z774,Z6440,Z774,Z774⟩,⟨Z1751,(R Z7741 u28 28),Z1751,Z1751⟩,(R u53 Z2828 53),(R (R Z5383 u43 43) u107 107)⟩,⟨⟨(R u84 Z1010 84),Z6756,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z1921 u69 69) u117 117),Z3317,(R (R Z5673 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5731 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z6842 u28 28),Z1079,Z1079⟩,(R u40 (R u7 Z1987 7) 40),Z3378⟩,⟨⟨(R u7 Z336 7),Z5968,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,(R Z7059 u74 74),Z1232,Z1232⟩,Z2308,Z4924⟩,⟨⟨Z644,Z6240,Z644,Z644⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7488 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2626,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6536 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1797,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5520 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5756 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z6883 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u40 Z2041 40),Z3488⟩,⟨⟨Z387,Z6042,Z387,Z387⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7126 u74 74) u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2425 u63 63),Z4973⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6304,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z7578 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,Z5285⟩,⟨⟨(R Z885 u20 20),Z6632,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u40 Z1829 40),(R u121 Z2958 121),(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5796 u43 43) u107 107),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1161 71),(R Z6900 u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2126 121),Z3551⟩,⟨⟨Z493,(R Z6110 u74 74),Z493,Z493⟩,⟨Z1447,Z7204,Z1447,Z1447⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z5018⟩,⟨⟨(R u71 Z739 71),Z6376,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z7641 u116 116),Z1732,Z1732⟩,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5362 u63 63) u127 127)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6723,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1871,Z3071,Z5632⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5829,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1207 u20 20),(R Z6972 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2256,Z3696⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z6168 u74 74),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u27 Z1554 27),(R Z7409 u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2576,Z5054⟩,⟨⟨Z787,(R Z6456 u28 28),Z787,Z787⟩,⟨Z1755,(R (R Z7752 u28 28) u116 116),Z1755,Z1755⟩,(R (R Z2872 u117 117) u127 127),(R (R (R (R Z5389 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6764,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u40 Z1925 40),Z3321,(R (R Z5678 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5740,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6848,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u7 Z1995 7),Z3385⟩,⟨⟨(R u7 Z340 7),Z5984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R Z7074 u74 74),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4931⟩,⟨⟨(R Z651 u69 69),(R Z6256 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1638,Z7505,Z1638,Z1638⟩,Z2651,(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z6564 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1815 u67 67) u107 107),(R u57 Z2945 57),(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5767 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z6887 u74 74),Z1129,Z1129⟩,(R u40 Z2052 40),Z3500⟩,⟨⟨(R u65 Z427 65),Z6056,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z7133 u28 28) u74 74),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,(R (R Z2448 u107 107) u127 127),Z4983⟩,⟨⟨(R u7 Z707 7),Z6316,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z7591 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,Z5301⟩,⟨⟨(R u84 Z892 84),Z6664,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1834,(R u121 Z2962 121),(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨Z284,(R (R Z5802 u43 43) u107 107),Z284,Z284⟩,⟨(R u71 Z1169 71),Z6909,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3633⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z6120 u74 74),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7262,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 Z2509 57),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u71 Z746 71),Z6400,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z7693 u28 28),Z1739,Z1739⟩,(R u126 Z2812 126),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z6733 u74 74),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u53 Z1885 53),(R (R Z3118 u116 116) u128 128),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5837 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),Z6983,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u12 Z2261 12),Z3756⟩,⟨⟨Z615,Z6184,Z615,Z615⟩,⟨(R Z1577 u63 63),(R Z7421 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2596,(R (R Z5199 u43 43) u107 107)⟩,⟨⟨Z799,Z6472,Z799,Z799⟩,⟨Z1759,(R Z7765 u28 28),Z1759,Z1759⟩,(R Z2876 u127 127),Z5401⟩,⟨⟨(R u53 Z1032 53),(R Z6783 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1956,Z3326,(R (R Z5692 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5709,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1070 u69 69),Z6794,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z1972 u104 104) u110 110),Z3353⟩,⟨⟨(R u71 Z322 71),(R (R Z5862 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),Z7003,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2285,Z3823⟩,⟨⟨(R Z625 u5 5),Z6204,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z7449 u28 28),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2611,Z5224⟩,⟨⟨(R Z807 u76 76),(R Z6496 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1764,(R Z7780 u116 116),Z1764,Z1764⟩,(R u40 Z2888 40),(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5746 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z6860,Z1108,Z1108⟩,(R u71 Z2019 71),Z3443⟩,⟨⟨(R u71 Z361 71),Z6008,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z7083 u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u110 110),Z4946⟩,⟨⟨Z663,Z6280,Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7527 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2658,Z5275⟩,⟨⟨(R u65 Z854 65),Z6592,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1820,(R u121 Z2951 121),(R (R Z5552 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5787 u63 63) u127 127),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1141 7),(R Z6892 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2083,Z3519⟩,⟨⟨Z446,Z6080,Z446,Z446⟩,⟨(R u27 Z1359 27),Z7179,(R u27 Z1359 27),(R u27 Z1359 27)⟩,(R (R Z2453 u107 107) u127 127),Z5005⟩,⟨⟨(R u7 Z719 7),(R Z6344 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z7597,Z1712,Z1712⟩,(R Z2689 u20 20),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z6712 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1848,(R u126 (R u121 Z2997 121) 126),(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z5810 u43 43) u63 63) u107 107) u127 127),Z291,Z291⟩,⟨Z1177,Z6937,Z1177,Z1177⟩,(R (R Z2185 u74 74) u110 110),Z3645⟩,⟨⟨(R u12 Z551 12),(R Z6134 u74 74),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1490,Z7300,Z1490,Z1490⟩,(R u57 (R u53 Z2524 53) 57),Z5039⟩,⟨⟨Z758,Z6416,Z758,Z758⟩,⟨Z1746,(R Z7703 u116 116),Z1746,Z1746⟩,(R Z2821 u117 117),Z5380⟩,⟨⟨(R u84 Z1004 84),(R (R Z6746 u74 74) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1902,(R u126 (R u121 Z3157 121) 126),Z5664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5723 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6818,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u40 (R u7 Z1981 7) 40),Z3373⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5956,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z1226 84),(R (R Z7043 u28 28) u74 74),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2293 u76 76) u107 107),Z3866⟩,⟨⟨Z632,(R Z6228 u116 116),Z632,Z632⟩,⟨Z1606,Z7468,Z1606,Z1606⟩,Z2620,Z5239⟩,⟨⟨Z811,Z6524,Z811,Z811⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7815 u116 116),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z5512 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5753 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z6872 u116 116),Z1118,Z1118⟩,(R Z2024 u104 104),Z3449⟩,⟨⟨(R u71 Z366 71),(R Z6032 u74 74),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,(R Z7092 u74 74),Z1288,Z1288⟩,Z2401,Z4968⟩,⟨⟨Z680,Z6296,Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z7544 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2662 u116 116),(R (R Z5282 u43 43) u107 107)⟩,⟨⟨Z869,Z6608,Z869,Z869⟩,(R u40 Z1824 40),(R u121 Z2955 121),Z5563⟩⟩,⟨⟨⟨Z247,(R (R Z5793 u43 43) u107 107),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z6897 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2115 121),Z3546⟩,⟨⟨(R u12 Z456 12),Z6100,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1435 84),Z7198,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u40 Z2472 40),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z6360,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z7633 u28 28),Z1726,Z1726⟩,(R u53 Z2735 53),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨Z910,Z6717,Z910,Z910⟩,(R (R Z1867 u104 104) u116 116),(R u57 (R u27 Z3033 27) 57),(R (R (R (R Z5624 u43 43) u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5822 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1203 u20 20),Z6952,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2253,Z3689⟩,⟨⟨(R u12 Z559 12),(R Z6158 u74 74),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1498 u94 94),Z7367,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 Z2547 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u12 Z775 12),(R Z6444 u116 116),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1752,(R (R Z7746 u28 28) u116 116),Z1752,Z1752⟩,(R Z2850 u63 63),(R (R Z5384 u43 43) u107 107)⟩,⟨⟨(R u84 Z1013 84),Z6757,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z1922 u69 69) u117 117),Z3318,(R (R Z5674 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5736,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z6844 u28 28),Z1082,Z1082⟩,(R u7 Z1990 7),Z3380⟩,⟨⟨(R u7 Z337 7),Z5972,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z7061 u74 74),Z1235,Z1235⟩,Z2310,Z4926⟩,⟨⟨(R Z646 u69 69),Z6244,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7491 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2630,(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R Z833 u145 145),(R Z6544 u28 28),(R Z833 u145 145),(R Z833 u145 145)⟩,Z1803,(R (R (R Z2930 u104 104) u116 116) u128 128),Z5524⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5758 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R Z6884 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u40 Z2042 40),Z3489⟩,⟨⟨(R u1 Z392 1),Z6044,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z7129 u28 28) u74 74),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2427 u43 43) u63 63),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z6308,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z7588 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2667,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),Z6644,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u40 Z1830 40),(R u121 Z2959 121),Z5575⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5799 u43 43) u107 107),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1163 71),Z6903,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2128 121),Z3610⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z6112 u74 74),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1459,(R Z7217 u28 28),Z1459,Z1459⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z5019⟩,⟨⟨(R u71 Z740 71),Z6380,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R Z7648 u28 28),Z1735,Z1735⟩,(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),(R (R Z5364 u43 43) u107 107)⟩,⟨⟨(R u84 Z947 84),Z6725,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1876,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5635⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5831 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1208 u20 20),Z6973,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u12 Z2257 12),Z3750⟩,⟨⟨Z599,Z6172,Z599,Z599⟩,⟨Z1556,(R Z7413 u28 28),Z1556,Z1556⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z788,Z6460,Z788,Z788⟩,⟨Z1756,(R Z7753 u28 28),Z1756,Z1756⟩,(R (R Z2873 u117 117) u127 127),Z5390⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6769 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u40 Z1928 40),Z3322,(R (R (R (R Z5679 u43 43) u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5741,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6849,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u7 Z1996 7),Z3386⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5988,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1245 57),(R Z7075 u74 74),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4934⟩,⟨⟨Z652,Z6260,Z652,Z652⟩,⟨Z1640,(R Z7510 u116 116),Z1640,Z1640⟩,Z2652,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6568 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1816 u67 67) u107 107),(R u57 Z2946 57),Z5544⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5773 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z6888 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u40 Z2053 40),Z3501⟩,⟨⟨(R u65 Z428 65),Z6060,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R (R Z7135 u28 28) u74 74) u116 116),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,(R Z2449 u107 107),Z4985⟩,⟨⟨(R u7 Z710 7),Z6324,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z7593 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2672,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z6668 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u40 Z1835 40),(R u121 Z2963 121),(R (R Z5585 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5804 u43 43) u107 107),Z287,Z287⟩,⟨(R u71 Z1171 71),Z6911,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3635⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z6124 u74 74),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7266,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z5026 u43 43) u107 107)⟩,⟨⟨(R u71 Z748 71),Z6404,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R (R Z7695 u28 28) u116 116),Z1740,Z1740⟩,(R u126 Z2813 126),(R (R Z5373 u43 43) u107 107)⟩,⟨⟨(R u84 Z998 84),(R (R Z6738 u28 28) u74 74),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u53 Z1888 53),(R (R Z3119 u116 116) u128 128),(R (R Z5651 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5851 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1215 84),Z6985,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u12 Z2262 12),Z3757⟩,⟨⟨Z618,Z6188,Z618,Z618⟩,⟨Z1581,Z7427,Z1581,Z1581⟩,Z2605,Z5202⟩,⟨⟨Z800,Z6480,Z800,Z800⟩,⟨Z1760,(R (R Z7768 u28 28) u116 116),Z1760,Z1760⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R Z1044 u5 5),Z6785,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1957,Z3327,(R (R Z5701 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6795,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R Z1974 u104 104) u110 110),Z3357⟩,⟨⟨(R u71 Z330 71),(R (R Z5867 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R Z7007 u116 116),Z1223,Z1223⟩,(R (R Z2290 u76 76) u107 107),Z3824⟩,⟨⟨Z628,Z6208,Z628,Z628⟩,⟨(R Z1603 u127 127),Z7464,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2612 u116 116),Z5225⟩,⟨⟨Z808,Z6500,Z808,Z808⟩,⟨Z1765,(R Z7801 u116 116),Z1765,Z1765⟩,(R u40 Z2897 40),Z5415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5750,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R Z6861 u116 116),Z1112,Z1112⟩,(R u71 Z2021 71),Z3445⟩,⟨⟨(R u71 Z362 71),Z6020,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z7084 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2344 u110 110),Z4949⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6284,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1657 u128 128),(R (R Z7529 u28 28) u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2659,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6596 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1821,(R u121 Z2952 121),(R (R (R (R Z5558 u43 43) u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5788 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),(R Z6893 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2089 57),Z3521⟩,⟨⟨Z450,Z6090,Z450,Z450⟩,⟨(R u27 Z1360 27),Z7185,(R u27 Z1360 27),(R u27 Z1360 27)⟩,Z2454,Z5006⟩,⟨⟨(R u7 Z720 7),Z6348,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R Z7603 u116 116),Z1718,Z1718⟩,(R Z2691 u20 20),Z5334⟩,⟨⟨(R u84 Z904 84),(R Z6713 u74 74),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1853,(R u126 (R u121 Z2998 121) 126),(R (R Z5608 u43 43) u107 107)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z5815 u43 43) u63 63) u107 107) u127 127),Z292,Z292⟩,⟨Z1182,Z6939,Z1182,Z1182⟩,(R (R Z2187 u74 74) u110 110),Z3649⟩,⟨⟨(R u12 Z553 12),(R Z6136 u74 74),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1495 u94 94),(R Z7322 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 Z2535 121),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u12 Z770 12),Z6424,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1749,(R Z7710 u116 116),Z1749,Z1749⟩,Z2825,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R u84 Z1007 84),Z6749,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1919 u69 69),(R u126 Z3197 126),(R (R Z5671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z5724 u43 43) u63 63) u107 107) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,(R Z6837 u116 116),Z1076,Z1076⟩,(R u40 (R u7 Z1984 7) 40),Z3375⟩,⟨⟨Z334,(R Z5960 u74 74),Z334,Z334⟩,⟨(R u84 Z1227 84),(R Z7049 u74 74),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2295,Z3868⟩,⟨⟨Z635,Z6232,Z635,Z635⟩,⟨Z1614,(R Z7472 u116 116),Z1614,Z1614⟩,Z2623,Z5240⟩,⟨⟨(R u1 Z814 1),(R Z6528 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7817 u116 116),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R (R Z2926 u116 116) u128 128),Z5513⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5754 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z6879 u116 116),Z1121,Z1121⟩,(R u40 Z2031 40),Z3469⟩,⟨⟨(R u71 Z368 71),Z6036,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7097 u28 28) u74 74),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2405,Z4971⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z6298,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u1 Z1666 1),(R Z7550 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2663 u116 116),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z881,Z6620,Z881,Z881⟩,(R u40 Z1825 40),(R u121 Z2956 121),(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R (R Z5794 u43 43) u107 107),Z265,Z265⟩,⟨(R u7 Z1149 7),(R Z6898 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2117 121),Z3547⟩,⟨⟨Z457,(R Z6104 u74 74),Z457,Z457⟩,⟨(R u84 Z1438 84),(R Z7200 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z6364 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z7634,Z1729,Z1729⟩,(R u53 Z2738 53),Z5352⟩,⟨⟨Z915,Z6719,Z915,Z915⟩,(R (R Z1869 u104 104) u116 116),(R u121 Z3046 121),Z5625⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5823,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1205 u20 20),(R Z6957 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2254,Z3690⟩,⟨⟨(R u12 Z561 12),(R Z6160 u74 74),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1499,(R Z7375 u116 116),Z1499,Z1499⟩,(R u121 Z2548 121),Z5048⟩,⟨⟨(R u12 Z777 12),Z6448,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1753,(R Z7748 u28 28),Z1753,Z1753⟩,Z2857,(R (R Z5387 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6760,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z1923 u69 69) u117 117),Z3319,(R (R Z5675 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5737 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z6845 u28 28),Z1088,Z1088⟩,(R u7 Z1992 7),Z3382⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5976,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7072 u28 28) u74 74),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2313,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R Z647 u69 69),Z6248,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7502 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2631,Z5256⟩,⟨⟨(R u65 Z840 65),(R Z6548 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z2940 57),Z5530⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5759 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z6885 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u40 Z2044 40),Z3491⟩,⟨⟨(R u1 Z398 1),Z6048,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u94 94),(R (R Z7130 u28 28) u74 74),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2429,Z4979⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z6312 u28 28),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R Z7589 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,Z5296⟩,⟨⟨(R Z888 u20 20),(R Z6648 u116 116),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u40 Z1831 40),(R u121 Z2960 121),(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5800 u43 43) u107 107),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1165 71),Z6905,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2131 u107 107),Z3613⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z6116 u74 74),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1461,Z7227,Z1461,Z1461⟩,(R (R Z2505 u104 104) u128 128),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z6392,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z7650 u28 28) u116 116),Z1736,Z1736⟩,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),Z5367⟩,⟨⟨(R u84 Z950 84),(R Z6731 u74 74),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u53 Z1879 53),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),Z6975,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u12 Z2258 12),Z3752⟩,⟨⟨Z606,Z6176,Z606,Z606⟩,⟨(R u27 Z1558 27),Z7416,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z5197⟩,⟨⟨Z794,Z6464,Z794,Z794⟩,⟨Z1757,(R Z7755 u28 28),Z1757,Z1757⟩,(R Z2874 u117 117),(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6771,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u40 Z1937 40),Z3323,Z5685⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5742 u63 63) u127 127),Z35,Z35⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6854 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u7 Z1997 7),Z3388⟩,⟨⟨(R u7 Z342 7),(R Z5992 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),(R Z7078 u74 74),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2332,Z4935⟩,⟨⟨Z653,Z6264,Z653,Z653⟩,⟨Z1649,Z7513,Z1649,Z1649⟩,Z2655,(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6572,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1817 u67 67) u107 107),(R u57 Z2947 57),Z5549⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5778 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z6889 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u40 Z2054 40),Z3505⟩,⟨⟨(R u65 Z430 65),(R Z6064 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1352 27),(R Z7146 u74 74),(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R (R Z2450 u107 107) u127 127),Z4988⟩,⟨⟨(R u7 Z713 7),Z6328,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z7594 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2677,Z5304⟩,⟨⟨Z899,Z6672,Z899,Z899⟩,(R u40 Z1836 40),(R u121 Z2964 121),(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5805 u43 43) u107 107),Z288,Z288⟩,⟨(R u71 Z1172 71),Z6923,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3641⟩,⟨⟨(R u12 Z547 12),(R Z6126 u74 74),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1484,(R Z7270 u116 116),Z1484,Z1484⟩,(R u57 Z2515 57),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u71 Z749 71),Z6408,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,Z7697,Z1741,Z1741⟩,(R u126 Z2815 126),Z5375⟩,⟨⟨(R u84 Z999 84),(R Z6740 u74 74),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1893 u5 5),(R Z3121 u116 116),(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5852 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1217,(R Z6990 u116 116),Z1217,Z1217⟩,Z2279,Z3795⟩,⟨⟨(R Z620 u5 5),Z6192,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1582,Z7437,Z1582,Z1582⟩,(R Z2607 u116 116),Z5206⟩,⟨⟨Z804,Z6484,Z804,Z804⟩,⟨Z1761,Z7769,Z1761,Z1761⟩,Z2878,Z5406⟩,⟨⟨Z1051,Z6786,Z1051,Z1051⟩,Z1960,Z3328,(R (R Z5706 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5716 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6804 u116 116),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R (R Z1976 u104 104) u110 110),Z3359⟩,⟨⟨(R u71 Z331 71),(R (R Z5868 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,(R Z7014 u116 116),Z1224,Z1224⟩,(R (R Z2291 u76 76) u107 107),Z3825⟩,⟨⟨Z629,Z6212,Z629,Z629⟩,⟨(R (R Z1604 u91 91) u127 127),Z7465,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2613,Z5227⟩,⟨⟨(R Z809 u76 76),Z6508,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7806 u116 116),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5751 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6865,Z1114,Z1114⟩,(R u71 Z2022 71),Z3446⟩,⟨⟨(R u71 Z363 71),Z6028,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z7087 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2345 u110 110),Z4950⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z6288 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7531,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2660 u116 116),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨Z859,Z6600,Z859,Z859⟩,Z1822,(R u121 Z2953 121),Z5559⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5789 u43 43) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),(R Z6894 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2100 57),Z3524⟩,⟨⟨(R u12 Z452 12),Z6092,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1431 84),(R Z7192 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u40 Z2459 40),Z5009⟩,⟨⟨(R u7 Z722 7),Z6352,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z7605,Z1723,Z1723⟩,(R Z2692 u20 20),(R (R Z5339 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),Z6715,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1859,(R u57 Z3020 57),(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z5816 u43 43) u63 63) u107 107) u127 127),Z293,Z293⟩,⟨Z1191,(R Z6944 u116 116),Z1191,Z1191⟩,(R (R Z2188 u74 74) u110 110),Z3651⟩,⟨⟨(R u12 Z555 12),(R Z6144 u74 74),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1496 u94 94),Z7344,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2541 121),Z5042⟩,⟨⟨(R u12 Z771 12),Z6428,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1750,(R Z7737 u28 28),Z1750,Z1750⟩,(R u53 Z2826 53),(R (R Z5382 u43 43) u107 107)⟩,⟨⟨(R u84 Z1008 84),(R Z6754 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z1920 u69 69) u117 117),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5672 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5730,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z6841 u28 28),Z1077,Z1077⟩,(R u40 (R u7 Z1986 7) 40),Z3376⟩,⟨⟨(R u7 Z335 7),Z5964,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,(R (R Z7051 u74 74) u116 116),Z1228,Z1228⟩,Z2306,Z4921⟩,⟨⟨Z641,Z6236,Z641,Z641⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7473,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2625,Z5245⟩,⟨⟨(R u1 Z817 1),Z6532,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R Z7828 u116 116),Z1794,Z1794⟩,(R (R Z2928 u104 104) u128 128),Z5518⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5755 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),(R Z6881 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u40 Z2038 40),Z3472⟩,⟨⟨(R Z386 u104 104),Z6040,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7107 u74 74),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2423 u43 43),Z4972⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z6300,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z7568 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2664 u116 116),(R (R (R (R Z5284 u43 43) u63 63) u107 107) u127 127)⟩,⟨⟨Z882,Z6628,Z882,Z882⟩,Z1828,(R u121 Z2957 121),Z5566⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z5795 u43 43) u63 63) u107 107) u127 127),Z267,Z267⟩,⟨(R u71 Z1158 71),(R (R Z6899 u74 74) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2119 121),Z3550⟩,⟨⟨Z459,(R Z6108 u74 74),Z459,Z459⟩,⟨(R (R Z1443 u76 76) u91 91),Z7203,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2487,Z5015⟩,⟨⟨(R u71 Z736 71),Z6368,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,Z7636,Z1730,Z1730⟩,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5354 u43 43) u107 107)⟩,⟨⟨(R u27 Z935 27),Z6720,(R u27 Z935 27),(R u27 Z935 27)⟩,(R (R Z1870 u104 104) u116 116),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5827 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1206,(R Z6961 u28 28),Z1206,Z1206⟩,(R u12 Z2255 12),Z3691⟩,⟨⟨(R u12 Z564 12),(R Z6166 u74 74),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1553,Z7404,Z1553,Z1553⟩,Z2560,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z782,Z6452,Z782,Z782⟩,⟨Z1754,(R Z7751 u28 28),Z1754,Z1754⟩,Z2858,(R (R Z5388 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6762 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1924,Z3320,(R (R Z5677 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z6846 u28 28) u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u7 Z1993 7),Z3384⟩,⟨⟨(R u7 Z339 7),Z5980,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z7073 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4930⟩,⟨⟨(R Z649 u69 69),Z6252,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1637,Z7503,Z1637,Z1637⟩,Z2632,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z6560 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1814 u67 67),(R u57 Z2941 57),Z5534⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5760 u43 43) u63 63) u107 107) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),(R Z6886 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u40 Z2047 40),Z3498⟩,⟨⟨(R u65 Z424 65),Z6052,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z7131 u28 28) u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2431,(R (R Z4982 u43 43) u107 107)⟩,⟨⟨Z705,Z6314,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z7590 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2669,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),Z6652,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1832,(R u121 Z2961 121),Z5578⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R (R (R Z5801 u43 43) u63 63) u107 107) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1167 71),Z6906,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2151,Z3632⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6118 u74 74),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1464,(R Z7253 u28 28),Z1464,Z1464⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z6396 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,(R Z7658 u116 116),Z1738,Z1738⟩,(R u126 Z2809 126),Z5371⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6732 u74 74),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u53 Z1883 53),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5836 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,(R Z6980 u116 116),Z1212,Z1212⟩,Z2259,Z3754⟩,⟨⟨Z609,Z6180,Z609,Z609⟩,⟨(R u27 Z1564 27),Z7417,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z5198⟩,⟨⟨Z798,Z6468,Z798,Z798⟩,⟨Z1758,(R (R Z7764 u28 28) u116 116),Z1758,Z1758⟩,(R (R Z2875 u117 117) u127 127),Z5397⟩,⟨⟨Z1023,(R Z6777 u116 116),Z1023,Z1023⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3325,(R (R Z5686 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5744,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z6856,Z1103,Z1103⟩,(R u71 Z2016 71),Z3390⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5996,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 Z1268 121),(R Z7079 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2334,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z654,Z6268,Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),Z7515,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2656,Z5269⟩,⟨⟨(R u65 Z851 65),Z6576,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1818,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5782 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1137 7),(R Z6890 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u40 Z2055 40),Z3506⟩,⟨⟨(R u65 Z431 65),Z6068,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1353 27),(R (R Z7156 u74 74) u116 116),(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R Z2451 u127 127),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6338,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R Z7595 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2678,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z6704 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u40 Z1837 40),(R u126 (R u121 Z2992 121) 126),Z5601⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5806 u43 43) u63 63) u107 107) u127 127),Z289,Z289⟩,⟨(R u71 Z1174 71),Z6925,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2164,Z3642⟩,⟨⟨(R u12 Z548 12),(R Z6128 u74 74),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1485,(R Z7276 u116 116),Z1485,Z1485⟩,(R u57 Z2516 57),Z5034⟩,⟨⟨(R u71 Z751 71),(R Z6410 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z7699,Z1743,Z1743⟩,(R u126 Z2816 126),Z5376⟩,⟨⟨(R u84 Z1001 84),(R Z6741 u74 74),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1898,(R (R Z3123 u116 116) u128 128),(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5854,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),(R (R Z6999 u28 28) u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2280,Z3799⟩,⟨⟨(R Z621 u5 5),(R Z6196 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1600 u91 91),(R Z7442 u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2608 u116 116),Z5222⟩,⟨⟨(R Z805 u76 76),(R Z6488 u116 116),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1762,(R Z7774 u116 116),Z1762,Z1762⟩,(R u40 Z2884 40),(R (R Z5407 u63 63) u127 127)⟩,⟨⟨Z1054,Z6789,Z1054,Z1054⟩,Z1969,Z3351,(R (R Z5707 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28239 ok28239)
