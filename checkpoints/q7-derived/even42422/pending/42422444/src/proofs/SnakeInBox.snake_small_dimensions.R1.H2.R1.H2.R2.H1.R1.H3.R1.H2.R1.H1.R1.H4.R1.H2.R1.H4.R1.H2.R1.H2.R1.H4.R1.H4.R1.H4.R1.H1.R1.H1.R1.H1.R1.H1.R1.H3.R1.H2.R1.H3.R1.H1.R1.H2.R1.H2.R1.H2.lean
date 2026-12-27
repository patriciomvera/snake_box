import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255656) (lf 57349) (lf 57349)) (node (lf 58827831877675) (lf 8486529200181396406336) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 138001058676774) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 6494001599448057430048) (lf 3244301) (lf 3244301))) (node (node (lf 139271) (lf 105564659515436) (lf 139271) (lf 139271)) (node (lf 1499191) (lf 137999447662624) (lf 1499191) (lf 1499191)) (node (lf 15101321437) (lf 1130514570298343492) (lf 15101321437) (lf 15101321437)) (node (lf 3408193) (lf 1071978768245833766) (lf 3408193) (lf 3408193))) (node (node (lf 972878685320429716) (lf 12885606464) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356162593) (lf 1103500665357533196) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030211084363) (lf 7969741112153366380552) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424633) (lf 1071975465952804952) (lf 3424633) (lf 3424633))) (node (node (lf 1319069) (lf 8265042165009354391606) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 1130500273828397082) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 999892585160196108) (lf 2007269) (lf 2007269)) (lf 1026940568519524363))) (node (node (node (lf 106663500726404) (lf 1026920777309929512) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 9150566955237920948296) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 1130500274902138922) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 7969741127546529169444) (lf 3244315) (lf 3244315))) (node (node (lf 12013707411) (lf 837764095804915756) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1130491476527284232) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 122059347632202) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 972874283515314224) (lf 3424597) (lf 3424597))) (node (node (lf 120407060603027) (lf 119860995244116) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 1103473178103300116) (lf 4765294659) (lf 4765294659)) (node (lf 893029) (lf 7305793433487435923464) (lf 893029) (lf 893029)) (lf 3408255)) (node (node (lf 6644129827) (lf 9150620988537844842550) (lf 6644129827) (lf 6644129827)) (node (lf 119310502109321) (lf 1103472079396962336) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528440295513) (lf 6125012668180596998164) (lf 66528440295513) (lf 66528440295513)) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 1035933474257109032) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 8412724220483030745172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711885001) (lf 1130512369932877872) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 891802893152731172) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 8412697176895033917484) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 1103492968507588616) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029942616135) (lf 5460866824533992112136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375457) (lf 130854232637544) (lf 3375457) (lf 3375457))) (node (node (lf 86322065875085) (lf 136354072559706) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1103466581167652886) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973843120) (lf 828743704692031500) (lf 15973843120) (lf 15973843120)) (lf 94563771711499)) (node (node (lf 125905692565637) (lf 9150539925943575281722) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730061) (lf 1103500666699710496) (lf 5033730061) (lf 5033730061)) (node (lf 2007261) (lf 999890386673778708) (lf 2007261) (lf 2007261)) (lf 7084387479601361141788))) (node (node (node (lf 13490004101) (lf 125351037157416) (lf 13490004101) (lf 13490004101)) (node (lf 35737416605737) (lf 1035953265466703958) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224362949183415074970) (lf 16846143672) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 972878685722574886) (lf 3244337) (lf 3244337))) (node (node (lf 14563942551) (lf 123157516910646) (lf 14563942551) (lf 14563942551)) (node (lf 12684992669) (lf 1103469879031496716) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720617126) (lf 999883788798607368) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342697) (lf 7453376426261984362564) (lf 3342697) (lf 3342697))) (node (node (lf 1564833) (lf 8264979114614571089974) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 1130512368188047382) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056439) (lf 6051252709085342334988) (lf 2056439) (lf 2056439)) (lf 954865381221548043)) (node (node (lf 15436406946) (lf 8486403099391829803072) (lf 15436406946) (lf 15436406946)) (node (lf 14698586323) (lf 1103489671851704356) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 6125039693076896153626) (lf 3252619) (lf 3252619)) (lf 1026906483659030556)))) (node (node (node (node (lf 286731) (lf 704552) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 8043735289215570313288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 7010555469509138186272) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 119858310889516) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 138000521404464) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101304993) (lf 134703328591940) (lf 15101304993) (lf 15101304993)) (node (lf 3522881) (lf 855785095679164458) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 134699570495500) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076801067) (lf 7010555456314998652936) (lf 61030076801067) (lf 61030076801067)) (lf 3539321)) (node (node (lf 1843361) (lf 8412670160794827784246) (lf 1843361) (lf 1843361)) (node (lf 57730333745221) (lf 1130507970409906202) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147479) (lf 792710507210866700) (lf 8121147479) (lf 8121147479)) (lf 125351439925259))) (node (node (node (lf 2483101701) (lf 900822184887795752) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786243596) (lf 1026930673317609544) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769417) (lf 1103489672254357546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 7969759141945038684196) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 864785693569187884) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1130494775062216712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076773038304280644) (lf 138002266128458) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424599) (lf 909831590682116158) (lf 3424599) (lf 3424599))) (node (node (lf 120409073868947) (lf 14227947604) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1103478675661520916) (lf 13624713411) (lf 13624713411)) (node (lf 1941677) (lf 891787499989942280) (lf 1941677) (lf 1941677)) (lf 3539327)) (node (node (lf 15235063971) (lf 8043645209526441345082) (lf 15235063971) (lf 15235063971)) (node (lf 6107553867) (lf 1103475377931894816) (lf 6107553867) (lf 6107553867)) (node (lf 1693419988130267224) (lf 7305604288900155785236) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 109956934729768) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8486529211176512684116) (lf 3288719403) (lf 3288719403)) (node (lf 190221619183690) (lf 138003608895536) (lf 190221619183690) (lf 190221619183690)) (node (lf 3457321) (lf 122056797388836) (lf 3457321) (lf 3457321))) (node (node (lf 10256777044238822162438) (lf 8486529189186280128556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103916399583387) (lf 134705073684488) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798886) (lf 6124949611188743929864) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 882809987549134910) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 136354475212896) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 1103472078725873686) (lf 125908377182403) (lf 125908377182403)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947)) (lf 13422362635)) (node (node (lf 125355399856260) (lf 8486484160886587736122) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254454881517580) (lf 137999447556128) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1810621) (lf 882786897804951572) (lf 1810621) (lf 1810621)) (lf 9150422815860589019164))) (node (node (node (lf 352267) (lf 1026943867054456872) (lf 352267) (lf 352267)) (node (lf 11215908654132681310224) (lf 136347495776342) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832853149) (lf 1130511271360757822) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 7305766428382346068006) (lf 3424567) (lf 3424567))) (node (node (lf 10805747849) (lf 136351656640566) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244527) (lf 1103473177566429196) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273498665) (lf 720650714149552136) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 972885278631592004) (lf 3457387) (lf 3457387))) (node (node (lf 1826971) (lf 9150422830154240180278) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 138003608682518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056419) (lf 7231844329804901122060) (lf 2056419) (lf 2056419)) (lf 102261695397899)) (node (node (lf 26940786663461) (lf 8043735284817523802176) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163)) (lf 1035913683316555804)))) (node (node (node (node (lf 548899) (lf 15435874344) (lf 548899) (lf 548899)) (node (lf 12483657899) (lf 954873079279550536) (lf 12483657899) (lf 12483657899)) (node (lf 12618104419557713788998) (lf 1130522264866586662) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162391) (lf 7453367399271520305184) (lf 3162391) (lf 3162391))) (node (node (lf 3288473609) (lf 11543593004) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 1103458883646619656) (lf 105015777091763) (lf 105015777091763)) (node (lf 6913040483) (lf 134705074192454) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 999903582289903658) (lf 3260743) (lf 3260743))) (node (node (lf 10404224881745549475850) (lf 13422477384) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115557171377) (lf 1103464382010146836) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355938164705535475754) (lf 792708308187611144) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391869)) (node (node (lf 123708011454621) (lf 8265123229802647207990) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512069) (lf 1130514567479771162) (lf 13490512069) (lf 13490512069)) (node (lf 974903) (lf 855760901994168332) (lf 974903) (lf 974903)) (lf 85767678656540))) (node (node (node (lf 4630618117) (lf 1035930175722176552) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 981901273039814740) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622493385) (lf 1130514568553513002) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178785) (lf 7969786163542802956324) (lf 3178785) (lf 3178785))) (node (node (lf 10537312403) (lf 900814490588217388) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 134702523547656) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 138003609223256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342681) (lf 122058945527876) (lf 3342681) (lf 3342681))) (node (node (lf 18143888236557) (lf 15301640278) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1103489670777962516) (lf 14161600707) (lf 14161600707)) (node (lf 61030076833871) (lf 1071931485487693832) (lf 61030076833871) (lf 61030076833871)) (lf 1026906483658555403)) (node (node (lf 12013887651) (lf 864793390150582330) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 138001058627616) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905573990584) (lf 828750302298767380) (lf 136905573990584) (lf 136905573990584)) (lf 136349911810076))) (node (node (node (lf 319495) (lf 1117002666804314152) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1008926169741606998) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350227) (lf 134702926594110) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260715) (lf 7305703377987562766374) (lf 3260715) (lf 3260715))) (node (node (lf 12282159251) (lf 9150620983040286703660) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 1103512759717183496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 127008828350631) (lf 5903624711100845686792) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 8781541996272953114686) (lf 3457381) (lf 3457381))) (node (node (lf 6936696433977169445004) (lf 15435907174) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 1103475377260806166) (lf 125908377182341) (lf 125908377182341)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059)) (lf 15301640203)) (node (node (lf 56628540153895) (lf 8486529196882861523002) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1103475378200330276) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652350) (lf 6494001593950499291158) (lf 210014640652350) (lf 210014640652350)) (lf 8265042150715703230492))) (node (node (node (lf 3020136461) (lf 1035953265466703912) (lf 3020136461) (lf 3020136461)) (node (lf 3959873587) (lf 1117012562409242714) (lf 3959873587) (lf 3959873587)) (node (lf 1008927827197329564) (lf 1103500668712976446) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440955) (lf 7453376409769309945894) (lf 3440955) (lf 3440955))) (node (node (lf 14563844233) (lf 12482953274) (lf 14563844233) (lf 14563844233)) (node (lf 4228341815) (lf 1130500272888872972) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738633) (lf 7305649318299359805448) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342703) (lf 972886378143219782) (lf 3342703) (lf 3342703))) (node (node (lf 999903581619568790) (lf 8043645207327418089526) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13423403202) (lf 1103469879971020826) (lf 13423403202) (lf 13423403202)) (node (lf 1859763) (lf 828752500785184780) (lf 1859763) (lf 1859763)) (lf 981894675969933323)) (node (node (lf 57727649128487) (lf 1008911876090413120) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544308436063486623812) (lf 134701181108260) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 7010528444612839030810) (lf 3178761) (lf 3178761)) (lf 900814488306286632)))) (node (node (node (node (lf 1597573) (lf 864791188308672552) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1026930672914841672) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603593) (lf 134701315325990) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 1071944679627227168) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 7379517379178834346028) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1130485978969063432) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 1103512763877933126) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 7969849220534656024624) (lf 3457357) (lf 3457357))) (node (node (lf 10537361555) (lf 126457259802696) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305052832) (lf 1103469879568367636) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1941613) (lf 7305766411889671651336) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 138003608715290) (lf 13490512009) (lf 13490512009)) (node (lf 16712130791) (lf 999917873928011788) (lf 16712130791) (lf 16712130791)) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 105558888153128) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 116555346788436) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368585) (lf 138000118644778) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 891813892295540772) (lf 3195173) (lf 3195173))) (node (node (lf 14295474325) (lf 9150539918246993887276) (lf 14295474325) (lf 14295474325)) (node (lf 136352328261814) (lf 1103489669972656136) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 16846143592) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473755) (lf 1071965575314260038) (lf 3473755) (lf 3473755))) (node (node (lf 1279039888305635340) (lf 123159932829786) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 134705073782804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958118) (lf 6051198665889813790732) (lf 1958118) (lf 1958118)) (lf 5771689995)) (node (node (lf 55528357437477) (lf 8265042167208377647162) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663170) (lf 1130511269347491872) (lf 1663170) (lf 1663170)) (node (lf 2056429) (lf 7969714097152671875092) (lf 2056429) (lf 2056429)) (lf 7822239228152575868956))) (node (node (node (lf 9740205138888510980100) (lf 1035944469373550632) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1026943867054456918) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 138001998348358) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325))) (node (node (lf 10134659209) (lf 109963377180726) (lf 10134659209) (lf 10134659209)) (node (lf 12685107373) (lf 1103464381473275916) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720846534) (lf 6493929528659879837704) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408231) (lf 972881980096708670) (lf 3408231) (lf 3408231))) (node (node (lf 8117414155484147122316) (lf 7379535399074901999670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 1103486372377247766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056437) (lf 7010456379322219577356) (lf 2056437) (lf 2056437)) (lf 837769590141796363)) (node (node (lf 88859811120685952419553286) (lf 7822320312737077985344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 134702523777060) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 891795196571336726) (lf 3187075) (lf 3187075)) (lf 954848888681562140))) (node (node (node (lf 10470137988) (lf 1117019159478976552) (lf 10470137988) (lf 10470137988)) (node (lf 12282388627) (lf 1035953265735155812) (lf 12282388627) (lf 12282388627)) (node (lf 23623114840) (lf 134702925938750) (lf 23623114840) (lf 23623114840)) (node (lf 3244351) (lf 8781559997477323096102) (lf 3244351) (lf 3244351))) (node (node (lf 14564139169) (lf 12483117114) (lf 14564139169) (lf 14564139169)) (node (lf 12953575607) (lf 1103489670241091596) (lf 12953575607) (lf 12953575607)) (node (lf 13282196222757368004680) (lf 6494001586253917896712) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424627) (lf 999917878088761418) (lf 3424627) (lf 3424627))) (node (node (lf 1297071879269613584) (lf 864791191127326774) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 15436669122) (lf 1103473178505953306) (lf 15436669122) (lf 15436669122)) (node (lf 991349) (lf 747674510937079820) (lf 991349) (lf 991349)) (lf 116555346771979)) (node (node (lf 57727112224777) (lf 9150566950839874437184) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530437) (lf 1103475378334548006) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7453340374375221149722) (lf 3293449) (lf 3293449)) (lf 1026915279751708712))))) (node (node (node (node (node (lf 155653) (lf 12885426216) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 1026926275271098432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406084) (lf 1130507971215212582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 828753601639006240) (lf 3260685) (lf 3260685))) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (node (lf 34638307680279) (lf 137999716098084) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101321433) (lf 1103500669115629636) (lf 15101321433) (lf 15101321433)) (node (lf 3440961) (lf 828759099868315690) (lf 3440961) (lf 3440961))) (node (node (lf 972878684649324680) (lf 119859653066816) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926223028272) (lf 122055186882572) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030211084331) (lf 999890385868472328) (lf 61030211084331) (lf 61030211084331)) (node (lf 3449251) (lf 130856782774376) (lf 3449251) (lf 3449251))) (node (node (lf 12953329821) (lf 8412616117599299239990) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 134702523695130) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007253) (lf 765688909446594572) (lf 2007253) (lf 2007253)) (lf 119853881704459))) (node (node (node (lf 1089541) (lf 1035927976698888232) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 8412724213885960978504) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332287332425) (lf 134702523826218) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 999890387747520548) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 7379562415175108132908) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1103472077786349576) (lf 100617327796375) (lf 100617327796375)) (node (lf 59930430971973) (lf 134705074225226) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473749) (lf 122057602695216) (lf 3473749) (lf 3473749))) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 1130494775867523092) (lf 5033730115) (lf 5033730115)) (node (lf 7315693613) (lf 7969876220142187741192) (lf 7315693613) (lf 7315693613)) (lf 3441023)) (node (node (lf 11208532131) (lf 7379562422871689527354) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 1130493677161185312) (lf 14564270217) (lf 14564270217)) (node (lf 13872496543863466164312) (lf 828747003763834900) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 105560230330408) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 8486511196778003169364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1117015867454554312) (lf 1130514568956166192) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260711) (lf 999910178957115428) (lf 3260711) (lf 3260711))) (node (node (lf 47832446984211) (lf 981879283881033772) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414164371814629402) (lf 1130514566271811592) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029942616103) (lf 5682227753418909384712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 7305793463174249873470) (lf 3408225) (lf 3408225))) (node (node (lf 103914386186389) (lf 125359358771296) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778691653) (lf 1130488178931875862) (lf 6778691653) (lf 6778691653)) (node (lf 974965) (lf 7010429357724455305228) (lf 974965) (lf 974965)) (lf 12214255627)) (node (node (lf 94569074278532) (lf 1026922976333447226) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315480589) (lf 134705073881120) (lf 7315480589) (lf 7315480589)) (node (lf 2007229) (lf 101165002719252) (lf 2007229) (lf 2007229)) (lf 7822257242551085383708))) (node (node (node (lf 13422895236) (lf 126450683002920) (lf 13422895236) (lf 13422895236)) (node (lf 91880723694654925561987088) (lf 125351439925334) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9224371956382669815962) (lf 16443179112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260721) (lf 122058140074022) (lf 3260721) (lf 3260721))) (node (node (lf 12416376969) (lf 125356540198966) (lf 12416376969) (lf 12416376969)) (node (lf 864795044787617948) (lf 1130491476795719692) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870067985174806694) (lf 6051252706886319079432) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 7969885260326791331908) (lf 3359083) (lf 3359083))) (node (node (lf 1826977) (lf 8412553067204515938358) (lf 1826977) (lf 1826977)) (node (lf 56630687899719) (lf 1130514567211335702) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 6125039685380314759180) (lf 2023651) (lf 2023651)) (lf 981886979388424203)) (node (node (lf 126456052375714) (lf 900825485704495168) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916739) (lf 1103490771363348516) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675)) (lf 1116978477548617756)))) (node (node (node (node (lf 548875) (lf 14630469672) (lf 548875) (lf 548875)) (node (lf 102815948431523) (lf 8265096218100487585864) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834291348) (lf 1103492970520854566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 792721502327144480) (lf 3244303) (lf 3244303))) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 138002266234954) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272225) (lf 1103512763743715396) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 122058140106794) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 12885770304) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421881) (lf 137998105378828) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 15101075617) (lf 8486457137089800208438) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 1103489671180615706) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 855785093665898508) (lf 8121147447) (lf 8121147447)) (lf 10469310492))) (node (node (node (lf 4630585349) (lf 102260353220648) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 9150611991234194735176) (lf 97318390292645) (lf 97318390292645)) (node (lf 103972048137830297584173128) (lf 1103490771766001706) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3473693) (lf 765702103586127908) (lf 3473693) (lf 3473693))) (node (node (lf 14161240211) (lf 7822320301741961707564) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1103475376321282056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076773038304280612) (lf 1103512764146368586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490135) (lf 122058542874686) (lf 3490135) (lf 3490135))) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161584323) (lf 134702523645972) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 999917873659576328) (lf 15906676909) (lf 15906676909)) (lf 10469212171)) (node (node (lf 11476983971) (lf 8265006138411358617658) (lf 11476983971) (lf 11476983971)) (node (lf 7181295691) (lf 1130496975696117792) (lf 7181295691) (lf 7181295691)) (node (lf 136905708437720) (lf 7969687075554907602964) (lf 136905708437720) (lf 136905708437720)) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 981894675969933352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 1026937270387376212) (lf 3288719399) (lf 3288719399)) (node (lf 190221619183642) (lf 138000521297968) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162411) (lf 828755801064947750) (lf 3162411) (lf 3162411))) (node (node (lf 1252047979033059334) (lf 1026915280154820652) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 105015911211163) (lf 138003608567816) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214755541699262988326) (lf 999876092217098248) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375461) (lf 7969885257028256448574) (lf 3375461) (lf 3375461))) (node (node (lf 121506840682637) (lf 126459138850916) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377215173) (lf 1130493676490096662) (lf 125908377215173) (lf 125908377215173)) (node (lf 974931) (lf 7969660049559096819724) (lf 974931) (lf 974931)) (lf 14227767307)) (node (node (lf 1026915284114751620) (lf 981886980462428218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182526178525196) (lf 1130534359092019232) (lf 182526178525196) (lf 182526178525196)) (node (lf 1126034063100707004) (lf 972858890352525332) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 8043645193033766928412))) (node (node (node (lf 614411) (lf 1035951066443415592) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 9150593986731289870426) (lf 12953460909) (lf 12953460909)) (node (lf 15101305045) (lf 1130512370872401982) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 7969849215037097885734) (lf 3522871) (lf 3522871))) (node (node (lf 12416458901) (lf 105565599039546) (lf 12416458901) (lf 12416458901)) (node (lf 4362592315) (lf 1130494775330652172) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755017) (lf 6125057697579801018376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506539) (lf 909835983359918150) (lf 3506539) (lf 3506539))) (node (node (lf 1564823) (lf 7379562420672666271798) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768226848774) (lf 134700241584150) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056403) (lf 7305631306099873546252) (lf 2056403) (lf 2056403)) (lf 105558888153099)) (node (node (lf 22542605918217) (lf 8265096213702441074752) (lf 22542605918217) (lf 22542605918217)) (node (lf 981901281160872082) (lf 1103500666968145956) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251)) (lf 1116978477548781596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 868392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 9150539933640156676168) (lf 102266125508770) (lf 102266125508770)) (node (lf 12618104419557713788950) (lf 122056931713062) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211543) (lf 891800694129475616) (lf 3211543) (lf 3211543))) (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 1130480481410842632) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181475939) (lf 138003609075782) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 891806191687614506) (lf 3293511) (lf 3293511))) (node (node (lf 10404368996933625331722) (lf 119860189937736) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115288670369) (lf 1130485979774369812) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355938164705535279146) (lf 855785093397463048) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3416479)) (node (node (lf 15101075617) (lf 8486484158687564480566) (lf 15101075617) (lf 15101075617)) (node (lf 119310502125765) (lf 1103500666297057306) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 7453367388276404027404) (lf 7986798679) (lf 7986798679)) (lf 1026906483658653724))) (node (node (node (lf 2483200005) (lf 102261695397928) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 1008922871206690900) (lf 103915728511141) (lf 103915728511141)) (node (lf 136904298930389) (lf 1103500667370799146) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 792723701350400036) (lf 3211553) (lf 3211553))) (node (node (lf 14295408787) (lf 954857684774584364) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 138001058430984) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307497435301) (lf 134704670769240) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 107764488405060) (lf 3359067) (lf 3359067))) (node (node (lf 15944730714125) (lf 15435874390) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1130512368053829652) (lf 15235342531) (lf 15235342531)) (node (lf 7449960527) (lf 5534689831825006821388) (lf 7449960527) (lf 7449960527)) (lf 85769020735499)) (node (node (lf 15235113123) (lf 9150449853951027707962) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1103486373048336416) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056411) (lf 7010483405318030360596) (lf 2056411) (lf 2056411)) (lf 6863008536317934354460))) (node (node (node (lf 581639) (lf 116554004594728) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1026940568519524438) (lf 4228243499) (lf 4228243499)) (node (lf 122610379350219) (lf 138001461477438) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 7969786164642314584102) (lf 3309867) (lf 3309867))) (node (node (lf 1499287) (lf 1116987273641803820) (lf 1499287) (lf 1499287)) (node (lf 9224218816401005428890) (lf 1130534357481406472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805726941351) (lf 999880490263674888) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 7969903271426765963326) (lf 3506533) (lf 3506533))) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276696404162) (lf 1130496975025029142) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987)) (lf 15435874315)) (node (node (lf 88858040197222780681601030) (lf 1026922976736215098) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1843401) (lf 1130496975964553252) (lf 1843401) (lf 1843401)) (node (lf 25636552766) (lf 828753600967917590) (lf 25636552766) (lf 25636552766)) (lf 8412616103305648078876))) (node (node (node (lf 80999653353768227677749252) (lf 125351439925288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405347) (lf 8486529217773582450784) (lf 3691405347) (lf 3691405347)) (node (lf 15101321435) (lf 1130522266477199422) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 999907980068044838) (lf 3473723) (lf 3473723))) (node (node (lf 14564139157) (lf 119859250413626) (lf 14564139157) (lf 14564139157)) (node (lf 11732417495893935570990) (lf 134702523580428) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66527500738601) (lf 7969732104954111623176) (lf 66527500738601) (lf 66527500738601)) (node (lf 3482023) (lf 122059079090246) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 8265006136212335362102) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 1130491477735243802) (lf 126457260597442) (lf 126457260597442)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691)) (lf 116554004594699)) (node (node (lf 57727112241161) (lf 1026926274868330560) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308436063486623764) (lf 137999715991588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 7453250302382673575962) (lf 3211529) (lf 3211529)) (lf 954857684640038952)))) (node (node (node (node (lf 1335443) (lf 900819985864507432) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1035937872303800392) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 137999850209318) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 7084387488397454164012) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1103466580228128776) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 1130534361642156102) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 855780693203468336) (lf 3490125) (lf 3490125))) (node (node (lf 12550643867) (lf 13422641224) (lf 12550643867) (lf 12550643867)) (node (lf 869299194036617376) (lf 1130491477332590612) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315742821) (lf 7969849198544423469064) (lf 7315742821) (lf 7315742821)) (lf 3539325)) (node (node (lf 2886000675) (lf 1026920777712959542) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 134700510019610) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130743) (lf 972854492306014220) (lf 16712130743) (lf 16712130743)) (lf 7822194192156302082076))) (node (node (node (lf 11074084997) (lf 981890277923356712) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1117009263874195540) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711885013) (lf 1103512761998884906) (lf 16711885013) (lf 16711885013)) (node (lf 3227941) (lf 101166076461092) (lf 3227941) (lf 3227941))) (node (node (lf 14295408773) (lf 1008900880974135340) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1130511267736879112) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 138004683014254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 122060287705176) (lf 3490139) (lf 3490139))) (node (node (lf 1279038238836817932) (lf 125358956118106) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 138003608666132) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 6124985642184786214924) (lf 1958125) (lf 1958125)) (lf 11543085067)) (node (node (lf 10773096719422698307588) (lf 8412616119798322495546) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1786059) (lf 1130512368859136032) (lf 1786059) (lf 1786059)) (node (lf 2056413) (lf 999889287162134548) (lf 2056413) (lf 2056413)) (lf 8043600157037493141532))) (node (node (node (lf 79791760605864921497911300) (lf 116555346772008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 1035951066443415638) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675210) (lf 138002266783818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522861) (lf 882806693175001126) (lf 3522861) (lf 3522861))) (node (node (lf 12416376981) (lf 116560447045686) (lf 12416376981) (lf 12416376981)) (node (lf 12685107357) (lf 1130485979237498892) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365720846502) (lf 7305586267904576503816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424615) (lf 8781623061066245931070) (lf 3424615) (lf 3424615))) (node (node (lf 8117414157133615890572) (lf 7822257256844736544822) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 1130507970141470742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007267) (lf 7231817308207136849932) (lf 2007267) (lf 2007267)) (lf 864791188308672523)) (node (node (lf 88859811120685952352403462) (lf 900825484362317888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 138001058660388) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 972859989864153110) (lf 3195139) (lf 3195139)) (lf 8412670146501176623132))) (node (node (node (lf 11543879812) (lf 136347495776296) (lf 11543879812) (lf 11543879812)) (node (lf 12550824099) (lf 9150621013826612281444) (lf 12550824099) (lf 12550824099)) (node (lf 193520556769312) (lf 138001460822078) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277119) (lf 999917875672842278) (lf 3277119) (lf 3277119))) (node (node (lf 14564139145) (lf 136351925076026) (lf 14564139145) (lf 14564139145)) (node (lf 12819325111) (lf 891789699885613068) (lf 12819325111) (lf 12819325111)) (node (lf 13282128667113555558440) (lf 828753600028393480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3252619) (lf 122059347525706) (lf 3252619) (lf 3252619))) (node (node (lf 1297089471455658000) (lf 9150449851752004452406) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1646665) (lf 1130494776270176282) (lf 1646665) (lf 1646665)) (node (lf 958565) (lf 828755799320117260) (lf 958565) (lf 958565)) (lf 119852807929867)) (node (node (lf 57727649128457) (lf 8412724209487914467392) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 1130496976098770982) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 891797395594592282) (lf 3326217) (lf 3326217)) (lf 1035922479140667432))))) (node (node (node (node (node (lf 286725) (lf 13422362664) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1035933474525855808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 1103489671985922086) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 7010510433512864399392) (lf 3293453) (lf 3293453))) (node (node (lf 647215) (lf 116559775957036) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 137999850315814) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321377) (lf 134705074176068) (lf 15101321377) (lf 15101321377)) (node (lf 3473729) (lf 7969786166841337839658) (lf 3473729) (lf 3473729))) (node (node (lf 972878685320429704) (lf 123158187999296) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223028256) (lf 134705073717260) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930564976683) (lf 747672311913824264) (lf 59930564976683) (lf 59930564976683)) (lf 3473785)) (node (node (lf 15100813469) (lf 9150485880549023481910) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 138001058578458) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 828759097855049740) (lf 2023543) (lf 2023543)) (lf 123152416636939))) (node (node (node (lf 872488965) (lf 100062672109608) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 9150593976835685220424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769429) (lf 138001058709546) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 747687705076613156) (lf 3293467) (lf 3293467))) (node (node (lf 10403111059) (lf 8265006130714777223212) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1130493675550572552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731139018789) (lf 138003609108554) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 882809992917844030) (lf 3490133) (lf 3490133))) (node (node (lf 12550627475) (lf 125358553464916) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 1103475377126588436) (lf 5033746499) (lf 5033746499)) (node (lf 892973) (lf 882780300735184904) (lf 892973) (lf 892973)) (lf 3473791)) (node (node (lf 11476967587) (lf 7822284280641524072506) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 1103473178908606496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1693419988264583272) (lf 7010456383720266088468) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 10469687324))) (node (node (node (lf 11074183301) (lf 1116998268757737512) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1008922871877861460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794139) (lf 1103500667773452336) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 999917875538624548) (lf 3309863) (lf 3309863))) (node (node (lf 1252030384766599174) (lf 9150566939844758159404) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1414164371814563866) (lf 1103500665089097736) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731273252903) (lf 5903588682303826657288) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 7969876249829001691198) (lf 3440993) (lf 3440993))) (node (node (lf 103914386186381) (lf 126458870415456) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853827) (lf 1103469879702585366) (lf 117111478853827) (lf 117111478853827)) (node (lf 958563) (lf 7231790286609372577804) (lf 958563) (lf 958563)) (lf 12482723851)) (node (node (lf 125355869642914) (lf 102261695627322) (lf 125355869642914) (lf 125355869642914)) (node (lf 182526178574404) (lf 138003608764448) (lf 182526178574404) (lf 182526178574404)) (node (lf 1941725) (lf 855765300040679444) (lf 1941725) (lf 1941725)) (lf 8043618171436002656284))) (node (node (node (lf 106507) (lf 136347495612456) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 1117018059967332438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101305051) (lf 16845832296) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 101166210678822) (lf 3309873) (lf 3309873))) (node (node (lf 14563860617) (lf 126456051843126) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 1103472078054785036) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 6125039683181291503624) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 891820485338775620) (lf 3391851) (lf 3391851))) (node (node (lf 1269911) (lf 8486340043499488362550) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 1103500666028621846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023635) (lf 828750301761896460) (lf 2023635) (lf 2023635)) (lf 1026922976333217803)) (node (node (lf 15436529831) (lf 9150485886046581620800) (lf 15436529831) (lf 15436529831)) (node (lf 14295916691) (lf 1130512369127571492) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391)) (lf 9150566931048665137180)))) (node (node (node (node (lf 286739) (lf 15033172008) (lf 286739) (lf 286739)) (node (lf 102266125508770) (lf 8412670170690432434248) (lf 102266125508770) (lf 102266125508770)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 101165808025632) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 16846143605) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1013431976714764448) (lf 1130514570432561222) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162439) (lf 101166479114282) (lf 3162439) (lf 3162439))) (node (node (lf 50029725442067) (lf 136352327729216) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 1103512759985618956) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830516477995) (lf 7969786148149640167432) (lf 58830516477995) (lf 58830516477995)) (lf 3219847)) (node (node (lf 12953329821) (lf 1026920777310191670) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 1130511268944838682) (lf 57729259970569) (lf 57729259970569)) (node (lf 974951) (lf 101164465848332) (lf 974951) (lf 974951)) (lf 819740897712603164))) (node (node (node (lf 1409392645) (lf 1008908577555300392) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 9150620998433449492552) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691792317210438565960) (lf 1130512369530224682) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490077) (lf 828759099465662500) (lf 3490077) (lf 3490077))) (node (node (lf 7748434236364146507923) (lf 900814489246040108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1130496974085505032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076771388835266596) (lf 1130534361910591562) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178841) (lf 104465953521726) (lf 3178841) (lf 3178841))) (node (node (lf 1286173) (lf 14630469718) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1103486372243030036) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 972852293282758664) (lf 1957999) (lf 1957999)) (lf 954848888546885643)) (node (node (lf 12013854883) (lf 8412580091001303466042) (lf 12013854883) (lf 12013854883)) (node (lf 6107521091) (lf 1130500274231050272) (lf 6107521091) (lf 6107521091)) (node (lf 136905708437688) (lf 6051252713483388846100) (lf 136905708437688) (lf 136905708437688)) (lf 126454307012636))) (node (node (node (lf 73735) (lf 1026930672914726952) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 9150611997831264501844) (lf 4228259887) (lf 4228259887)) (node (lf 190221619118106) (lf 1130534360165761072) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 10256777044238822162438) (lf 9150611975841031946284) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150620029098) (lf 134699302060040) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563297027211302) (lf 630578721601978376) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391845) (lf 999907981678657598) (lf 3391845) (lf 3391845))) (node (node (lf 103914386137229) (lf 15301689444) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 1103473178237517846) (lf 117111478853765) (lf 117111478853765)) (node (lf 974899) (lf 999880490532110348) (lf 974899) (lf 974899)) (lf 704523)) (node (node (lf 125355869642884) (lf 9150566947541339553850) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (node (lf 7986864191) (lf 6125057705276382412822) (lf 7986864191) (lf 7986864191)) (lf 864776897476165660))) (node (node (node (lf 1155085) (lf 123152416636968) (lf 1155085) (lf 1155085)) (node (lf 12886352044) (lf 9150612001129799385178) (lf 12886352044) (lf 12886352044)) (node (lf 15101304989) (lf 909831586185822270) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 855775195645329446) (lf 3359035) (lf 3359035))) (node (node (lf 14563942549) (lf 109963645616186) (lf 14563942549) (lf 14563942549)) (node (lf 4362592311) (lf 1103475376589717516) (lf 4362592311) (lf 4362592311)) (node (lf 66527500754985) (lf 6493992579054663139336) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211631) (lf 8781560015069509140550) (lf 3211631) (lf 3211631))) (node (node (lf 1826967) (lf 7822284278442500816950) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 137998776467478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056371) (lf 7969714092754625363980) (lf 2056371) (lf 2056371)) (lf 981890277923356683)) (node (node (lf 57727112241189) (lf 9150539929242110165056) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 134705073913892) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567)) (lf 11543085096)))) (node (node (node (node (lf 1204357) (lf 16643981352) (lf 1204357) (lf 1204357)) (node (lf 12483649698) (lf 981894675970048072) (lf 12483649698) (lf 12483649698)) (node (lf 1777753) (lf 134705073930278) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 972865487422292000) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 6863008545114027376684) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1103463281693196296) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181492323) (lf 134703462809670) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 855785096081817648) (lf 3342663) (lf 3342663))) (node (node (lf 10404369013426366930954) (lf 123158724870216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 869299194305118384) (lf 1103466581033435156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13355929156955920744490) (lf 101164197412872) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441021)) (node (node (lf 1335331) (lf 8412724203990356328502) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1130522264061280282) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798647) (lf 891789699013197836) (lf 7986798647) (lf 7986798647)) (lf 1035913683047612444))) (node (node (node (lf 4630814725) (lf 1116994970222805032) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1026937269984608340) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272277) (lf 138003608846378) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 855785095276511268) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670547) (lf 8265096202707324796972) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 1103486371437723656) (lf 16711622839) (lf 16711622839)) (node (lf 1099008066820260036) (lf 1103512765085892696) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391835) (lf 122059079745606) (lf 3391835) (lf 3391835))) (node (node (lf 18143888187405) (lf 868438) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1130514567077117972) (lf 14161633475) (lf 14161633475)) (node (lf 7449927759) (lf 5682263784414951669772) (lf 7449927759) (lf 7449927759)) (lf 327691)) (node (node (lf 8338730055520019054755) (lf 7822320309438543102010) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1130507970812559392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056379) (lf 7231844334202947633172) (lf 2056379) (lf 2056379)) (lf 7084369465202851627036))) (node (node (node (lf 1122313) (lf 1008922871206674472) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 119853881704534) (lf 7449468971) (lf 7449468971)) (node (lf 121510733373595) (lf 134703329247300) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 999895885439959078) (lf 3326251) (lf 3326251))) (node (node (lf 12282159251) (lf 102266795671606) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1103463281961631756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 6051207670890045292552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 909831585313407038) (lf 3539301) (lf 3539301))) (node (node (lf 8117414157133615939732) (lf 16643981418) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954873085387358340) (lf 1130500273559961622) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13651122103079349665842) (lf 6125012663782550487052) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 868363)) (node (node (lf 88859811084653856798556166) (lf 1035930175990972474) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1835208) (lf 1103478676735262756) (lf 1835208) (lf 1835208)) (node (lf 25636487230) (lf 999903580947726358) (lf 25636487230) (lf 25636487230)) (lf 8486403079600620503068))) (node (node (node (lf 95118293049477) (lf 1117018059967332392) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 9150612004428334268512) (lf 12550856883) (lf 12550856883)) (node (lf 15034212570) (lf 134705074126910) (lf 15034212570) (lf 15034212570)) (node (lf 3506491) (lf 891803992664358950) (lf 3506491) (lf 3506491))) (node (node (lf 12416458889) (lf 123157785346106) (lf 12416458889) (lf 12416458889)) (node (lf 106115691405495) (lf 138001058463756) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139051561) (lf 999889286356828168) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359091) (lf 1071978770393317446) (lf 3359091) (lf 3359091))) (node (node (lf 53330676293661) (lf 8412580088802280210486) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457260597442) (lf 1103472078994309146) (lf 126457260597442) (lf 126457260597442)) (node (lf 9224480056518695862450) (lf 738667311682322444) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981901273039798283)) (node (node (lf 26940786647049) (lf 8265123235300205346880) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308434414017740820) (lf 1103512761596231716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 909828290133966874) (lf 3227913) (lf 3227913)) (lf 94563771711528)))) (node (node (node (node (lf 1597587) (lf 100061329932328) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 109958277021768) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348809) (lf 1103512761730449446) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 7379535393577343860780) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1130488177992351752) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007363) (lf 1103500669518282826) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 8781505959779352690736) (lf 3375445) (lf 3375445))) (node (node (lf 14698127515) (lf 136352864600136) (lf 14698127515) (lf 14698127515)) (node (lf 869298094524989600) (lf 1103472078591655956) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 893035) (lf 855758702970912776) (lf 893035) (lf 893035)) (lf 3359103)) (node (node (lf 6644097059) (lf 9150611981338590085174) (lf 6644097059) (lf 6644097059)) (node (lf 14564270277) (lf 137999044902938) (lf 14564270277) (lf 14564270277)) (node (lf 16577781943) (lf 1071933684510949388) (lf 16577781943) (lf 16577781943)) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 1008911876090232872) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 981901274113589332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136904298930377) (lf 1130534359763107882) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162407) (lf 8781505953182282924068) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670533) (lf 1026915279752052780) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 1103490769484300296) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099008066820014244) (lf 134706147213416) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539291) (lf 118759604682840) (lf 3539291) (lf 3539291))) (node (node (lf 88521223397525) (lf 126458467762266) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704851525) (lf 134700107366420) (lf 5704851525) (lf 5704851525)) (node (lf 1958065) (lf 6272559594774731063308) (lf 1958065) (lf 1958065)) (lf 837764092583575563)) (node (node (lf 88255274378863047984037892) (lf 8486403096093294919738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14631395522) (lf 1103492970118201376) (lf 14631395522) (lf 14631395522)) (node (lf 2056381) (lf 738671709728833556) (lf 2056381) (lf 2056381)) (lf 8486322014807327686684))) (node (node (node (lf 9740205152082650513412) (lf 1117009263874179112) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 123152416637014) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 134704671424600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801))) (node (node (lf 10805764233) (lf 12214517814) (lf 10805764233) (lf 10805764233)) (node (lf 12953559213) (lf 1103466580496564236) (lf 12953559213) (lf 12953559213)) (node (lf 1071983720075411622) (lf 675614717875765256) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457383) (lf 122058542219326) (lf 3457383) (lf 3457383))) (node (node (lf 1319067) (lf 837769592020877366) (lf 1319067) (lf 1319067)) (node (lf 1026937276696404100) (lf 1103489670912180246) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251)) (lf 864793387331960843)) (node (node (lf 127005875298467) (lf 8265042170506912530496) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 1103486373316771876) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 122055857864726) (lf 3219847) (lf 3219847)) (lf 8486457122796149047324))) (node (node (node (lf 11544002701) (lf 100067101294636) (lf 11544002701) (lf 11544002701)) (node (lf 12550824083) (lf 1117018059967381604) (lf 12550824083) (lf 12550824083)) (node (lf 23623114784) (lf 1130534361105285182) (lf 23623114784) (lf 23623114784)) (node (lf 3350935) (lf 972868785957175334) (lf 3350935) (lf 3350935))) (node (node (lf 828750302433935496) (lf 109964048269376) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105565935583414) (lf 1130512367516958732) (lf 105565935583414) (lf 105565935583414)) (node (lf 13282196222757367775272) (lf 7010510420318724866056) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375481) (lf 1071967769371410506) (lf 3375481) (lf 3375481))) (node (node (lf 10625756967207516209168) (lf 7822320307239519846454) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964805) (lf 1103475377529241626) (lf 48933166964805) (lf 48933166964805)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549)) (lf 7114244107)) (node (node (lf 10920940892388331929636) (lf 1008911876761583680) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510599237829) (lf 1130500274633703462) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 6125057710773940551712) (lf 3178765) (lf 3178765)) (lf 94565113888808))))) (node (node (node (node (node (lf 548869) (lf 14227767336) (lf 548869) (lf 548869)) (node (lf 90068884532267570048622602) (lf 954873077937373256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9002984002601856041108) (lf 1103490771497566246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 747685506053357600) (lf 3162383) (lf 3162383))) (node (node (lf 9961593105863934033926) (lf 11543429164) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 65425170161687) (lf 138000118751274) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305049) (lf 138003609059396) (lf 15101305049) (lf 15101305049)) (node (lf 3506497) (lf 792726999885283370) (lf 3506497) (lf 3506497))) (node (node (lf 972878685320413320) (lf 125357211287616) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1441187619047604256) (lf 138003608600588) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076801099) (lf 828759097586614280) (lf 61030076801099) (lf 61030076801099)) (lf 3506553)) (node (node (lf 1581217) (lf 8043735279319965663286) (lf 1581217) (lf 1581217)) (node (lf 57729259986953) (lf 1103486372645683226) (lf 57729259986953) (lf 57729259986953)) (node (lf 991351) (lf 7969786150348663422988) (lf 991351) (lf 991351)) (lf 1117015860944044043))) (node (node (node (lf 1409359877) (lf 864793387331960872) (lf 1409359877) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 8486529204579442917448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865737) (lf 1130507971483648042) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 828755800930730020) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 8486367059599694495788) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1103473177297993736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 59930162274341) (lf 134703731245130) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359063) (lf 891817192172601406) (lf 3359063) (lf 3359063))) (node (node (lf 14698373275) (lf 126458065109076) (lf 14698373275) (lf 14698373275)) (node (lf 13356277955) (lf 1130496974890811412) (lf 13356277955) (lf 13356277955)) (node (lf 1941733) (lf 7969885227341442498568) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 12013838499) (lf 864793388808405050) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1130494776672829472) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583256) (lf 7231817312605183361044) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119857237147676))) (node (node (node (lf 13221666949) (lf 954873077803057192) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 9150593983432754987092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033349713947) (lf 134705074012208) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 972867686445547556) (lf 3326247) (lf 3326247))) (node (node (lf 1252047976952643590) (lf 9150593961442522431532) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105016045559963) (lf 1130522262853320712) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 999906882167013438) (lf 3490145) (lf 3490145))) (node (node (lf 121506572230797) (lf 15033253984) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 958547) (lf 7305577262904345001996) (lf 958547) (lf 958547)) (lf 12885426187)) (node (node (lf 1026915284114751620) (lf 1116994970223034426) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182526178574348) (lf 134700912672800) (lf 182526178574348) (lf 182526178574348)) (node (lf 1941693) (lf 7453367392674450538516) (lf 1941693) (lf 1941693)) (lf 837755299711893532))) (node (node (node (lf 221195) (lf 1117012562409111592) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 1117019159478976598) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853205) (lf 134706147819630) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183))) (node (node (lf 14564139159) (lf 12214681654) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 1130493675819008012) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273498697) (lf 6493974564656153624584) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 999917877686108228) (lf 3441003) (lf 3441003))) (node (node (lf 1564827) (lf 837769593363054646) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 134705073799190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 7010483400919983849484) (lf 2023603) (lf 2023603)) (lf 102261695397895)) (node (node (lf 126456052375714) (lf 954868679890862144) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698569923) (lf 1103492970386636836) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 7231844337501482516506) (lf 3293443) (lf 3293443)) (lf 8486529180390187106332)))) (node (node (node (node (lf 548883) (lf 15301640232) (lf 548883) (lf 548883)) (node (lf 11544125602) (lf 8486457146985404858440) (lf 11544125602) (lf 11544125602)) (node (lf 47834326425623) (lf 1103500667102363686) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 855771897110446112) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 138004682154094) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1859683) (lf 1103500669249847366) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7969849217236121141290) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389089) (lf 1130534357749841932) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355938164705535475786) (lf 999895883426693128) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375485)) (node (node (lf 15100813469) (lf 1116992771199778870) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745161) (lf 1130512368456482842) (lf 57730333745161) (lf 57730333745161)) (node (lf 974935) (lf 7453340366678639755276) (lf 974935) (lf 974935)) (lf 900805692213231644))) (node (node (node (lf 2483134469) (lf 1026922976333217832) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 1117002666804592712) (lf 103915460059301) (lf 103915460059301)) (node (lf 12691900403601495457864) (lf 1103492970789290026) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 7305703376888051138596) (lf 3522845) (lf 3522845))) (node (node (lf 1220629) (lf 8486403088396713525292) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1130500272620437512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304034852) (lf 134705074339928) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277145) (lf 1071961177267748926) (lf 3277145) (lf 3277145))) (node (node (lf 18143888236565) (lf 15033172054) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1130507970007253012) (lf 13624729795) (lf 13624729795)) (node (lf 7449960551) (lf 122054918340616) (lf 7449960551) (lf 7449960551)) (lf 85767678558219)) (node (node (lf 15235080355) (lf 8486367067296275890234) (lf 15235080355) (lf 15235080355)) (node (lf 7181393995) (lf 134702523744288) (lf 7181393995) (lf 7181393995)) (node (lf 1121531563521802424) (lf 6125039689778361270292) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 10469851164))) (node (node (node (lf 188423) (lf 1035937872303685672) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1117009263874359380) (lf 7449485359) (lf 7449485359)) (node (lf 1558295504352788506) (lf 104465953628222) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 7010555472807673069606) (lf 3244331) (lf 3244331))) (node (node (lf 1237139) (lf 1035922479409578028) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029082) (lf 137997836943368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526567) (lf 5682263782215928414216) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 891817186803892286) (lf 3424613) (lf 3424613))) (node (node (lf 121506572181645) (lf 136354743648356) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 1130494776001740822) (lf 125907571875973) (lf 125907571875973)) (node (lf 811091) (lf 666609717644263436) (lf 811091) (lf 811091)) (lf 14630469643)) (node (node (lf 1368103) (lf 1008908578226700346) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1130494776941264932) (lf 7449731147) (lf 7449731147)) (node (lf 25636552814) (lf 6493992586751244533782) (lf 25636552814) (lf 25636552814)) (lf 7822320292945868685340))) (node (node (node (lf 1946263557) (lf 1117015860944044072) (lf 1946263557) (lf 1946263557)) (node (lf 1466419) (lf 1035947768177016922) (lf 1466419) (lf 1466419)) (node (lf 14832803997) (lf 1130514569895690302) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 8781505954281794551846) (lf 3391803) (lf 3391803))) (node (node (lf 12416360585) (lf 116560715481146) (lf 12416360585) (lf 12416360585)) (node (lf 34638576148527) (lf 1130496974353940492) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273269289) (lf 828752500516749320) (lf 57731273269289) (lf 57731273269289)) (node (lf 3285391) (lf 999917877820325958) (lf 3285391) (lf 3285391))) (node (node (lf 1827007) (lf 864791189785149494) (lf 1827007) (lf 1827007)) (node (lf 127007083520195) (lf 1130534358420930582) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859795) (lf 6125057699778824273932) (lf 1859795) (lf 1859795)) (lf 1008911876090232843)) (node (node (lf 26940786663433) (lf 981890277923536960) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 138003608797220) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 828755800259641370) (lf 3383707) (lf 3383707)) (lf 864785690750451752)))) (node (node (node (node (lf 1335429) (lf 837769590141796392) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1008916274136924232) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 138003608813606) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 122056528953376) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 7084369473998944649260) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1103464381204840456) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 138001997692998) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 101166881767472) (lf 3195211) (lf 3195211))) (node (node (lf 10404369013426299748362) (lf 125357748158536) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 869299194305118368) (lf 1130488178797658132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13355938164155175485482) (lf 7231979435594699227144) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473789)) (node (node (lf 2617548835) (lf 8486511180285328752694) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 134705073831962) (lf 14564270279) (lf 14564270279)) (node (lf 7986667575) (lf 999910177346502668) (lf 7986667575) (lf 7986667575)) (lf 1116978477548240924))) (node (node (node (lf 9463472261) (lf 900825483422728232) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 1035944469373567060) (lf 103915728511117) (lf 103915728511117)) (node (lf 136903762026697) (lf 134701583761450) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 882806693040783396) (lf 3277089) (lf 3277089))) (node (node (lf 10537312389) (lf 8412670155297269645356) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 1130507969201946632) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 16443490408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 108864000032838) (lf 3440987) (lf 3440987))) (node (node (lf 1279039888305635348) (lf 16643981398) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 1103500665894404116) (lf 15235375299) (lf 15235375299)) (node (lf 13503516619794991923246) (lf 5903624713299868942348) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 102258474024971)) (node (node (lf 1351717) (lf 900822185827434554) (lf 1351717) (lf 1351717)) (node (lf 14631395522) (lf 1103489671583268896) (lf 14631395522) (lf 14631395522)) (node (lf 25502318700) (lf 7305631310497920057364) (lf 25502318700) (lf 25502318700)) (lf 7379517370382741323804))) (node (node (node (lf 9740061023700435124228) (lf 1026937269984591912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 1117012562409111638) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 134703463465030) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 792724800862027814) (lf 3391789) (lf 3391789))) (node (node (lf 10805764245) (lf 105565330604086) (lf 10805764245) (lf 10805764245)) (node (lf 12953559227) (lf 1130484879725854732) (lf 12953559227) (lf 12953559227)) (node (lf 135805189808295) (lf 6124994647185017716744) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 999917877283455038) (lf 3359079) (lf 3359079))) (node (node (lf 8117414157133615939724) (lf 7084387493895012302902) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026930679425286276) (lf 134702523662358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023669) (lf 828747003226963980) (lf 2023669) (lf 2023669)) (lf 16643981323)) (node (node (lf 88859811120682653817520134) (lf 1116994970223198266) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1130500274499485732) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 855766399552307222) (lf 3162371) (lf 3162371)) (lf 9150485866255372320796))) (node (node (node (lf 94568470126724) (lf 126450951569448) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388643) (lf 1117015860944126048) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 138003609010238) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 909818391173873702) (lf 3522875) (lf 3522875))) (node (node (lf 14563942537) (lf 125356808634426) (lf 14563942537) (lf 14563942537)) (node (lf 12953575611) (lf 1130507969470382092) (lf 12953575611) (lf 12953575611)) (node (lf 66527500509225) (lf 738665112659066888) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391859) (lf 1071965570348154950) (lf 3391859) (lf 3391859))) (node (node (lf 53330676293649) (lf 8486367065097252634678) (lf 53330676293649) (lf 53330676293649)) (node (lf 15436677319) (lf 1130493676758532122) (lf 15436677319) (lf 15436677319)) (node (lf 2007157) (lf 828753600296828940) (lf 2007157) (lf 2007157)) (lf 1026937269984591883)) (node (node (lf 57727649128485) (lf 8412697187890150195264) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308436063486509076) (lf 1130534359360454692) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 101165405372442) (lf 3260681) (lf 3260681)) (lf 1008900880973791272)))) (node (node (node (node (lf 1597603) (lf 1008906378532012072) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8412697192288196706376) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769431) (lf 1130534359494672422) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 7305658340891777351716) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 8486340038001930223660) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 1103469878763061256) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007331) (lf 1130522267282505802) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 891809490222497840) (lf 3391829) (lf 3391829))) (node (node (lf 102814874558611) (lf 14227783764) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 1130493676355878932) (lf 1597507) (lf 1597507)) (node (lf 7315742765) (lf 8781505937789120135176) (lf 7315742765) (lf 7315742765)) (lf 3383707)) (node (node (lf 3422904355) (lf 1035927976967716918) (lf 3422904355) (lf 3422904355)) (node (lf 13490495625) (lf 1130534358689366042) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 6051225691885624573972) (lf 2039929) (lf 2039929)) (lf 105563585773596))) (node (node (node (lf 10000375941) (lf 1026926274868150312) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 9150566961834990714964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950553) (lf 1130507971886301232) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 882795693897973796) (lf 3211559) (lf 3211559))) (node (node (lf 954848892909928580) (lf 1116987273641639980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1130512367248523272) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 138004682096744) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 14899675240) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682651) (lf 14630600794) (lf 121506840682651) (lf 121506840682651)) (node (lf 6778593349) (lf 1130534358286712852) (lf 6778593349) (lf 6778593349)) (node (lf 1941681) (lf 6493920523659648335884) (lf 1941681) (lf 1941681)) (lf 864785690750451723)) (node (node (lf 125905692565667) (lf 9150485882748046737466) (lf 125905692565667) (lf 125905692565667)) (node (lf 14631395522) (lf 1130514567882424352) (lf 14631395522) (lf 14631395522)) (node (lf 2007277) (lf 828753600833699860) (lf 2007277) (lf 2007277)) (lf 819740901202378780))) (node (node (node (lf 9740205152083120300038) (lf 123151745466408) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737416622121) (lf 1117015860944044118) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029609626) (lf 16443490488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))) (node (node (lf 12416458903) (lf 119858981978166) (lf 12416458903) (lf 12416458903)) (node (lf 12953559197) (lf 1130488178260787212) (lf 12953559197) (lf 12953559197)) (node (lf 1108012517094375590) (lf 5903651732698609958920) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309929) (lf 1071961172301643838) (lf 3309929) (lf 3309929))) (node (node (lf 1319063) (lf 8043618185729653817398) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1103490770423824406) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 7969687071156861091852) (lf 2007219) (lf 2007219)) (lf 900822184887795723)) (node (node (lf 12215181474) (lf 8412616123096857378880) (lf 12215181474) (lf 12215181474)) (node (lf 5839151123) (lf 1130507971080994852) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 6051252716781923729434) (lf 3227907) (lf 3227907)) (lf 9150539909450900865052))) (node (node (node (lf 94568470126724) (lf 102266124582956) (lf 94568470126724) (lf 94568470126724)) (node (lf 837769598262853778) (lf 137998105485324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 193520556769312) (lf 1103490773510832196) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375425) (lf 122056931606566) (lf 3375425) (lf 3375425))) (node (node (lf 972865490509791368) (lf 116561118134336) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581121) (lf 1130514566540247052) (lf 1581121) (lf 1581121)) (node (lf 13282196222757233557544) (lf 7305658325498614562824) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408249) (lf 122060287049816) (lf 3408249) (lf 3408249))) (node (node (lf 1297089473536073744) (lf 900819986804178998) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 57729259987013) (lf 1130496975293464602) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040053) (lf 7969759128750899150860) (lf 2040053) (lf 2040053)) (lf 1008926169741606923)) (node (node (lf 1400875) (lf 9150593972437638709312) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 134702523793446) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 738678306798600224) (lf 3195149) (lf 3195149)) (lf 1116987273641295912))))))
set_option maxRecDepth 524288 in
private def p28974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec5a18a9d009e405c0fa81ef0c222ddc5bd870b00820a5c0d1865d1712070c1268301042e099a82dc5bd0b7605543f5901120b308d47fc5057a0661a0a82ac47708e9179e32980130d7e179a829c23500f541462d2904f8b6e1bfc3898710a09b1bcc324504b802a00dc824c15b0255410e377860ca06f239c82182f1206d411e2de80e901de0c5a822c16916d11b16362847aa06f40dc821c5b511f141062da830d05f91c7638e86fca06f40dc473503f8b0e169281ec16f173140ee0b48c76a0731c8435ac7130d6940de7b787210e2619bc7f450358a5a1502819c7030e011a7e389869ea0630efc6375029842a309a4bcc2ff0b6a25e4814502d8b6a40b2817c5b511420bac454502d92f226c2815cb7b171215b42b085b516860abc142896712f30bc41758978a0530bb44b350278b1e174a812cc6f079e31f2811d017168540762d985b5013e05040954fe984e20bc4161471d8e3e1c747bc4f1396fe142c5c840b7816e3fa23fbc24904962fea3f9c04f155a30e4616838700bd02de78981610b7a16ec80c816702de40740aa80b901e602dc24690230fe61ffc3fb84251961408e0779023204a07d4567502598360a5c0ef81a317e5408e0fb81fb15522a94810c1a3038540763cc901d1f1e2c1c5cc81311789407e0fd8b9ca03b01f4808d011203a2b5c0978adea03b04d40988b16a0232c6c5b9813315c53c4e80890191e25406e0498ae29e2714b417287ed112615e40f88f12a03316d415b82b505f9405e062809b012e2c5a29ac0510c1a190c043853503b540561028fad810e3eb432650138e16192a808c25d1ffd403e2d98c311e9230b2806c19b098e076a805c1e903de2a92804c635200f1bec2fa50058b662b0c7a48abe9fcb16cc1e783d1181a3d2460440cd809e021c7f280cc8cdb1c7c33650038986131c64b5001812602445504fff8b7215027c9cc0d098e32322ffc70d0bfd3c8e7c982648deb15542db8f230de93ff62f785d29ff715e42f78f789ff3010403b4ff780d201440cd8fc7040a18fe31f8ff58e1a19327f9c0511f8d3fc62de85bb01ba03640aa4fdd8b7a16ec01b803902b117a61e783d11919176631e86450bb217a42f886931fb93fbe30580868bc3021c303860b0bb217842f8868f1fbb3f7402d4fed8df61a3a7f5c05100a630227e6c19504293f1e0cd81d49f8b16cc1dd4fb58b660f3c1e88c431e9231027cfcf49192517763358fc50bba3fa2573c057000603122eecfb51f3e16cc14b816103be05bc00f819503460efc7e38c49009e30d465285dd0432086c5734fc59f8a068c7e64fe982de31827f3c6fb0c293f9630a86fb0c153f8e55981fb18c93f86043860f04ce3f7e2f486649fbb001c1b34fdb8a162d8a7ecc06700d22dfa7ebc1a31fab01040e14fd38a5e223a7e8c70b0c213f3e0278029011e015c7c8c0871f2217c27e2cfc51f9b05bc7e48c609f970eec5df4fc9852e077a311c6ef0c45177612a8069079e142c102864d0bba1824043809317893f1e0b7816b16d13f162de85b91f8608fc00b807a9f8716d47e0c1ab04293efe2da830d1f7b0a5c17e45e58c86179430b80c49f770bfc14082fc9f433e8431e4fb98e1618f27dbc70d0c3d3ed62de85b90b6a090c7d9c2471f63069410a4faf8e161a327d6c70d0c113eae0bc80871f2218c27d4c16702a93e9e30b86ef0c853e9606280571f4718447d0c70b0be13e7e2da82109f3b17a43224f9b8e421b9638986e49f33191404385e90c1d07160e2801703993e5e0cd81d29f2b098c7c9c0870cba3e463858606967f04b40978131167e2c3c7c7c03f00ed3e3664d8f4919593e2e0d181de9f1300647c3c01f03853e1601e8f309f0716347c0c5d10bdf1c742f7870f8e1e16da789c5871e2519ae0b78cba8bdb17b433541af835a06bc2ba4f7f8afe0adc2d64f7d887615fc15b85ae8b5715fc21b85aa9ef7160c2e54f798b0e174a7bbc25d06053dd62cd8f738afe0ad42d64f718b260d8c2084f698b6e11f47b48710835306a40104f6f8b22174a7b6c4410bd53dae23c869f1ed31c4c3614f6788f605cc05c81549ecb15e42d346f98df21552350c7030d413d8e35d86c90ce93d8634e86b38e3e1aca2f5c57f0b550a362f5866905193d7e208869d0d4f1c7c3534f5d8b6a0b3c168827b041d3d6e16f85ca9eb311e4362c7010e061b127abc581096a17142014f558b220bb41454f538afa10641ec83f09ea3005400e83549e9f069c0d28f429e9b3d0c7a5c1a5041d3d2619783be80030014000824b03aa3d1e1328f458c7a1c2c32e42d38b6a0b641694f438b6a0b4a7a0c2dd0b953cfe3488f3d8dde185a79dc57b095e3ce62db86cf0e061c520d4c1a7035215d279bc5ab0b320de22d8c57f0b61122624485ca938b16d44e243b786520eda79ac3911e670c9c1b94f31873e018a797c39906e53cb61cc83709e5716dc18187110e261a02794c2e10b953c9e1d7851d08923c962db86b31e471c7c3874f218356083278fc51d075e144a78ec5790b4a12ac78dc6ff0d9b1c4c3664f19844a3c5e2db86590de61c5a78ac3af089d3c4e2d28f118ba23c3e37e8f0d8e3e1c72785c56f0aca077c26f4f098af2162c2d343e587c60f940104f0787ba11224eecf07083e10844ee4f0793b610a44f84f05883e10844c0483d883e20f22d1c5790b45) (ReplayFast.packedGroup 6 0x1ca80ecc3d207e2fda5f9c04d0e02185c37786510c861834033808f0336094404381db097e09b429c8217040a080c83e8531057e05bc63e468d811e013434680670e02184430b870b0dde17c43068643203a07bc0f581f317ae41845f94bd797ae066c128808703b63ed425f907b8a7231322f2c2ff02e6030c2de85bb02ae179434680670b7a16ec0b980c302ae013434687010c221c2c2f886170dde190c80e81eb03de185437d8621013604b4088906317ae31240ff816f2085418e826906117de2f4c0b7907b17bd4076047804d1636015c125825104b200140148bd703ae413425f853918791a3604780c30d1a2c6c1258251170241345bf468d818607bc0f5906317011796061812d011e030402685b316f6019c04d87010c2e185437786fb0c1a188408881130bca0eec60645e580ce15b42b08c1702de0abc601897905d20ec404340c382d217940618c168baf094c1248c3e81873f0c061904502ba05a40b3804d0b6616d463b8bc5186a023c03482530bae021c303860b0e161bec2fe86310c2a420c06282ff060202540018097189204ac59d826d025a407410b8073160d175e0b490ab1f8a3292061d0450bca05740b48167009a16cc1408c1718ee2f147e1808f186a01a41298f8b17de00a40cc90a71f9e015c2f8870b0d1a175c8558ca51e920efc649801f063e0ca40f38013190e12fc061838106d142ae1e683cf192632ec854c4d50a71429e0b482810bca305c7c58bef03f232e2852c50b1949428e026802b071a0162850c25b1879427e7e185b90a8213546168c41177631ac1298091213b0c04134509b97a63f3c0fc8c38a13313545f281f9192d425e0fa81fb17e542561c08366a10312fc0f045e582d205942f28b689f9b16d47cb81d31f9a2d4a2f2c15d00aa1794840808f20022eb2840c5e502d24204842c1ef18914206842908104ae2c6a7d2c5b51f2e074c7e68baa9637013457386bf0c8a074c00680051f4917968428169009a16d484a908104ae179457386bf0c8a3e5c0e98fcd18692b9e02685f90c322b9a2f2d0952102095c842815d009a023c0448ae3203a413458d8bab012e17947cb509583e605a465c495f8b6616d4175895ea1270eec6525091977e3d245dd508f97e640fc61c508d975640fc5d1508b811e2f22841c04d0b6616d40628179012a420a842d0852089422604386070e16197413450878a7a2dba822c165208942161429080a10704b4095508182ce40ea83fcc3f050a2d5283ec251033601a43068643010e076c25f85310a7232ea83dc09b00d20afc14281110e023f9c3104fb192f226c2329c6bf0ca52f5e2da8bd71f62308283cc299208141de83b8b9ea07f069481f5077857e30f2839c3bf188541be0d282428d2b19f434a504d8b6a08b410850178b6616d480b80c5012a04aa821cc21057e30fa7dec5b51f7940fe2da822b042540f614b83189f93068c7e4502b857e0442382c04d011201cc02c90070c011c0604d80c48c930afc10145a787ba112a0fec0690405073e2b68561206e192c0b29077102640dc837864b0c9241e40ae903d00aa40ac158903f20e607242ac85b90ad212d42c3857902ca073c0fe84f70e02169c20a80ff013e00841a3891a8e031c04381868312160c0c2da82eb11f107f658f81fd209a1c1281fc1fb03de306c5e4829718f60c04485502fa086021a58fc579207d1926325815d20de2a0c3258165169640bc81b82811026013402a85bd0ada15842dc903d1746161c0478167055e073c7e18245047e407412e80ff163e105401380970b4e031438286110de61c2c32485f103fa13dc02c502fa0de192c81b881320f640ac158816717be40bc1368bd704c2242a83dc64b206e41cc0e1907982ca15b42b081a320ef059c157507584c20c22839c5bd0b7616cc2da8015008a0104095907182ba056a837d03d0af2204c0fc81f50c9640dc2da903f0e021c0c341902b056223e4485906d85d60c0a835c54d0ba541760b082a8a07b192c81b902b056a2552815c1650ada15840b382a8a03f1c84337c7130cdd2c5e026808f02f203147f386348c9740ac58b864b207a2a72325c8130c96407c5c0503d81de2e12325d02b162e40dc2b685610c9603bc06c903d0551192e54e864b20562c5c0798b848c972e5482e864aa0d30c9c1b8464b8c962e72833c65320cb1afc302506396ee418611a826c8c9701348158b17206e0a0440981f903e62e145bb8b7b008a068c14d829703862d0c5c480eb042e08d41158b7315be2dfc7ec808f004a094c02c85f10e16184432580c5001a0812815d0370502204c0578b85056240ac06f80f501f22d0c54e8b95009e009c80b86110e1617c480f8b8104da417402c808915be08d45bb81f9173941761c78b9ca05741745c085bd0b7602bc0aa8b85206e0ac43d7901120b22ddc1409063171240ac14d8b431f8609b4027901716fe3f6410b861704a606643779060a05740dc5c282b110262dec81581eb01c62a72831d05d170216f42dd80af02aa2e1481b82b10f5e404482c8b7705020a5c14c8b7b168609b40288197202e085c116861716fe3f64377825120c31944102505d8b7a16ec05781550f5e2dcc2de85bb015e055481b8b850562404482e890b06022e2414c80ff20bf00dc03c505d815e40445b98093206e2e14140881301ce)) (q (ReplayFast.packedGroup 6 0x183c04386410df6193c302853516a6066c15f82090a66421a29ac0c302da2d0c0338163168e023c2da8211209a085c5f98ada8627019c12b85b30b6a3f34322863d0c821afc38586fb0c1e197433c808705e60afc5a982150422007c10b83bf04c62d8c5aa83cf210d01de026856d0ac2030403b8971214e42bc1728257050a0abc29a908b102e423c044831302c619447d28ae30c82413437d8bab0cf20d82189c28501820c4a847c28504ae14d458d50658b660f3c1e8909086270b9406185b502e23184624831305de41944ab481780ee25c485390af050a03042b6856105ca0abc29a908b04ae013412e80911e8a194440b8cba8ca3422c17285bd02c60c64328481780ce095c2da908f186a0afc40b508f8b6616d410a8211003e085c1df8f95079e3292846c21704213d1629c84bf1e8a0762845c0c315e914d606181f3173a07cc0f581ef050a095c0268067216a2eb4845908d03360afc17986790cf61bec37786410a6a076c8478bcaa16b058c7f2508984b201340489088a167092c29c84bf03aa3d167a28268a15f01dc856d0b12159429e03b90a7215e42c60b1816f176942be03b90a721591bde1b9837b00b5155638986f70aa942b663b81611789429e17f897100ee0304061856d0ac20b9414282af15ea19447f29084a0cb019c12b804d0b6a0afc0878c35042a08448268195042e2c1c0e98089004a01cc8328644a10b16d4820c2eb102d3f960f98cb88ca3019c1428257009a058c38086170dde190c3288fa503de07ac5d6908d04da066c15f8bdb842e080a5ebc6fb0c2a1c0257acb9902c62dca4b8c077174e058c60b495f85da2572308c2ed12bd0bbe2d985b512e20bc44d4407785de05bc03b8c1702de184457a86370dde198c8428c49011e092c1344af5811e05e40968af502de030c5cc8131160e2fbc58bc04100f12bd62da8611011e030c0f58b230bea1bec31a866102f22bd45c0824b04c6085c10c821116fd2bd6096816f025e04c46248b071676092c13182171f1d184630882810d1b05bc8208c608c23030c80e861117022e14186868c8c234074047804d00ce026c3808b170c22185c09681310e161bbc34685f10c1a190c5918bd7061a2bd2591c04d03d600a402b4af595ea41645ed42ef80ee023c061804d05de2c8c80e8fe5171230fc04d8701162e184409681310e1631cc57b85f100b241640148bde9fcb0bbc5918077011e05cc02685bd0b6a095c58d81eb03e63f9410890a701361c0458b8615025a04c437d868d0cf20c6417982bf15de41645e950a781862e727f2cb2305de05cc2de868d182309ac18c4b2385de05cc06080c302e201dc047804d16f6300c04d87011fca2c5c30a8aeb025a04bc37d8b230cf23e3c8538bfb04a60d8615f82f285df05cc06080c302e201dc047804d06c22dec6018067013630047f28aeb05de04b40978b231f1e085c8538bfb04a60afc8569059179e03cc01481991822080c327864d0df61c342fa86150c660164063841d02fd42b60618b7b18062fec15f85bd0b6a0c6447550a7842e0134826823117fa2f3c12681f50052098c02b9063a00e1982177cfe515d6030c5bd8077011e16d40bc85e50c6e0bbc15f86ef17f6198c10a8211209a069410b8bfd179e07d41314fe581862dec0338077011e16d409881790bca18dc15f86ef17f6180c1088217004a01ca2f2c09b00ce2b9c088436182e6030c047804d0b7a16ec1428b892052019c04d85e5025a05540ab8fe502f200fc18c86350c6e413437d86ef184e177c2fa86150c1a0944063808720c60164009837b06c20c7c1b88c6aa0c700a48298bde8bcb0a1483140778b6a0bfc03b828105fa17941428fe520c731cc0618173018205c42d990a708ea11dc83150a78046009403c8af6a0c7030c5c4808f009a01642fa86fb0c6a41f40bd50298b6a06540cd902898e705cc06080c302e216cc1bd906318d20e2c639848308e9418e0618b89013605cc0608171011e013483180c70c221c2c318907d02f6420e23b83d4a0fb04bc0988b2f04be2bda831c5b308ea120c639840d20d231aa7f2c0c30b6a0a0417e82851712026c0b980c102e2023c02685b3025a418c0bd86350df617d430a8fe5018e0dec23a848318e610341c58c6b20d231a2831c173018616d414082fd018205c42d990549fcb16f42dd81730186055c09685b505020bf41428b890182023c026805900be00a40f7906320fd2b9e2d9861f0e1a18cc3fbd05502f5179617f85b500ee0a0417e82ed1805097e01f807880ef0bfc04780c1018601342f2868d16f6019c38086110c2e1c2c37785fd0be21834573808700ee2f3c014805703f2306a03bc08f009a097c02b8023004a2bac82c807717fa08c43fb425f81862dec03382ff011e097c5fe905904da2bac10b8bf3804a41f2573c5b30ada15a42b08fe5183e305c29c816f055e300c4af8979076230347a484de8d1b023c061901d0d1a2e045738b77207e2dfc1288b1b03e62e72573c08f018601340f5819716362b9c12c86bf173e1914853468da03a1a34047804d00ce1c0430886170e161bbc2f8860d0c862fcc5788bd7004a07ac02b501d811e07bc1258b1a97e7013438086170dde190c308870b0be2023c5f990831636015c12c800500524074853c1d7211f12fc29c508383d607cc847507d8262) (ReplayFast.packedGroup 6 0x6645ed4bc9809a031a593c079160d0bce06180771f863f6437b804d0ca22c2c043860b0df61854303870b0c623f140e782f30cca2eac5aa8b27168630d2593c0771f8604b4097825f164d0bce3288fc5039e030c03b8fc31fb21bdc0268b0b010e1824386864d057e2f24101821705e52f26328807706be06542b4856109b20782179c6511f8a073c15f80c300ee3f0c7ec86f7009a2c2c043860d0dde19ec1af821d0ad2158426c81e504da0a0417f82f2839f01dc7e180c3039e2ee67898b9e876b142c1da4b99857a1bd25a1c0c300ee3f0c5bf804d16852d5603b8fc31756030c5bf804d15de04c461a8b4382da2d4c38085e505ce05e2585c25321412bd630586fb0d1e0c7c00f804d070242041b349718502077a37bc65106be197e7e283128ca314f410e42639f7e318210ec21d04c630fc0b78c4884c701dc10e85b304c63ed462690a918820f341dd8c4284c701dc7e1821d1842094c0618b81057e2a247ec804d0b6616d404386090e1a19341318c411e92310c8548c4d0a16272c10482070b9a111c1d9c1a1033e149437a426784a60afc0078011022e0ecc1044263818601dc7e18fd9043a3084129804d010e182c37d868f0b66312c1c3826306ce0c7c192907284c712fc260907a843b030c03b8fc31fb2087429c84bf09aa098c126826702c619446498cb903f60e1c2f04651992616cc1e6909284cf098c126821d00ee14e426a84bf04ce030c7e18fd90b662f245dd81fb070e17841e68fca8bc301342f0426384ce42c45e282672162058463b421d84ce01dc2ee865f043a01dc7e185dd0a6a099c0618fd9009a16f42da86f7050e021c131860b16e62eac18c86fb057e26c4347850b0ca10a1e1e7828684c7058c13380770bba3f0c29a821d01863f6402680870c0e183438586ef0cba19ec57a8c35057e0bcc1408f8b17de07d410c8262843b099c10e86f79796058c65d421d809a030c03b82670bba3f0c29a865f1fb208744b8850b050e021c30586fb0d1e1946143804d0b6614bc3288163177e3d241df8bbb063e0ca41b383811771194602685b3194a3d241df8c93063e0ca432842878b661bda141c28705061bd210ecfd90c9608744b8cbab0ccb058c61a421d8b660afc2e6821d0cca19343868609010e1bde83283d102c61bda3f9cf49194919962da820704c220ca10ec5b30b6a272c1e78447010e1824386861f0c9a0824103800d0342067c10b821b043a044437a812d00fa29fa32fd0b118ed17a603b8fc3184e030c7ec804d0b6600a40cc8013040a0c7c285903084cf16e41338540862717a464d83cd195909a663b816d16b5099e0b980c300ee3f0c7ec804d0a72135413382170cbe092410d826902de32e418986651f8a17c4652870b21561986303808684d3099c32f821b042e01dc13481fb212e3f5c585426984ce197c10d821700ee14e426a80c31f863f6402686610cca325c13483cd1f8a32a2330c65f049201dc29c817301863f0c7ec804d0be217d438586fb0c0e1984043909f213a0f347e28c6e8ccb013402f8057070e008c03d8afc8cbf01dc29c84d51f86015461a8c3902de05b40fd8535184e2d4c84e90630fe5099e03b853909aa030c7e18fd9009a3f141338c35187230b4618816f03f60f3429a8f2284cf01dc7e18fc50a7213540b980c31fb20134124865f02de19941338301171e2e441e68fe08cbf01dc29c84d501863f0c7ec804d0626324c65283cd1e45099e12480770b7a3f0c7e2853909aa05cc0618fd9009a16cc2da83190cca0c0415f8fe104ce26a44d886610cbe0ec437d870d195232342fa864d03f60e1c101800500b5199603b853909aa013463d8c6b03f60e1c132866500be1afc2fc467986020afc44d45358bae093461342699f8630e412480870c0e1c2c32e909d04d231ec17f8fbd18c90c4e03b80c300aa425c7f18f8b05360a5c0b840778626305c29a807702be0c4c02685b50cf22f140478b430a7a312418090b3032a066c4b84b4386263f924b8c2151869205e048853d175919e603b816b062631da29ac07702d614d4302c60504b2096c6014605983e095c63e4535862632ec29a807702d60c4c06185b3182e31dc5cc8605186a0afc33c83cf07a21bde7cf8ca48cf3181461a819b01862e64033804d0b66021c304860b0e1a1bec326868f0412142c6528f49077e324c18f8329098e194684a8c868c0b030c5cc8067009a16cc2da8215003e06540d283bf17de32940f58029079e14c404384bf098e181c649870b0be21bda29ac07702be0c4c0478bc480ef0c4c03b8b688a633e640ea431380ee05b45a7831303e62db2189c07702da2d3c0b78b5b02c62d1c2b68561055e0c4c4bc86110c0a030c5a1806704ae023c02685310c8a1afc307808707623f145b1453184ae0bb40e9431380ee05b45a7860501862d0c033816f16b6095c0b18b47011e15b42b082af009a16cc18981d5097e14c429c8b5516de131c5b08f4916c60f3c04386070c121c2c38685fd0c9a14d45a982bf0a160822298c60501862d0c0338b47011e2d6c02685bd04ba0c6481690b316de14c484446058b6a06540cd821516a50c4e026807702da05bc5ad80c316862d3c0b18b47011e0c4c12b863d0e161974302826920fd18160b6807702c62d1c04780c31686019c5a7816f16b6095c02686450d7e))) (q (q (ReplayFast.packedGroup 6 0x3f52086c04d005206642f382088217003c0478816801f01dc06185b30216003c5c78f492152073a007c10b018601dc7e18fd9009a0434007815f02c2058c2fa87f3010e1824386861f0c9a1a5c10e90a90b6608747a48c35022a099c04d8117057e31da08acb6f022a31f210ecb61185a31ac08ac09b057e045a007c10d0216030c03b8fc31fb201342d985b5001e05bc0b685f50ca208741d48f4904c6045430f870d0c12021c5459025057e272c2f2853317950456089811501360afc5ad426380ee042c0b785f501863f0c7ec804d0a12140c043421d8ca2003c0b7810d021616cc2da812d050e087432f8f49204a0afc4e58533075617a210ec12d050e194403b810b001e05bc2fa816d021a08740618fc31fb201342d980870c0e1824385870d0be2187c326869704c60bcc7a482670136045c15f8bb518de31cc1da800700b1099e5ad8b6304ce0ed2179cc6b057e2bf2143c65100ee042c007816f0bea05b47e18509165d003e03b8fc3001e0bcc08585f50cd6095410e8fbf1849003e1798077043a042c3f9810d01863f0c7ec804d010e003c7df866b0bbe0a1c2d98f49018601dc7e18fd9009a021c304870d0d2e181c38585f1021a1bdc1da8c5a8def013418f800706e20dec02c45df82163162143c0771f863092007c6090e1a1a5c326861f1fb216cc14381150226003c61a82bf18d631f47a483b518dd0ece1cb83d4850f04b461a8263050e41f45da42878b6616d415f8afd15ea272a131cbcb18fa2cfc15f8217022e0034101410d8216030c03b8fc31fb201342d9810d02c2058c63b85f5186a1fcc04386090e1a19341318c931e9232ec65282bf0a16111c1038209151a17341d9426380ee042c086816304c5043608580770b661bdc0b7816d021a17d42ef87f707523d248549025057e2a2c2f2828695172dbc1e78b62875305b40b7810b018601dc7e18fd917762b9c1d447f79f8630b485485088beb17d4129825518d642a463e45f59f86309c61690a91615177e08686f702da05bc08580c300ee3f0c7ec804d0b66021c304870d0c3e19341d48f492152140c2ef8111001a026c1048fdb16dd177e37b810d0a06181c385863102de16cc15f87f71769140e30586fb0c2a181c385863102de01dc7e18c2716862eaa1d4cb61185a31ac04d902a821b140c328810d050f0a1c5e5410d80ee3f0c0858509010a0434087812d043a030c7ec804d025e04c41d483cf1f8a2cd457f8c8d20b23e3c5f4821700520664101864f0df6177c2fa801300b20c7c1bd837087530ea42f449c98df6177a284d00f079e30f2281c6f702da05bc03b8fc31392140c282cb0b1f31140e37b816f02da2724087812d0216087406180771f863f6402685b3010e181c304860b0e161c3437d85f10c62193430a8b2f15fa3d242818bcb177e142c1038071042e01f45714503821a043c096816d02de042c10e80c300ee3f0c7ec804d0b6604bc0988b1317921c041ee828108ea11dc0bf8505151e140c284850b18de2a2c1414a8f818601dc7e18fd9009a08244bc800518e60162282c281151e31f42f489790a1a14141414b1396262b6c82c8bf295fb04b45dd812f02622ccc57e90591f1e2f6c5f24b2f818601dc7e18fd9009a021c30586fb0c2a181c3858631043a309c5d58b5316aa416484d49c9825a042c10e80c300ee3f0c7ec853921522eec5b08c2d18d604c41298afd20b242647e78be48def042c06180771f863f6402685b5186a1fcc4e48171165e19ac12a80870c0e182c38586fb0c62185437b8b691e262f1237bc0c300ee3f0c7ec810b0fe6013461a89c902e22cbc3358255010e1824386864d0b6604b408786f719252cbe10e8077018605c47df810b215231624e4c07702161fcc7e18c3501863f6402685b302d631dc15f8253010e2724304870d0c3e19341798111001a08246498cbb15eb3d2485247f38b66324c85587f2939304b403b8fc3021630d40b58c7704a60afc0618fd9009a16cc04386090e1a19341798c9319761bde5e28f49025e04c46528b3b160e142c7c78217040d17a62d98f8c85e7042c03b8263a152324a085c0c300ee3f0c7ec804d0ca21bdc0858b9f16fe310412a808682170bcc32880771f8616cc2da85e90216098c4e589c902de309c63e8af50a1631ba4e4c5b30bd2042c2da82631396312c328835f018615a42b081710cd614bc26c89c884c717a40858c4b05e6098c597816f216217945ad4b2f8bd2312c37b8651018601dc7e18fd9009a3194597808698cb098c2f48c6484c717a408682628bd30bcc2f4410b8216312c17986f70ca2030c03b8fc31fb201347918087165e05bc7cccc2704aa31f2597c0771f86030c0b88b2f0cd53c8e17985b30c0e1c2c3188c650fee42c2632c60b0df61854303870b0c62312c10e8077018601342da81711f7e2ec46328f1382f23eec3804c6596d2312e17980c102d609a257ac0c300ee3f0c7ec86f7009a0bcc3288c7d184e095404385b3077e2bd41948c6882170bcc08582630bd305cc85642638bd205bc1314b2f84aa30d2131c5e9043a098c03b45e9825a0bcc37b8651043a030c03b8fc31fb201346138c7d176a09540978131010e2cbc57b860920b23e3c3868bdf042e176c32685e898831bdc3288077018616cc0e783bf15ea0ca45c64bf396a62b6c5a58f8f17b7) (ReplayFast.packedGroup 6 0x197c15f85cd03b62e9c08b8aea83b701440cd82031f8e076c0f8828516d9080e0cd80510c8a190435f86fb0c1e193c10482030762086c80d80868b9b15b42b082af0b6a2ff45d6907f0b9a2bc232fc2f318422fec5d58b53187201441808093050a07c47a2426784ce305a0c1cc31188616f42dc85b5030519360b1861f81ea3182304c3af136118160b18a6e8a070afc18089b1075e26a21dac23f00f50eae03385b318422bbc5d58131011a0c040be87cd0f9618dc1d8902e84cf01442de802f06320bcc03385b514de30d415f8c4904ce2f14180809313620ec4043860d0dde19ec1b089c51505099e2de83190ada158413383ab05dd0eb62fa82670757038c15742698b7a16e42da8243186a31245e28117160d099e2de856d0ac20a9c18a82ee805f16d40178b910a7a29fc826821515be005c03bc00f153a0f047988b8c805f003c2b485610b6a00bc03b8ab70a7a099c6138215003e0ed2133c0770a7a40940e78605180640a4637800f156e00bc285826904ce42c41cc8a8b00a2003c55b806715ee022c04386090e1a193403182050076087c5ef426782e208760078ab701ea314a03bc56d0ac214f410e8c0d04ce0abc5b18285075601dc65443ab995a15a42b085b5057e259c29784db12c9099e133821d8a7a00bc2de85bb0ada15a42b085b5075a0abc10e81630756413410a8157003e0ed400785b315522a645508a93050a04c43df83af0f750eae10e81630ada15841d682af0a7a00bc1d583991516140a308c50b1f61140e2b68561055e0eac2de85bb0b6a055c28182bf0c22142c4bc87c71362411c80846118b6a307c5e58b0f16de0a142e6c1310f65140e2d985b5187a2a1c5fd8aef16a62eac14281310f761ecc2ef87be843b15b42b083ad055e14f401785690b6a087410a801f14de0ed626d8f2e843b30d415f8a8304390eb629e802f0b6a057c0b68a6f07323fc40318017006e0854143cc35057e16d465d8bc5160e142c09887c6843b16d434b896680ef16d4618861f042207b41359085103100be0338feb00ee0c4c302821d18de300c0e78c6b20520c941348b5b01360a1c2858c27075a40fc5ef802f0026176c3868609010e022c85642878ac2300c03b81cf18d6131c0078ab70ad2138c2de85bb0b6a18444ea810f18ee1fa4629816301de0552134c0c104d108762b080770ad2138c2b685b5043a30346568f930a06099e0b68ca4843b01dc30285610ad2138c1898feb00ce16f42dd856d0b6a275c15785cd02c62b9c13381ff207e4134108821502ae085c0ca821d050e30245a78ba7076a2f3c192809b026200bc0458013139201ca143c28516c22d1c5a58adb098e022c5b681ed0a610876143865f043a302232fd003050f16cc2da89651326043c3de42678ac215a427185b50cbe099c6048bfb18360afc285828695cf15842b484e30b7a16ec2d985b5183e2dbc64d8285197e13144b2899320ee043c82681570f7917362b6856113ae0abc03b85cc93af05b44eb4503855e2d8c1428965057e0bac618850312ed099e1428267057e2d4a32fc5b50cbe068615f81a08757003c55682bf07552b8e1ee8f268b9b2a0c2b0856909c6305c2d985cd1326400c65d45cd8b6a111c65d8a8d2006267c4b285070a020af615e85cd0de927264e48600951f1ecc17687c084cf16d41428b6116de19e413343ab801e16d45548a9907562b4a545c03700c5197e61e8a870b6615a42b085b5185a138c32f89651326267c2efc2bd088e17342ef4a83982e0a145b44a7f9772192a537c00f1595275e0078acb138b038c6304817875e0bba3f9c04d0fe6021a3fbc3cd215231aa3f9c04d0c161bec30a897101891bde18081788d2f142c65d46798cf22dba2ebcc431842142c62645358bae14d461046798a162d4a32fcc3d098e2fea328cfaf0be1187e618903f17d1184660181cf0b6615a42b084e318d6131c53742ef8c220bba2fac30105dd17a61088c268bcf04b403c45e5857a177e28385010de914261288f968a0709ac10843b597f6413457543ad95ee413461343ab850a0686285896680ef15a42b08076833f187c326819e819b019c066419f857e094c03384470a1608241038525001a06640d0819f042e1734088812d00e21bd453f8ff915050ea61428b1a81870ea40618c2c87530d7c1e680c318610bce126825717f9033604d828501990a1e26089d484cf131c4ea42638a0e1bd210ec4c11835073e3358c7c83072bfc1218117843619e205bc219016d04362da8215003e042e2d983be818715a42b08fc300ef137c29c400f8186003c048807717023f1429e81ce80ef3f140858163194a0434085816300ee003c048811519763f0c61a816118ee0afc0af856d0ac216d42858c93022e32c44e28187031226c44e78979083e0aa415a89d6822f0e5c24583d4821b042c0b1800f01223f146528c4900ee3f0c00780890216058c61a816118ee0afc0af8b690136045c04180c31fb20c9465d8b070a1604345f790590306418208bc00f0122042c0b181158a7a3122085c00f0122023c03b8bad02163efc5d8410b801e023c7e28bbf00ee3f0c5d5810b1796142c2d985b5176a045415f83ad13950456007808f01122b8c7e28bbf00ee3f0c5d5810b1796142c0488bad0106030c7ec8bb5057e2f140b68b47013604345d181a3046a)) (q (ReplayFast.packedGroup 6 0x18c0b285590ad215842dc853d1e6205a41cc84b509b2045c5b48cbb192632e45f78cb1190e130420684a514c1099e00e835a810302040174203803a00541cf8358839f16d410a41cd801e2aca0c1c09f004105fe01c85bd0b7616cc2da904a822f16f42dd85b30b6a07240e6801b046a412208ac04f00a22d3a040c00f02d22b2a017c02f1f8602045c88a7f21522e3c1e68325022a045c7e18fd917122dcc8548b8f00a62dfc1298b810126021c30586fb0c2a1a3c303870b0c620c042de8319001e2a742b68561039e068c0c181df03c20aa425f817f01ca0d9c1b6841d1729073e5c08fc316fe16f42dc8b77047e08643f781f71739060e8548b8f00a6003c54e81a303be03bc071828120450456040802f1f8614f453f4081810219343028080819b007c1ad4081805e3f0c7ec8081019a31bc7ff8c3f176a024c0078ab71f8614d485487f718d6014c19280870c161bec3478539097e31ec1b3837f1f0a31a2066c5bd01020c640178fc3001e03345618bbf0306329401b8266819b00bc04085bd0632033408a81cf057e0a1c10180cd057e0a1c7e185bd0ab215a42dc8f31096a0ed40d181c884073f0c1338268839f16f418c8fc30a6a308461e8bab0602073c1cc8a8b17562a1c2de85bb0b6616d40ab820315dd073e7e18c2117560c0461a8093079e3f642d98c2d00a6021c303870b0c62073c1d68474839f014c61a85bd0b7616cc0ab90550755045601780810b7a0c640668fc30a6a3f648548539097e04540e782bf04ce0a1e2d985b5007200dc7ee90110f8a0ebc3e342678b66099a0e7cc211756030c6168c390126014c19280870c0e182c38586fb0cba1a3c84e836703ee0dec1418bd2822b16f418c8fc30b6a05c406982ef186a04545e282bf06021822066cfc3001e16cc2da8aad155e140c5504081805e3f0c00785590ad215842dc853d01022adc6378c27039e142c1038c6b09b231ec0f084c1002e068c7988bdf096e31a42528a78810314f40178fc3001e15642b485610b7216d40408ac3186232b415f8207191a136465481e10982005c0d18f3117d212dc64084a513a1020629e8081005e16cc2b48561019a081c26c81e1002e099e15e8062843b1304206886314c213cc53342078732067e03180191e5903367e18505001e15642d985690b7216d45698aad079e142c15f89cb033e1c3437680cd157e14dc56784bf03c23cd40d18abb096a2a9425289d2819b0f3c007853709822b3a040cc77194a00bc7e18fd90a7a2c2c53780cd04da085c1438c61043a020465d8c350a160afc133820705020a6c3278bd716d10a1e1e78cba843b3f0c5858fd90b6a32ec61a850b057e1d9c7d68206819b3f0c2de85bb062e03340ab8286819b15a42b0803700c60ac41cc84d903c900be01780cd022f2e1400780f5153900be0668b7b00a22e44035802f17120bcc5c085bd06322dcc0498117173e0f3c10e411781262e241808b7b00a2192c1b083b10bea045c1408f4486c301ac0498051043b021c303870b0cba427408bc1f117390336066821d019a00bc7ff8c3f176a024c601824b00a2003c55b85b518ee0d8408b828317be065c29c84bf03aa18f4385865d04ca085c10c85e886c316cc15ec3d308e90a0e01d8062822f003c55b81e900c600ec5ef40cd819a058c08b42678b6a0afc30841a1888e1bd208bc0cd001e187c56540cd822e00bc17980670b7a15b42b085b5063203346068c43195a2efc0288301012632940b682af16c640b41428957057e14cc618908d1fc103362de802f0632045c2b685610b6a099c0b682af019a08440ed823105062e9c5408bad17962d1c5d1828503d242140d04283842e15b42b082af05de111c1798067057a0c04049902d07620d8428385010b9a2a145a78283034117360288fe086c3307c5fb805103d23e5215ec56d0ac20abc177844717fa2a24626907f03423c9c4bc41a185de111c2da82bd205903362b68561055e16f418c82f30b6a17340668ba717562f2c5a3828503410336177844700ce16d41808093205a0ec433c804f010e1834377867b06c2142c2838501150e2fec14280cd12ae163c5cc4361983e30f414283608b9b16d42eb90431f61099e017826718910af62838501057a255a1d6c477006e179c0be4267805e045c1338a6f178a305c01b85bd063215b42b08cbb075a019c049805105e60f3c043860b0df61a3c2de8319060208242238a8d079e01442b485610b6a138c6498325098e0db44d78a050b1e1792133c5bd063216ec0ab8bc50b6616d41808cbb151a2c1c101c1310f961f042ef87cc83b716f42dc85b51f66084208bc1170b6a0854101801f0ad2158429c81db0c09080e01781170b6a08540d28195002e15a42b08539040617340078aa9154240048058051060242ca101c01f001e15a42b08aaf03b73cb426f4117805e045c60681db02c632920edcc31033601446218bbf0602024c85981f11951045e29c856d0ad215842da811702be058c1578665057e29bc26f80f7073217ac0c48a83196225a4782895c822f14e401785bd0ada15a42b0831904ce05b4157811703b60afc10180370b9b137c104c39900c5080e00785b515522abc5508a9906020a144ab41db82da197a08bc5bd005e0c642b685610a72099c0b682af05de12fc17980670b7616e42da824302ae) (ReplayFast.packedGroup 6 0x15242e74aa185ea09d41664a9d85e23c2478785d295333c342e74a93887e16c2365c491095517d62fa86ca950f0f645434a8da04e11ec544c61f0e4d2a1e20b902707e61a843914a8588d6172a541c46b08052a0635a87ee94ff0f842014a058c7a1b9a4ebc5270b9527562bf835d85c214a42e5435386a600641ae49d3808627461948354939717ac2b184b6939318542e649c588ce0f8420249b18a361c4a4d4c69f0d9a12a42a783f093270f84204497985d60b12289c70f0c0a144a4b3c6a107e125762d6860d0a290cae2b784b7096a0124195835492af064418b481785ca0b3a3fbc4690f991fbe36184788f9b048c22e47cb86963d5a3e3c7071ec91f162c38f648f83126c24c80208f7f0f8422d47bb85b2172a3d9d05706091d9e20a871f8172101238dc41b0e211c6630685ac8e2f413c2d147158c121ae2389c06b00d21a4a388d04f1ec91c3603380650e1705d409c47058b4e1c0e35b8701a0663d92349c4930a2901461ed844e801301443498fed1f3a3fbc00481d48df701ac1e786368df300540e146f5864e0e4c1b845ff82f217fc03946f3808601e2378c04503911bbe19283870ddb0d9c328805a8bfb00b4027808b0dd2045c7e885fc8dd304d403946e38b020722370c02b012207ec1c6805a8dbf11b40ad46dd80e617fc0bd46db812e1034063842f0bca186a36bc04300f51b460f585088d9f11bc2e541d386660cc42ba4081850a02047d381d28d93052c03c46c7865a0d5235fc64d0d6e112235dc3db08911ac60cb8b231f42074a188c3110b951abe01f807a8d5714fc2e5448987aa14fc24446a98082414a352c2751e851a6e02483548bff17fc3194699a01205ea11dc5ad0c120f220a6c14d0b9508e611d82390b951a5e0a780788d1f007c1ab468d8afe172a345cf4703a909067a781c2847b09042e3823c8d133ce4256467d864e0d6233dc5b70c620c12196c32d065615d233cc0570cef3e8c1894639837618e4327466b8bde173a334c5cd0ccb187c23c4643878a18442e642ad8a12190c79e8312854b0a942b382ac8a63014429845d980a61762324c0690c911986126909c8cbf014c806465d80ca1c1232dc57f1e6d19661288ff68caf01140e1405b809a016a02bc04d00ad0176026805c80b3013402c405f809a017a256c57b09590446033811083a701440e9420580d20812089c06702250da6029836886cf014c1b3407380ca01ca1b2c05306c90dae029836a83af01440eb41d580a207520ecc05103b1031e02780c68193013c06440cb809e032a1fbc57d07ed0fd62be83f487e715f41f945a58af216922d4c5790b510fc62be83f0895f15ec25744a98af612a2255c57b0955193638186f88c971c0c36d46458e061aa2320c7030cd118f638186ce8b5f1c4c2d7463b8e26195a314c7130c5118e637d863a8c6f1c2c33046318d161a22317c68b0ced18b6345865a8c431a2c317461f8d921b1a30ec6c90d75185e36486aa8c2b1b2435246118d921a6a307c6c90c59183637986e88c171bcc36e46098de61a62303c6f30da1181638f86e28beb1c7c36b45e98cfa1bc22f3c67d0dc1179633e86b08bc71afc36f45df8dde1aba2edc6ef0c6d14d638685348baf1c3431c45b78e3616da2e6c7190b6d16be38885b68b5b1c5c2db45598e2a16da009c5e3002514d62ed80128a13014428443138136031602780c48187030c18945338b3216aa25bc581096d0b3e2da82ce880b160c202445d8b66117222fc5b308bd11862d9846088b716cc22d44b58b0212d225ec581097912e62c084b88977160425d440b8b06102a203c583080d100e2c184028813160c20445058afe16b2281c57f0b5d0b562da82d485a316d416842cd8b6a0b32231c5b308c501de1d38076801f003c80244478b3217aa1e1c32f06e10ed60078ad28763003c56343ad801e2b0a1d5c00f157d0db60078aba86c3003c55742f3801e2ab2177c00f15510af60078aa4850f003c55b417f8de619620a9c2dd047d05460a985c902a1020602882850e0101de017816700ee1a340174077805e15b42b0807702d60aaa03bc281005e058417285bd0b7605bc03b8081209a073c0ab801714de406407790110fd62c9c1e18ffa81030a0403b802f02c216f42dd8087010200dc077815500f10206017830d04da05bc0b0825d05ca16f42dd85b902ae091401d901901de416c80885790f9a02045934087805e05bc5374077810e00bc0b7816120f204542de85bb02fe41340e78157002e29bc07790172022185437d8621050e01dc56f428780d6026c1d7811284d31c2c30e417f805e05bc61a850b0a7a19aa043c02f02de41e45b4408187863caa017c08718b600bc0408087021215b42b08165055240dc2de8315102e314a043c08701ea1812043c02f207600bc04381691949021e040817f1f8614d4017826902d242ac5e28c4901260c04027806b0b6616d4043812b025a3eaa043c04f00d6006c04a81df0502031430b86ef0c1a021c0498c4884d34114017417f805e40ec01781650ada158415785bd01020c6400785bb0ab215ac1348ac3181a310c5df8b6302fe03bc1428301166a03ec2028c9f12da0fbc7988c8084d300bc04081650ada158415785bd06320bbc08483af206d045e04b80c4810300bc0ae802f010205a46304081810200bc0bf80ef01f6)))) (q (q (q (ReplayFast.packedGroup 6 0x321e6438722943b106c2138a1c9e9f106c52e4f4985da239a7a3c4250e213d1620d89348b4b161c2d286e69e6f153c4ae4f3182ea3da2503c41f0852281a700ce01083224ba791c3db00a23d841f84f1380920722787c51b13f53c1600c81c89e07155c2e54ef58e3a3d9228bc4950a5e145a779c3411ea53b8e22e855d0b661eea3d9c7b31e113a060e084ba9ce715e42be892a963f16bc37f8b1e9ca31a7c37283f10a9e14521d0c101074203f270fc9251252382e2bd8de8826f05d409b4e018846105c4884deb813e02fa4b3c9670dcd37a628d8de5892625726e6c5870e2136ce82785a89b63253c28d89549b4b05d46904da3884a105c49b4d7b8572317265dc423084a2472646c41f0e2131960ba8ac6977f023c632400d849a003254ec59115391b7604586dc8bb316fc2ec4111977e04425b9c4ed16e53136047817a8103095c0404c498a363232578cc4918991ba61e88af0805b00b4374464984a61922330c0930cc1197e12a865e8cbb009432e4b9188ce32ea56dc51b15b52dfe1768f6e822f013c08b410d80ce01ac5c88069021a2dfa6b6c5b30b6a04ac00e83bf1ad7059c0174697807e1a5a3e6c3bb0772007c19a87cd0425359e26381d49abf153c2274d5d8b8e17146acc12308ba15cc7a14d2581721022690c5b70c4204e2688c06b0efa3c1c3c145a5a066169265dc123197534362d68ced8c120f1a673c275054d1d562c785ce8e27146403585270eaa1d4438986eb0c3a339c3a78f070e99339e2e285190eaa149c3a887130dd61844035806507920cfc3a483430e960cec373903307c2100c20a84370eae31643a646cb89d206e429186ca99bf006c00a81c899a315c426f4ccf9f460162376c32106d1075637681d4998b011405f4c8d86862b6a58dcc8d163637aa661c46b080932fe2ce849709b1071e0d281c699770f8422e4cb98aea0cb4639c49f00412fee5fd81ef18e527fe3c5879903721eaa1aec46d06b927b64f689eb083627fa4f6c417083e27b2658c01906e112a629084a8995b0f6c1f84ca98b9e3c3c7b24ca5890e172a64fc1c30975326e2c1857f088517fe04585fe99270fac2ba4c8d826a04bc6af46838d06321e8198b1e990315942f54c7d8762172a63dc34108323b8a63bc38d18fd1f1e1758c3e8c2f162420886170f8d31ce0f58e2e98df15942024c6b8a7a1372634c2852039319634c805698c3149c5ca4c5b8c620c0a62cc5891ec9314e1c183891a4131366268ee3071e3b92626c38b071a3bc2625cc49191e0e2c63f4c4987020e1c1c28ee89887066c2984c4184a23fca358c1eb0d6130fe38e8b1e987b34a41be8d24816f02dc179407780ee0eb261cc497096d2f3e5e78d048df71bec2f844e1892212a21d4c25707511376270856309b930c66188de9026635aa618c135025e3572616c58113ad309e2c385ce984b0bac7bc4c21984233446608131199d30866108cc50266337a610c135025e330a376c011000a1bb260fc52709692da62918b6898370f647b84c1785ba09ac18e4c0d8b360acc2824c098a56172a601c3d907e12ff62068dcc97f7387c0fa8e5097ef07a40f58d0c84cb418c1324bf385ca0aba5f7cbe91cfe39cc2608e8097d32fa477984c31de92fa626284c71e052a665ef85ce8d8311e42968a990d812f962e98bdf8cca1c9a5edc2ed1ede2f5e1818bd38c621ca25e7c1e91a212f2e2e5846f06a92f260f88cec978b33940f88ce6977f07cc0fd8e0097770b5c18c4bb988d2172a5dac52b09792cfe24b84de8bb3170c59f41d58bb2075232ac215041e194e13a862585b20b3a311c32106fa0d92301c19704b207520fec46f0805044670581ef1c0d01ce0d781de801b0afc10d80730222000c00681fc80e7189431186530c061924002807283fb09240fe45e98356083a29bc2050caa17a429b4bb1866e0ee25d6c5ad0c1a143a5d5c60d0d712a8616b8aa0974f16d416b85ca97470de41d24b9f892612a25cec50f1f36173a5ccc5c70b8a055c357c6af02a92e5624b84b4971f184436949d1896e12d402489d0971b149403885ad0c120f2a5c4c347069e0082133c01504cd2e1629181b904c208a25c0c2ed06092dee21a89c480ff010c03f4b7799f6396c1c08e5c96e707447324b6f8876140a5b6c2211af52da60dc84ae96c716642824ac7958e11ea5b0c43f0a052d6e30a83f096ab0ebc7834b539b62368c0988d40969f16dc3178fe8969736b40988d38968f14943884b43875e145259fc6e304892cee2d6860709512c9e30685108ddf0f3437747198e321442591cb27164636cc0998d66851b0a343914b27964e379259ac18d062d2cce0c78156965f193439149c993920fc2593cda5026a3562591c12f0262350a58dc1331ad92c4e0d581e0961f0e340fc84a510992c2e8518fa301892c1e42b833f108d2bfe28f852f1f052bf628f82010e1e19b416041b1836206cc2ba4af78346078257ac07b05c201e2578c4c706d52bbe2c685d095d708ac573c1a504192b7e78d85a495b7124c2564ad38af22b3e8278f088bcb40e4225428f8bca17ea144c2890a9a0a3a0fec21b00e6419c0fe4acb81360442563c61f0b992b0e1db8d48957f025c04d8d34957714a403d4ab780920082559c199043e07f2557c49d155b16742ba4aa987a213041b34aa58a220b940ff82cc8a93) (ReplayFast.packedGroup 6 0x40be8178880a0670ee400f8019086a060a818c88b205f01c409dc3c902760cec0578408a05b01c4446502b8a5240a603784671f31409621c8404a04702bc4e2501b8092011420448179ef2042440b501985da3caa80bc2611e553e6e29786391f362bba808c885124e147c801500f8562339a806c4f11f55402e13a82d495bf146c56f8b9ea00b0f7451d4fdb867e3f6a801c6391f3634327ffc5230b5d2d6e5cf8b5b0da53fe61ec8a56860f149c1834ff786863c8a7f9c14704893fc679c8b9e89c7077c2714feb8a423dfe1a189c89e3b1c846864d5d8a3e1732686c52f0b1a173a676c3db139126a637f834313512ec60dc8f1c8fdb14842d747b382120b42037c06f0775190e2ab855b09b10c1e32183bc80df0c1c2948bb100de149c28c83a71a1a1e8a349c1ff0d2501be1838529074e2ec403787af0a4e14a43d94799888216c2159c27515420bd42cd82b30bd20a9a373c01703bd01be03783070a522ec41d38de90a4e1eac0388519074e33b43f6406f860e14a45d88519074e1b9c2c88d5d1fd622040378893057716647bf406f860e14a41d382bb0a32149c3cc806f11193fae2c8857d1fa70bb47fe4d5d8a52149c44684930a323f4c5ce4bb18b8a1f346ae47ed8afa16b2373c5270a5216fc2da83a7111a21f41a182750dce16745d883b9066a15d2373c5290a4e223424985191fa6223c28786e70c7a12a427487ec9fcb06e44094fd58a36147c4464fcd9f1a29027bbc5711e993d162ce82aa9ab33ddc2a04a178836109c50b49c98afa27223cec55912ba40cc0ff8f091ab21e725c7c5e919cd29d612e8540887b0f245c784ac878f10f42f5430794ea35641e387a3078e24a418386a5078e0c1c1d3851d1a1b221449280710af634321e3ca751ab20c1c1e387990d4a1ebc1d387ab1bd30d0c28e857d0b9a15646f486110c7a0f2410f8c489ab311a416d8d58878f0c1c1e38f4484770d0c11d4f45874e1a943d94ee38b5a183431c4bad85ca3fea559c41b084a29621e3c307078e1a961dc8643803e00643524639892a14bc28743c7860e14741d383c70a3a15f4321406f8afa37a41a184930afa17342ac8bad0c2218f412a83c9189212a4038806f03322acc2798638878f15f41d385cd111a184403883c68c870d0c32148cb8a4214944654d218326123264fc4f30fd929d618383b9003e083a3d9c57d11222534292834300e208ea352c3370652327a289c8910a4a01c4690430785b216d47718513060e1a3422a8f430ae209ec1dc8019065201e412284b5039119ee0ba867a860f1a944948ee30d4a1e8c77186a505b2144c7f28fcb074e23fc739851d0b6e0c1c4918a750aae156c2c08925175a14b429784d9124d0c1e3188175060e09d45c088da8d4b1a943d9894714ea16042be894d12aa3d142908fd71b651ece16c85130f6629d42c0857d074e3f3428e8dcd08362b6e21383d312211ece352857d1292161c28e87110e17106c49746a59dc6144c23b8adb0e161ebc77182d91fca242c4aa8175084a0b642c087b30f76239c22a86a48e170b642898ee31fca11dc3858fd50f3d3f961358fe3847e3f7658b82429fab1ec421285871eca1bf47868fdd0f3a0bb47ea4fdd85b209d416682e51fab409c3d2470b8a262b6c3858fd512193ef629789088e1715f4385851d0b6e1c3c1838f0d04ea3ef447489530a5e3dc2385c42502ea15f428e8ac6860f1884318817505b20b4c166810905ca1c2c183806d04ba090a56dc513074e3f744a382d90afa250c28d8ada9fbb3f744aa84250afa2abe557894c9fbb144c1d38fd505b23f362be894f1b622b6e2e685ad0686184430383c91f9a2b6a7eac4250a3a3f527edc4a91e3616a27eac57d1b993f360db806d0489144e2898fbd1c3e08ac5d884b69f871b147b24f478b0e3d1a7dec497096a3e0e19483b894eb11943dd45138a2607fc1d38a749c3f14e42a04a759c3e15f453a83430a42190a53ac57d04d6253481a8fcc92cf3e0c53a451383fe3b8c16c85b5074e387c289868d08ca259a632c3431805259e2be8967128e25343d7890b126a05d420b8521158d259e2be8de9120e250c498841718c9144e1d381ff1c3e3f2c7de896708ca1eec2ab855b0afa144c4a689351e8a0f641a185211391144e2be851d1bd2144c296852f09b2252a557c5870a421c424f6c5b504ea2aba4b3c3a703fe3b8c70f8fc3120e240448583430d260f644f689669f873ef47ea8fc31fad3f66279878a9f8715f47e18c649faf2534279881298cb14746f487ab18ca250a7eacfbd0afa3f0c7ea894d0a4236ca7eac51d1b653f3628e85129f970cbc1dc4fc7883e29027e1c425083629746f48a589f7f14742d74fbd929e382c4aa4ee388d2048c7714fbb84ea0bec1664fb58b021eea7d9c2b901f93ec6249851b1f5b3ce42554fab8a3636ca5d6c4930a362eb27d2ce0b0ea13e8627b84eb10e13e7e08787d29f33160c3ddc5b50f753e5e2c78ffc8307100c202832903053e561948f948e03161c3804f958876100a7c9c5790af6253a3d9c2ed0f6532362c48c8c9f1b107c51a46938a361a4a7c1c41714c93dc62c882ed0ba13d8e7b180509abf185436945479abe15142a38515089f2eac2274d5f8e1e25743598d5e9ec30cdc19484b4836706cc0d284b69eaf085400f83be8e07161c21287030d75)) (q (ReplayFast.packedGroup 6 0x17a40d081090a5a339c2478491059e267c2b384da83431c3c35985af0e42163c81385a7130e06827b9c5991ee5408e2bd82db2092242a4c3c2e5021209bc16747b384824284481857b119616bc3908b7f0af6232c2d78721130e1ecc807c46f2046403c8534987925a105c83947b394621ecc4c34de9875e37a256fc5a715be409a3d9d02b204d17562be85af0baa1c842a445d58b5e1c3c39086b30c0a1754832851105ca1eca857c2e519ce266a335c58f0cd542b62c78591131942ae2c7859111b9429e05c843b0809429629788a6a143048c16d909f0ae63d0c7ae87cd88d2048c3e6845ea13f048c16d8f5d0fed42767cb8a348dab18b436a509b950e221a593c5ad09262c9a264c1d1099142665d5850e9e47246c49f908112511a4e1d78343195a3c8c35181090c1a1a4c7a15073927624b4505c3431415410e4a68ced868633b2465c51d119540460e983789f6315ec7d84f878afa3ce46244f5386862d6a788c4b50092070a4ebc07b02c6055a120c2db048211a42da903313ad3bc67888f648e0b16243824a818882246a461c3631de10c1e2bc8dcc84830c1c4a38307127e090482182db125224d4839841715010c1e1838939060e230c82189210afa24b47a3c4170cd10c1e16d851d20920ebc1838475194109061208f469c03108c7a94241a0860b6c7c38915124624e419e8e01128e0ebc1208f229f0f426484d908112520ebc7c39010a13741ec48d83af20063e1c48c50999242244c19e8423125a3d4e7b58f52a1030cf421190808483042412050978d66419284ac441155d3e1e293859918c23e1c61c509380860562848c33d1391411e5c484b49f0f0124195904703853dde25b84b5197701247c38354973305845cc42419976149c7bb84b700920902847c26117b5422e0d184de93af3d1c23489d6a1130cf47a94f47a08639cc83d8f471282410c490908912593d1e8218f47125639cc1ed8f2712a93d1e8218e73211641ec16d90491e8d423619d8c1e9e8f3d1c494508ba086248c83d9089125d41ce29390731eee09ec13e8b88950304245409064a113162438d50878a4e30e2842cacf11bd42067b58caca0ff149c25e4f37875e0f2410f8f37089141f67ac8f649e4b3c9483246bb875e1aea83dc51d0a4a224283cc07b02b141de00b801f06a941ce65d8f4d096d2ab62c084971559230e28e88c2a0cb0f6c2255063a0c613ac2768846a0c7283c27b8858997715c424d8f1a948f09841814a0b87b22722503ca0b1976281c8314a17a09a0b32505ca0b142e4192505ca33148e1084505506786e21372832ca250832297a831ca3b083a284a82dc41f122141564a0841f12591176237841508b9414e167904d84f609f4010504b84ae1ac2824c3af0305411e2c085b504f6126c2ba502388de408a577ca811e0d2a9624a852f154a2bba822c51d0a4a234a3d9c1ff0f65410e23789d785b616042da89d6a07f107c5ef8c26a07711bc05c84390815230e29288c2a06f0ebc80150338a4e1a32818c109059d403e2b283f90bd52f5e5eb85d085eb0bd48074f77896a3ddc25e502f89d62c7a816c37109bd3d760b78f5ca0570b9467341838e1e1acc2d6860d089a1124084854f0a9614547fe81ff0305339e2cd827505b6339a811c43b08b93e66057817302a93e562d78681061112e624b84b899cf0b342f48ce6997316d4010827b19712e3e55082f5171d1e7620a840680df01bc1dd45138a42173222ec0b9081501be03784670a260f84819845c8a2701bc3ce8513172310ec557c2b70b61144e037858308ce40a41f0845d02122e4409d8f9512161ebc4a3894d02ea15ec289479d80de119c1f0845d02122e4409d8583074e2abc5d385190a52149c3d788911f261e72557c06f08ce0f8422e8109172204ec4aa890b0f5e251c7cc894d0a4215e42e68aaf0c1e10548118136a05314a43dd4f958a4e40a209dc3bb00de0f84233813b1f2a0ee2673c2b519cd403617690269fb7018c0824fd995c624da7d5cf1b0ace138a78dc20f1e851c462bc8710827704ec1dd4c9f89e220da38bc5790e2d2b7e084818385ca0b4209dc06f0b060e9c1f08467172211740848183174e1464294852702763e4c3d8879d112504ee03784670306160c5d38527172215e409d87ab15be0f4c3d48c9f1fb23eaa64fc41f0f492b7e3d585791b4a3c6c3d0413b830601bc1f0846708ba160c5d385270a52146408483a70276403464f900d00de160c2338ba70a52149c1d383e108ba042428c813b09263f6c2c3843908060cec56f4fdb9b4a220c20a8fdaa01b0e9c03783e108ce11740848583174e14642bc879c9e371054806413b8af240b409d45a39e36168a09dc5ad0b6e1824310813a9fb713c47ed4da588ce0f8420189c50c730ca402383568b4b13ac2d28638830701bc2338da5030540a63dd86a58a4e1a927ccc5270d4a149c8144da58a4e1a942938f98830701bc5c8902b07c2119c22e81831f2636c444987b1121a0424819894900e236927eac1b910191e762e680710c1e184409d4183a05601bc5c88fd5205e1eac0378b91074e1e743d6849303051e762bc8ee2830701bc2bc83e108ce11742c183a70772007c00c89ed030610543ce502fa05601bc1f0846708ba3f542bc8109074e40cc2e6860f0c2240c48178175026e02bc2028415158d) (ReplayFast.packedGroup 6 0x6040a849d789d620124e3c18102b526fe06980fe935323bc19e88ec934b06040b8495f85d6257a4b4cf7112d217424b6c9a505e225b24c8c2ed12d30bac4b44939938226fc20c89c6918311b434648bd8142028c2ba48b788de101407c815a915722ac72681f31a0d22ce0e88f54915b0d8c75a48ab83e207ec67d471b8af21c6a444c8d705e223aa443c2ed14051f3623685ca8ecf321c613471582d6110c07f470387a61a82372c42112691b5636a8427083622b236ac8b3084222aa350ca1d1422108451c469393b210844f3463d8c7a109c20d8a148c7b28c42108a088483048c230411b830609040c7818308da046c24645d58b1a299a2e7c3b908c115562b2871e8483060c21a82408a1f124c28742418baa155413a82410b9e22422aac5d5125215544659043127d17565d882408b9f15ec2918acf11cd14461ed83d913dd0906120851113ee1c544954511830610fc2b385ea88bb10fc22342419196144416d85cf0aaa09040d0869308b9173e2bd82db147615542ea8a3e8aab0b6c0c1846d02463c6c7a1801713ae1f32288c8cb0af60b6c28881230aaa173c67685d51471173e52a8a0b14791556288812305b6232c2aa85cf0d26247a2e7c57b05b617522aac92d1196282c490451183060b6c23685b50d1a2e64167411b85b6046c7ae450d8daa08a2283cbd30ba10f1e2cc83c6895b0cfc27a8b6888bb3dfc52742419416295a0d0c3db2009060e0c18241128609040c1894d048212b428e826f0ae606840c1909f08ba11bc3b38579127624c42c38f6507ba1bfc37e86b50dca155478685071e0d11760c18241095a15cc84f81a108ba24ec137892512620f642c385791eca1c0c37f86fd0dca155478685078a1a141c28845598b5e3c72256c1a10306090416d84ad0b9e156428f88bd1182161c20f863c8ab312b42e781a10af2060c12082db0566412452944ad8342060c12082db08ba12b4183851f116e22f446083d90b0e1562256c2410306068422e82db024611a416782e5095a147c45b88bd150e3e6454644ad85b6048c16782e5213e0f5c23482410306068422e85790b9a427430a83f3015e05540b98ac688bb2acc7c642b38af23232131c41f1261068612081830566253a0c1c263128e12b42b9818308de1d9c22e86a08307060c13184ad04ea222c470858b0341117628d8263095a09d449c4263895a15cc22e846f0ece098c2bd82b31322255222ec26303061174382c4251251117613189290306224429182411fae26a42d4426394c62b7c35084ad04ea0b6c22e8889110e107c131445d94c62b7c35084ad04ea0acc382845d1891298e350851b0af60acc5318dcc95bf27dc25648858a1e2eac22646a1895a15cc15986a1213e250240bc49d18e517561ee85cd1f2e18741729031089512b62568947095a222c2ea85870343068440645538aa6112a31ec3dd0ab33d9437f86fd0d6a3c3440b844a8343124c28d81a0895b175456f841f110e24d456f888519ce1176249851b0af6117419d8d5d0ab2184430e863d1e6e12b2673c5d515be0acc5314adf8baa15ec56f899193222242650c5871de92b7e28d8adf0ba9098e237888710fa3c2413187070212187c7b34c498af6312457188dc9893146c2bd8ace9763146c56fc57b1b991c0681387010e45298e20f8da3123d267620f8425116522162ea857b056622142e7899c910b17542bd82b3110a267644490551323148c6e648858baa0b6c0918469059e0b944c88887110a107c5468f992135264616d8123059e0b942918ffa8e0b41544c845d58baa1a86159857b1fb225522eac2b30baa048c4a045d583060acc469857b05b60b3c2e782e51f2e295a2e7c3e1213d098e20f8704834313cc5d841838566090416d86a1119a293453e851f0afa06842b9826f0ae209ec13a899d0b2216bc39085cf14da0f6c0c182630ba9173e4ce859114fa0b6c091846908c234342e78a7b0a5a3f2c7d541a18d420acc1208a4d0afa29f4466851f05b616bc3908a6314da060c2ea850703422992531c2db02460b3c172902714c90bd62f482f48d430acc4aa82b311a61a8416d857b20922502350c6a113ef15cc84f46a182460b6c78d8017059e0b9415988d30af627dc2ac86a108d241e405783431ffa152c1fa463b8c761a02469c5230a36234a501d06520723dba4fbc2b312552646291857b2109261e27284f310d524e62bd8acf11c11c5644989411bd225522f2cd5f18910f1638a83c48567179415982411285179615985e5128d223617285a68bcb42841598939125e15ec57145a78b1e0f742f285d28a930bb44c842b38b4e0acc12082db0a9242b4446894d0a3e0adc0c68987062e2494172899f8afa3ff24c3c46f133d15262bd85a7056615fc12082db215627dc4c3846f174e14647fe82e50a91261e2bd82db119615643508987140642547914a038af641224fbc5a7056642ac2bd857f05b6048c234909f174e15cc28c82cf05ca3ff24cfcf7d0aca429a4c3c92d12421ece20b8c648a930adc59a45118a9214422d3d0a10482169c46582db08ea1ecc49d8987129a0ebc09d8ca0930f0b6c2d790490e42298c5bf90af204d1ece50189f7075e41241dd8ca08b4f09043d9857b11960b6c81190490b5e1c845bf89350af61c3c35985af0e420b6c2c7902715be3c1c2d385cf05ca))) (q (q (ReplayFast.packedGroup 6 0x6fe7db85f28337134c2ba415985be064436f414b8b3a137a05bc65f02b231841a4846f03360b8405b85270b02052c1ea4159833602dc170883b02b21a940df865f038211bc654414b8f9a16cc0a58161061f0ef40174159861e066c170865f0a4e02dc2378349113a0d441f28021016a056405288b702ce0784152430f861e197c15c83ad039a11bc2c085271e52066a44ec49b037e12da32fc19b05c202dc293858113a6197c0c787cd02ae16cc0b387148cbf02dc0cd82e113a620ec32f85270b02110c503828318f920ee4e9819b0a4e3ed232fc527048a197c25b47038042047c82946d5842a090a352c527048a12ec32fc49b042917567ac87c48aab085412242f38172063c21a848d02d205420cdc19b18c217541a485271872012424b82f313a6070c0d184150aaa40b22eac6f90337160429380b7061e274c179841507aa175432f819b16f6411435286d510751756739830f0336160429383d516f60bcc49c85d5208a24341758ffc8dab0f844e2814308c1066e1ea86d5168e1604293830f07aa2dec0cd87031a0e26f41758f790e5218c4181825d1c3d1f1e10082248e0723443e3889c8cbf1f3432f856b1505066e45185250336282445046d587aa0bcc38186d50a3e2284831841b084e2a1c2768a1a914315e458f46938d26106c21389da913f018c07f465f8ad6052c20283ad01d60732179c30f0cbe125c6308527187232ec1a480490386068c2c082f3205a16742c28b7b20ce14b415c82fd14a64114486896913221c8462785ae90ff10d4246465f861e0bcc43f85810a4e2dec32f9045168e20ee48688fb05d625044a98955075e3e6a0cdc19b10760ebc421489d8af2228444f8aff1139228e2bc88a3114e22a457fc51d205d21fe179830f0a4e16045bd865f112639cc48688fb05d6254c57f89548cbf0bcc187887f0cbe234243fc5810a4e2dec2bc887f17312dee2da82db0f992d1e05c8b7a914b149480b487f8a4a36ca179c30f03060bcc0c18587114a21fc2bc8b4690ff1f1437e8f0d184a21fa452c7c50dfe15e445285438a4a16ba179c90d208a23ec17582f30d0219fc2d78f0d0a86174a179c2eb05e526f64de8579106620c4414851f205d341e2bc8525163d2296383861f08f22292676c2eb148d2db67418b6d1c4d28c60b782ce91a323444578a30995b32b47428d87043e38c2656ccad043208846bf4cad9ae6086c714489585da0bac44a483785d60b0a0cdc8431082066c41b4a3f877212644e846f98a4e1be24e9c46d07a91be66308cbb18710eb601e806286c3012425a430f816e149c16f83d508da06440ab830f02ce3042187c58105be172c2b4814b09760b7c0ab815b19ce195a0d3c571034e3c4215ec01b0df106162c387c50dfa3c3481a85d08297055c0ad8ce7013e059c023802f0652008208ac097018d030e1358246816f061416f80b70b02149c2da8a3e816f06142c0852705be052c23785cb0b66274c1dd802f151602dc18781cc816f06142c0852705be11bc2e585690976010c65681850b02149c16f846f0b962a2c1d6806b005e15a425d8349057a30e417f830d06c2400405b8217047e07fc589816b05de04541ba824b01863f824e9c18502960f540c889d319da06142c0852705be11bc2e585690ac215ac1868fc90172149c2048349205a387a676c041195b305c03d49d38b02149c16f846f0b9616cc38ac3bb005d052e0c282df0a4e052c83f804306aa007c36b826b042a08fa05bc211016d052e0c282df1516149c2c0814b08da1f3438a856909691c564e986d68297061416f8a8b0a4e16040a5814f0b9607340798a070761052e0c282df151633b40a58cad04d61c5418c4ced85be149c2c085cb0b6607341dd802f061e3ea2673c01f02ce042e085802e995b010403d4ca987ca34922eec5dd057131ce1308866830b06142da85270b020b6c51fc7cd07a917562c785d48cbf15e42928dcc8c7f0a9c2eec0e7055d169605880ac876b38546968ea11bb6407473e4185947e01040c2807a87570bac18242f39126291c40a419b8a3e16920c2c18518c22a2c2938581042e0b8463983d50f9a15a42d984bb077a08c411a8539075a00bc1798361076a0bf42ee824906ea142c14082ef0756066c32f863f040932361bf8d26947f061483f412188d20fa409085ce834306847fc8a3e990f0f644974c738a4e12640c284b4989325f44c08425130928c646887f0941313b427b89e0915f13b4457418580862a2c2938a0918720f5423686d705c206fc4e983490042061405a8a3093a7274c2c0808704712f2e2ce8adf0ae928f64c88a3c92b30bac4ac49bd89ee13b44de4827904e410440c4bb191f608044aa48d191a213dc27587fa91a3234427787fe97332e645294adf84ee2b7a504ca090dad2e665cc87c7113e14bc4504b99a14a22a25b4c0d101fd2b7e13c80209413282411a8acf8a4e387a546ce9b1a3a07bc7364a8790ca2124275886294c7298c72a81fb1a05298e0f881f31a1d295e6978ddd1c2e3a8c80e8e7e904f0bb4178882694ab161c7784a538b0e32a251ec9b305e225ea518c11902a928761aa8499096d0b1617585d3203e0b12504c043141128567de890a94170fc465683d914a1047608e818102a9282617085270b0212dc2b48499179527de68a8e9703de39924f7c1190162) (ReplayFast.packedGroup 6 0x106c4a44ddf8aae157c68ac0d3055d212e279884a864709ac1918d151bbe0dec2ad85570abe170c294853d09b23ef46448c7f07060e1c6418ab901f62a2c0728f5f05553ef61bd8cee9ebf2c4c57b82449bbf15fc15c8dfd18ae31541c38f851561345668a832306f6377c8348ab89bbf377c1c7832306f616042c1835307aa320c2418c849bbf0c8c1bd85810b060d4c644432384d6085c7af8055009a0e2c1c0838d196632546fe82811f7a039c07980f91bbe2cf45e38097022e17f479e8b09045a08d461b8bf11f9601a40cc8323194d3ef67af838d18c53d7e1bd855b0aae157c2e1826b0a523d7c5668dfd0a7a0a0c5458d1509b2091464a8b1306fa32cc07d80e505553d7e2bf826b06fe3d7c15c8c571a2a2ac27afc38906fe0dec2ad85570abe170c2948f5f157a323c29e80fb05062a2c07284d905562c4c1224f5f86f6345429e8f5f15220f0c1e08ac09ebf2b442c0857f045a08d45558aa3094a3f2c560850b10e613dc53e4dfd8afe3d7a2ecc01f003217626efca97071a2daa68ac37b033d33e607d8c6299df16042c1835299cb339471d8e6503d63452672cce503e607b46774ce59c3a07e467d4bc585a6059c16649f783121232455c8ab13ed04460888bc519d1069e0d381c499c703ec5e44bcf979e37f40f98ce2979f07e40f68ce492c30bac176896097932f3c67c8e1b17912566176895899f32f3c0fb81f903da33e2152c2b5054936b61c884b48e37162438d43f387b2106c1f94dab875e382a58dcb1b1b552e065c08b7e88930ebc28e90990891367e2cc8f6c8bf70bac7cb44ff8ace15c426c405b804a13fc02d85e70bf50f2e03883ca96972d2c6cf4d619ac2377c0998dac9c3707cc0fd81f91c353e560ba8f949ac704cc6b14da19f0a389a618cc311b413ed6293854099a3159c6684ceb9a7212946a24bc9979233aa7d5c2f11ff93ea6098817a9f33166424185ea9f1b0b5c1684f7f8a521a327bec0210252414a740c52b06a23a027b4c0790489141e175850707553d9e0af810283af065c0f581d69ec315fc2c18a069ebf0ae46314f5d901a250c0dc888a95b73d6c2bf8da3126e2b6c4974f5b8b06247a7acc583124519463288d7e9eab06442464f3789222cea791c57f123928ee28d8ff0934305bc246467d807a19f24c5c57f0b06262c4d0842507a6265a51ac57f0b0628d451d4f1f87322a2a51ac5810b0628d42798852910b1034648454f8b3a0aba227c885075e3c7c2a7844e910b14741d78884899316542644f1d9ec20ee2367c58305c21b3a19ac33508ae0efa788c20b05a51a3e00b868e9caf14ac25b4a3182d228c263ec1d118f92f3e7128bcf19ed389671281ef03d638ca712ce2503ea395a66dc04d009e014c66d4a17803e005c16d8a169e13068c3784efd8b0616cc23385ca9deb10d42054ef18b8a17241214eed806e01ea085c10b065200ba73cc047080539c660183d91ebd378e17882710581355e7388de31aad39de23784089ce304d46ab4d55826a04bc6aa4de79d4e131472c425784ae07624d7c9af05e225da6b3c3d11acd016e044805a9b7336e471d8e9703d239926dccdb903ee07b47264db99c5a07c470e4bd3867e12a25c0cbd3170136be21985ea9ad335a473b8eeb098e3bf26b4cd691ce2130473c4d69898a130c7764add9ad22dc409a8adc9ad304cc0978ae09ab7356c099812f1ad1356e6ad81351bcd36866d08d469acb359469d4dab9a9636ac0988db89b53369c0988db49b4336dc0988da89acb36840988dae9aaf35940978d569bc704cc6f14eef8372253a43ec8e3037221f2331c02900b105f60be85db0cc53ad60f281e1053a06ba751c09b018d055e16f81569b4b369423041d583e613140ea442d881a10b274dc325079a0d9a742c02500b13a0e2358435091a05b407f4e29802a38a272ac271058538a600e83569c4f00ec0e481c31c2f14ac25a4de98356077a6e6ca731492109453d4011865e0de2005c4c30c06191c2f384fa801300241b3800b002214c20a9c52902a50996048826500b5072e02481ca9b6701248168d2783ba070a380c41f0e012cbe59785d28e4b16cc693431b830e0be418d460b8c161c92608c2dd18212c9e2bd8b26950f106c54340a5a0a602940104d87898e130c75b428d8b220a347b74323864600d400941bf804e0264097808f022606fc02c4d7f879a0c941b24d73872241a26aec3a31a5b120c1ea4d2788d21a32692cf5918b1333e0478117004e333a691c5210e2134862908f689a1f048c2b982ce9a0f2f4c1d543df812e0f7c209471f88de1c7a65dc2e5194132a64658710991b11bc05c902498fb09c41454c4f8a5a294a0bcc08f02f2402402c4b9f887239825cccf0d1edd2d862378f5a968f0d2c60f4b1f884a3f0a001c003018d132e2fa84ca85cf09c4173828a95ff14a41358540950f1f1437f8a7f8d3e300a50ec59d029615c41574a1b8a4e28261a58b948a1f146c287424188d209024f1c46f214d278628d8b9e805b022c016489d8a5622724e9c46714fd26f62cd82b516c126462bd8ffe92d312741b84939808e0d52468c43519851c7621a8d2088f705d423d45a98e3a16a245bcaf11a46323469648a99dfe3bbc1c38d2a914f12641a484b4801b023400648a3943a12f241dc2eb11d91a964f0852f13c5197e2b885630551)) (q (ReplayFast.packedGroup 6 0x1b8c07f858300262c3c0a0812d05720a04012802915ba31345df863503f23f9c6e64add804a09ac2bf805705720a04014847714ce32f406546b18502036c14d8b19164a2cb4590808f04a61ac256cc6e304d615fc02b82b900aa02bc4df46e383121b8a368c19905020c4c30986191fea3e7432486d08dc7015c2bf826b01be03e407582b9050202541168025042e1b8c59b8b251622299c0cc8ad88da32cb414b86d116412b660ae8161162a032c59686fb8c263fd432446e380ae15fc13580df01f20ae41408095045a009410b8b5f18662d940cc8097018a184c7fa815d02c22e4c3248c7080af015c0ddc16318bd015e012805703f2318a02bcbaf011e009404a822d18460664014821700ae17cc2eb81ba8bb30c8c02e435b96fa2d445d4808f0cf1025619185290b8600940db82450026160c1358217012a0d6c2ec80bf008e1bec32e8ad90dc62f1c0988b9b02d232da371c5810dc52b665db8131171605a464246fb8b022be458486e383f2129440745d9805215fc096865d15c2023c02c85f10bee3f442ed817b15e611dc15c80f301b60a045808ad914ce032a1adc0eb01ae05842ab855f055237a45ab8af318a22ffc0448285209502561918217012a2b5432e835b1632058c59c435b8262032658a81691671025619185290b8600940db824500aa15fc1358217012a0ae4140835b01a626fc0648a11178e2c242fe8b6a819317042e1815b050214f41918025005206dc02a855b0aae14a41ce83970096032426c80591ebe17c46ef8fd102ce2b746e681f9183a1e521adc26b0afe0ae42af815d02c218947e08dde812b2bcc32e813502662ebc0ae8b82804b1bec371822b0bb216042c1835b0df602545768323004a025437186fb045617641dc853d02c6328c1e783c11915009637d8095004a2bb60b18b04804b022437d86e3045601340128aed15f214f4034802b16922c32012c6fb0dc608ac2ec8095077200941e08163190900960128065009a30bc29e8cab169309547c88058961f00fc05f4a118b023c8c42cc91709e62012066c0430b02160c06646fb846a1b8e04a816317d902561358095011e02245d0906115c10d6e024835a8cef011c05f40cd86520d6a04ac26b012a03345d08bb720c208ac57085d907720f045de40cd812a0c8c29e855b0aae09ac10b80cd09b6136433b83970df62f8483081a30dc62be4022865d026a2cc237dc04d00562164116823517a22fd412a8fcb17ce1bec02c485980aa21640d18f8b0dc601144df4859842e2b9432e813116ea05a45f646778b020dc41e1801f003207245f08be70cee08b41e08ae48cef2fd42c0858317a23f2c5f3850b14520d0c50840cd809a033457b81e11626007c0ca8bd10a7a2fd412a8069042e0ee45f3850b079e4052133c5810afe3074516884f09e6289a066c53d06460254066822b04d641842ec83b904ce322458483c1194d099e1338c8b161a0f04655426784ce20440f98c0515d20f046054267809a130c5748bf918163a1412a86fa819b16042c18bf117ea2f345f084c303e621c41a18858812b0c8c29e85810ab6155c2c183530722136404a81e11e262fc45fa8be3179a09640f98d66812b16042c180170199004e2c0857f04d6005466f801318fe027404f8bd9057203ac0588281012a2d245ba8ba10626023c79e85f706463a1403c8ae4812b16042c18267002600a4135857f17b20ae41408c7f016203ac04f809d002a032404a8b5d03f23222064c08f011201e4570409584d615fc5ec82b9050231fc04f809d002602542c085830cee0e2c33185f11fa22c3c1e98a6701922dac0fc84a510ae21d42128868961f16045878f5a8cef09ac2bf8bd905720a0463f80f3013e02740098b9306462d9433b86629eb70e2c33185f11fa237365b5831317352d765c5867916b92f6663f809d013e2e0c2c08cdf17b2004c00d8dcd1eb305bc62f4dcd96ae155c2af82a918a2077c5ff81eb032e020263fc01300aa160466f80950abe15fc2ae826b019e02b40ae80fd05720a0463f8b1d16922e8401380c51af7023c65ecf3d0bee3266191805898ff157c2ae80cf015a09ac2bf801300aa057407e82b9050205a404a8029064631fc2f8866300ba023c0fc8bc698ff3f440628b66983315fc6bd4b5f95b6299e2bf858314ce105c20f892a94cf15fc7de8f5886b3319c62e8b5718ae2ffc20684c71265004e1ac826b002522162068b6689f303bc056420396be323c4428ada806b299c279886280270054031858119be006c2ad85570b0614f41cc820307a60e8c26c81e1019e004c6448b5d18fe2f846418c05183a10340f688628027155c2ad84d90b02337c04a857f0b06004c5f88b4917d62f8c60e840d1b9a0d0c51a40138ab6155c26c803509f237f465e8b6b192a3064140804f018a0c840cb84c71e7a1d4c00944f9894a13e460ecc1d0986131464c4c1d983a130460344f98b0215fc2c188711b9a07b4607435984d600542c08cdf012a007400d858315463f2414080d1152e14f41918acd15a2031430c8f9d0bc60d641e9835b1572129427c81e1154e130c0f6860289f32b342c0855b0aae160c25f84d909f20e5c5628ab31f8e3d6a1acc01506462b342c08cdf154600742c183591572129448b4fd982c62b227ebc41b14313f262bf82b915613f0e06780ac9f7b) (ReplayFast.packedGroup 6 0x3ec6a58f85041214f46a28d471aa20c840658f3f15510c7e6a082970526353c01e8d4501f6352c1c48d43007612e467582b100c209b44ef82eb1a9a26ec0b48624855b0a8c2ba832d01520f941f540e78732039a14cc603050634e2126c24d0c6d099e0e98f2c84b30cb455b425385b61b7a11ac017041108760b78d4c840f188c7c28d44840b0ee41dd801f08aa0854814820e84071b9c03141d784aa14da0dec3131a6906ee0348c42836b03d46a041999a96065e07d8d4082fb34dc0b18d4c822f038c6a040e5860205f206ecd5716a50336066897505e226b2066c2ed05d6258a064c9af05da0bac4b24095912a225c178889a806725cc17889aa805b0b645e2402587ba1122009c025002600b47ec8a9e805b09ac2bf802d0572004c0dd8bae805b004c2ab855f005a03d407d80e3178206f4157816f178500b60098baf01ba004c5d785570abe4172009c02504d6004c1408fc9005a00e406c806301e230642bf82b916ae16042ad85570a7a0e646fe8c6718ae136410e402d84d6009400982811f9215fc15c8217165600cc579802d0c023fb429e8f85064637f46338c5514220e6462b805786422aa2019c26b00260a040128fc915160f4c5af83a31831004e0098057004a156c2ab826b0a7a00cc04a84d903ca039414d8ab0812b081c0cb40338646004c0128033072e02541048a11159902561cb8cb0806714f40098057004a156c2ab855f0b8614a426c8af71ebe2c4c0f081e5002e065401982a902de02541e98063159100ce07d80f3152e2af466d8aa315562a540198069012e045c309853506420c9455c80cd1581025614b8c9b07462ac2009c05702e6156c2ab855f0026032429e8095020200e410484d903ca3d6415440958a7a156c2ab809503323d841cc84d901a607920ccc26b01a63062064c173036a0412009c05702e6009400985810afe09ac15c829b052e032454b80ff156a3c2455181d70b06085c1168b0f155605040cc86fb1535075e0128acd0a7a2a8c0b98ac50b02156c2ab85c30afe14a47af824509b2080c1e9839114ce075c55c42038b82157c2e1857f0b06281c2468a311f81032602b855b0aae170c29480c90a7a080c7af820709b1080e0778f8516622cf459b857f0b0208d45458b1d07a6299c0ebc4a5146a2acc53240c981de15fc135805705720a5c14d8217037a2d940648c71009e025c08b822d046a184c6198beb1fea01a40cc8253040a00cc29a831f0a7a0ee465a850b193906f62ad85570b8614a429e820709b23d7c54583d316bd05de00c820880af009410b8057154e05dc6078bff01de038c5908b4d15b617f42068ae91e3e301a0bbc0fb17fd015e02b8177036b09ac012819781a63f220bbc17300ae039404a80e3023b2d7c62e40958b8205b42464057842e015c08e809502ee03ec5ab85fd01e203ec595417781f62bca04ac11d00ae09ac10b809502ed032e20680ca82ef155c2af8c19019203bc1554095864614f42ab80950abe09ac0bb82af02de080c4428ada82ef155c2ad84df1bfa099c60e898a823b025402b80250aae157c13582171f922a5c55e8a91055617f454a80f3158a1034065861b0d2a14f419186e915a1025602b80250aae157c2bf826b012a0ae4157811d02de2b2208ec5570ab614f41cc84db01cf018c00c837281932c045b285fd166d025601285570abe09ac10b82ab1f922bcc5ab85fd165600e41044057804a155c2af826b00ae02541558f1f1f9102562af8235045a00942ab857f04d60ae4157809502ce3c7c54b8aab159a2a6c0f682ac812b3c7c55140578a7a155c2ad84df0646157c11a822d036a00941358057151602541d1835880af015c2ab855b09be15fc5518aab15a22af4566819703da01a41e884c704ce002c42088790a620f4c0bb8986812b004c2e0855b0b86157401b80ef1f0a008419c8079023a0eea02bc25104b230ea012c0e7011e015c135857f0572032414c82970502025411680250052004c10b83230cc617c42f98fd11f72175c1ad81d703d612fc0cb8509037a30dc26284a518563cd4614435b8b062d3408b831316422de40a08b0e81cf015c135857f0572032414b86e305020254116802500522ea45d281eb0a123ee42f885d881931b8c135857f00ae0ae4140802500520d6c07380f301922c645a28097018a3cf42fb8323178e07e402e40c98c9e015c1ad80e701922d6404780250332085c19186630be2404c3248b4102d22d9a064c0250c9e09ac2bf805705720d6c07982170d621b4406446b1811e0094135857f00ae0ae41408029197a045a327c26b0afe015c15c835b01ce03cc3718281012a08b4012802916a22c945d48d7b022d0d6e371826b0afe015c15c8281012a08b4012802900aa004c2c18ad90d6203fc58781410c9e0d6c0fc8c368c9f025402a857f04d6015c3718025045a0ae456c86b101fe160c0098b0f02820a0410b819915ba023c3274add97662d1437d8b708c9f025402a857f04d6015c3718025045a0ae456c86b101fe160c0098b0f02820a04014864f16b22e1c33c81f918f1193e0128199012a01542bf826b00ae1b8c07f858300262c3c0a082b90502085c3278b6517261bee37d83128c9f00940cc809500aa1b8c07f858300262c3c0a08029042e2b745a086490c9e401c64c4add812a01542bf826b00ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a431883ab11f106d625c833d07a6246a072c0e512520f4c48d833d036a255425cca87126912b619d8b8c81cb12e43d78583090206d44aa80e508e605bc49f83bb005e12b483d90291e8223e4485810f05d60b0a256c1b512aa12b418344b9836a255449a8589095a0f4c48d80b7129a13c42908716895b0f4c48d81b50dca2552218d07b0e2106d6241844712a224d407283d312360ddc1b18481086206d427788128863111c29c41cb89de074473a41b58afe15042f585b1192e0c440b7859b12163d2476740e58a4e14a44a6889102c624d4072895507a6246c19f81b5088e14fc4a8837709ce0d8c7728e9f0dae1a3c6ca81cb044239020dac43312523bcc3518607095a204a072c9350a522244293894d0a3203940da891b086224a41a18a86836b105449a858f067e3f940da40e58b1e149c4a6857b0a52224428c847707a614fc48d833f084213c45c681b50b523a8470a81b90126039212cc2dd04b112ae7c280fe845301c478b82288953091c11e82d90429115621985b087d7124414c43c58af241421dfc2eb204d0ea60e281c90a5241ba072c0e50cc10e6e2b8827904ee2e2460f42c39ef21c8433786b50aa60b0a1bcc12b02d2116a036c06d04362db21b9c1d306e10dae1a1890e86d32c1c1b4833d10990da61a18b068367149c0d9436785622cd20dec2dd03790d6e0e9837486b3257c4b741b5836a13c42d14335884a1c5a192c50d09550c8e19b83bc863f146c593431386260c5618a8e2303e633d218ac1f903da340a189ce491a5e07ac73f429d8882166c2814299868612a20ccc1991b1235d410c8d8284b70b7c4ab425984d60c52128c51d075e0f145aa41bb84a206ea12bc34b080e15bc60f42559e860b34084888c83af0b6c0eb424f9cfa0a146ed42358402378a10ec4f310bd08261768a46840f106c63241d988de10141ce8e7683af28c43fb41bd8a523bf20dac4f1095d06be2be8f2483370b7c18c419983323a1c10f8e328333088410d8e2a832f01ec0bbc0190771057e0d18258822f107c21289e68197142c0eb40c7835e0782060c459077d021610a8625041d020e26884d70ae90206267819a805318942f482d4801316740ee84da800f023c02c4005800e34ec0028cc11a9e00240f68d411a7203ec14180e31a960e640148d331a8e1a4479e80c68013002469f80051982001c69d8085022e352c040861b010634cc06080c71a8e0e6414c8196818f001c69d80cb043a031a060cd4f000a33040038d3b098a03040bb8d46822f001418f4085800a33040cc864701031a540148d4f000a33040038d3b1f0a018c0408019018102060028cc10d2a00a414185e71a9e3514675838909f500a66a780051982001c69d837b07460e641cf8d4b1a8e351426286ed081a00a46a640099a9e001466081b51a6e001c69d81f10496024c040837b07460e641cf8d4b1a8e35142628321001202143238d4d0d2a05b41b4840d1a65030625f84c51e5e351a040c0071a76353c0f8800519823e1403182831a8a33ac00c907f109a0dfc7968d46805305b469940059a9e001c69d81f3022e023c69b815f02ba05846998d351a860a1401480810c323cf40028f9d0bee030425f8256832f14f46a84117800e34ec0f9811682fb06c410a41179a9a001c69d816d02de34cc1d48d42810b02140038d3b098a07646a6816d02de34cc063c2851a85030602e838d070e351479a8d468053057c0ae81bd1a65001e0418029032e001a014c17d1a660874014409b8736067a003c0c1036a2b5c56a810105260a7413381b50202352c6998d47081a35340608293052e001c0b4809b0356195204dc1691a6a350c04d8d3c8183001c0ef8de9035a08d469e8d47010634cc6a080fb1a9610346a6816f02d2350c69a809b85aa0afc415408382da3532003c0831a66045c00340838136020c003409b83be005c00380630732077c0d18d390182353c0fb809a8183351c0ef8017000e018c1bd81e5097e35441e88d4101f6352c206836b0d223cf40638255157d020e04181dd0182353c1048d3f03ee34e401d81c9092e3682041caf703c2079469c82811a9e07dc6a08d3f01f6352c11a8d47081a032c30d8695040e14f41e88d50800f353c6a6816d02de058c69980071a6d017e1cb83c28053353c003ccc1011e2b5c56a80831aa200a40fc8d391a82068c7c58af7049e0a741498281097e133c6a38575070e35340b48d35157e0c4c585861b1e7a351434a85f704b201641f4800706ce0f34561402981063544660808f15ae2b5402f82811f1634e401481e503be12fc26984d5035e351c3778d49066a353202fccc1011e017c69c80290cf2096a02fc0831aa23304047824f1a8e0e1c02f8d4d0be205a47e881bc81073304047808304b734d412ac1691a99093e26a8af6813714f469f408381063304033809b1a8e13041e883870bc2093c0fc81a31a71026e0b980c1021205c4033808319822b5c56a809b003e068c69c837903f2135c7e781af079e0cd46a4409b8136020c660824f079e3524192832f19823e2c1408b0b1a8a0e441b8424f8136019c3f940839982020c12a825b049e34f46a18d3f035605ac0b38d331a6a0c8c192cd39005207e44b8867886473e2c17d8aea863f065c66042099a6606d40f0831f00c608241d181008413018c1bd8d4f0502) (ReplayFast.packedGroup 6 0x143e1d7850e93d3106c4db424185b6343c12049e194260d0c51542998532357c63249df883e26da4ebc2971bd126be7228d2b03d639ea4d6cedd14ae39fc1428ddc93570d7403d499388ce264a4cec1eb1ba1262e6d784330aca330a4bacbcf1bfe33a40f58e0692e73b7c73784c51da125c60aa8af502a10f1628e83c49237246c6ea4603883e180a4b7cfa31d4525960fa8d0092c7011c849487590ea258c53d84f51459258e27784e9145521d6428887509ce21e2039c5710ace15b42b9807309bd255e13888e092ab11bc20547cb8ac6159421b87ca9177126c0d184b6916b267445d841b1169143e4f08a050a1d254601c8062929b2d2c6b08135025e354a006c1310019086610c8d70928f0b6416648e78346239c0f0493f875e3fda49ac06900ca01ac6be492988d6102a48dcecd081a3b5a485c6c5080d0afe15f89b291f30f744f448eb8b6615d41f3c3e907ce0082473cf85034600ec0e484971c4d1bb62b786ec8147028c55681c891ab386470984c71c0d19de66286770975234e15a859b16dd233602081c884cb0d8c618400184960244000826491370b5c16648979c6e07b472d48359dde20d244acbe91cfd1e76295879d113a2e22192c52304c206e419248918ace15c426d488d91a6233428f8a7c910b0b843d8479f92061e7c08788ea90ff15ec51d47f78fee246427b88108d070bac341485b8faa13b43c7483385720402409c66f0c820b0414547f789da275a3f9c6f309511ba635e861d0c5e1c9c37447c78f6a03fa341c68306091e763ce84b48f7f23bc21388ec8f6b007400c80be8f5f1ebc27984f713bd1ebe64f883e8f3b1f040e084bc8e3f2274823471d8e3a18d2161c10f05851bee37d8a8e8e3b3f9c75146fb85d61bea381cf510ced1bee17887b48ddf0bb417588d48ddb02b440b46e9a0d620da373c1750a0d1b96417851b106506d60da87c488f711ec5bf46e39e1e27f236fc2eb19410b0672a82c11d463e9c620417d8ace15b42b9817c8daf0de423046d185e2409a367c2f11edd1b1605980bb0041140e23385028ccb106433246c18a3e1f1a358ce1b1c491a8e0c98e828237128408d4537887214da1adc55b06b50a7615a829c8d2b0224742415384d6054a18dc2b10635030e29480c28cf315a42b084d9073216cc1e9847514dd198e16d87028cab14a42aa464f8a363d4a324c5211f0d188e28d8b5a887b148421e42f388da0bca061c2dd018517862788fa08bb307140e481a51de1175e2bc89408a1b0e441ea41a9808a06a226bc08b1f51015e1bf805686b7158c2b8856906b5134605e80b5102d0cd642d84f31495039619a895501ca251c2688935066a175c4aa44d38752091a256c3d70ade42341f8433589a612b40728947066a242c2f585850b363d245f244d38a1a24a426b87af09a62a0226bc50d125203944a3857f09ae176449f84412102246a26bca81095a1434494833d09ae27222ecc4690b661464794907a89a703944a384ad066a242c0ba847f0d861a7c269450da01e1ebc286843b0bd516a629486ce8a1b0cd448580e5128e166c2ec447b951211ea256c935082a03944a384171252107448d8335121616ac7ba856511ce1c7c2a987ae8863165463e4335926a10c44738591066a14b407289470bc22a62218cc0d12aa0cd429680e5128e40fc49a43358a1a25342d4862312a2163440980e5128e2bfc606889112aa15e42768649057a10c460f907b0ade1f0419a8717008a1e74494443195fe22442d48c0d12aa15e421884ad0f5d1926286894d0a4e10c43d784ad0979191e0f08af7093612da311cc61210e125c2ce804915fe408426d45a98a1a25342d4861b98c2421c30ccf8b0c2735cc26e45a991ce1644409895103a2079457f80e5128e24d483d85e10fde16a460985ae8a1b14342f089348a1b03944a3861312aa143444889910fdd184e15d8951212a135448d4431886224d2286c0e5128e161c286443181ca178421882e5128e181e2c78be488630b7c0c68317056e17840c68c1112aa162421846038d8a3162300c52904d60ea406145e78b322cfc7c58c388bc303944a3841f083a255484a891a8b53039449a89470b5217844aa841f0bad178607289470a0a3dd42f582b711ce10544858bdf201916a6072893508ea251c2b285670ac616a449484170bc225542cc89510bce246c1b18e7106760d0460f894c8bcf3dd447380e5128e42544858553201a204c3d7872303a2075c32082e711f117860728947082e2a1c62c833b0dfe307c34f8207129916a62b3856501ca11d44a385a9123610742f087af03ae278c47c89550e020b9417582f11216239c1b3c2df06cd178607289470bae25545c88f75121617662a988e68baf039469289468b53039423a84670aca10e44e983450772168e0b484608aa705d45c04537817614c61a684068a1b1b0457f425b82de096a284c46d1ea9140e4e98f830f7d13ee24884c88317160460440e581ca25541e9891b0dca062a072c0e5125210fc2238951137a239c1e9891b126a204c20c81d109de079473e40e581ca115621f846b091a11546d780eb18dd135e1ec893489ab15ec27384910a423ce45e944d3a11224d2268c41f126912e6235871c8757160c54241b5a0ae0eaa0c5c1b5125211ac2c180e510fe161c0b9818b12160c1c7b2907b0e12)) (q (ReplayFast.packedGroup 6 0x20406280d3066a077421c859d005213fc26c856f093a074c0ec853712161b142e4871b0de6072440b86ed04da049432a4029810203141e980d3066a077433c84390b060dbc1cc83910d8a03fc48589d3081605cc0ae83d70ae61c6c014825d010615e41b48357083e27f479389f486d315e418486810cfe1a1c2d78f0d0c3e309423e851d139d0cd62ce84db112215bc157853701a2205a173c345067108762b785310dd907662b784d103b105c62c183e5179503160b8816f018906d632f84d907320b9a062c08102e20f4c0da859d0502295c062417182e2020410e828107a60bec06242e7872e041213bca7f0e4105c6040821d07a60a040b880c58b0e09dc0628a55207e196418382eb0dc509de2c38f650e1218c41ab86a10a5a1964183906d0a3229d20b8c08102e20f4c10e828104ea09dc093802884ef00a4084827684f3147438842778b0e294c13b80c59eca1bf435386ff0d3e15e419a83f307b2300c1ef84110826031479f805684ef17545288a5914ba24fc519421d87a606d610e817d09e63f320bec853083e21520b8c08102e20b941e98ca1043a0b9c7fd41718b3a05c46688d1482e302041e985871f960da42b9855f04ea09e413b889102fa14b429d853d01a617bc0b8845b0b92169c65441719eca1c1c30f8ca90b4e0b84388812b02e205cc23f81b50dc517be10e82e70af217bc61343698b3a345210ecab30836109410e408386be020c1eb83688d430d5c52a82eb138613cc41546938b8e15021b4c3690d2613cc30b89f28d27185c41c43698c2e0da427986df13850da636f882a86af20e427989f283a7127c0e9427182de00ba0e9c56f093a1b14202408187aa074c21a81d306ae0da4349827108d602042b9829305460b0c0b18fda810305bc0ee846b0b0605a44da83bb02c600bc0b6808107c61b14255840a86d31674816836902951a4e2ce84d906e20da61f1832715050d5e235856f093a0b0c1ab8a8284e311ac4fb41d383a614b41468a5283a70a3465d859d03a60a341388ca083a7074c1b445a7847e233412143698b3e110c14683531dce0da427984f713b5074e1468cbb051a074c650859d04e3295c138428d851a0a6c27989628537212420d884683a7167437280d30536127426c83310d26074c150829701061a8404d81cc83a7167424e84d90dca1a4c1e180d306a600bc0e982931d621a841b4841509e613dc50983068537167437280d30f5e0a6c17282970d4210543e287090c620c0c12e85410a52169a350c189094704044a88104853716741b884ff01a60aa42ce86e506e213642ad8569091e13fc1a987af0536128c20a848701f203ec07987c50e1218c40b886a10e02169c13885291ab11c062ad9029024a071403e804b102d1a861ae863d91960c1a138c7af05d609c2251c35313ee119438d825d04da18f4773830706d2128c27b89168c7b1ebc2bc86a10c7a147479582eb0e0207fc4a387be8e0314742bc83af12b91b9626e896909b51b46278882e8cb323dc2798658836b0c1c0da86e509e623da349c5bf0a82004c13646598dca0c1a2d3c8cb0af2413a19acfbf06690b9e28e8334858739e4202428d89ee13c42138856835306a4204427191da13c447b42298a4a08a2103c1dd029506f62bc827111b20b9c14682c3040e169c0de89168b4f277c4dc42078586081c13888d905ce23b42d38579037b19640de8a7b140a1c3a32cc65905e2212c61f46598af214844d145a785e229944b58a1f0b4e2862161c2070f410b0629085b6851b1f1437e8f0d11da25f42c58d2284e3081c4ac86d10d260b0c65082c113ba19641388b8102ea2452138c2710b161f443808c3f0ba60a3427284f30e42204c39146598fa6154c51142c38d26162c4ac85791942260447e8271082a162c1618c3f0ba6139427987210e4619bc3208de305163fec4c8851b0cb10b0e23587d3170205cc24681690586287c4dac3e11b4926064bf89ba8d272564349898292ff14847fe4971886a11ac24646d18da2256434989639fae283238dc5c50a811b464ac8ca0840f081c16f871b0da225c420a80b912c525c63e286fd12e229ec47649718baa2602368c71b140e25c447687c50dfa3c34368891092fb1b4450c49718e36081c4c18c490f8a1bfc53e82e51322226460881730b0e260458f897c8e370bcc173c8d911da0bc417386938a423fea173ca0d1fae2a72103c71b05ce081c4b88a9c840f0bcc10342e792b2081c17982c193721c044db420792fe256438d891705822764349858b1eca1bfc34f82068583243c138858b153a106c61f85d3051a139427987210e4619bc32082c105cd25fe38d89bb136a14844f48ad28e3725644c18a7d05e614844be871b12fd29f64c0870112fd29ee1788b9894cb119c1f084b9086a05a46d249a3821e2d3a284c1910335096e12d850892d73e7c50f495992b225ac4ac82f1134506c60d8821294af09d40b6816900520aba525c57b167528ee2c18b60946b16a40c14a2d8a42284a515c91505662442513c4ed144d258e237840508160f8c1ab8963008641c24b1c96306ad25c682d891485e711bc17980b9086a063c4aa848d008605a44b84a2987b23faa509c51d1451046e1ae811a93b7288c514851d05662862103c20713b528464e4854b0e212816291851b1161213e27984e5109d) (ReplayFast.packedGroup 6 0x149428e88b083bb22645c687b683530aac387418590b202060de82ad0a5206142358081113a229c0d482a0810306f415680810309055e1c18d18810313c42c1846b205213dc0ee815701022a720c2c2ad0a5206f41848497113a229c7408185209a00841f286c5060506161568309030a22740de84971d0214a4453802107ca421c630833500120bf4085852d0b3e0ae429488a7113a13dc362828d03160ff40678258851b1724202841505190cd6004861a830b0ab427b8185084210a442f430989e213dc0ee88690b1610a483e42ad855a318419d859f016e13dc2bc830908421fd45c687908613421c6308009189e1862181c1251f850b9e45d81c2855b13c427b880e837b06f440384f7121d06f60de8427083624420dec1bd18c20cec072851d14210a364138a54837b0a3431e81bd030a0ab40ee418585ba06120dec1bd001213c427982ad103506f631e80090b3e13c40de82d903090ab63d787c50dfa0aae7868b7e83bb002441084f713050616294821d04d606140c383188053125c45384b5205a077401442a98b0212c417342a381520aa20b8c041008a056a081c497167e0c9c8164029869200a206ac52b0e3d01de14982a3020500a624b835102e1002600483d3001200a4293807708d6229c0d480d5113a0a861f2829b8d8a23420d4c01506a206a415040d58012167c01480b70a4e01dc23580d505360cec83f82bd03510a6e2bc830910b62e3445787f08353229c2c084b50ade15a42b181a881ab149c453859d18c2421c24b8db280ef0024155859f005202dc156852700ee387a069c89d0fe612f203bc0090556167c01480b7055a0c34293889d03c2160412e80d303820a0c1198a3f00ee122465283770536035438189be81ab00a425a85710ac61f0406a8bf314aa1f1445b870918b61a92069c009055609742cf8029016e0ab4831830d0a4e22740f084bd096e228c19d8f850ae2158c24c83b9008e034c0c482af137e0b940b78167082a121c22f87c50dfe1c2434f863107e20c0c288430d85620872156c0290a4e0cac44e85810b3a318484384971ea21c0c024830d13a20c9c4f68b3f042a239c19a86f31de2090c36b85bd055a2ab4149818901f90cd60148c61064e14f465f43098af213dc27587fb171a1e52155c0290df20aac14dc309053613b448c430989ee13ac210886285672e243e084b4855741ec183400987aa00a4293800902fb0d2c21c82b2801300240e981178556045c20f817c8557109420d8a5b09da217a0e9c31b060d05f652184ed10a9045e51b84ed10a502c61ef817c80130f540148527172a167484380d1066a00240c080ab171222ec1c88b3e815702c45b4400980520f541ab83351436149c5ca859d210e03441a7849707361604004835f0e3e227447582ab08ea0ec41ef80ab02f903461ca88e7167d02ae0148a1b022e125c293871f0b020e6c5ca834f068e03440e980ab16d205cc37985a100520e6c44e8a1b07e614b42838c270e5218c4182830905ca07ec04289471996334c67081330f850fce2938b95072232fa1efc4250e15045e08b89f1083627aa0e9c1d317950ec6051836981de29ba155c0d10b3a0aac4738103039a028a1afc02907aa149c5ca839b0b3a160424b834f0012227447583b7143611d438f80d1066a421c1a383690762294c2968cbf06be0f5c3e286ff0d3e12b41838ef90a02185c51c43b1979635b427c83b086d3034415588e707620d9e45e8102801300a41ea8a1b210e149c5ca834f092e0e6c0e188bb001214b406985790a9e0b9452a85a1116a17442a1872086af149c5ca834f210e0e6c158821d03860be406988bb0a9d0cd61ea80290a4e2e5420a8393189e32fa18dc51d01c90c362938c1f0d3612da173c3f90ae90616172830d03090ace45384b50ade126c48542a1897a12dc133c3510f8109661418102843b305c0b0825883a735b4056411b8b6a046a0c9c51d075e3b8a088c3e708c500d623285ca8053074c014803502220874276819314f108760148873032714741598192806b00a427284f310ee146c01a41d98a7a057418c41d380520f4c04d41b5806a064c1598110806b261c159803482230444434419390c213b453040358b3e139401a411189da29ca04dc5e1109e1784513884c8053167401482b102220f4c0c982f901a60c6c1b3865f094614f426c843501360dc43da80fc822300a4088853d063504460148aff11962eb4014811107a9055e368882882230ac42ce818701a606d2062c6af02ad020e16e8600810310844304029805205bc04080c50052020c21c81610a060eec0b5811103ba133c854829703a6041408083e51f0a0ce4362411180520204062816702d610e408881d30296334440b80b30439044604080c50052020c17d81610a7a0f4c29682e507320e4481d85870af229542e881110e4216bc0ec903f06ae298c0ba879083b31474531886c810719e406981610872160c2ce808305420a5c082810104ce0184059881709b1020e21c84db09ba15bc24f849d0722242a014c081018a00a421c83d308ea05a41f0846708c23e0c4e94029810203140418028822304440ec8507107a0d5a0ecc82b0c0620b2041c4390a060eec069802f010628740ee84cf03a60f94173817083a710e4030834d0749020e1b790a90a9e15cc29b8ade8053))) (q (q (ReplayFast.packedGroup 6 0x3945d8844e8c77149c0be461b8b3a318484381030092349a30cc57d121d185e1ad8f330969184e332872684cf099c05a46058afa2492301c3af1b2d18061d78e428b3f15ec3f6410f85d6167c08786e88bdf06e444145e5821e2502211c34108450fd62f283f484ef09dc3aa4423884616341b18e708bc325246d1892a8a9f0d0c2a745d58416285a2e8cfb101c9134638284d08b9f158478145bd88ea26922d0c01f1e0913ae29184ea8b3f043c83244c79af2131c6ca458b9d9e131c736457984be15521fac34307e915ae0388b848a9f0cfc50744cb8922132a27dc4e909f502f623380bc8a931f2c2d540a38142028a014ca090051150e2c78faa81a714ac06942ad84d60ab229bceb5055d0bd617a8aa0833706340cd43f1867e0fc2298c01703c5144609a8dc88a170b7c208418b85c2062a05ac56f016a39da062c19108da0b7c0624507917a19da281c35912b20d8c06445018a4214943fc44ab831227dc0b684aa89ff0cf47384285850a347227cc79700e21ffa27bcbfb19fe07a46854225844a18ec52344f382ba03fa21ec3af0879113e087844e899716540e884e909961b2a145c1e9051513c645c88bf082e231a275c1b907e513961ec84170c9d13664b38a4c89a33d3c52244cf94d229dc20b8a4e816302c44378865082e2172264c40b13c113062bd8688895b356c6d48004894b0cb4649403392c200ca24ec54913e912262bd8f3688ff083c214445f8a5a2e72214c2cd02ce3d0a213cec307063b12212c4190fbd10861bf8ea4883f3b641bf8eca88373b7c76883871a3d104e26184c11cd10ce62b28563067110462d98bb886b30d64178895f134d102e19f833d14990ff64b682eb05da256a1fcced31d1e142c76d40358b6600d21f9c57b1f590fc619e8a4087bf30841c28c3084af095c61043a9916e2bc462983a8876b30c461083811ab600141da81311b4d0ed66da83811b6d093e76c824f0769095e4a681eb04ad0a1666e82851a090f3e1e784c3098a3ae21e7ce5d0982399a1d8c3b117ee33cc0f78e308763394c4b28e2087532bc461e42638ade1594131436f9dee3bac2858e92866b0ebc43343099d72399c2628ec0831716cc234818a817b0f8405e832908c10c0e072851d051b0004450427d9516091a13cc4950a5e1322126c3d3016d09263ce80b6848b1f643ee83630f9d08f61ef891f083e248a046c511011902f61f085ce816b02f405a87c0846b200c0dc888083ab021416a41cf86ea0cc420141bb84fa0c0a0dac5b51469026e04d88748243007409041ad8b7a16e40e78244806f16f42dd80370072271a08bc38703a901b612e806c8197024c12640bb99c636e2046c8f913cd020605c802d9f0a1a8a000c117010208d4294817d01020f4c000802c80970d2c83f402d876206d2000c081022e08d400082e108de00b42b58c8c805b14a47bd4001805a020411a81170a522824000800b85ba09ac19a801700f2020a000c02d010208d408b8529141212fc10b837b0012167c15c828d05fa000429e8eaf0096396426e800b07323f2c71a8d131d52418411581f3079e362c74480890375012e6f481df1d12007c0ca83b91d520f3c065400b9d5e184c72c8ea503da12940054001801200b408b82fd046a14a40408a09051a167c15c84bf042e0dec74a804b162e362c04680010b921a4c117852d1d120c241248415017607240ca81a31cb207c434540bb869a01142054001962e3a5429482171fc60ea46f4803b11560002025c009005a045c17e82350a520204504828d0b3e0ae474a84bf042e0dec71a81f700961724349852d0612105405d8af5095208f46c581950356023472c824b0d1502ee00b834d0952097c205404b9d2a085c7f182471bd2417c000c0011cb100b604083d3046a045c2da804b146a00b2025c2f7030e3042016c117010208d4004859f05720fc429e8279035a0dbc1cb8d730732224401682ab045a082c02583e51215012e05d804a87e30b642948a091fc6082c1f981c9007601141f843f38a52091c12f905f07e310e47b381068763148428e887309da29e21cac2ed1001033e08c80cf13490d7e0228150835b37a40ef81ad00590d5e23a8eba866b08542d34309851a2952000c0011a2504460938110860f049c183845f0ae628c2183c12708c10ab616e85291fba054a155c22b0059049616c801d002a049482940738abe01ca13cc4ff09ba37a401642579aca35546b18de0844f2acc7e6411781020f4c08b8227010209e420a82ab168e0d2c12b849b0cae41fa155c8cb03690a6e29780e4822f045c13cc2270b0e0c1c0de84ed04f214943fe4117844e045a146c009104e13cc0664263a1163c2a113c081044e286c11ac5870102039413c8235123e107c1e98922846b106c21283d3125d089e4658081044e08d427983d304c6250a11ac08107a6203420f8808844f2b4c004880109e6238a0eec70f0e42181455241bd8a4a1474467408181021fda0c2c17f044d02060ee8185092e06f444e8e8107ca14ac453829b0102039428e8a2a83bb02040c28259210e318419d859f016e002411a81dd0c3214b42bc870f1e1a3dc447e41dd8012077211ac185010206f412c8c610676149c2c180090af20a342358ba705561c3c33680e5110608d447642ab8b3e02dc0eec57903b90a360408a2b04b3) (ReplayFast.packedGroup 6 0x2266c3830880bf379c75640479b8e384409a8d92807f17bc707403182d21b14010402785960852003c0070062380a003c03f1cc634b41ce837b004e397c0238e5d079a01ac0038dbf1cb60e8c67d8e6502d205b46f68dd3025e032a02bc5a308e9011e24183b2804f00c4701804700be009a023c0311c0600fe7318e6102da00fa018c1631cc5009e013808b19f5009e0238e5d000e36fc01385f10bee3ebc2ed8031025a04d46bb817700f100c60498e5b1cca015c733853d1c9a00c40444093865203047314027811e001c6df80271cba1bf402c4047800e36fc6f68099025e022c67d8027011e011c31a8633200e3edc02c8113009e2dda023c08b19f6023c0038dbf004e37b40978415074e05ec23b83d506f601640df85f115de3f44751804681173574731404f888a0eda01fc173000e1054080403181261bda003c04f1cba022c1b8804f1cba00fc06c8031000e0cc454187b481170f4c003404f8062097c6bb80d91cc2001c23b804f1ba6103473184851c06022c0b48dec81171c7426b404f81b2398401f804f1cb502260b38e58808f398c0b68dd2807f35cc72e80d91cc23e1467d838501b23e1467d80310de635dc6b98e5d008e398434a85f10bee3f442ed85df007e0fb405f809d013e374c6f6840d1d4500fe06c8e61000e11dc2168dd301ae398c0b48ded09ae380a018cc0117fe001c0188d77007e26aa018c0e91bda050c05c8e03016633ec0188e5b000e11b460080891cc20ffc1ce808a8113022409684771ae639741c286990d2903a605c8e03016633ec003847709ae18d4803869501b21be473040d9800e120c73140b9800e121473140b38062396c078839f01b203a419a408b985a0d4a018c0310112022c3808cfa8063001c0188e6101e204b423b8cfb0916380c0bd8635200e428c73240318062374c027c04f017237b4003847707161a542fb85db09ae035c701404f8782397c7318459077500c6018840d1cba001c1e08e5f07a60f0a018c007025a013c34880311cba0f047e58e5e809f04b400384771e7a176c751817b1bda04f4701403186420df4018847717fe0d946bf8e6307a2397c2428e671c0605ec36e86351fce14f47518e4d1bda086c1028e4a800f39940278d77000e04b429d8e5b07aa0dec05980ed1cba0c840a08e6101e233ec34a865d0be2085c7d78aa91cce14f40c78e4c828310542d880b300b903b61cb8e610b62017611e85e0809f03b4003c0b3000e1ed41dc4007809e35dc059800700ba013c6bb80ed807e2aec34b8bff1802053202ec09d161d013e29d86ed1cb5001e6e98e5f0a76396c0278e61000e00fc1fd404f87aa0e5c72e83cd01e233ec732804f00d614ec72d837b1cc60174096850d019700ac027808f02f2428c2f882690c6e05bc72c82e902d22b2c6f6405d87aa0e5c72e83cd0a76396c0788cfb00563994035837b00ba17c47d78e9b079e05bc72c80ed1c06032c38240079ba60f5420a8007081a398c72e839902c60412003cdd31cbe14ec72d83d506f6001c1cc8e5d1afe1a4479e8ea31bda05240a083fa829314ec72d83c120be35da003cdd31cbe14ec72d83d506f602cc67d802b000e01742f88fd11d4613e202eccfb00ba1a544558ce520b235da003c53b1cb600ac1ea837b078235dc0a481411c0637b44b780068a770f541bd839d073e0e447308cfb1cba14ec6e9840d1f06397c3288d7f1aee1a443798f3d02821c2229dc16d1cc514360768e0289f337ac6f64335875a041205cc0d919f502ce0598e5b066a397c05c825f07f70f046bb433587aa2e7c059841513a60eea059cf830a1a0f541cf83ff08020fec0238e650002397c5ff8c010b621c2c29e853b1156172c43d8af5066a02cc05c8d770dae1eec27c470b9cca16c426e83cf0002254a384cea31bd91c1e1c2840d0ca3194434a47058a7a39320c7c21b0442392c0c78e1c8e0303a470144fd897e000427e46fd870e399237cc38f1cc91bb61e08e5e8dd322ec0ef46e58832306a1d8c46b1de9089638a85ca816b02d405b417185d60892041c19108da0b7c0618171010507a60f483b08dc72f7c3aa46d19ed6300a365c35d07a91b162b78571015918162bd86048d5f111423a46a7902a3bbc44940878032018c7e280868d4b0f7435f46a39f121a8624b85991f1640b234dcd07077d1a2e15b821c8d1309d44a3467f8af6245a33cc43b088d19de47788fb150e23c232fc83b11f914de2b185710a6e197a332c2e3034e0b52327c5271e3907c654681f103f607cc72741f19a1207c467e42658c9e21e4428879704ca2192327c2570f61014e029806b079a3fba11ac235120d17be70481f11c09129e02480430aa90a1e2538ee8838f17bc402418f850e11b457385b505b630b40e3818f02e113de1ba83a8850f060c57341f585fa00ba0f7c0b91de9045e048824b022d07a614381ef03ea07a427b840d19ad07d6678840d19a907be5fd81f503de2ff2143c64f081a373c4ce8cd8844b0984112400f8b6a0bf401783a7050e140c007465982c2189232bce3d03ee3a7218ac3151db9195664084068c9f13dc71744ad84c208a206ac3a1096902ae295859d172a30e424b80d10156035205ac34b016a12d21f2c4ad16360df461842a3854615d2150c46b086a0a841f28349080518f615e87c0889f25043d8889311f6)) (q (ReplayFast.packedGroup 6 0xbe27d85f509c100361e9800d0c9e1194293802f08e6116a046ced31d32346c7658e6b079a045a024ced51bae34746c88ecf0e0e3b62017c3e10655009629782790c163dc2006c025001a10540e9400d801a15842938563004a10d41e984b520ee041c0178049087e0ae42b3832b155a010673980d912a500be01283d3001a00bc2b085670a4e10d41958aad0ac612d483b81e10a720102044c52700bf158c7bb4041805e0f4c0038025087e00342b085670a4e10d41958aad0ac612dc25a810706aa0c9c2c284150b02150424380890b96254c11981bd02f500be0128435087e0f4c293800d0ac612dc25a8f51020e0d54017830320ee159c0bc8189016e070c66280fd02ca05ac31287b1147a1bcc591402f8312017a006c3d30a4e009421a8041096a041c83b8355005e003202fcc171f1100be0438048801b00941e98527008200340178435065610fc0bc805f14de16042ba8291057100be012843507a6149c020800d13a200bc19585810aea009421f82b9086a0f4c05b808c801b149c02084b5004a10d41e981071ea241dc4e884b7087e05e40c48581012600bc05b8cc501fa05940e1809d185a08e4119822f01ba00340008884813b121c01240938a4e010425a8025086a12dc21f83d31ea205e40c4824d198a04f2024c4350a4e228c2c081c305ba3292020c0250ad216042b8843507a60104363849706b60c8c1818025087e254c1e9891d004a10d421f80e5128224ac49b83af067a0d8c7704041818206240bc8025087e15c424d80150092149c25e81c1008a125c0f08041049a024c061863f090e149c24d849703c20f4c012835b064615a421f817900be06242c08143062214f404e80dd0f1e1f5c3db8b730fa902761da814d013a254a0a6c001112a1eb20a1c527092e387a061c1790312030c185813d82d603f2061c527004a15a42c08ca4818306240bc8025087e15c424d80150092149c25e81c1008a125c0f08569049a024c107858101820b8c65240c182f2062416a813d02d63eca049c165025603f423f82c705ae1772024c025087e0f4c05b8025087e125c0248303008612641e98435127200541ad849b0ae205e40c481430186083c0f58093025502763cb87eb0fca1f5c06084ef0139050e012843f092e01241818953008612641e98435127200541ad849b0ae215a40bc805f0312149c2c084870b9605340f0863f05f604ac17181431109053624b835b093614e40f38bee804b149c01281070ac617ac2938025020e017c1e98019092e0dd40c4848d002e11ac2368179029a0c0c83f86f3127203fc0b281eb83c209920a6c527004a041c1e98019092e0dd40bc81c100920ea412c828d1239041e1b084b6804b0f4c293805f03121234235846d0b7605e42c088a3004a12d40838527004a12d402f8189091a11ac1e98355064e41dc451846d00f23c740bc84470b6217ac4de81e1056e1c0c2b381c3113e05940b585390c4a021410281eb0df6053420d8ed907f239ac26187e8840b256459187a0820f0d5483b81c30e0603fc083820505720a7c14a832c83d70f7c58d402583120f4c0bc805f091a11ac29388a30ac6126424d85eb092e0dd425883a91222123c78e81e103d6254c5108a2f075e35a42968024840b05ac60841eb81ca162400083c482f30f4c02f81890a4e16040bc84b720fe15a42b88563007a25c4363417987a60a0a0b9c1ed199103166ba8d7903d63332051c51f0519017e05183bb02de00bc0c480c5182205cc1e9830300bd028e2c080c5077605bc017835d031230440b6889d02e6149c1e985410a72120c24080d318c207041418105057212ac15080a3198905ce062818902e605bc6084173818a0eec293816f005e05cc29c81790a8105ce2938581210e31842238599078e2d8c06581c1020610cc14986c6818b05cc7cc80c50a4e09b470f4173818a09b41e980b70a4e16042a0816f02d214e42409087044a3d2c33240c5818a0f4c1dd81890a4e1604240854102de05b4241802f043503160b4816f0a72421c7a58f8d018a08140b98483088e113a102c17300021d9a0c7c363083213fa0b9c18f0606081411e817907a605bc02fc4810b021aac293816d04da08cc16c8e57113a421c0b9856f0a6e078402f41798a4e160424084830d5605e44e5423d831e1604293820507a60624241848102da086e18884a2840b0eec138418f8a5a3ed20b8c20102e105ee004871682f308cc136417386ea3cd40b941778b1a2f5a0b9c3330975055e24c84ba81b303644a0414384ae050c618414d829a0e3c1c28ece829b055c68e405b9b3222a402d414985ee2eea046c41504ea023437f87210f8a24dc47d83bf1219023613a826f0d6a19bc20a808d02921b7c41b85e50f6105264d48676811b02343cf844b120500367568df71c1a3a3474b800d1b19040615c81008287254c432836310a1050674f8e751bb2384c7678c691a5104f617d900a825f21f4400411393fe3d740ba82348203001c044895281e3105c2be866881db40cc1a940e98c26403206cc19301c9035e0e880068197125c25a86f50bcd03063f183630fad02fe6dd8dc103d6334a05cc56f09621022059c4d1099d02761d78eea8133166484386a30bd6149c8438c61092e0d3c1c982e709bd017e15c805e81270bdc44d405f92a628f402f408b800e) (ReplayFast.packedGroup 6 0x3409e4147821a1caa069c14505b21d5c08680d3028e1ccc7bf846508ce1e143bc870d0c521df420b87ee828f0b640a38757021a034c7bf84650131051e08682d90eae034c03580690a3a051c3978f7f200609343a984170fde1a7c72887b306763184398414780d601a4386862b0c421834132414580161d1a086c10d0ead04860908248821b002c12d81af03061d1c0a2810d0e8a0ad4033806b1bea059c1758ea8828b04340d7806700d601940fa82fd036207ac3ac82ed1bf2363c6368145028e01ac0348c2d0eca232c6f2876883d704340d882fd03ea019c035806505d637e46c78c6d028a051c033806912f218bc2db85190d1906c603381ea821b019c08681b103d71d743ad8fe9203e1b3a0d8c10d00ce01a43a282590e8504360d78747051206bc0f58f21048e05a408681b10d021c841388ced077e1ce2138c73704e2291a0d8c59b0afe019c03580690cde1ad44bc844d0ec6115c0d8427185ca05b415241eb8e8e091c0b4806700d209c40f582fd0eb20bb46f841eb80ce01a40f5427180ce01a4175816f1be1091e034824704e21d7414682fd0eb20bb4748428d856a3a2a138c06900ce09c42c782c50e8d09c63b581af00d20a24033827112f10a2603380690e7e1cf4162858f0e8109c6339860d0c5e1df403580690a3e099628a85450b6d091e0d7821083d70ad46f741af835e019403581eb04ca365a0f5c1eb00ca06bc03482651b0107ae0f582471ead0996123847483d7091c23a81eb00d601940d78d96847715ec28941af84ca043417085290b521c941388289035e14742908788835f08ec0d74289821a16a4294807500ce01ac03481eb1be608c44e588a3073a2ed211dc57b00d60194144823b0ee90a26033806b00ca113435c86090c1a0f244d883430ef106be0338781035e1dda138c2e10a521c94132810d0b520a24138828d0eea15f4387851d0f050a363a3806700d6113430e87270d7a18bc034897916fe1d843ac90810b363db43af428980ce01ac034876f0efe23d44918f6312f109c603380690cda09c43b689790ec509c6359806700d61132134c51d0a8d09960a3826484b711b412d826593aa043467385b5042a043403481691869096e00583d3087e1d1c3a4873b00ca00343a884470ea6124427383250e6909662c882c48017002c3ab81bd887e2aba069cd6d0219002e00580d30eae0964557843b0eea11043b881bd0ef50966557843b08820adc12c86b70c8a1d343a4874b0dca2d8c3a9425980ce01ac0288f070ee5034e04c878680171d5c04c80d30015093623484670e59034e16b87131dfa2abc3a584410e9a06f43a4400b849a1d14005806b00d23e94072400b8016303403580e50e860bc484a8f9b02f21d4a005c0d30a32002c46540d38a320964135889d1e3a034c10a8b171269096639d851f01c909362bf82df0e261042123c4690b66275211ec70d0e5507d62da81f484731f5c4c289e50aa62892117d06f048d08ae010904d1e2107e62ea818283e7124427484ea82e740f418e40c5818a05cc66381f31add05ce0fc81728437164c2cb88228077091c01d85d8806f0bbc01b806284270b747bf420f8af6203a103c16f063103a6074881e840b1f6c12287dd0f72132c3cd41ef883a19a20f5c5b513aa11a41dd41d385c217147f941718a3e05c20e5c4171ed503a640c81750f19017e7ba805f1002200c21d880701d21104402405f8882149c15b843b0a0a087402f41bd867a38020d9c49f040d00a62ce8028834f14941e5408188da02040f74189856e10fc12d408785fa16cc043830e82f3149c0bc417b8b0e00241e2417998c2421c2f383270d4105361158e1e8287005413582dd1822049436486d4827b04f404cc0cb0d160262065c0e50a3a032c14689488197032c4a28447082a050c48a80e50a3a05344918c872121053606586791289050e06589451b3e04f2065c0cb028600244a4880d09de0a7448a41438196050c4a4890511c20bb42ca8b7f0e421c8c34f86410c96203427784e903a222cc48a8943051215442a48f6d125e248c2b18c1f0676300c072840d0a5e13320a1c4ed1019032e065813d8606252208bc2e50d11032e7ba8117122a24bc1b188e1097e0ddc065880c822f241414e880d11c2037601280e4814714745a140998146252408b8945027a03742bd8099128504f60518f731291037608b89450146252422380dd0876248a06ec0dd11ea255c47080e5022e251444582010146252449783d90b2e02644a184930c9a19c46f140dd822e251406e894318c20cec05189490a4e125c08390870b6a111c20a85991116039428f857f057a069c7c48cb905520f5c4e4892281bb060c08b894511161ea403884a1014625242cc880d1faa071406e833f09ea35d403f8e3e822f12fc072888b101a04f448a84ef0286149c08b88f5040205344538375125e0d8c74981b30425053607284951116147c491857d0a5e1c6208bc527101a24542778183022d050e406813d122a13bc07289431eba3ec209ec80d01ca04f44a18f5d09d23ec209ec0a312920394445851f0a92248c2be8558822f245444587a900e212fc497861706c601f46ca40dd9eda245205ac5270169028e44580a301c903662cd85aa819707940e540c3888e149c06540c1898e367204ecc9507023222049c4930981)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc44e8549073a111c2f581e10b360bf43278030803b385c014815f1eda1e743278565073a3e1401e801d08c500f60b2809f09e500a601e8029001a11c4295811900523dd40208015010e1a32020cf6d03b6173a01ec54902bd00a600a800d1eea14ac392811908ea0bf4014815e806300c41ac81f1101100c617e803103e200f420b8806807b023476c403187fa105c13b4029819e1e72011c303002a046400680410046005444e852b0b02125c630859d020e00a40a584db02060e4c5048031021e0e6c4754031830202aa014c52b113a007401180310b3a125c630858105260a5c0148a09007a048408580cf094900f600a802318c214ac24b81070b3a22742c088eb021e35cc65f402980620a4c84388e70b3a051c0068581123a29bc0148443140e0dcc4544031892e041c2ce908718c200340548103016e239c0e680a90b3a125c2c080290886281c0a2807711d60d5a011c119002a0ae4181801d05fa28f4755401d802a227410a816f02da05a4011801d0232003429584750b6600f481987251dfa114c22880311fc6070412e80430a72057c3ce80ad015e3dd47b68441027a158c70b833b00a2039402f86670d8611f402d841706b2087a02fc05f11fe2f6c46d405f8afa3efa02dc8ff02ea1e8a028c4790d861a7c1fb80e507fa0fe2021c581092e1664475403d8606003423a81210232005444e82150046007401e804183b2254a01ec89d0a56160424b8c61020e23ac3798d730b3a090c0ef8c6a806305b444e852b1cae12f42aa8499094e1bcc0a780308047003429585c9007a395c25e856f004500f629582330a8200f424b8538807b17240068e171f06015c0e0889d001a0f9c23a401d803a15c42b9800d0b92385c011cf8300ad00760b1800d08ea14ac2b88e170ace15b400e8023075a05b4006810501fa0ffc0a287250885008e2b8852b0f3a028405380d4803b159c08c801d1eda0e6c15c401d8ae2385c2b38015075a007415a85eb0876034200ec52b0ae2041c08c800d02420ae414a8adf114e066a00ac02305b22274006847502be1e7400a801d02de3df2011c15f004614ac083806f113a044401e8023001a2d1c0a9403d804614ac25b82d91c2e0d1c083904d0f3a047c7a1823113dd008e2958571092e04044a3814d020203b424b857100460c0c312879d0252012c0288040804715c424b810101da06bc08c8563093216d42c0856f128e031c181803d1eea14142f580fb0a56053425e80f901e610ec10b88a30de6008c0d98975018a0c5405f813500bd00f608c8375113a003429584a100d6070425e803d06a2010c2218a071dfe34ac4d7805a80d7254c1ba82d9014a0abc15c806b115a08e2076c5710202189408482d9092e12642b1856f0b6a227408c800d0a56160410b812d03ae198c08f8023038201d43ce8267097a031c05b833b01da00f47ba85eb027e1054111805f1246282c24e90970d39017e02f831305da07aa02fc05f12ea17fc0624223844602da02fc05f1071088e18a81b283b700342a48470820315c424b85630b6a160480884970a72158c08c800d0a56191c17d830307aa3db408041b3801a06cc09e41d98b1a04f43d8890d11f60a6c373419b88861f1a0aec15d0cb1062e20e860682a716042389028821f14b408780090ecd043e08c892b11f625043d8810f1219050e7f18215002e01e41174119861a057c295879d113a2bfc0cd8153055a050c0b585390232125c6d6807304c616920a1c18b05ba14ac2c081430449066e57f879d002a22740c5826b05ba14ac0ec822303350766006858100f2076c2e58471141214e20c5c26b05ba14ac0c581d9113a3f8c111c2f70429076616e8c1102be1e743278aff07d207640b18462843f24cc478880908622372104c30312a507d6209858a80a30b642da80511efd01ae15c806a83d7003440e805f103d06ce02f880882f709b42a041578692055a0afc00d07a9051e0bd80e4828b160428340d19ea241dc13f400b801614d2054c497183e0d1c1a78adf0b3a160424b81450366421c06881cd155a12cc15980a9054622f40b083a0828b16742c084970726421c06881cd068e0d3c56f8aad028a057c153816b1e89051605483668237046c0c1406b80d6254a09cc33f06d500ee545803a826710cc557410d94d63e544fc406d96da01b410f8e2c81af3afc0318019028a2a2c1d68063007204cc06b8dc31d66043420a83ef06fa255448741339b863634099813881af018c00c80d7028b0dc475b413982d237da06bc3ad1d66035c086cd5d1d79035e20a837d0b620c0c3eb406b931e035c43240699756028a033c7b100e2224a032c45300dd0146006847080170c0c0a2800b0e761cd40a3806700ca014409c860f0d0e41d2028c1470eae05d404c8051037200343a8405184c20194034822302fe1a140f582090e85002e3ab810d0132002c033806b00d20144375861d1a220034134800b00d601a4705878080a31d5c00581f51a220034033806b00d226c428b87810ea601442cc8daf0eed07d63ab806b00d2187400681f50a2e11743a941f584761e22086c10d0e56002c033806b028a1c3431386b3089a1d3a0f5cf750ead06c62bd82c081a71194346400b81ca034c00581b100ce01a43a289790e8d06c633986750c1a183c4d8810d00161d1c11e8751035f) (ReplayFast.packedGroup 6 0x32c7b6843b006e24b449084f509c90096274802480a70cfc03540018002003449d80010026014c181857b128226f40d488de80d70f4c01b405386060004029801d0a4224ea029c52100a501561a0803680a70034536404d800a40a2000c00111be004c09e85530f4d0006000801d127604f42cd88d31ee63db4490893d125a108c01b40018002004e0098902800304f402983030fca00044e680130bae29c400a88c50a3e0132029c30314da29c42eb87e50a363cc2026cc73021900063d3894102ea00043414013802600ae181894080272abc21f9095006e2e4415b8099125a248400e8b631276108c49e400b803a24ea004c57b0a4206c47958a4b1e7617b42a8828a800b00140158cb6800b002400580130b0200142ab802b01ea03ec2e0848d11ce0c0c2ad857f0b060e6426f805312a6023427480b080570024005801301de038c07a88e70aae157c0b782af0055004e0028009074601ac65983030016002400985810b8615fc2df805500d631145f5805303ee1a9c11f8de913ae03d4158804d108901ae56d800507a6299a02ac00507320022029cc0f1966156c2ab857f191e137c04340058012004c2e185bf00a609f4002405385060022002c0091516002400580ef01f6014c01b83030b82170c2bf858302b60154002806b17422b945f58135084a2b6a035c3030b0215fc353400580262c745948221000901562bf889280a7002c07a8008809b004c6388c4506022f02015c0090016038c07d80130b8615fc103883280170024005802b07460472015cc63001615fc01b85830056315c1c1804c8057002c2bf80370b0600ac62a8389009b110c62e402b801216042c1867c801716042bf858307a600dc631835318aa000420540098abe014c2e18055059e002c00480130aae058c0b68319055e01340158ab480ab05bc005405382d2002a004c0530026002c2af85c3146205bc0b18ab5063200240264053801200ae01583d300160dec009855f0b8611d4518816302de05a42228319009a2ecc5c38b5f037e31c459680f300ed01362bf806a8013004c2df85410016157c0b78009035605a40424009801605bc29680130b02157c2e1857f0b7e0154166823f009a00240b181690d4e05cc5d08b7517aa2f445ee8301057d01365f885810afe1d9c353402b80560134029402b80560224029c0370b0215fc2c18cef15720c0c205402b80562b140058483193500ae005804d005617042ae83c30906015a026c0370b02160c1a98c4b001615fc2418442805716042c18353006e029c052400b80162b2465b80370b02160c1c6809c8017317c564804d002615dc1bd80a1072e0e746238c85192232dc048802b06421b840fd85f10be617e48038fd11fbe178c27e80a916ce03cc07c8b391786025c6678661022a002c1408c750b2e103c0ca827303ce30540b3824b033a2e5c02986bf037d02a60098c4702d631d433080e117850286564858307a6004c2bf8c47195e32dc0fd80b0813b0d4c6424055802616042e185bf03460152044c03720d2029a043c4c512a501562d381c4802714f402a8087006e16042bf801301362b341d68063191200641ba8c9506fa33e4659401380aa021c2c0857f0c86067c5668001002607143538aa280ab0154043855b0aae0dc41bb801f002614f426d81df011209b202ac087006e16042c1835300aa028404e40a7871e0e2c64440a599060e3465940a1814231dc55e40a186fe0e1c55c408d844e1362044c5c305620be40c38316810f0c0c1e9813d0b02004c0e2857f0d4e24dc2c1857f0b02004c446825d0abe170c2bb85ad0cd205fc5f680b309e2105c51886c1138101de2af85c30afe314462f8a3100d70c0c51e406980d2419202fc1b9095900de01b891900be1174035407187c2075a036c57d00ed01ae02f809900da017c00e89170af601ac22384150cd101b60388a2c80d7246401bc05f003a0394035852f00da00dc48b831f03fe0ab2035c0e500be007448b8087100a13a436c806b04f22362043c05f003a167c48b406b8b1a01b402f801d122e19fc248829b01ca146c38c80871f0207fc08b4037853601b401b805f003a245c40284e90b1a017c00e867f122e01ac170872501ca244c28d8089011a021c0c68c16811b017c00e891700d615fc5bd81b50272143a044c2b500bd021e32f8f80806f23640728037100a017c47e8025003a13a448b403780d612fc0f2880500be15fc28580e511b2244c0e88037147618640c9407787b62cba036c05f003a01b2038c01d00bd01ae02f801d00d62464294806d9106245c0f9880480d7017c223857f003a245c294806d082a046c03588fd11061e840d880710c5a2e14402406d8b8e017c2dc85c51efe01ac47e888301ca20140368917037205c4476406d8b8a171c02f85b9206501ae036880500ee24642e385c50b72017c274806a80ef0aec02f406d80be007448b85c50b72084c0e381c5056e38ea035d033122d017e181891c80b703ec06b40518832230a021c4e9053100a65b6806d0432361200ec0291722007484a82b701121412014c029003a09b2020cbef019100f648d8933006307d44b940299eea030c567401d801a00742b185eb08820f5200ec0290a5612dc00e82331eea15040bc8538805314ac25b801d046615042968e171f0a35cc00a81190676)) (q (ReplayFast.packedGroup 6 0x111c07d8b62800f00f4003884100761fec7ba882305da007443885230af624cc10d8ffc800f039c01e803b1eea3e1400e8933000e0f4c776803700c60a0c21f8017007224a44478027007e016c50082ed1331016e01b84f50a9e06e471f40278bd6159c00e82fd04da1a4c78d8027033232b427a8419149100fe0888ed91d9e0df4764400792663e1400e8007006e0e8c7b687990aca03bc2038605007e14844938f470279011e20b8e46800f039c7ba8f85003a0dec0318283002e00e40f1800701f61954302803f09ea04f420e81ef050e391a01fc01d1295001e1bd80d700c2001a01ec03b1eea3e1455783a301f600dc0318283151610fc5b1801701ce078c01e805b000e00fc0458933008e018644b81ed06fe38e2023c83110d6208c178818a807f105400e852d0a7a083405d8029007e139c3fc403f92661b8c435403d955e03ec7ba83a300c6005c5b181e301ce007414180f71f0a0b5c18e83170a7a0b9421f843b006e016c045893303160fc444b886a8077001410e80fb155d001601d83a30a52001416c85b500d60f5201dc5b101de3e142f58565080e3dd4294844703ca039c002804d05b216d400e80f5007a2a2c01d853d00ca0f5424080d31182000401f806107ba00dc1f2810917de03941d78f15008e18742a78727013901864998d69075e039201fc7a517de1fa43f3854f04a100f62d884470bd6159c0778f850aca001416c80e7009a0184518803d007e059c0dd822a807f17ac22380e71f0a01bc19c403d85b2159c16681250416019419c8020800b00141d185b101c603d42f5806107a63e142b280ef080e16147ba8529088e07941cc82fd042e007401e80a10106026c170803f02d22c8c06585d30e4e187c09e8479082e1e8a065c7d90fc214844cf403f8a8214b42f58585003a246c480813d007e1e44373882a807f00fc0ba87d90fc20d0c76340a18a5200141d185b101c601840778f850bd615942038f75088e0e641e982fd003a417c57a872508ea028476e891b126620242748930814300cc1ac83fd104e0324066841709d23bfa01ec005074616c407180f50bd603bc2b0839907a63dd417e85291f0a14f401e905f046e08b435489d50e4a074c2de403d8bd61594203844703ca0bf410b801d007a026e019835907fa209c06480cd082e13a47748dcb0142026a01ec03d02d2054459180310f5900167ba8f85003a018c1418a8b002e006401c8f2d035a032c29e8203021a1954002410d89ba0bf402d80fb021a0f3c06440058406137417e85b1017a03d4071803702223b647648dc507de3b3c26e803d000a00dc0b483e5048904462138389083d043601b805b01f6108475340cb8a5212a205ec03706b2140c1fe8c7b019902a60a58491028a0fca032c065077500be274802e811b2e8c054407580ea02341728071002a02c40a5857b00463e5c4804075802a02c403882d90a52032c03a823f04ba043203ac16700e20b9404681b701ca005405880bd01960584169811100ea0d7a05ec14b1ce6192405e4111802a09ec0e4410d9ce6043205ec0bd1245032e00a80b100e200547c980cb04ba04361728f2b0215032e07281ff05b200540a580cb00020c7c705852d074e1c6c18340cb802a052c07281ff1b5502f647f867b017d023629482d90b6a058403882fb02d60ae41e9806b0945020e29484d280e3039408c814b09262bfc296807101060234000813f089101c6294826b05ba050c0c3814880470bfc06580231f2603940a5851b00e20bfc05e803703de044205ec0e500463e4c0a5851b00e216b430685b70c42124c21c810d138a274c05780bd021204dc0674111920203160888f310189043607285af0e420b64000810d1202028c5bf81ff1f760452086c00101f303942e6861d16a901c604180e50046052c28d8f9300e206d40a780f9021a150c480414f829a043a038c0231f2603940a5851b0106043c038810b029b17ec082407180463e4c072810f04ea01c45718000804702d4011414b8606253a046c3030119051e181883480cf0c0c033414586061a9a09fc303034104b6181888c82430c0c5d8411f8606411208ec3030db5046e181842a822f0c0c21741158606263a088c30314bd043e1818936821b0c0c4d9410b86062432082c30311f5040618188e881fb0c0c49540f9860625ea079c303117103b618189c081c30c0c3e440d586062192068c3031125033e18187b0818f0c0c40a40c586061f8a061c30310b902fe18187de805b00b41d840b389ce00da058c3031b6102b6181800d0686253a055c3e10001026e04d8dda808b0d2c60f80450c7902a627b8036814f264c0004083810616a2052c45b00010286140834307f902764cc8b7f1401026e70a85fd1b35020e16f85bb04d6063418c831d02ce05bc1b481548103062404083d30232020c044c3030991020e08c83d301020d4c044808315160db204cc419006d023609688850a52023204bc33d006d024619f8036800b00143654035800a00d2046c00508210226002835c810f00145bd4077800a1f32035c005194900ae00286aa80270bf4020803c8017003404d400180260004005802a800301ac01588df137a0004479859f0e420efc4964001827a00040da8921125a072c3d9406b901601ac01280e480d724f4015845d01ca00ac223859905fe) (ReplayFast.packedGroup 6 0x39424980891f260244037812112ba16b407183c1030901ae0228527005a01c48438a1b0c3602dc630807f092e041c37482bd0386040c04385651f060144357806700d50246038811e80df01c4068406181221222028c047014501160388051001a00b40378061008a0f52037c051005a012c05b852702ae0dd4030800d04123e3c087806f012601b409e409381a2149409e806715f619a2035c60301c90186028802d00c201ac1a5815e810f0b5c043406b805a149c453800d014e039403586af075e3bea030c209005a149c0be80d280b702ac052405180e208240a58f9301ca04b402880710151014610484e901aa14bc335403f8042018404f4035808e02ac049402d805a04f407e831b01e2043a016c0e501fa00340738035005a043c1ec83f5029500d6085803500a204f4739831b019e05d401f4035821600d4739831b015a04141758015001a016a056c01501a200340a5801700bf033c2d6817f016900d6085803500a3014402f8e730636053a02fc2db015d00d6739831b002a017c09e80cf01a216bc0ba803480bf02b400a8e7301e602fc0638923018600340a58e7300bd031e18d85af0d0205d483a80c280bf03cc47f805f017d02be2da8c2d002d024e049809e81470de4000409f87720002049c09f07720de2043c27b034a10a203dc235025e044c5c0405d841e1c3c78688031ee2200202dc31b01a23ff42a680d701c9014618d805108de39cc38786b300b61aec072405b88de39cc2e2808700a203b447f82eb1ffa152c79380e4807f04f402e8ac6802f0224236801505b600fc02d80170ae600041dc801900f5005e02d846d05b63c6c00b807b80f62cca01fc10f01ca0ebc0a584930af60b6c01f8f0704de1ae430680a303fe0952043c087011300540c1402d87a600b2040c097139100b60168081037a031c006807102960514068852300ee022425786d30c22069c067408188da02bc0c882df02aa02040ac8197012635ac0154093832211b405782df02aa059c284402d815e00b2005c0930cf2002a052c0470149035e0a584930a363e4c2608afd028d024e19d80d701ce052c07280b10125039e00a814481c7130424980e481af00340058a1b07a9030603686e28017002c10480c101a7022c06340c1801608241a5814b09d2031a005c00b0182032c1ce80d3027a035c2a9900f0f1613a43d640d7955e24242748aaf1005034e065839d155e0074060800b201e04f448385530f55032e060800b0167001c06580d3016621ac499806d1722210423d900f0f29034e00e886910c201b40698b91107d034e23d900f0f25032e00e8281011601dc5398b91001e28042a9908f0fce16a446440c191a600740608aaf086e02f2060c0c100160074807813d11c615ec27480e91a41030600588d3132e00744cc857b017a0e74557852112ee403c79887bc817702ac023840480170f4c00581331b5e16142cd80bb001a02f605e80b30116208205ec82300ee266205dc00d017602cc0458873041e20fc28e8fd28177252c03b881080a70034029814a816b15ac06340358d0200d202cc37b00b102861bd811a813b0dec08b4037870200da04dc385006d02561c58036811713bc01b407789ea00da03ac37d006d01be1b1803680db107401b406b888a0ef2034c44502550006230800080cb049c000406388e60002030c1290001016e091800080a311a4000404788ce000201fc58f0d49008e00e80b4802b0054082831b00e2008c7c9810b05d63e5c0874023802a008c739831b00e2053c0854023801a01c409e8105021602d40678175004500ee2d781dc806b41d406340238d36043a00ac0e5002a052c7c9851b092616b4306803b03fe008c0518000804701c4011801502963e4c067810b0a520b6401a803d827a05d4690403b80e23e4c0a5851b0b5e1c84085807505b20b3413a8b7f0201008e038810b0a5201d416c85b500ee008c07e803b0482000401e82d1059a042413a8887020100f603a803b04820004038810b05b216d42948077004603f40fc80e5002a052c24981ff007a04042c882ed00da280c1378109010900f603a803b04820004038810b05b216d42948077004603f407280150296124c329810900d100ee03a82d90b6a14a403b81f901ca00540a584930a360e9c1dc806f066e0cbc0b490030c4a194c10485670202138c2c8845e806315f44cc88c914020bb445240279db210346eb4007804e14e401e802701ce00ec7ba8007007e17ac2b38051008e00c40f28bef00b628c2018c2fd104e07940184047807617ac2b28f8507a60dec2d880ef080e00f401380e71eea00740e280e300b6018417e804709d2033413681e503ea195a030c567146207945f7405b84da1a4a023c2fd008e375c6e28ecf1db23b241f7811c808f033404a803307fa0d640dc804680a33dd40138007007e16c40778f85007a039c01d806305062a2c07a801700b60f540f1803709de030446a85eb0aca101c00e8065017a094c01b84ef00c20144102813505da04bc6de405180a21e9419e851080cb17ac2b28407003a18142c2826d0a8214647fe406191fe0144480405b9eea009c003803f0b6203bc7c285eb0aca101c00e86050b0a00f401d85011ffa00dc2f58585003a016c47f818f1201016e17684d5104100fe07383a301f6018c298808a804f))) (q (q (ReplayFast.packedGroup 6 0xb242f4802b135900060098047004e000400883d500d23e0c1d2402780ca000a009c565004201ba001c02d002600a4001863b00fe012403e857b0a420a6c33540038006004c019806900c611dc35780bb0032009c014c01300d2000c23b80330d5e02ac05d804900c60104043893300520a6c2e987290c6201cc04a81e5060a05dc0ba825d03e21e42019c01300c600fc034800500de3b742b2800b0805004e8418003800600cc009803b00a211ac246803500de15940358a830586024c0058e1305e601e404181691b2a04c46fd403b80060f4c0194013800600cc028809c800700e4001806306ee04f40288085002625440058d1d1db2026c767400380c600f4034800507da01bc2b2902508060064044800b073e3b646eb8d1d1c1e028404786ad00763f44001403d80c6012c0348005004e006401e402780d20014037856508060e4400580268097018c010800500de15940358403080a0074005804a804f009c767404b9d9e0064013401392a2004a01ac0511ae602341f18a82801b008404e4007813e1644003806b003e01c420a80210c0a003401882ed12fd00c6020806700aa0f64072805b00ee188a006c007006a007c010806b00e2027c00680610082019c04b804a801b007c20a82ed027a181c49840078536252c14d809f000e14842bd852d001a29d480c400d8536017a003c529000e20444a580770ba206e444740078a5214641e98933000e1814408800d00622922006c5cd0c2a249c3d9813c800f0034003409f8536027c4cc899b006a265400f8021131a262428e80f0813f0a6c472801f006a0084072813d11ba236c28d80f08123171c048409d8112001401ec03d0809006606d8018812b03bc00c408981d60062025c4170da1006600c804b01120f5203dc0050809008e011807a8063008c018405d80460172049c0230a050246011817a801b403c006408d8cb60032044ca93001900ce0118032810f008c1ac408593160032041c0230df501fe01180cc80fb008c06440759b5e0032039c9e3001901c67b6800c80df17ac006406d8b360032035c599001901a621b800c80cf008c47f406380460bf2030c02313f5017e011890880b7008c40140598046241a029c02311ad0146219800c809f367c006404b88820032024c5330019011620b88dc8083008c480403f80461bbc4444007800e1eb201dc059051e0272017ce4719ee026c72040218876003200ec0051e66073a003c00d005e00e4003801d00422024499893109d2015a010c00d003a04f403680e5018211e429786c30b3e252a007cef71e02026c6984007801a10cc0038c811505001e0068039005e26f400e868f007e11ac2198485000e032c379800f009e26840b4816d001a008c1bb84331b5e01242b380e50a720754042850306dd003e006846b005e00e454989bd000e1bcc065801d0d1e078c7148377086600a405d80ab01b618e4378800100a20c6c007853f004200ec7fe400f801a008c235804d001e078c21983ab058e0124136803b80762f241ca403f88aa003201ecc81001900ee011890103d2200a01cc679001900be00680d9001a008c21b80050b561594201833b0072111c2a489070a42200c011890911ae28540174039807200342a488e30af600f4006854911c615ec29085af0e420f1c4728d0d01c900e62a9803787a604f201ac45d001900b67ba800c805316342c789328047003484a800d037a0f5200dc00d003a02cc05e4017882e24ca009c013002e346404a8eca802f01d401b8d1a80273b1468b809b1d8500160068007001a17ac2b28023000a10042e4801d002e16c42cd859903ca011c23586af0ace11bc55786f3001635cc041853d0026006c07f82ab02d6010476e4013801a1abc55780df02ba004a011c00d155e008c2f5859b0b3217140bd800d003a07140f2852d0a7a2f24280805c8047001c00640218af6083c0f48930803f111c006401b800a1bcc23583d5000a0d1400685c90b8a234c00b8f69088e00142008aaf003600840dd85548037011c589846b0d5e100400d820b00d20bf47c2800b1dba1bec12b8826800b100c541840703fa005c006801504be011c2e485c5155e001422386af010609747af85eb011a159c2cd85a106260034407820f088e02342d0801f0af22044290800d155e008c0c988428047406401d8824803316c40064017801a006400b8447069a101c01c8ba2802f0b0c23583d4802b0074006c0150052042c00b800d008a008c1ea802d008e02ac00b8b470096126c24c80b9203600fc01a4023805a008c00b4045823e005c0168023008a014c02280f880a700b400b8023001a0312022c017001a1abc0338045160601fc6304045841240dc0724017821e016c00b80b100a601140a5405b802a03440a5857b0162017c02940578a420182029c029021501162bd814c805300b4022802900c612e2022c071005200340a5804501ca124c0a2805300ce10f2022c2f3005900a60168071008a01ac0a281c5005201bc16b80e500e6016c35780470156015a02dc60100b501ce7e5813b00e628c2037c02900d63e4c0488088805301ac0388145010e0114048806f0b3a00a412e82f501ca3e4c1148f1904020382014c04500d601c40e2808700de1674158807d00522e3c1084089821e04142a18100810f01c403581450296) (ReplayFast.packedGroup 4 0xc6c0014005801204f41e9808b000e001400a80dd005a238a004c009000e0054498829b0dc500260008007002a24944988099082e00da003c02d000212840038005001a01dc005800f05da3dc42c887230c9613ec49380550011003e02b88e4801b0f4c0388585005a04f407284a1000e002c2bd80050a36124c006800f05da3e02007c0010016239446d804311b900360008005001a009402288da801b000400b8926801701ac038800100ee039409c887e800b005402c800500be0004035801f00e2105401840058002016402d8067053613a4016805309f61b6436683ea80070f6404c8080800300e400083d300020054042805100262a0c001868f0de1000e0008003010a025403a806d0032003402880131506002c6b9846b091a07940b78bc90282093c04d8cdd050a103440e4003802a021404a805100262a0c0058d7300ea01b429e8007001d000600980010042025403d40018002000c00a81b50036001402680108037008400e4011805a008400d8023038a00ba002c02100090006008800100d20014009806f00da100c0058003009a1abc69785670c7616d44658539012210a47a6802b0bd21ac4003805c802301a4002806f00021abc2b38003009a059c29c8011012210a2008c003000a013400984030016101400c800d0b6a)) (q (ReplayFast.packedGroup 1 0xc403880f1012026451440058006013c408829b07a600040018809100e04f420b86e28007001c0028003002a013c4a540038002001c00a89251262) (ReplayFast.packedGroup 0 0x8015000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28974 : (runProg 6 (evenMask 217) (s28974,get4 s28974 0) p28974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h63 h64 h76 h79 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u12 := (R u76 Z546 76)
  have u15 := (R u79 Z705 79)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,Z5638,Z1032,Z1032⟩,⟨Z2180,(R Z6412 u28 28),Z2180,Z2180⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5195 u26 26) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1341,Z5894,Z1341,Z1341⟩,⟨(R u104 Z2482 104),Z6608,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3615,(R Z7631 u47 47),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1614,Z6086,Z1614,Z1614⟩,⟨Z2722,Z6814,Z2722,Z2722⟩,⟨Z3860,(R Z7851 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5447,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6979 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4627⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5096 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,Z5685,Z1088,Z1088⟩,⟨Z2250,Z6452,Z2250,Z2250⟩,⟨Z3445,Z7497,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z421 65),(R Z5231 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,Z5972,Z1378,Z1378⟩,⟨Z2560,(R Z6661 u47 47),Z2560,Z2560⟩,⟨Z3710,(R Z7728 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z632,(R (R Z5374 u26 26) u90 90),Z632,Z632⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6856,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3882⟩,⟨⟨(R u1 Z830 1),Z5501,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1859,Z6294,Z1859,Z1859⟩,⟨Z3079,Z7055,Z3079,Z3079⟩,(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z5768,Z1125,Z1125⟩,⟨(R u76 Z2288 76),Z6508,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3501,(R Z7550 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z493,Z5286,Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z6006,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2619,Z6713,Z2619,Z2619⟩,⟨Z3758,(R (R Z7768 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z683,(R (R Z5395 u26 26) u90 90),Z683,Z683⟩,⟨Z1726,Z6170,Z1726,Z1726⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6891 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4219 u107 107)⟩,⟨⟨Z909,Z5549,Z909,Z909⟩,⟨(R u38 Z1931 38),Z6334,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3205 126),(R Z7104 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4966⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5159 u84 84) u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,(R Z5802 u107 107),Z1193,Z1193⟩,⟨Z2346,(R (R Z6560 u28 28) u47 47),Z2346,Z2346⟩,⟨Z3547,(R Z7593 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5320 u26 26) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1546 126),Z6042,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2664 u116 116),(R Z6776 u47 47),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3800,Z7797,Z3800,Z3800⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5424,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1770,Z6208,Z1770,Z1770⟩,⟨(R u121 Z2954 121),Z6932,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4383⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5593,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z6370,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z7294,Z3322,Z3322⟩,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,Z5664,Z1049,Z1049⟩,⟨Z2187,Z6424,Z2187,Z2187⟩,⟨Z3384,Z7435,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5200 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),Z5910,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u104 Z2495 104),(R Z6622 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3619,(R Z7643 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z599,(R (R Z5347 u26 26) u90 90),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6094 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2732,Z6830,Z2732,Z2732⟩,Z3864⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5467,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1832,Z6260,Z1832,Z1832⟩,⟨(R u57 Z3021 57),(R Z6990 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5103 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1102 u30 30),(R Z5694 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨Z3452,Z7508,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z428 65),(R Z5243 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z5980,Z1390,Z1390⟩,⟨Z2581,(R Z6668 u116 116),Z2581,Z2581⟩,⟨Z3719,(R Z7735 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z644,(R (R (R Z5378 u26 26) u90 90) u117 117),Z644,Z644⟩,⟨(R u65 Z1692 65),Z6126,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6867 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3886⟩,⟨⟨(R u65 Z847 65),Z5513,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1873 38),Z6302,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7061,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5129 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5774,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6524 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3512,(R (R Z7564 u47 47) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z517 u12 12),Z5298,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1481,(R Z6018 u47 47),Z1481,Z1481⟩,⟨Z2635,Z6718,Z2635,Z2635⟩,⟨Z3763,(R Z7774 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z689,(R (R Z5401 u26 26) u90 90),Z689,Z689⟩,⟨Z1746,Z6178,Z1746,Z1746⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4267 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5561,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6344 u116 116),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u126 Z3209 126),(R Z7150 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5172 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5812 u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 Z2384 126),Z6572,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,Z7598,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5325 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1555,Z6050,Z1555,Z1555⟩,⟨Z2670,(R Z6791 u116 116),Z2670,Z2670⟩,⟨Z3806,(R Z7813 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5429,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1789,(R Z6224 u47 47),Z1789,Z1789⟩,⟨(R u121 Z2958 121),Z6938,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4407 u117 117)⟩,⟨⟨Z971,Z5609,Z971,Z971⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7300,Z3326,Z3326⟩,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5668 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2210 u47 47),Z6436,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3422,Z7462,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,Z5954,Z1368,Z1368⟩,⟨(R u57 Z2509 57),(R Z6642 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R Z7657 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1643,Z6102,Z1643,Z1643⟩,⟨(R Z2741 u61 61),(R Z6837 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3874⟩,⟨⟨Z800,Z5481,Z800,Z800⟩,⟨(R u104 Z1845 104),Z6272,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7007 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5110 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5753 u107 107),Z1108,Z1108⟩,⟨Z2279,Z6472,Z2279,Z2279⟩,⟨Z3469,Z7518,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z467 76),(R Z5254 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1426 76),(R Z5990 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2596,(R Z6692 u47 47),Z2596,Z2596⟩,⟨Z3732,(R (R Z7745 u28 28) u47 47),Z3732,Z3732⟩⟩,⟨⟨Z654,(R (R (R Z5384 u26 26) u90 90) u107 107),Z654,Z654⟩,⟨(R u65 Z1700 65),Z6138,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2837,(R Z6883 u116 116),Z2837,Z2837⟩,Z4099⟩,⟨⟨(R u65 Z854 65),(R Z5517 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z6312 u28 28),Z1885,Z1885⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7072 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5136 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5789 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2322,(R Z6534 u28 28),Z2322,Z2322⟩,⟨Z3522,Z7581,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z522 76),Z5305,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1497,Z6026,Z1497,Z1497⟩,⟨Z2655,Z6733,Z2655,Z2655⟩,⟨Z3780,Z7781,Z3780,Z3780⟩⟩,⟨⟨Z699,(R (R (R Z5408 u26 26) u90 90) u117 117),Z699,Z699⟩,⟨Z1758,Z6186,Z1758,Z1758⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z926,Z5572,Z926,Z926⟩,⟨(R u7 Z1996 7),Z6354,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7216,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4995⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5178 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u57 Z1248 57),(R Z5833 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2396 u102 102),Z6586,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3593,Z7612,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 Z1566 63),Z6060,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2680,Z6799,Z2680,Z2680⟩,⟨Z3825,(R Z7828 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u79 Z754 79),Z5435,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6234,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2962 121),(R Z6949 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4483⟩,⟨⟨Z977,(R Z5618 u107 107),Z977,Z977⟩,⟨(R Z2157 u46 46),(R Z6394 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,Z7334,Z3351,Z3351⟩,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5089 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5674 u107 107),Z1077,Z1077⟩,⟨Z2244,(R Z6442 u116 116),Z2244,Z2244⟩,⟨Z3428,(R Z7488 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),Z5210,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5964,Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z6650,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,Z7701,Z3675,Z3675⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z5358 u26 26) u90 90),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1656 u128 128),Z6110,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2772,Z6849,Z2772,Z2772⟩,Z3878⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1851 104),(R Z6284 u47 47),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3046 121),(R Z7031 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5118 u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,(R (R Z5757 u107 107) u117 117),Z1119,Z1119⟩,⟨(R u76 Z2283 76),(R Z6488 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3489,(R Z7524 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z479 76),Z5275,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5998,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2610 u116 116),(R (R Z6704 u47 47) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3738,(R Z7753 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5390 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,(R Z6158 u47 47),Z1706,Z1706⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6887,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨Z877,Z5525,Z877,Z877⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6320,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3197 126),Z7078,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4956⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5152 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5796 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z6544 u28 28),Z2336,Z2336⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5315 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1535 126),Z6034,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2660 u116 116),Z6753,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3786,(R Z7792 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z703,Z5419,Z703,Z703⟩,⟨Z1762,Z6198,Z1762,Z1762⟩,⟨(R u121 Z2950 121),Z6923,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4315⟩,⟨⟨Z942,Z5588,Z942,Z942⟩,⟨(R u57 Z2086 57),(R Z6362 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z7276 u116 116),Z3318,Z3318⟩,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5185 u84 84),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 Z1277 121),(R Z5853 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R Z6594 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3609,Z7622,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u79 Z1585 79),Z6070,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2687 u56 56),Z6807,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3837,(R Z7837 u47 47),Z3837,Z3837⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5439 u117 117),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6242,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6969 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4575 u117 117)⟩,⟨⟨Z986,Z5630,Z986,Z986⟩,⟨Z2164,Z6402,Z2164,Z2164⟩,⟨Z3357,Z7364,Z3357,Z3357⟩,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R Z5639 u117 117),Z1044,Z1044⟩,⟨Z2183,Z6416,Z2183,Z2183⟩,⟨Z3376,(R Z7413 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5196 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1353,Z5898,Z1353,Z1353⟩,⟨(R u104 Z2485 104),Z6614,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3616,(R Z7633 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5344 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6089 u47 47),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2723,(R Z6815 u47 47),Z2723,Z2723⟩,⟨Z3861,(R (R Z7852 u47 47) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u79 Z787 79),Z5448,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1826,(R Z6254 u28 28),Z1826,Z1826⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5097 u84 84),Z35,Z35⟩,⟨(R Z1097 u30 30),Z5687,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2253,(R Z6454 u28 28),Z2253,Z2253⟩,⟨Z3446,(R Z7498 u47 47),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),Z5235,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5974,Z1381,Z1381⟩,⟨Z2572,(R Z6662 u47 47),Z2572,Z2572⟩,⟨Z3712,(R (R Z7730 u47 47) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z635,(R (R Z5375 u26 26) u90 90),Z635,Z635⟩,⟨(R u1 Z1666 1),Z6120,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2790 62),Z6859,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3883⟩,⟨⟨(R u65 Z840 65),Z5509,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1862 104),Z6296,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z3092 u64 64),(R Z7058 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5123 u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5769,Z1126,Z1126⟩,⟨(R Z2289 u107 107),Z6512,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3503,(R Z7554 u47 47),Z3503,Z3503⟩⟩,⟨⟨Z509,(R Z5288 u117 117),Z509,Z509⟩,⟨(R (R Z1470 u30 30) u61 61),Z6008,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2620,Z6715,Z2620,Z2620⟩,⟨Z3759,Z7769,Z3759,Z3759⟩⟩,⟨⟨Z684,(R (R Z5397 u26 26) u90 90),Z684,Z684⟩,⟨(R u38 Z1729 38),Z6172,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2933 57),Z6892,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5553 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1934 38),(R Z6338 u47 47),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u126 Z3206 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4969⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5160 u84 84) u107 107),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1203,(R (R Z5803 u107 107) u117 117),Z1203,Z1203⟩,⟨Z2347,(R (R Z6562 u28 28) u116 116),Z2347,Z2347⟩,⟨Z3548,(R (R Z7594 u28 28) u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5321 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1547 u90 90),Z6044,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2665,Z6779,Z2665,Z2665⟩,⟨Z3801,Z7799,Z3801,Z3801⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5425,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1773,Z6212,Z1773,Z1773⟩,⟨(R u121 Z2955 121),Z6933,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4391⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5594 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),Z6374,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1054,Z5665,Z1054,Z1054⟩,⟨Z2188,Z6426,Z2188,Z2188⟩,⟨Z3385,(R Z7442 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5201 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5930,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2498 104),Z6626,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3620,(R (R Z7649 u28 28) u47 47),Z3620,Z3620⟩⟩,⟨⟨Z605,(R (R (R Z5348 u26 26) u90 90) u117 117),Z605,Z605⟩,⟨Z1633,(R Z6096 u116 116),Z1633,Z1633⟩,⟨Z2735,Z6832,Z2735,Z2735⟩,Z3866⟩,⟨⟨(R u79 Z794 79),Z5468,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1833,Z6262,Z1833,Z1833⟩,⟨(R u57 Z3022 57),(R Z6992 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5106 u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z5696,Z1103,Z1103⟩,⟨Z2263,Z6466,Z2263,Z2263⟩,⟨Z3455,(R Z7510 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z431 65),Z5248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5982,Z1391,Z1391⟩,⟨Z2582,Z6670,Z2582,Z2582⟩,⟨Z3722,(R (R Z7738 u28 28) u47 47),Z3722,Z3722⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5380 u26 26) u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1694 65),(R Z6130 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),(R Z6878 u47 47),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5514,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1874 38),Z6304,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7064,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5130 u84 84),Z87,Z87⟩,⟨(R u7 Z1135 7),(R Z5775 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6528 u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3517,(R Z7568 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5299 u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1487,(R Z6020 u47 47),Z1487,Z1487⟩,⟨Z2637,(R Z6728 u47 47),Z2637,Z2637⟩,⟨Z3775,Z7778,Z3775,Z3775⟩⟩,⟨⟨Z693,(R (R Z5403 u26 26) u90 90),Z693,Z693⟩,⟨Z1752,Z6180,Z1752,Z1752⟩,⟨(R u57 Z2940 57),Z6897,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5562 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6348,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7168 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),Z5821,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2386 126),Z6576,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,Z7601,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5327 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 Z1557 63),Z6052,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2674,Z6793,Z2674,Z2674⟩,⟨Z3808,(R Z7821 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5431,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1790,(R Z6226 u116 116),Z1790,Z1790⟩,⟨(R u121 Z2959 121),Z6939,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4435 u107 107)⟩,⟨⟨Z973,Z5610,Z973,Z973⟩,⟨(R Z2131 u107 107),Z6386,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3333,Z7303,Z3333,Z3333⟩,(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5670,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2212 u47 47),(R Z6437 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3424,(R Z7472 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5206 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5956,Z1369,Z1369⟩,⟨(R u57 Z2512 57),(R Z6644 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7671 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5355 u26 26) u90 90),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1649,Z6104,Z1649,Z1649⟩,⟨(R Z2743 u61 61),(R Z6839 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3875⟩,⟨⟨(R u76 Z803 76),Z5483,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1846,Z6278,Z1846,Z1846⟩,⟨(R u57 Z3032 57),Z7010,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5111 u84 84) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z5754 u107 107),Z1113,Z1113⟩,⟨Z2280,Z6478,Z2280,Z2280⟩,⟨Z3470,(R Z7520 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z470 76),(R Z5268 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1427,(R Z5992 u28 28),Z1427,Z1427⟩,⟨Z2605,(R Z6694 u116 116),Z2605,Z2605⟩,⟨Z3733,(R (R Z7746 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z657,(R (R (R Z5385 u26 26) u90 90) u107 107),Z657,Z657⟩,⟨(R u65 Z1701 65),Z6144,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2839 63),Z6884,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5519,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6314,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7073,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5148 u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5790 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2323,(R Z6536 u28 28),Z2323,Z2323⟩,⟨Z3524,Z7584,Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z525 76) 79),(R Z5308 u117 117),(R u79 (R u76 Z525 76) 79),(R u79 (R u76 Z525 76) 79)⟩,⟨Z1498,Z6028,Z1498,Z1498⟩,⟨Z2657,(R Z6745 u47 47),Z2657,Z2657⟩,⟨Z3782,Z7783,Z3782,Z3782⟩⟩,⟨⟨Z700,(R (R Z5410 u26 26) u90 90),Z700,Z700⟩,⟨(R Z1759 u102 102),Z6188,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z938,(R Z5573 u117 117),Z938,Z938⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6356,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7217 u28 28),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,Z4996⟩⟩,⟨⟨⟨Z268,(R (R Z5179 u84 84) u117 117),Z268,Z268⟩,⟨(R u57 Z1250 57),Z5838,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u79 Z2431 79),Z6588,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3594,(R Z7615 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5332 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1574 u15 15),(R Z6062 u28 28),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2681,Z6802,Z2681,Z2681⟩,⟨Z3830,(R (R Z7830 u47 47) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z758,Z5436,Z758,Z758⟩,⟨(R (R Z1814 u67 67) u103 103),Z6236,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4555 u107 107)⟩,⟨⟨Z980,(R Z5619 u107 107),Z980,Z980⟩,⟨(R Z2159 u46 46),(R Z6396 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,Z7337,Z3352,Z3352⟩,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5090 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5675 u107 107),Z1079,Z1079⟩,⟨Z2245,(R Z6444 u116 116),Z2245,Z2245⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),Z5222,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5966,Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z6652,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7703 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1657 u128 128),Z6112,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 Z2777 62),Z6852,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩,⟨⟨(R u1 Z823 1),(R Z5495 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z6286 u116 116),Z1853,Z1853⟩,⟨(R u121 Z3048 121),(R Z7032 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4927⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5119 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R Z5759 u107 107),Z1121,Z1121⟩,⟨(R u76 Z2284 76),Z6490,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3491,(R (R Z7529 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z481 76),(R Z5278 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,Z6000,Z1447,Z1447⟩,⟨Z2611,(R Z6708 u47 47),Z2611,Z2611⟩,⟨Z3739,(R (R Z7763 u28 28) u47 47),Z3739,Z3739⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5391 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,(R Z6160 u47 47),Z1712,Z1712⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6888,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),Z5526,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6324,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3198 126),(R Z7092 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4958⟩⟩,⟨⟨⟨Z164,(R (R Z5153 u84 84) u117 117),Z164,Z164⟩,⟨(R u7 Z1149 7),(R Z5797 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2342,(R Z6548 u28 28),Z2342,Z2342⟩,⟨Z3534,(R Z7589 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5317 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1536 126),Z6036,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2661 u116 116),Z6757,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3787,Z7793,Z3787,Z3787⟩⟩,⟨⟨Z704,Z5421,Z704,Z704⟩,⟨(R Z1763 u102 102),Z6200,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2951 121),Z6924,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4319⟩,⟨⟨Z943,(R Z5589 u107 107),Z943,Z943⟩,⟨(R u57 Z2089 57),(R Z6364 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7288 u116 116),Z3319,Z3319⟩,Z5015⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5188 u84 84) u117 117),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u121 Z1279 121),Z5855,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6596 u116 116),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3610,(R Z7627 u47 47),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5338 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u79 Z1591 79),Z6073,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2689 u56 56),(R Z6808 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3854,(R (R Z7840 u47 47) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5441,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1818,Z6244,Z1818,Z1818⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4591 u107 107)⟩,⟨⟨Z989,Z5632,Z989,Z989⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,⟨Z3359,(R Z7381 u116 116),Z3359,Z3359⟩,(R Z5068 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R Z5643 u117 117),Z1046,Z1046⟩,⟨Z2185,Z6418,Z2185,Z2185⟩,⟨Z3378,Z7414,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5198 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z5902,Z1358,Z1358⟩,⟨(R u104 Z2489 104),(R Z6618 u47 47),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3617,Z7639,Z3617,Z3617⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5345 u26 26) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6090 u47 47),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2729,(R Z6816 u116 116),Z2729,Z2729⟩,Z3862⟩,⟨⟨(R u79 Z788 79),Z5452,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1827,(R Z6256 u28 28),Z1827,Z1827⟩,⟨Z3018,(R Z6982 u28 28),Z3018,Z3018⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5098 u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),Z5691,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2254,(R Z6456 u28 28),Z2254,Z2254⟩,⟨Z3447,(R Z7499 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z424 65),Z5240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5976,Z1388,Z1388⟩,⟨Z2576,(R Z6664 u47 47),Z2576,Z2576⟩,⟨Z3713,(R Z7733 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5376 u26 26) u90 90),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1672 1),Z6122,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6861 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3884⟩,⟨⟨(R u65 Z843 65),Z5511,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),Z6298,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7059,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5125 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5770 u117 117),Z1127,Z1127⟩,⟨Z2295,Z6518,Z2295,Z2295⟩,⟨Z3505,(R Z7561 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5290,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6014,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2623,Z6716,Z2623,Z2623⟩,⟨Z3760,Z7772,Z3760,Z3760⟩⟩,⟨⟨Z686,(R (R Z5398 u26 26) u90 90),Z686,Z686⟩,⟨Z1740,Z6174,Z1740,Z1740⟩,⟨(R u57 Z2935 57),Z6893,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5555 u107 107) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6340 u47 47),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u126 Z3207 126),(R Z7143 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4971⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5163 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5805 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2377 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R (R Z7595 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5322 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨Z2668,Z6780,Z2668,Z2668⟩,⟨Z3803,(R Z7801 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5426,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1787,Z6218,Z1787,Z1787⟩,⟨(R u121 Z2956 121),(R Z6936 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4399⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5596,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z6376,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,Z7298,Z3324,Z3324⟩,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5666,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨Z3386,(R (R Z7451 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5202 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5942 u47 47),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2503 u128 128),Z6632,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3642,(R (R Z7650 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z606,(R (R Z5350 u26 26) u90 90),Z606,Z606⟩,⟨Z1637,Z6098,Z1637,Z1637⟩,⟨Z2738,Z6835,Z2738,Z2738⟩,Z3868⟩,⟨⟨(R u76 Z796 76),(R Z5475 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6999 u28 28) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5108 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5700,Z1105,Z1105⟩,⟨(R Z2264 u12 12),Z6468,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3456,(R Z7512 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z436,(R Z5249 u107 107),Z436,Z436⟩,⟨Z1392,Z5984,Z1392,Z1392⟩,⟨Z2585,Z6672,Z2585,Z2585⟩,⟨Z3725,(R (R Z7739 u28 28) u116 116),Z3725,Z3725⟩⟩,⟨⟨Z652,(R (R (R Z5382 u26 26) u90 90) u107 107),Z652,Z652⟩,⟨(R u65 Z1695 65),Z6134,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R Z6879 u116 116),Z2825,Z2825⟩,Z4083⟩,⟨⟨(R u65 Z851 65),Z5515,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1876 38),Z6308,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7068,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5132 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5777,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6532,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z519 u15 15),Z5301,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1495,(R Z6022 u116 116),Z1495,Z1495⟩,⟨Z2639,(R Z6729 u116 116),Z2639,Z2639⟩,⟨Z3776,(R Z7779 u47 47),Z3776,Z3776⟩⟩,⟨⟨Z695,(R (R (R Z5404 u26 26) u90 90) u117 117),Z695,Z695⟩,⟨Z1753,Z6182,Z1753,Z1753⟩,⟨(R u57 Z2941 57),(R Z6898 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5564,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3229 63),Z7202,(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5174 u84 84) u117 117),Z247,Z247⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5826,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2390 126),Z6577,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3589,(R Z7603 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5328 u26 26) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1560 63),Z6054,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2675,Z6795,Z2675,Z2675⟩,⟨Z3820,Z7822,Z3820,Z3820⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5433,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1791,(R Z6228 u116 116),Z1791,Z1791⟩,⟨(R u121 Z2960 121),Z6942,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4439⟩,⟨⟨Z974,Z5615,Z974,Z974⟩,⟨Z2136,(R Z6390 u47 47),Z2136,Z2136⟩,⟨Z3339,(R Z7322 u28 28),Z3339,Z3339⟩,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5672 u107 107),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2242,(R Z6438 u47 47),Z2242,Z2242⟩,⟨Z3425,(R Z7484 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z387,Z5208,Z387,Z387⟩,⟨Z1370,Z5958,Z1370,Z1370⟩,⟨(R u57 Z2518 57),(R Z6646 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7688 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5356 u26 26) u90 90),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1654 u128 128),Z6106,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2744 u61 61),(R (R Z6846 u28 28) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3876⟩,⟨⟨Z811,Z5488,Z811,Z811⟩,⟨Z1848,Z6280,Z1848,Z1848⟩,⟨(R u57 Z3033 57),(R Z7020 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5113 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5755 u107 107),Z1114,Z1114⟩,⟨(R u76 Z2281 76),(R Z6484 u47 47),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3471,(R Z7522 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z473,Z5270,Z473,Z473⟩,⟨(R u76 Z1430 76),Z5994,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2607 u116 116),Z6698,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3735,(R (R Z7751 u28 28) u47 47),Z3735,Z3735⟩⟩,⟨⟨Z663,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z663,Z663⟩,⟨(R u65 Z1703 65),Z6148,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2842 63),Z6885,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z859,Z5522,Z859,Z859⟩,⟨Z1897,Z6316,Z1897,Z1897⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7074,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4953⟩⟩,⟨⟨⟨Z141,(R Z5150 u84 84),Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2330,(R Z6538 u28 28),Z2330,Z2330⟩,⟨Z3525,(R Z7585 u47 47),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z5313 u26 26) u90 90),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1499,Z6030,Z1499,Z1499⟩,⟨Z2658,Z6750,Z2658,Z2658⟩,⟨Z3783,(R Z7785 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z701,(R (R (R Z5413 u26 26) u90 90) u117 117),Z701,Z701⟩,⟨(R Z1760 u102 102),Z6192,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6919,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z940,(R Z5577 u117 117),Z940,Z940⟩,⟨(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),Z6358,(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7262 u47 47),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,Z4997⟩⟩,⟨⟨⟨Z290,(R Z5181 u84 84),Z290,Z290⟩,⟨(R u121 Z1274 121),Z5841,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z6590 u47 47),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3595,(R Z7616 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5333 u26 26) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1580,(R Z6064 u28 28),Z1580,Z1580⟩,⟨Z2682,(R Z6803 u47 47),Z2682,Z2682⟩,⟨Z3833,(R Z7831 u47 47),Z3833,Z3833⟩⟩,⟨⟨Z774,Z5437,Z774,Z774⟩,⟨(R (R Z1815 u67 67) u107 107),Z6238,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2964 121),(R Z6957 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4559⟩,⟨⟨Z982,Z5625,Z982,Z982⟩,⟨(R Z2161 u46 46),Z6398,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,(R Z7356 u28 28),Z3353,Z3353⟩,(R (R Z5064 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5093 u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R (R Z5676 u107 107) u117 117),Z1080,Z1080⟩,⟨Z2247,Z6446,Z2247,Z2247⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),Z5223,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,Z5968,Z1376,Z1376⟩,⟨(R u121 Z2547 121),Z6658,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7704,Z3707,Z3707⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5361 u26 26) u90 90),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1658 u128 128),Z6114,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6854 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3880⟩,⟨⟨(R u1 Z827 1),Z5497,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1855 104),(R Z6288 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z3059 121),(R Z7036 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5120 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,(R Z5764 u117 117),Z1123,Z1123⟩,⟨Z2285,Z6492,Z2285,Z2285⟩,⟨Z3498,Z7538,Z3498,Z3498⟩⟩,⟨⟨Z484,(R Z5279 u107 107),Z484,Z484⟩,⟨Z1459,Z6002,Z1459,Z1459⟩,⟨(R Z2612 u116 116),(R Z6710 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3741,(R (R Z7764 u28 28) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z679,(R (R Z5392 u26 26) u90 90),Z679,Z679⟩,⟨(R u38 Z1723 38),(R Z6162 u116 116),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6889,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4199⟩,⟨⟨Z887,Z5527,Z887,Z887⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6326,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3199 126),(R Z7093 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4961⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5155 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1182,(R (R Z5798 u107 107) u117 117),Z1182,Z1182⟩,⟨Z2344,(R Z6554 u28 28),Z2344,Z2344⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1541 126),Z6038,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2662 u116 116),(R Z6762 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3789,(R (R Z7794 u47 47) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5422 u107 107),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1764 u102 102),Z6202,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4371⟩,⟨⟨Z958,Z5591,Z958,Z958⟩,⟨(R u57 Z2095 57),Z6366,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,(R (R Z7290 u47 47) u116 116),Z3320,Z3320⟩,Z5016⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5193 u26 26) u90 90),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u121 Z1280 121),(R Z5858 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6600,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3613,(R Z7628 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5340 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1601 u87 87) u127 127),Z6076,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2691 u56 56),Z6809,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3858,(R Z7842 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R Z782 u15 15),Z5444,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1820,Z6246,Z1820,Z1820⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R Z992 u28 28),(R Z5634 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2173,Z6408,Z2173,Z2173⟩,⟨Z3372,Z7398,Z3372,Z3372⟩,(R (R Z5069 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1047,(R Z5663 u107 107),Z1047,Z1047⟩,⟨Z2186,Z6422,Z2186,Z2186⟩,⟨Z3382,(R Z7421 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1360,Z5906,Z1360,Z1360⟩,⟨(R u104 Z2491 104),(R Z6620 u47 47),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3618,(R Z7641 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5346 u26 26) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6092 u47 47),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2731,(R Z6829 u28 28),Z2731,Z2731⟩,Z3863⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5465,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1828,Z6258,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6988,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5102 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u30 30),Z5693,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2256,Z6460,Z2256,Z2256⟩,⟨Z3451,(R Z7502 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z427 65),Z5242,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5978,Z1389,Z1389⟩,⟨Z2579,(R Z6666 u116 116),Z2579,Z2579⟩,⟨Z3716,(R Z7734 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5377 u26 26) u90 90),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1689 65),Z6124,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6865,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3885⟩,⟨⟨(R u65 Z845 65),(R Z5512 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6300,Z1871,Z1871⟩,⟨(R (R Z3094 u28 28) u64 64),Z7060,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5128 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5772,Z1128,Z1128⟩,⟨Z2313,(R Z6522 u47 47),Z2313,Z2313⟩,⟨Z3506,(R Z7562 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5296,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1476,Z6016,Z1476,Z1476⟩,⟨Z2632,Z6717,Z2632,Z2632⟩,⟨Z3762,(R Z7773 u47 47),Z3762,Z3762⟩⟩,⟨⟨Z687,(R (R (R Z5399 u26 26) u90 90) u117 117),Z687,Z687⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨(R u57 Z2936 57),Z6894,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5557 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6342 u116 116),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u126 Z3208 126),Z7146,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5809 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2380 126),(R Z6566 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,Z6048,Z1554,Z1554⟩,⟨Z2669,Z6782,Z2669,Z2669⟩,⟨Z3805,(R Z7812 u47 47),Z3805,Z3805⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5427 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1788,(R Z6222 u47 47),Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z6937,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4405 u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5608 u107 107),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z7299,Z3325,Z3325⟩,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5667,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨Z3388,(R Z7459 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5203 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),Z5950,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2507,Z6638,Z2507,Z2507⟩,⟨Z3645,Z7656,Z3645,Z3645⟩⟩,⟨⟨Z609,(R (R Z5353 u26 26) u90 90),Z609,Z609⟩,⟨Z1638,Z6100,Z1638,Z1638⟩,⟨(R Z2740 u61 61),(R Z6836 u47 47),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3873⟩,⟨⟨(R u76 Z797 76),(R Z5479 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1838,Z6268,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7003,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5109 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z5703 u117 117),Z1107,Z1107⟩,⟨(R Z2266 u12 12),Z6470,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3458,Z7515,Z3458,Z3458⟩⟩,⟨⟨Z440,Z5253,Z440,Z440⟩,⟨Z1393,Z5988,Z1393,Z1393⟩,⟨Z2586,(R Z6690 u47 47),Z2586,Z2586⟩,⟨Z3729,(R Z7740 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z653,(R (R (R Z5383 u26 26) u90 90) u107 107),Z653,Z653⟩,⟨(R u65 Z1698 65),Z6136,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2836 63),(R (R Z6881 u47 47) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z853 65),Z5516,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1879 38),(R Z6310 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3120 u128 128),Z7069,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5133 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5784 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6533 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z7579,Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z520 76) 79),(R Z5303 u117 117),(R u79 (R u76 Z520 76) 79),(R u79 (R u76 Z520 76) 79)⟩,⟨Z1496,(R Z6024 u116 116),Z1496,Z1496⟩,⟨Z2652,Z6732,Z2652,Z2652⟩,⟨Z3778,(R Z7780 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z696,(R (R Z5406 u26 26) u90 90),Z696,Z696⟩,⟨Z1754,Z6184,Z1754,Z1754⟩,⟨(R u57 Z2945 57),(R Z6899 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z917,(R Z5568 u117 117),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6352,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7204,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,Z4992⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z5176 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1235,(R Z5828 u117 117),Z1235,Z1235⟩,⟨(R u126 Z2393 126),Z6580,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5330 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1564,Z6056,Z1564,Z1564⟩,⟨Z2676,(R Z6796 u28 28),Z2676,Z2676⟩,⟨Z3823,(R Z7827 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5434 u107 107),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1794,Z6232,Z1794,Z1794⟩,⟨(R u121 Z2961 121),Z6946,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4443⟩,⟨⟨Z976,(R Z5617 u107 107),Z976,Z976⟩,⟨Z2151,(R Z6392 u47 47),Z2151,Z2151⟩,⟨Z3341,(R Z7333 u28 28),Z3341,Z3341⟩,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5088 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5673 u107 107),Z1076,Z1076⟩,⟨Z2243,(R Z6440 u47 47),Z2243,Z2243⟩,⟨Z3427,(R (R Z7486 u47 47) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),Z5209,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5962,Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z6648 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z7695 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5357 u26 26) u90 90),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1655 u128 128),Z6108,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2745 u61 61),Z6848,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3877⟩,⟨⟨(R u1 Z814 1),Z5489,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R Z6282 u47 47),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z3034 57),(R Z7024 u47 47),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5115 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R Z5756 u107 107),Z1116,Z1116⟩,⟨Z2282,(R Z6486 u116 116),Z2282,Z2282⟩,⟨Z3472,(R Z7523 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z477 76),Z5271,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),Z5996,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2608 u116 116),(R (R Z6702 u47 47) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3737,(R (R Z7752 u28 28) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5388 u26 26) u90 90) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6154,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2848 u56 56),Z6886,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4135 u84 84)⟩,⟨⟨Z864,(R Z5523 u107 107),Z864,Z864⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6318,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7075,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,Z4954⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5151 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5794 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,(R Z6542 u28 28),Z2332,Z2332⟩,⟨Z3528,(R Z7586 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5314 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1530 126),Z6032,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2659,Z6751,Z2659,Z2659⟩,⟨Z3784,(R Z7791 u47 47),Z3784,Z3784⟩⟩,⟨⟨Z702,Z5418,Z702,Z702⟩,⟨(R Z1761 u102 102),(R Z6194 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2949 121),(R Z6922 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z941,(R Z5582 u117 117),Z941,Z941⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,⟨Z3317,(R Z7263 u116 116),Z3317,Z3317⟩,Z5000⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5183 u84 84) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),(R Z5848 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R Z6592 u47 47),Z2454,Z2454⟩,⟨Z3596,(R Z7621 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5334 u26 26) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u79 Z1582 79),Z6068,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2686,(R Z6804 u116 116),Z2686,Z2686⟩,⟨Z3835,(R Z7832 u116 116),Z3835,Z3835⟩⟩,⟨⟨Z778,Z5438,Z778,Z778⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6240,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2965,(R Z6961 u28 28),Z2965,Z2965⟩,Z4567⟩,⟨⟨Z983,Z5626,Z983,Z983⟩,⟨(R Z2162 u46 46),Z6400,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,(R (R Z7360 u28 28) u116 116),Z3355,Z3355⟩,(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5095 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5681,Z1082,Z1082⟩,⟨Z2248,Z6448,Z2248,Z2248⟩,⟨Z3443,Z7494,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),Z5230,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5970,Z1377,Z1377⟩,⟨(R u121 Z2548 121),Z6660,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R Z7716 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z631,(R (R (R Z5373 u26 26) u90 90) u107 107),Z631,Z631⟩,⟨Z1659,Z6116,Z1659,Z1659⟩,⟨(R u62 Z2781 62),Z6855,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩,⟨⟨(R u1 Z828 1),(R Z5499 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1857 104),Z6292,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3071,Z7054,Z3071,Z3071⟩,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5121 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5766,Z1124,Z1124⟩,⟨(R u76 Z2287 76),Z6500,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,(R Z7544 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z491 u90 90),(R Z5283 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,Z6004,Z1461,Z1461⟩,⟨Z2613,(R Z6712 u116 116),Z2613,Z2613⟩,⟨Z3756,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z682,(R (R (R Z5393 u26 26) u90 90) u117 117),Z682,Z682⟩,⟨(R u38 Z1724 38),Z6168,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6890,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4203⟩,⟨⟨Z897,Z5530,Z897,Z897⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6328,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3204 126),(R Z7097 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5158 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1187,(R Z5800 u107 107),Z1187,Z1187⟩,⟨Z2345,(R (R Z6558 u28 28) u47 47),Z2345,Z2345⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5319 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1542 126),Z6040,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u116 116),Z6764,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3799,(R Z7796 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5423,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R u121 Z2953 121),Z6928,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4375⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5592,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2099 57),Z6368,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z7293,Z3321,Z3321⟩,Z5019⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5194 u26 26) u90 90),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1282 u90 90),Z5878,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6602,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3614,(R (R Z7630 u47 47) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5342 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨(R Z2692 u56 56),Z6811,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3859,(R (R Z7849 u47 47) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5445 u107 107),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1821,Z6248,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6978,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4623⟩,⟨⟨Z1023,Z5636,Z1023,Z1023⟩,⟨Z2177,(R Z6410 u28 28),Z2177,Z2177⟩,⟨Z3373,(R Z7409 u116 116),Z3373,Z3373⟩,(R Z5071 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28974 ok28974)
