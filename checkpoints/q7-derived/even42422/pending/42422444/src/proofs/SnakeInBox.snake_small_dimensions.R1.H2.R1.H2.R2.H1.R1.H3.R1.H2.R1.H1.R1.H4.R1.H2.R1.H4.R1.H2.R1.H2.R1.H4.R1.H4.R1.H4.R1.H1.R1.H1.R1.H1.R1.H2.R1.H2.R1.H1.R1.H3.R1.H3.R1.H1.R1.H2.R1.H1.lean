import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 7453376415266868084784) (lf 57349)) (node (lf 55528894308389) (lf 9150620974244193681436) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 134704670924888) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 7010555458514021908492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 85771235917852) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 94564711301164) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103492970520854566) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 127553683800086) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 918834388870463542) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 828743704423596040) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 837755296490520604) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327646) (lf 109964048269376) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1576312652513787934) (lf 7453340364479616499720) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3309873) (lf 1044943976207532068) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3342703) (lf 936853188446388286) (lf 1335429)) (node (lf 56628540153895) (lf 116553870114856) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012041) (lf 1103463281961631756) (lf 15638012041) (lf 15638012041)) (node (lf 893029) (lf 8781559983183671934988) (lf 893029) (lf 893029))) (node (node (lf 112710479126669) (lf 109960491499560) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 954857685714108460) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 1103500667773452336) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307161204) (lf 101166881308694) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190509587) (lf 12483354682) (lf 46731190509587) (lf 46731190509587)) (node (lf 855785096552530086) (lf 109963377180726) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101272277) (lf 6493947543058389352456) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 909818389160312864) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873420) (lf 981870486713958428) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 1116998268758032448) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401054597152) (lf 666609712812425228) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522875) (lf 8781442903887011250214) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 127558248497246) (lf 2483101701)) (node (lf 26940786663461) (lf 102261292744744) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698520779) (lf 134704670638102) (lf 14698520779) (lf 14698520779)) (node (lf 7449747505) (lf 101165002129428) (lf 7449747505) (lf 7449747505))) (node (node (lf 647215) (lf 918828891312324652) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 954865381221548084) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 1103512763877933126) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 999917870841004054) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856606773254) (lf 13690830859) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 136351656640566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711950553) (lf 738665108498317320) (lf 16711950553) (lf 16711950553)) (node (lf 3522845) (lf 909835981346619424) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 8264979100320919928860) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 738667307118805004) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 7674755353052736733222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 85770966990876) (lf 8191327257303536304202) (lf 188423)) (node (lf 26941055131685) (lf 981901273039798312) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513101) (lf 134702523777060) (lf 15906513101) (lf 15906513101)) (node (lf 679987) (lf 7453376399873705295892) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 119856096297012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 954873077803057204) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 126452897726564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 8043735281518988918842) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 792708304429465608) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 1044926384021225508) (lf 3408169) (lf 3408169))) (node (node (lf 6644080675) (lf 8265096193911231774748) (lf 6644080675) (lf 6644080675)) (node (lf 43435608825923) (lf 126458065109076) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805726957799) (lf 909804095509102604) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 909835981346619434) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 1044943977012838448) (lf 548869)) (node (lf 55528894275589) (lf 819749693805658152) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012103) (lf 1103472077786349576) (lf 15638012103) (lf 15638012103)) (node (lf 15638249672) (lf 1044931879968833548) (lf 15638249672) (lf 15638249672))) (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 819749696892747820) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 134705745018918) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 101166075904022) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 100064618643510) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 136347495727156) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830153938) (lf 693629111150755848) (lf 135254830153938) (lf 135254830153938)) (node (lf 3293453) (lf 1044943975536443418) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 981870486713860124) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 1044943974328483848) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 7969930278730879074340) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3482023) (lf 972886383511928902) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 136347495333928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 909804098395127820) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 81366008119316) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 9060515880) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 123156845821996) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 134702926594110) (lf 5436448841) (lf 5436448841)) (node (lf 136904835801273) (lf 127555160375318) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122309) (lf 918839886428602432) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974287311014) (lf 8265096208204882935862) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101272265) (lf 7453178234893030866952) (lf 15101272265) (lf 15101272265)) (node (lf 3293463) (lf 101166881308704) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1116978477548339228) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620096901296) (lf 136352327729216) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709890961617) (lf 6493920523659648335884) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309887) (lf 936849888703545382) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7969903271426765963326) (lf 9463472261)) (node (lf 1333091880732508196) (lf 981890277923356712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 909811795379175450) (lf 1679437) (lf 1679437)) (node (lf 1657385143260282928) (lf 7453223277486374420500) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302673) (lf 94564711235595) (lf 1302673) (lf 1302673)) (node (lf 3288703017) (lf 1116994970222805044) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 127556905771082) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 855768595756744730) (lf 1941725) (lf 1941725))) (node (node (lf 14564139145) (lf 14228185172) (lf 14564139145) (lf 14564139145)) (node (lf 104466222637234) (lf 8265006138411358617658) (lf 104466222637234) (lf 104466222637234)) (node (lf 50033349713947) (lf 7453223270889304653832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 999910174259494944) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732817) (lf 8043645193033766928412) (lf 35736342732817) (lf 35736342732817)) (node (lf 14295867587) (lf 13691027532) (lf 14295867587) (lf 14295867587)) (node (lf 1859779) (lf 972854491231731724) (lf 1859779) (lf 1859779)) (node (lf 3408201) (lf 8781559997477323096102) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 85770967089180) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 1008926169741606952) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738445) (lf 1103496268921569316) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 8191264177221939052564) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 6711312395) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1008918473160097844) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 6124949611188743929864) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3350935) (lf 792718200034115610) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 136348770959460) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211759) (lf 116560715481146) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 7305703361494888349704) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 8265123215508996046876) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 9150593986731289870426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 7969732107153134878732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227993) (lf 127556905418794) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 1044946176036126768) (lf 548875)) (node (lf 11544076450) (lf 94564711235624) (lf 11544076450) (lf 11544076450)) (node (lf 114912455614601) (lf 909801899371872264) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960227) (lf 127555697999884) (lf 16040960227) (lf 16040960227))) (node (node (lf 24740957888517) (lf 94567060045864) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062946280693858444) (lf 8265006130714777223212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 111058526748714) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 792724797103849494) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 12214951990) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 7084387493895012302902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 792708304429301768) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1044953871141240858) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 1116978477548240924) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 116561118134336) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1044946173351772168) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 101166210170918) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3252619) (lf 999910180299456586) (lf 1597579)) (node (lf 100617059360931) (lf 981884780365135912) (lf 100617059360931) (lf 100617059360931)) (node (lf 99739700883462732043010058) (lf 134705744805900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 6125012668180596998164) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1105960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 136350985551916) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 16443572408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9187586568371679461560) (lf 15570763798) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312389) (lf 12885426187) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 981884781036519478) (lf 16711622839) (lf 16711622839)) (node (lf 1777865) (lf 747672307484590088) (lf 1777865) (lf 1777865)) (node (lf 3244315) (lf 127555160375328) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 8043600157037493141532) (lf 2080595991) (lf 2080595991)) (node (lf 11880144581317376917571) (lf 116561655005256) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 1153045214564942040) (lf 7453151215494289850380) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440961) (lf 1071957877524906022) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 8191327250706466537534) (lf 10000375941)) (node (lf 32438747504683) (lf 1116998268757737512) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495254455082893324) (lf 104461859536928) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974947) (lf 7453277320681902964756) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 11543830572) (lf 1433739) (lf 1433739)) (node (lf 4362477609) (lf 954868679756480564) (lf 4362477609) (lf 4362477609)) (node (lf 6107586627) (lf 1103500669920936016) (lf 6107586627) (lf 6107586627)) (node (lf 17249018081) (lf 738675004102967322) (lf 17249018081) (lf 17249018081))) (node (node (lf 118759605043336) (lf 119856096378970) (lf 118759605043336) (lf 118759605043336)) (node (lf 104466155454618) (lf 105565599039546) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765696388194831515674) (lf 747672307753074696) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227941) (lf 999917870841004064) (lf 3227941) (lf 3227941))) (node (node (lf 10625612834976808796176) (lf 105563585773596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295867525) (lf 981901273710936148) (lf 14295867525) (lf 14295867525)) (node (lf 1603345245797105700) (lf 6493947545257412608012) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3539277) (lf 891809487940616234) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9740061023700435124228) (lf 900805696441352220) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416781) (lf 15033172008) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 1103512761596231716) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1044953870738587668) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 136347495333899) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1008922871206674484) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 7453115184498247565320) (lf 14295916693) (lf 14295916693)) (node (lf 3547567) (lf 972862187813290010) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 119859250413626) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 1044931879700398088) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 1044931881579446308) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 1117015860944076896) (lf 13490512067) (lf 13490512067)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 909828291610361904) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 8191327243009885143088) (lf 77978150488493595035746308)) (node (lf 11544076420) (lf 100059182432296) (lf 11544076420) (lf 11544076420)) (node (lf 15638077641) (lf 1103500665089097736) (lf 15638077641) (lf 15638077641)) (node (lf 15973843146) (lf 7674755338759085572108) (lf 15973843146) (lf 15973843146))) (node (node (lf 81000834017446539126980612) (lf 102263909990440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 101166881923120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 108856349114390) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1008908580441292858) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 127552475807752) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 909817289648668704) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 9150359765465805717532) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744825) (lf 119859653066816) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332287299617) (lf 8781587002582412951560) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7305703377987562766374) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 127557308973136) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 900822184887795752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1103500665894404116) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7010456383720266088468) (lf 16040911055) (lf 16040911055))) (node (node (lf 385041) (lf 819749699509993516) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 100062269456436) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1103500668712976446) (lf 123709085556881) (lf 123709085556881)) (node (lf 208915397509228) (lf 127556636950550) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10256632915856606773254) (lf 981896878281670732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 891787497707929608) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 909831583300042784) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 100066027552796) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 13422592072) (lf 1859779) (lf 1859779)) (node (lf 1859683) (lf 1044916486805815308) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 105562176487435) (lf 1044949476047454278) (lf 1220741)) (node (lf 10994520702001000833034) (lf 1117002666804314152) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082829) (lf 16443572256) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007699) (lf 909828289731313684) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 109960223064116) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1035933474257109044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 1103503968992739416) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7453223280784909303834) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 123154631262304) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 109963645616186) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 7453232278088559411208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7305658340891777351716) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516209168) (lf 109961632350236) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561655906436) (lf 8486511196778003169364) (lf 116561655906436) (lf 116561655906436)) (node (lf 13208400242012121219110) (lf 7969687071156861091852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 111063023042602) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13490004101) (lf 954848892238331932) (lf 13490004101) (lf 13490004101)) (node (lf 11068532859376786292748) (lf 15435874344) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 855768595756695574) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 425995) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 1008926169741606964) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967054547) (lf 5682263782215928414216) (lf 14967054547) (lf 14967054547)) (node (lf 3227913) (lf 1044931880908357658) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 16644137080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 1116994970223149114) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 936849886690279432) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 972878685588357156) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 15435874404) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 891789696731267084) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 1071957878195994672) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 7674737344151785357360) (lf 90117)) (node (lf 55528088969221) (lf 126454307012636) (lf 55528088969221) (lf 55528088969221)) (node (lf 1477224663142154248) (lf 1103463281693196296) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 136904835915977) (lf 7305703363693911605260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 1035913685262712860) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 1116987273641361452) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 909818392448942118) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 111055640723478) (lf 958517) (lf 958517))) (node (node (lf 14027202705) (lf 954863185889493046) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1117015860944044084) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 7010429355525432049672) (lf 16577716423) (lf 16577716423)) (node (lf 3195149) (lf 7969849208440028119066) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 918839883811356736) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321435) (lf 7969849198544423469064) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 7674755351953225105444) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597573) (lf 3408241) (lf 127556101013566) (lf 1597573)) (node (lf 56628540137507) (lf 119852807651368) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107668971721) (lf 666609718919331852) (lf 128107668971721) (lf 128107668971721)) (node (lf 893005) (lf 8191327223218675843084) (lf 893005) (lf 893005))) (node (node (lf 112711552868493) (lf 112159246352424) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 972874284790382640) (lf 5436465225) (lf 5436465225)) (node (lf 1693419988264583256) (lf 891809487940616214) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801122323) (lf 12482723851) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 918834386253217846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 828747002958528520) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 972868784883023904) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 1008892084880834588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 12885721152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025212113) (lf 6051198665889813790732) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162431) (lf 855785095410728998) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7453376422963449479230) (lf 1409392645)) (node (lf 22542605918217) (lf 1116994970222805032) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 16443572246) (lf 14698537163) (lf 14698537163)) (node (lf 7315529777) (lf 855765297221861396) (lf 7315529777) (lf 7315529777))) (node (node (lf 81605370723245044590002182) (lf 954857688331354156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719401) (lf 981886979388424244) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322190992) (lf 936859781019861066) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 127557845057558) (lf 2007277) (lf 2007277))) (node (node (lf 12416360585) (lf 1008922874092453972) (lf 12416360585) (lf 12416360585)) (node (lf 105016045559963) (lf 7379562422871689527354) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885001) (lf 6493992579054663139336) (lf 16711885001) (lf 16711885001)) (node (lf 3178785) (lf 127556636950560) (lf 3178785) (lf 3178785))) (node (node (lf 122058542669978) (lf 837755299309240348) (lf 122058542669978) (lf 122058542669978)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 747674506507763724) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 7969903258232626429990) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 85764591550475) (lf 8781623067663315697738) (lf 319495)) (node (lf 26941055131661) (lf 1008922871206674472) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432077) (lf 1103490771363348516) (lf 14027432077) (lf 14027432077)) (node (lf 111830139851395718072385586) (lf 1044943975133790228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 123151745187851) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1008916274136809524) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 630578716099051528) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7453232287984164061210) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 136347495727111) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8265096210403906191418) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 909801896485928968) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 909817289648717860) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 954848889621086236) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 136353669906516) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 972854491231813644) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 936859778536783914) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 7674755358550294872112) (lf 286727)) (node (lf 88253503491431971867082756) (lf 864785690750451752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 1103473177297993736) (lf 13490512009) (lf 13490512009)) (node (lf 136355080093896) (lf 909828289194442764) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1269899) (lf 10470088732) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1103512761730449446) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 909817289648668694) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 100064887078966) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161687) (lf 819252) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254427451590) (lf 738665108095549448) (lf 135254427451590) (lf 135254427451590)) (node (lf 3326221) (lf 7674755346455666966554) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 1008892084880736284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 8265096213702441074752) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 7674755336560062316552) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 1044949473765752868) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3539313) (lf 127556637884486) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 426024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 1103496267310956556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 909808493555531796) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 9328951336) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1035922479141126188) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 111063023394890) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360920) (lf 1071953475719790614) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182836931262867980292) (lf 1008911876090232839) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974220161190) (lf 954863183272247350) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 7969687068957837836296) (lf 16711950553) (lf 16711950553)) (node (lf 3326231) (lf 891809487940616224) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 10469408796) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 828743704692031500) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 8191264200311683235902) (lf 10000343173)) (node (lf 1333091880732508168) (lf 1008911876090232872) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921869) (lf 134701180551200) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317522141232) (lf 828753600833699860) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1433745) (lf 94567328940076) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 12482723892) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 134705745313866) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 909811792090497050) (lf 1941693) (lf 1941693))) (node (node (lf 12349243528) (lf 14227767307) (lf 12349243528) (lf 12349243528)) (node (lf 855787295844221082) (lf 864793389747929146) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765696389844703002698) (lf 7674584199774221926408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293473) (lf 127556905418784) (lf 3293473) (lf 3293473))) (node (node (lf 53328528777233) (lf 8265006121918684200988) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867593) (lf 126457528238156) (lf 14295867593) (lf 14295867593)) (node (lf 1859747) (lf 6051225687487578062860) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 7969930279830390702118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 85771235524636) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 119853479051304) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480269) (lf 1103500666968145956) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 1044946174157078548) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 126452897726516) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 112156897542196) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685304852) (lf 630578717441228808) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3416479) (lf 101165404864538) (lf 3416479) (lf 3416479))) (node (node (lf 120407060603027) (lf 1106020) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 8265123232001670463546) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 7453277314084833198088) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 7453277329477995986980) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 981870487385358364) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 14630551642) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 1044925282898968588) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 1071967769371164714) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 8781560002974881234992) (lf 286739)) (node (lf 94569074278532) (lf 1035922479140667432) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 1103492968507588616) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040878283) (lf 7453340366678639755276) (lf 16040878283) (lf 16040878283))) (node (node (lf 42334217805837) (lf 94567328481320) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877965025420) (lf 864785693166534700) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 134703730999338) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 101166210138134) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 864793387331960839) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8043618185729653817398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 855758700152012808) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 8781623041275036631066) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 10469310492) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421881) (lf 8265123235300205346880) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 8781559980984648679432) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 909818389160345638) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3375481) (lf 127556906319946) (lf 1335443)) (node (lf 127005875298467) (lf 100062269456424) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 1103473178103300116) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 693635709294297108) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 327691) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 900819985864507444) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 909831586185822270) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 909831583300042774) (lf 1007707) (lf 1007707))) (node (node (lf 14295474325) (lf 13422878792) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 9150566945342316298294) (lf 16711688377) (lf 16711688377)) (node (lf 2040025) (lf 74769609523208) (lf 2040025) (lf 2040025)) (node (lf 3277083) (lf 111063023042592) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 8264961085922410414108) (lf 4228112411) (lf 4228112411)) (node (lf 1630403) (lf 119860189937736) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 7674512144379207122956) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473729) (lf 7453340380972290916390) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1044953873557159998) (lf 11074117765)) (node (lf 32438613270563) (lf 12885426216) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495254455284244492) (lf 111058526748704) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 974931) (lf 7969786154746709934100) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 11543085067) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 981890277923356724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745107) (lf 134705745363024) (lf 1745107) (lf 1745107)) (node (lf 17249018049) (lf 6493992588950267789338) (lf 17249018049) (lf 17249018049))) (node (node (lf 14497022088) (lf 1117012563684425818) (lf 14497022088) (lf 14497022088)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 6494001586253917896712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309861) (lf 127557845057568) (lf 3309861) (lf 3309861))) (node (node (lf 10625756950164884652048) (lf 8265042150715703230492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561924391106) (lf 8486484175180238897236) (lf 116561924391106) (lf 116561924391106)) (node (lf 1603345246266892324) (lf 828747003226963980) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3178833) (lf 909823886718533674) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 900805696709787676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 126450683117608) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1103478676869480486) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 84664543035414) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 136348770959412) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 116554944118836) (lf 12550824099) (lf 12550824099)) (node (lf 14564368533) (lf 7969624018563054534664) (lf 14564368533) (lf 14564368533)) (node (lf 3383707) (lf 7305703371390492999706) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 15436144742) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 1008908577824047162) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 8781442887394336833544) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 855785095276511268) (lf 3457325) (lf 3457325))) (node (node (lf 29139809902627) (lf 1008892085149630492) (lf 29139809902627) (lf 29139809902627)) (node (lf 15503794375) (lf 15033204832) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941383) (lf 7969741114352389636108) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 936849889374634032) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1044953872617635888) (lf 1106053)) (node (lf 1368103) (lf 102258474123304) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 134705744773128) (lf 14027399305) (lf 14027399305)) (node (lf 15839543498) (lf 7969903243938975268876) (lf 15839543498) (lf 15839543498))) (node (node (lf 81000834017453136398098442) (lf 105562176487464) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 918828888695078956) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1103490772168654896) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 111055640805398) (lf 2023607) (lf 2023607))) (node (node (lf 945853788618653843) (lf 102263910334522) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 135802505339063) (lf 7527136373262611120182) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549291054346960968) (lf 6051225685288554807304) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3195157) (lf 127554354970656) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 819740897712701468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 1008911876358930496) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 1044953869933281288) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 7453277330577507614758) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1071971072872398928) (lf 1089541)) (node (lf 1035927981061849222) (lf 954865381221548072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 134705744871444) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7453178241490100633620) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 837764098019508268) (lf 647185) (lf 647185)) (node (lf 1071961176731410598) (lf 12214255668) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709085524113) (lf 134705745215550) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 936859778536783894) (lf 2105589) (lf 2105589))) (node (node (lf 1252017190627065862) (lf 1008918476045942860) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 32439015923739) (lf 1116992771199893558) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 909801896485847048) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 936853181466918944) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 7084387479601361141788) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 136352864600136) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (node (lf 3457347) (lf 7969885243834116915238) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1351813) (lf 116557292929035) (lf 8191327255104513048646) (lf 1351813)) (node (lf 10994520700901422022666) (lf 13422362664) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14832738507) (lf 1103473179177041956) (lf 14832738507) (lf 14832738507)) (node (lf 1007667) (lf 936849887495585812) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 112159246352436) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 1116998268757737524) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 134705745428568) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 7969732114849716273178) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 1117015862219309152) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559197) (lf 7822338323837052616762) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 7674593206973476683784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7453232293481722200100) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 918820092602056732) (lf 1335331) (lf 1335331)) (node (lf 116561924341892) (lf 9150593983432754987092) (lf 116561924341892) (lf 116561924341892)) (node (lf 131407277777123) (lf 747674506507845644) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342673) (lf 114361557975082) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13490069641) (lf 981870490002604060) (lf 13490069641) (lf 13490069641)) (node (lf 11068532857727317475340) (lf 16643981352) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 101166210834470) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 891797393312530454) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1138740) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 119853479051316) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564352199) (lf 666607513789169672) (lf 14564352199) (lf 14564352199)) (node (lf 3260681) (lf 909828290133966874) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539877081226) (lf 774704900767809564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 12483067962) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034767) (lf 972878683709308936) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 127555698196516) (lf 3211569) (lf 3211569))) (node (node (lf 24741763391493) (lf 1035913683048103964) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933703852103) (lf 16643981412) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 909804095509184524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162463) (lf 7305766433879904206896) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7969885249331675054128) (lf 155653)) (node (lf 29140078338053) (lf 136349911810076) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027399367) (lf 134699301388296) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 7453277316283856453644) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 352267) (lf 1116978477548142599) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 11543150636) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1103496269055787046) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 118753161642006) (lf 2040053) (lf 2040053))) (node (node (lf 936845489248239752) (lf 981884783653765174) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638307680279) (lf 15033172020) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621060294) (lf 7453151213295266594824) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3244301) (lf 1044939577489866778) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 900805692213231644) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 8486421113790339317824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 7453376393276635529224) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 7969903257133114802212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3441009) (lf 909835988728627270) (lf 1138823)) (node (lf 56628540203047) (lf 123151745187880) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013001) (lf 1103472078054785036) (lf 119311039013001) (lf 119311039013001)) (node (lf 892973) (lf 1044953870201716748) (lf 892973) (lf 892973))) (node (node (lf 95118293049477) (lf 116557292929064) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 981879283478380588) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 134705745100848) (lf 6510223439) (lf 6510223439)) (node (lf 206716307144792) (lf 909823886718533654) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 46731190509573) (lf 12483387450) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974287311026) (lf 112162400469046) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885013) (lf 7010456377123196321800) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 111055640805408) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651824268) (lf 85768618278940) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1153027620231151792) (lf 9150620994035402981440) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025179345) (lf 6124985642184786214924) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211583) (lf 891813892429758502) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 1044943977952362558) (lf 2483134469)) (node (lf 26940786663433) (lf 12482723880) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 101165405528090) (lf 14698504387) (lf 14698504387)) (node (lf 202317522370640) (lf 909808493555613716) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1187979) (lf 981879286095626284) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 1008908577555300404) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322158224) (lf 1103496271471706186) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 747682203089240090) (lf 2007261) (lf 2007261))) (node (node (lf 14563844233) (lf 116557293060180) (lf 14563844233) (lf 14563844233)) (node (lf 103916399648923) (lf 7822284280641524072506) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 828752500516749320) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 936859778536783904) (lf 3211553) (lf 3211553))) (node (node (lf 53328528793629) (lf 9150422815860589019164) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758963907) (lf 123158993305676) (lf 13758963907) (lf 13758963907)) (node (lf 15504007363) (lf 76968632696844) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 8191264187117543702566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 85771235426332) (lf 8191327260602071187536) (lf 581639)) (node (lf 59926672416811) (lf 116554944118824) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 909817292534661156) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7674755343157132083220) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 123154631229492) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1117002666804314164) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 630578716770140168) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7969741122048971030554) (lf 3293443) (lf 3293443))) (node (node (lf 102815008792731) (lf 136348502524004) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 954865382295502906) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 828759097586614280) (lf 15101305051) (lf 15101305051)) (node (lf 3522857) (lf 972867685371428900) (lf 3522857) (lf 3522857))) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 1008926170010091610) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777063) (lf 828752500785184780) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 972888576092618794) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 7969903263730184568880) (lf 155659)) (node (lf 88255274378863047984037892) (lf 918828887084204072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 1103478674856214536) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093896) (lf 936849886958714892) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1663115) (lf 10469212171) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 837764095402262572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198023) (lf 134701985955882) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 972867685371379734) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 15435874356) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830153926) (lf 747672307484508168) (lf 135254830153926) (lf 135254830153926)) (node (lf 3162383) (lf 7969903251635556663322) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 85768618180636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 954868680830386240) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 7969903241739952013320) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 8191327236412815376420) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3359091) (lf 936859785516154954) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 837769590141796392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 936825696562053132) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 972858889278242836) (lf 1941709) (lf 1941709))) (node (node (lf 6346382602072256233604) (lf 126452897726504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1116987273641754668) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 134703731900490) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812360888) (lf 111063023042582) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981046450943836164) (lf 105562445217856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 116560447045686) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 1044919785072312328) (lf 1843417) (lf 1843417)) (node (lf 3162395) (lf 909823886718533664) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 7379517370382741323804) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 112163608428616) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005191888) (lf 7010429357724455305228) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375425) (lf 999900283486847014) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 7969930293024530235454) (lf 11074084997)) (node (lf 1333091880732491784) (lf 105559827677224) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 59928551710733) (lf 16443179040) (lf 59928551710733) (lf 59928551710733)) (node (lf 202317387923504) (lf 7453232284685629177876) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1695889) (lf 1116987274648551468) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 900825483422728244) (lf 4362477613) (lf 4362477613)) (node (lf 5704933443) (lf 127556905820234) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 972862187813208090) (lf 1810621) (lf 1810621))) (node (node (lf 14496727176) (lf 14228217940) (lf 14496727176) (lf 14496727176)) (node (lf 104466222637210) (lf 8486367067296275890234) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765696389844703002650) (lf 7969732104954111623176) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326241) (lf 1071967769371164704) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293661) (lf 864776897073512476) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758963845) (lf 136353133035596) (lf 13758963845) (lf 13758963845)) (node (lf 1603345246266892386) (lf 6125012663782550487052) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3457357) (lf 8191327237512327004198) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 819740903416971292) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1117012562409111592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 134705745002532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 8781559987581718446100) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 136347495333895) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 1531287650886656020) (lf 6493884492663606050824) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3449251) (lf 909811792090578970) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 819211) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 981886980059775034) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 7674638242969750470664) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 7674638258362913259556) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 8486484144393913319452) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 9150621008329054142554) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 747674506776330252) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342681) (lf 855785096081817648) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 7969930285327948841008) (lf 548883)) (node (lf 11074289796) (lf 1116987273641295912) (lf 11074289796) (lf 11074289796)) (node (lf 128106595147913) (lf 909801899774525448) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857723248842) (lf 7969849200743446724620) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 80999653353768227677749252) (lf 9060122664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763625100) (lf 9150449846254446313516) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714439) (lf 111058929401898) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 909818389160312854) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 8264979114614571089974) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 909801896485765128) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 747687700647411744) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 774704901304713244) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 981890278594658368) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 7969930263337716285448) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 828759099599880230) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1071967774337515594) (lf 1597587)) (node (lf 127005875364007) (lf 12214255656) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500821782538) (lf 1103478675661520916) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449927759) (lf 6493947549655459119124) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980775231620) (lf 1138728) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 981884780365135924) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 1103492972131467326) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007675) (lf 972881979022753814) (lf 1007675) (lf 1007675))) (node (node (lf 14295408773) (lf 13422911560) (lf 14295408773) (lf 14295408773)) (node (lf 136352328261814) (lf 119858981978166) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 792708304429383688) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 118759604551712) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 819740900799725596) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 9150593976835685220424) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 7969660049559096819724) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506497) (lf 7969849215037097885734) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155205) (lf 94567060045835) (lf 7969930297422576746566) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 954873077803057192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432139) (lf 111058929401888) (lf 14027432139) (lf 14027432139)) (node (lf 974899) (lf 1044931880505704468) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 100064618266676) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 1008911876090232884) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 127557308473424) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 828752501724708890) (lf 17248821441) (lf 17248821441))) (node (node (lf 118759605043336) (lf 14630838362) (lf 118759605043336) (lf 118759605043336)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 828753600028393480) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 6494001601647080685604) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 900805694092541980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284611940484) (lf 119860995244116) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 972874282441244714) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 918820095219302428) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 136347495727144) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 792724802137096230) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 738675003700232214) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 425991) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1117009263874179124) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 1044912088490803208) (lf 14832803989) (lf 14832803989)) (node (lf 3178761) (lf 7453277323980437848090) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 16644104312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 9150593969139103825978) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 891813890416492552) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 909828290805055524) (lf 3506477) (lf 3506477))) (node (node (lf 29140078338083) (lf 8486511165991677591580) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 126458870415456) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 1044926382410612748) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 972878686393663536) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1071984266475061296) (lf 1138821)) (node (lf 56627600613411) (lf 105557411659816) (lf 56627600613411) (lf 56627600613411)) (node (lf 15638143177) (lf 1103512759717183496) (lf 15638143177) (lf 15638143177)) (node (lf 15973761226) (lf 8191264172823892541452) (lf 15973761226) (lf 15973761226))) (node (node (lf 95117487743109) (lf 105557411561483) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 1103492971191943216) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 118753161723926) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1035930178205564986) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 864791190724673590) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297300) (lf 6125012661583527231496) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3227925) (lf 792724797103849504) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 837755296490618908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115557171377) (lf 9150593972437638709312) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457315872) (lf 666609712141336588) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473723) (lf 7969786164642314584102) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3506553) (lf 127557845844056) (lf 872488965)) (node (lf 1035927981531652230) (lf 981886979388424232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 134701180551190) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 7969687075554907602964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 864785695515344940) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 864793387331960884) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 1103496271203270726) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105581) (lf 127556905418774) (lf 2105581) (lf 2105581))) (node (node (lf 1252030384766599174) (lf 112159246549068) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11585104751532957909034) (lf 12214632502) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 972852292208558088) (lf 136904298930377) (lf 136904298930377)) (node (lf 3473693) (lf 972881979022753824) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 7822257242551085383708) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 954875277900152908) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 693631310174011404) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 8191246172719034187814) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 1105931) (lf 1044953874094030918) (lf 1105927)) (node (lf 10994520702000933650442) (lf 112156897542184) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980237) (lf 1103478676735262756) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 972878684514615316) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 112159514787892) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 12885426228) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 1103512765085892696) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 6494001596149522546714) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 15033491552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 9150503897146556252218) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 7969741112153366380552) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 7674593222366639472676) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 116561924391044) (lf 123159530176596) (lf 116561924391044) (lf 116561924391044)) (node (lf 128108608643271) (lf 76968632778764) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 15570763818) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900799099506311300) (lf 1008892084880637959) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 819749693805723692) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1103490771497566246) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 909811792090447894) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 837769595577647158) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 14630469684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967054535) (lf 6124985639985762959368) (lf 14967054535) (lf 14967054535)) (node (lf 3293449) (lf 936849887898239002) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 85765396955164) (lf 1286173) (lf 1286173)) (node (lf 7084410014100092207262) (lf 136351925076026) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913153249393756454942) (lf 127555697967112) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 7453340379872779288612) (lf 3244337) (lf 3244337))) (node (node (lf 55528357437477) (lf 1116978477548732444) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 136354877866086) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 936825693676060684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244383) (lf 7453340386469849055280) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 8191246178216592326704) (lf 286725)) (node (lf 55528894341157) (lf 94561490010152) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1103466580228128776) (lf 14564270279) (lf 14564270279)) (node (lf 16644907238) (lf 7969786150348663422988) (lf 16644907238) (lf 16644907238))) (node (node (lf 614411) (lf 1116978477548142603) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 7084369473998944649260) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1103500667102363686) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 792723697592205334) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1008906381418037302) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 126450683117620) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060287918278) (lf 7674512142180183867400) (lf 122060287918278) (lf 122060287918278)) (node (lf 3260685) (lf 7453376403172240179226) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635348) (lf 954848888546983964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 860289795624386718) (lf 9150503900445091135552) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321423) (lf 7674737322161552801800) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 1044946175230820388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3457393) (lf 936857586492899398) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 6711312424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 134702523580428) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693645) (lf 693635708220522516) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 119855827861544) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 127555160989744) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 972874282441244694) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 900825483422728199) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277862) (lf 8043735279319965663286) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1777877) (lf 7305604282303086018568) (lf 1777877) (lf 1777877)) (node (lf 3277079) (lf 118753161723936) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1035913683047710748) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 126456722931776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 666609713483513868) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 909828290939273254) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 7674755366246876266558) (lf 2483200005)) (node (lf 26940786647049) (lf 954868679756480552) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 909811794976522266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522370608) (lf 972858889278324756) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1187975) (lf 1008900883859898412) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 102261292744756) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229187940496) (lf 936859781422514250) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 84665214173210) (lf 2007229) (lf 2007229))) (node (node (lf 14564139157) (lf 1117009264881107028) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276699) (lf 8043645209526441345082) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 7305649318299359805448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 972888576092618784) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293663) (lf 102265050841116) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295834819) (lf 1117004865827799116) (lf 14295834819) (lf 14295834819)) (node (lf 15504007331) (lf 909804095509020684) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 1044946175365038118) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 774704907143184412) (lf 1044953874765119568) (lf 1122439)) (node (lf 24741897609229) (lf 14227767336) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 909817292937314340) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7969903248337021779988) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 9060515892) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 13422362676) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650886656082) (lf 6051162634893771505672) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3318163) (lf 1044926383350136858) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 136347495727115) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 9150539925943575281722) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 7010555456314998652936) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 116558702215196) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 8486511200076538052698) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805324288199) (lf 7453223273088327909388) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 999910174259494954) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 8191264192615101841456) (lf 286731)) (node (lf 94569074278532) (lf 1008900880973791272) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 1103490769484300296) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907208) (lf 972878683977744396) (lf 16644907208) (lf 16644907208))) (node (node (lf 1155085) (lf 10470121500) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025444) (lf 9150422824656682041388) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966972619) (lf 12349038634) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 127554354970646) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 12214919222) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 16643981364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 74769609441288) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211535) (lf 1044946174559731738) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1035913683047612444) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 9150539929242110165056) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 8191264170624869285896) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 1044953871812329508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3391859) (lf 972888582535184458) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 864791188308672552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 1103500665357533196) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941677) (lf 6051225691885624573972) (lf 1941677) (lf 1941677))) (node (node (lf 7526974222789667537028) (lf 136348502523944) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 11543543852) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 111063023444042) (lf 5436416017) (lf 5436416017)) (node (lf 9445854497302812229816) (lf 118759604551702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295408787) (lf 12886007872) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 738665108095631368) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 972874282441244704) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 7527091322972686172188) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 8265096218100487585864) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976714764496) (lf 7305577262904345001996) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 127555698212902) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 3506557) (lf 8191291221909447508030) (lf 1122437)) (node (lf 25841543503907) (lf 1035933474257109032) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124497688531386380) (lf 12349038624) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007735) (lf 909808493555695636) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1302667) (lf 1302667)) (node (lf 35737416572945) (lf 918839882200645684) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933395) (lf 1103512764146368586) (lf 5704933395) (lf 5704933395)) (node (lf 1153055660864929980) (lf 6125057707475405668378) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14497022100) (lf 1008926172627337306) (lf 14497022100) (lf 14497022100)) (node (lf 103366643826842) (lf 9150449853951027707962) (lf 103366643826842) (lf 103366643826842)) (node (lf 12765696389844702937114) (lf 1044925282630533128) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195173) (lf 972891874627551264) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293649) (lf 9150449837458353291292) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295834757) (lf 8265123246295321624660) (lf 14295834757) (lf 14295834757)) (node (lf 13134604257418382426148) (lf 693631311247785996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490125) (lf 1044953871946547238) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 837755301926486044) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 14630469672) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 127554355683364) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1044949472692011028) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 136348502523956) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 13690830900) (lf 12282388643) (lf 12282388643)) (node (lf 14564368595) (lf 7305541231908302716936) (lf 14564368595) (lf 14564368595)) (node (lf 3482023) (lf 936833390257455130) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 1138788) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 9150566947541339553850) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 7969786148149640167432) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 7969786163542802956324) (lf 3309867) (lf 3309867))) (node (node (lf 1017911383462019235) (lf 9150566931048665137180) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027736546106338197510) (lf 136354072559706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 828753600296828940) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 891813893100847152) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 1044949474571059248) (lf 548899)) (node (lf 94569074278532) (lf 11543085096) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335817) (lf 1103496267042521096) (lf 14564335817) (lf 14564335817)) (node (lf 15973843170) (lf 7453376395475658784780) (lf 15973843170) (lf 15973843170))) (node (node (lf 81000833945388945089052676) (lf 9328558120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 105564659515436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 16443572266) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 972868784883023894) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 900822189384204346) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 837769592960401462) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 972852292208476168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 792723697592205344) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 774704904525938716) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 9150566950839874437184) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1044949471886704648) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 7010555472807673069606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3424633) (lf 972891881070067792) (lf 1597603)) (node (lf 819750800901554310) (lf 864793387331960872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 134702523645972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1648378493358686254) (lf 828747003763834900) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 253969) (lf 94567328546860) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1008906378532012084) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 909831586588475454) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007725) (lf 127556100014102) (lf 1007725) (lf 1007725))) (node (node (lf 954848892909928580) (lf 954875280517398604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1008906378800791606) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 101164196823048) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 15570763808) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 9150404801462079504412) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 1153045214430691536) (lf 8191020978444014092300) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 100064886702087) (lf 8191291226307494019142) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1008916274136809512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 134704670638112) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007715) (lf 891813891221798932) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 102263909990452) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 105559827677236) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1103512764549021776) (lf 14295916739) (lf 14295916739)) (node (lf 141303889002688) (lf 7305649328194964455450) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1269787) (lf 14630469643) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 900822186766958650) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 7305658325498614562824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 828753601907441700) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516225552) (lf 9150485866255372320796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112163609395332) (lf 1008922871475208276) (lf 112163609395332) (lf 112163609395332)) (node (lf 61029808136231) (lf 7453178237092054122508) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 127555160375338) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205152083120300038) (lf 954848891969896476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532859376786292772) (lf 819240) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 101166210785318) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 101165404733462) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1105972) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 14227767348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406036) (lf 666607513118081032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7969786158045244817434) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539944263818) (lf 16643981323) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 123157785346106) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 909828288926007304) (lf 14832738461) (lf 14832738461)) (node (lf 3522861) (lf 936849888569327652) (lf 3522861) (lf 3522861))) (node (node (lf 55528894275619) (lf 9150593952646429409308) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 101164465340428) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 127555698294832) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 909831590682116158) (lf 1204357)) (node (lf 30239724216359) (lf 112155286732840) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 666609718516678668) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 1044946173620207628) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 109960223064104) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 8265096202707324796972) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 1103496269726875696) (lf 53331750412365) (lf 53331750412365)) (node (lf 1693419988264583256) (lf 15569600534) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 1116994971498381370) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642841255) (lf 105565330604086) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297288) (lf 693629112224530440) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326229) (lf 101166210138144) (lf 3326229) (lf 3326229))) (node (node (lf 990895282651873428) (lf 864776894657495068) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197695665) (lf 123158187999296) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 5682263784414951669772) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506491) (lf 1044931881713664038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1071975470918910040) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1008908577555300392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 12349038614) (lf 13758980291) (lf 13758980291)) (node (lf 7449976913) (lf 81366679289876) (lf 7449976913) (lf 7449976913))) (node (node (lf 647199) (lf 918828887084204043) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 900822184887795764) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265082710607389065360) (lf 134705745281094) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 972891874627551254) (lf 2105565) (lf 2105565))) (node (node (lf 1252030385236402182) (lf 112159514984524) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11585104751532957909018) (lf 126456051843126) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 127552475889672) (lf 15101272265) (lf 15101272265)) (node (lf 3490077) (lf 999903577189629984) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 8043618171436002656284) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 76967961608204) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 1044943976341749798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 85764591550471) (lf 8191291228506517274698) (lf 73735)) (node (lf 1417261) (lf 13690830888) (lf 1417261) (lf 1417261)) (node (lf 14832771277) (lf 792723702625468452) (lf 14832771277) (lf 14832771277)) (node (lf 811059) (lf 7453340371076686266388) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 116557561364532) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 918844280247222324) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 134706148212846) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 15033171979) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 112162668904506) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253867162) (lf 1044926382142177288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 7969741127546529169444) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 14227898452) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 855760899175350284) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 909831583300042794) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 1008892084880637963) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 864785690750517292) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 909818392046288934) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 972862187813158934) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 918834388602028086) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 123152013983796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577667271) (lf 6493920521460625080328) (lf 16577667271) (lf 16577667271)) (node (lf 3326217) (lf 972878684917268506) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 819740897712603164) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327662) (lf 900825485301841984) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12913153249393756454942) (lf 1071957875511640072) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260721) (lf 1044939578160955428) (lf 3260721) (lf 3260721))) (node (node (lf 29139809902597) (lf 10469802012) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964745) (lf 134701181263908) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076843046387410583718) (lf 972854491231895564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 1044939578966261808) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p34671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c38888310f8245128f1c03d0131478606682dea3bf45943b551db88e2017c1d691daa3bb017c8edc3fd07d1476602f83fd07d91c5e38b80c2a3af1dac41891d58e4a0c2a8e9c25f05b90c2e02f813a860b0c2c182907884cb099483c51d185920b3452951cf8e1a030a8e6c2190451472e19c836c905f21244178662a393017c121804100e1471e19c836a8efb45943be5121a2421bd28e2c463097d470e0768245053a1d72883c38905bd1d7602f914110021d741138013000e441a8a0c05f0dfa1ca48a051c180be04fa8dfc17d03a51e9e40e87a6a223030c88881d6a37b032406d82dea377097c16c51b9a2560b628dbc28105c146d608681b1010a0ce4184815d234646ce89c8730a233006406191190db946c6400876e8f8f1eac3e351af872e0b7a89bd137018546b638780c2a35705f40e851a9a2ce0742897c1e5225d469e02f80e5012a01cc8d2d1650e09468e086813884ab0ce412a51a18a620532422c0691089467e1588382a33b021412a47ad82721eb412c479990921e628cdd1390e8d466640e876c8e171f6c3d5870aa32f1dbc4008708a32b038c16f519381f60a0416c5191855e0b7a8c7c08901f60a048ac518d906e1ec28c5c28105b946261578236a30f1a848c2c6b9106a212442351838f121d8e4148762908b0abc422518184ae442e885876a8fe321243f8517f82721eb689c876a8f2f1e5c42987ad22fb0b441c650e5a1ca1e5a41bc839106d1c5638a80c28fbf21243ef517b8d060b9c17e50c78ece431c169515583c6455487d46f3871a1bcc3cb517985ce0bea8bbc48b01c145d624b858ea2e703e4374515f8d060b9c8af517184ae45be06191190ed145b64208766a2d71694285516990621d628b3c74722cb20c437c516382fe074287fc063048a43fa8b0c061027505060308140a2bf0bec866833ea2bb214c3cb515b8d060bec87686a0a1ff00fc038470390861c0a83cc6630d7241e4416480f8cc643fc407515980a602b28abc08500c6078c8a3915584ae454e3ab915190861da28a7c063228d45360d481810186025c89bc70d10821c02374c089009202b2373c7c701861ba438b46db8eaa1d7436d86e70dea1f1489b514b8e22030a89bd13700e9452641887c0a28f078c11451458bae450e1d683eea28301c40028138a27f013484e513d90861dea89dc08d090a0382370c6e1018544e641887248dc31c9441887108283030c38886e10e4a05023c0c6e70f0144de00483e8a26b014c107420390821c820ffc201150907ee0fd820303fe2a02887c061221d44ce030804101da44c603890f9818643e437a512f856a01a418c8236a25b2074399512b87120742894c2bd051d449e181837ea207440c3aa5125836204e2891c2b5064d448636d87210275447e4208754a23b210c39747bd90821ef288dc0c30e221b843e083e6a233210c38751178e86074a88ac38908de0744889c0c3222343e43a14177811605da887c10d221b030c388910b8dc21c9409d51098e4e20743ad5107827201c4882c7212207210437a51018e8a1c6e421871aa1ff214c41650fd8dce1d7210cc75d01861b9c38a42118422008410c50fb83c6089a3bcc2d301861de487cc8410e1943de06490f581960e1a844c069056a21160f28236904f191c377c6ef104d1e5602790888703211435c417b811605ea1bfc38101b60dfa378c6f10f2943368668796a1e71a1c29286aea1e307ac0f68678a19f0d6c2bb90cea1df05640c350ed906a1e1642487848ddb20dc37687b1071943ae15e838ca1d31a5434286d3065e1aba873d0ab00711bce37987aca1cb1bcc3d6838ea1c70e3c18890e18f5a1e3e429878ea1bf1f7c4248804a1bb1a1c26985270aea04cc27b50cd90a61e0a856c2fd0f0f1ae485687868dd70e3c3d786eb108e433286dc2e504420c3a3f0c8390fc11fbe3f788530e6d436635485b68fef1fdc405879ea1af1f7486ac8530fdd434e39d90d190721e1a867c0a10341201e1ad86ce898f166c41b8839100d12f625e80cd098d433631186b8a197007c01a83d4a193079c1a750938776424a863c8410ef143161aa834ea1870324066858ea1831a4c35847a390821e8a85fc3590d9d36261fd8d88a17b01ac34b83f680030024002800108e60fec1f3813b21771f0c85cc81d0e4d42de1fb85dd0bce19e285ac0d301b200e2859c621216319fc2e990af8d72204c856c839109542ae0f381e90cf1141e34b850700d612341fb50a98d261aaa853c49701c142962b7846ca14719b43398508a1431a4435847fb90821fea84fca9506aa2d3a84ec067084e01f284dc06701fe01f284cc067084201f284bc4b10f7a21043e95095856618f2849c08d091a111a286c50d0cde141a848c5a70b461b3a847c489098a03242c7508d8a12141c34b908aa10b02341da9084a117121c035840507660fda844c0670202106c03e508780ce121c20883f6a10b11542428446a1071ae41c6884710921eba840c57706ba1b3a83fc5770d9d41f62a5907b8d721fbc83cc853108941de33e86a10b9e41d641a88119092204213bc27720e71ae43b98829109941c633486310ade1b3a25ac4b509760382837c11902e91a8e33e85190d49136633e868d0d45135e26b84d9007141b631282cd0c9941ae35a82eb06c60cf234fc67d0d3d41a625484ad1785) (ReplayFast.packedGroup 6 0x1f6033807c8d5b1a1435646b18d0a1ac2357c6850d5d41be045906e82eb022c0ba4173811605ca0bcc08b02f11d9e026909a8eab040489f413b80ce11bc07082b91f9211dc240813a8e5b431c12b4265848a03cc0d481e301060a74031810b02fe00fc87f86f510821b6439687550ece00648ea815f228e43ec12b85bf09a20cec3478264a35346a403851e584be083a37cc76b10621be40ce51d7810a37c472682630216060c12c919902b94756041810b02fe05728e3c599080247c28d1c5c90071460623184c0a2ff1e243b9c8290ee5456637481d0833b03bc87f419b833a1b340cd513d8c620a3a89ac52f21513ff67fe818102fe36c27fecde1030639123b7c085067209743b788010e121cbc00280948ed30a7c079838b05a51cbe04281b3067249240ae46e9810a1d243a2881d10861db439791e4818744f43b440a18142030c7d98ffd1fbe1ba475951219cbe410e0a1901e8dd33c0408681b101061ba412f82610e2708447be46e983c60a7403191808187030c77a8f9b1fa63a9404181b30672043403182a903c60c248bf40c381861ba43898eed1d3637ec0748f25071606043d2c1b30e66466c0e84713853e02140f187131cfa371c0d9833901d2098c12e876f10021c2439a8e8303020254002815c8e27078c042829f036e0c243898dd704c6095c3d2876a8e4f032c31e47258ed61c8641887250e651c4e18481b703c60214031829f0672491a374c29f1f263b8c74a8df1010a06cc19c810d04c609643b788010e6a45540ae42cf88fe04ee7e084111f6d030e09d82cf1dda3a6c0d9808300c6012407c829f00ce1ccc3908727108220743a187131e4a03cc1c580c303ae129403e8fe9084e3f8a167c2cf1cfa1ba40798eca8dd30c240db81e3053e3b2c1c586e90f4b20c43d28efa8dd3021407c87470ed6074412b817d04be1ba23d2c0630e4a48ec3acc1431c750b3e0f1808500c60a7c0d9833904ba1dac3b4883110861c943ac87450f4a410c0798e83061243ec16791c6a08706cc3998ead1d060e2c0e8817f028638aa399c1b300c6483209dcee3027603cc790470f821a0f86030910a82773a54086806103663e4c19c80f9053e04ec0be913482773a5408681b3067202140ae872f10861d149098f2081430f843998fb31ffa3c047ef8d811d6604340d880ef03c6020c122829d00c6028409d8f388143448472f8051036203bc0f18083048a0a74031817d1e72412403b870f07f203f4050904707fa410c825c3b307ad412608681b10dea2104390830a8e1f03bc03b83f92092095c3b488430e1e1d1406181d308de164425084c5208d412607780770112097c0588463208e1c341fe84012096410c27e9048a2430434388c1b101de018c89090fe827704ec8ab82570baa1dac3b4883110861be4387807701860f8c926413b81de091414e80630112097c1308f7d00a602b407e90470e1a412c8ea88310e22030c239904309fa04ec824872108022104901470da44a165c38688410e860b340eb47a98106492a399c3e10f523e6c7c98d591dc63a54042833903660434399815d1e4205fc72691d700a2021414f825d04b2076c0ef825f041e3d6a89ad10b010a022412e825903be097c8ac8f5a8e670ce4042829f0e6620743b6825d04b2076c0ef825f226a3d6a3d4c2a90f520c2473e8ea51d36020c0d9833903c609743b488430f4a3a0c1c5836c8f5b042c71547a98552468c6948ef51cfa03bc122924087c30f843d687a91f363e4c6ac8ee31be20a7c042833901de00f413182590ede2004384809522ab060479047a986121ea473e47ad87c245541f080830366468c7cd8f931ab23a546f8829f0672017c08682630f59468e0d9808300c60aa48d18fd31d4a0ce40f19247821a45fe8bf825ca3470aa403181b30106491c19c81e304ba1dac41887250eb243ec12291a31a29491e15481b31d36358c122924687c33ecc7fe8f011fbe36047598e1300c60a7404181e3048a03bc0d8810d007a098c12b91570ed61da42ea883110861b7c37c870f003201d406183e1249b128c821908b208d45567718d291dea375c776806305520914040826322a9492e0b19249a3320972923c0ef0eb949162c7924389b6158a8ccd1990e651ea6041806305520c247528d151d36371c12280ef0672078c01e825d0ed620c437c8070874f20043d443a1874e1b041d05241836e1d7291fc8410e5948f604080e904da011404a523b821204e291cc295246f03ec16f5235806a0f6a919c32d05bd48c61c4836ea45f1044285522d806e0f6a915c1e5042948a61f9850a8fff030c389881d0ffe15f28b7d16f04b9489e033804d00f94836086920ca44b03dc23a80c2a4471c4c06152218a5a16da8dac0632369487e20a807ca43b040c24380e0a437040c90cc48901c1485e89b8098a42b0acc16f521387160742908c52d0a15483e0428140a41b0c2409c47c181861c4441887c123b1482e3de86f4a413017c04386e723b520ae41587b90f6e0e42903d11d0f7d48162ea908aa4071bd403b5201a336075a8ffc3ad086d47f615190faa3f71efc3e5c8430f9547e602f807300120f9a8fbc5290b6d47d607d91f380d20abc07051f180ee459c0eb51e98366020c8f451ef819a47b606f82dca3d70c243ae51e9821a479e1848140a3cb0974009815ca28b)) (q (ReplayFast.packedGroup 6 0x49fe93f8715250306c4741527f88de18d407082b91e9948760f1829b04c2011c923921d04ad49f6310880a8033078c14d8261105a006412b527b809203e404283890e5a097c8b980b10aee0d6c0cf5279876610241ec5277a172458293ac62d0d9d49ce19b91268033078c14d876b22d2089c34787510e3a46c40318085003147167ba880fa18e40ca09dc2b901c1006602380190416083409685bf05f218842e684cd101d002e0508f210276002c6ac80f3238a37c41318181007a025474a870524cf043493a51c5801635647e382471eb603cc14d91c5244b097c10851fd873247f28e2cfa71eb649cc9128e4d1d2a47140a38fc2a38b06a4933874303a616442cc85951f823f1407e848908324712912cf5b24e63e9c042810b24ee3f0c3548e9524ca3e9c01f810b03521c643a1812d025607440e98389066a0c0c91287230282447489f815f21f6132c2bd878321aa152a93bc10b00a606a493b916d04ae076c10a5277807e1bd438c874300e604b428981d2a4e73e9c0be817f1c9a3a5408681471f86499c37a9273000e095c3b59275a2720c2a939d27300e610047e0527380a603f423180ae8017002c7d35249812a001c12b400ba492050c0055271821a06a438287010e0e44e491f8749027205740e8830324df0cdc8ebc38906f9002e14d80f31be2098c0c0924d0352021472691d70216010c04a87050e021c1c38e923f22da1d24096812b02be095c0e984cb21f6002c3c187b924a743542bd854a82773c8407980a1027635649298df104c6060401e809524d749ac3825253a4a63e9a936c4a503ad49ae8b28070a4d306a40bf803f2311494e07992531c9a014474a81471f86499c37a807707f210041ff8fc11f6e118c8255267821a4996101830aa4c703f4930c4630161497e1fc840107fa3f0c7db925d89e6496e1d983d8a4b346c412b525787320dfa92ac1df0082095c8ef8070a4a703cc0d4817f007e01c48c486f50712080c91f9225227e492e19b837e82773c8407981a905360214050924b1be2098c0c08fa702863a54726819b00c2010c432809502761c04383810100f61ee43a48fc1130a494625081d2a49f18bc149524d808a077c8cbc095232e095a925cf212493022407c813b81e606a414d80851d2a018408692491eb6489c09d910ca4930a6c13081df059f0f8412b413b827607047e28475059d491e042826103be1cb2920c183012a1c1491dd13922c1489618191251d29487e8ef8074a43b1dac3a8820d0c42485e35c87b7071d48361dc9209876e19e2901c071220a44928ffc053051611ac05851fd8d4e0cd28f8c2b9070947a603891e38dea47761019160a3ab060c8d451cf8996139a8e6c17d0159471e34d832aa38744e409c51a982161cba8d3d14706531d6c85c912486430c8433883288e1b03dc386510b8372442a8afc1b5221d455e02f91c68e5b0a6c396476f854a1dba8a6c081242d450e03191cca26b039c8a650b780d642da899c47924111b6e03286daa18306ac89945078a0e1422397c2a50e5d09560428254a153021c8ff4d89855247a2429c47b2285214604091a6909f1a14854484d8d0a4302425c1ab24752126035921e908701ac90e430b83560c2a420c1ab238520e623991dc906302048f1482d8546455a414c6b522bd208602b820e903f10046c4407580be01d2038c05f00e101ce02f807280ef017c03b454f8d66153a2a5c6b30a95174633f85d082bb020c0ae422780c6089a04cc0810131096e042825a84af021412b415f8106057a0b1c08302c50fae03283ea87d301941f4409581020252219c08708650f9e03283e687df01941f743ed80ca0fb20b0c08302c108ae031822a845f018c117422980c608a2116c063045904f6030813c827f018409f413980c204e2218c087086110d60438434812f020404b409b8102026a17fc68305fd0bf634182fc86031a0c18044ed8d0213b2275c68109d513a634084e885f71a0c17d425d810a097221bc087086d1a8633e86a0867b1ad419e45518d6615422a6c6b30a990d0635a8340867f1ad419f46a58cfa1a92273c68109cd096604282588ba719fc2e945cd8cfe17322e7c67f0b9d207634291348f2720e43c948139072204a405c84910591ce642487388dbf20c436f47e990621fa23a8c8310ea11c76418871c8f7321048e746d990821b623dbc7b90f6d1e863dc87a08f1b1ee43c647778f721dda3b2c7b90ec91d063dc87409013202c40447e390161f8a3e7c80b0f9d1cfe405873e876320a41d8481b9052206a3e6c8290f99205641488148cc7214c33147ab8f562082401c7ab10051fb63d587ec8fb71eac3ed48019002207a3a9c8010ea51fae40e87ea8e9320743a446dd90861b723a7c8430e9d1ae642886b8908f213c35c482d908e1ae23ddc84d0d711b9642586b88cc720b433143b18f760ec200cc6e500311b8e37180188dbf1b7c00c46dd8dba006236cc6d900314626076805f235145e619c81b3054a0daa8a3c06323f944960868061224944fe0d491d4a1ff01a48c450fb8d0645e2879c69321e5428634290a0a18f016c84c4447811a111a05ac089016902c604480b0846f01a411b423f80d208fa11dc069047508e60348238847b01a411e46ab8d0a1aaa27bc68709ed0fde03583f6815f022405740ad811202b2059c0890165) (ReplayFast.packedGroup 6 0x4ec12082451a9234a469d81a91a2a043468a829b07c30f84893d22504ad330e2f1863c827704ec071900f03c6018c73486eb198634a47858e7d0356319489392251db1418e37a86fb0f724a4c3a4838924d93e0e7c180769f0b455c200838900ee4a4c37a4f83a4ca1bd26c7c03707ad36363dc87170dea1f1c831413ba01e078c031829b010a39a404480a11f0609041228d491a52362c0298c53035203dc09d8d8f0f721c546c687432362051c12b8d05058e458a7c1d00f03c6018c73480a106c21bac0798cc31a523c2c0ce8e3b00a2051c73e8f0d035610042cc912700ee097c37d80ad0e9246fa661c6eb201e1d446618147198e097c1088c6501e63a2c7c192971f09331e0d480f303c6018c14d8257224e1dac9338eba998706a407981e300c61be46619225224d330e6618cc704ca3992375c6eb1d9506760f1829b007e067463286f50dee3b6488f916d0e36014c113914f04ae0974347825f10520bac056833f02fa1e6c095879302120c42893c29b010a095c3b5915122ca46b42518076a0c701d4724c00907cd3336316927e8df3319437c817f1c9133266668cc904ca39aa830c41b00f9417e2ca81d32027466c8b04e698f2a39a2807c00b1dc539a607c8067011202847348f9b1dea3f4c80580630546020c807814302923cb4728900d035203d482f500f88ea404c0e0900ea02711bc23b80e10572404a734c0f900ce02240508e691f263bb47f18063053a020c07b8f07028605247928e4f1fca06a482fc17f0b323e1e3dc91169e0f11d478381c11fcd3c1e237847701c20ae47f54e69809203e47348ee31e16018c0f1807d1d9639f40d58f0704be09841088ed89e0f03dc14d808504ae45448d68f0f08e610547834e698536021402480f900da019c04480a10016314c3a8806303c603cc120807d02860524722825704be08442108f869c8b06a43b5876d22a244e489687491cd246b2407c04918a603cc00581e3014249ec40792611c893af62d284c49c8b078c14d82570ed61db48b4912d1cb2089c939913e901f203c03181e3250e03cc0d4829b010a095c8a891ad1cb205fc079829b04ae1db43a4902d094b12940e9475198a606a400580a10ea2014475e80cb019203e468a810d1c8a34546c9825f04c235241c3838506a643241074f4982fa04da75ec0a10016314c3a8805101e606a40f180630536050c0a38d8d1b1e3af46c54f19a122491275ece451a2a0434609805103c60a6c6c9825f015a02c40be81970332119c92b4d9383c60a6c1674d8f8112021409d85990e2a1ee48d8874304ae074c12f91cc9b0b0ae431e413b88de11d423984771b1e36146c981c100d604ea3a8c1a903c60a6c3a880f91a0a05fc08592911e311d4607981a903c60a6c3a88c11182a3414722817f0216466400c83371a92014c62a825704be02b40588577033e0d6c722829b03c6341408581a902fe492c8cc4e6d83a61d1c38e91690dbe453c2df8e6098ab06a43b6874918aa07423a8c08901e6078c14d927b02921d4412b825d04be098419b82111d16449c8d3475180ce03cc0d48063053602143b5876d22a244e43a8912d0e9246b47348f4902fe042c89f86b51cda458474587551d793d269418e2a9cd306a4734817f0216074c0af857b1e92070482f859920c13d2623780e105723d2423b859920c53d268b08eba9cdb078c130804700321a0c1054e6988de399423a84771cd239b40e0813a9e33032406583871c8b0c0c8d38d149bc30c0c8eb4c5587120dfa629c00b03c60a6c375824518a6378469d8f3304c603a412b91b10e12050c1484c53848a090469d8f191e9603e4863472d8052083a375c00b03c60a6c04280a106c23d240778e4518a631546f0826304ae1cb48d887090dd620c294cc33707054a4e0f1911f22da089c12e83031e8f0cdc1be4c6783c60a6c41682570baa1dac8b28c669c8b3d240058e451e66319478c805301de0a6c74181b1021a051c7a3929304be4a6407e92971e894a6674180b1252e118c7a25297821a06c42009295a3c601da949c1e3059d495e367925725230cdc8ccc15d23320972722cf4918ca3c640298c5518a6002c0f18063053602140508e450216067401f86f50dee447c8b686d90e36089c8a7825704ba16fc181868f04be0cec730833702fa43dc056528fa156085a946c49525170ecc1fb4e6182564a2c0964c6781de067403b8e6708020ffc732908b1cc13196077829b04c2495237cc1e300c60a6c04286f904c239246328c670216067401f86f50dee447c8b686d90e36089c8a7825d0b7e04ac096868f06764a2e87d84cd0cc61e0a37cc0ef03c60a6c92a82570df23922943c2611ee93d267a480f7016e002c69d8f45250e3c643aa8f4aa50f078c14d826104ae1dac7999139028639149438e82a4c3097c930528988ce02c2943c10b22c14876317828e9e93002c0f1829b1e92378469d826304ae46c4384921d052337847fe82911c894a160d89283821a4582148c04301290a3614886cb05193d267a48d3b243b050c7994f498016028469d804901f2391462a8c5306c2487478c8f4922e602c42bb819f0d9649fe10781e90c353d261b08c5318aa391490e8f1903c603e4033808900c60a6c042825f105a095c8a891b124fe018c04281a7038246b47a4847508fe3d147a08411244d))) (q (q (ReplayFast.packedGroup 6 0x331e0e08264995f18f4633c5c30c3531960e88de12249314e2cc84b0985306a48ac480f872e03fc15882d904be022402491930286052403e8f5b03be203c07a841b1f81203e74a80611c9a05fc0858fc3056206a407f80670106417c7e281c1243609947e482a71c8a095a3acc339054a06a402481431c9a042c0bf919903b6077c7ad8281041d002e3178294800300040058ff08e1b074c04b86eb8e061d12005c00100163f62252d20d07b1119e01e818123110c3624b8d8484cb0ae4853413b8e3a1c12050c5c30bfd002e0008efb0016078c14e80a104c6095c8d887090eda1d24074808500c6000462981a90302074c38a8019013616442378449093e35dc8168101083612fa050c0011df600047058c5300160004050813b1aee3ab41328051048a06a4079829d061a032c06480fd205a40cc7c2902f08ce01dc1fe902509e649e2233c0f3010a0a740319062861b0914132805103520c348178c67048a06a40798085053a018c8168cc720921c3403b903107fa13f4812430d848a04341328051035203cc6c9825f0162412403b840108c640b2132ccab195e099472c413b80023ab425280010016314c09d825f22e606640cb804901f202c414e830d0352043405080f3010a018c0a2902f20be40c488681c1195a03e4033808908de038415c903508ee40b42338f18894b03e40058001101e09048e2430d98a6002c000817d22e6097c756813b83520a740f1870f04ad0006050813b00023e6c77a8fd31c0a0a8c0f18f2d0302039c1838f6b061a35ac1f0d22500310cf607386fb0e92420c0e8430d828638147cd82a31dea3cb40c080e7060e39440218f9b054606a40f1810b23320cec1b0900104064584752430784ce493200cc03d01ca465a000c13b0142002c14e83e101e600047768dd703c6098c12b876b22ca3c1c14e8eed1bae078c3ac80f3030a010c8054001800200646fd803d0302324464a8245035203cc8c480710dea1bdc91f8703012a09c435c87a11d360434420906b02b9006614e81e3003200f41834019848a31946f38e1f0422097c663882d08321754304400180023a6c0008dfb1ac6006402181431c9d006608680011bf606046b181a901e6018c1b0801904823d8c7f487551fc6050c0a48e4f1fca16640e987470e8a1c7489c911d0256212c0ae82e521f6433419e4019821a00046fd81811ac606a404180f3053a018c0a1814903363f94432905f1fce070400c8f63033a489c4c280cb020249c47f180970b3212747c3419d8352020c03d841b1fc616640ce8f86803307c4136828d12f500060f181a9010603cc14e806300320904186803b000234546e382630302010c12b876d22a246c43a491ad0e12074c04d849f0286399473582cf82024272000c29d03c609041868005035203cc252800104c60b3a000ce1f1bce050c3aa8e19000a00ec0d48ffd0842052470d800120be385c70e83b324f20f5c28084a38ae613da186c0f3060e33c470f8de71b8e1d5470c81a9021a052470d85992026050c7fe81d28033078c14e80630032128c68a879502860c340218dc6894700640f1829d060e371a00cc1e3053a006425287950945129608681a901e633c4131818104ae466419b86ea8947050c0f181a9010603cc14e80631ffa066c18680431c32052470d85990002074c70b874308161ee42518984861b3ff40d4808301e636c4732826304ae1db48a88749094a46b200cc1e3053a0c1c67881430f2a0062183c0f30302402a00cd1a7061a0c1c08681e30352020c079829d00c63ff48cc86b5201630a470c8db10032052470d85991cd9402e131919687c30f847654f079a520914734c03d00e10f866298f2480173b8c0058f92827739a409d8f9b1dea3f4c6b58f2d07c2402c78382431ed6404402984630832403e1eb8037042940368ee90018e321d0c09581d11fc30bec3c287af07193c1e07681a901063c1c752810d23d13c1e07e82a303c6018c01d84630162097c12b882d0ed645442ea9165235a422c03b83e320010f8607681a907c23a92649c59903a50f8615181e3021a324c12183e11ed5332612f82ce992704348f4803f1ca2477437a80770802051c8064c55a2c244241174711a1721b8a37cc487097d0a26354860e827739a4050813b1f26324c7768d6300c60a7412280ef0df2393c0288e9b03620434792884106061c447f184650ea23d8c7f491fd051208423a8d1e323911c4674d8eed0362014404180890e2206742398475019603247f08fe7070a0e248ab84fd1fc91c463dc86f500ee0fe41fe84011fc249747f246f99dda042c3888e9a833b3c1c239806b1fc104ee73480a10536403c0f1813b01fa067412082451a9234a46c8805318a603cc37c84650592095c6948d1500a6304c3b59139224a0c0c8fe8289015a20840be819721921baa144c28b05121b3a232c0fd0332119405746f99a52341468a829b02fe06a40859199066e03cc3758257058e404c0e846eb8ed6315489c83032249067609d80fd201e39a405083610dd61be4694819d1c76014473e81ab18cd1be609d86eb201e1d4437c8051035203f4633d26101e603f40f180630536021412b876b22a245948d6807708de0fe48c046f981fa1be40298cc918ce097c058846724fd319e633882d08461aa489fc5d50c1904ee80781e31cd2) (ReplayFast.packedGroup 6 0xf41fc83e30baa4a2c70b446b8c5a186a209d0e107190cee15181e3010a018c085803f02fe01c48cc86f50dee1bec19d923f223e1b6438d874902be451c8a785bf03a61344347857b1cc10a4615181e305223acc19c8e6d04ba05f43b59165239201c4745803d08250a4664182a303c60af43ae8309196632dc79c82911c2600f40c08071003209ac19e42918546320c3ae8309021a1d447be91b707120a8c0f182911d660ce4736825d02fa1dac8b28e832392119c7458413a31e371a148c38905461d74184901f073e0e7479c92691cbe119c709829104be0a0492a8f7c852332d402880ad0162066423586ce821f0944000810f052234a407f82b105be0e5c77d42918522032407f80fb19e234ec0c08d1503520ac415181e3021a466419b8383072e35da148c291101e35da0b0c16105b10a4637482a303c6018c1f28291093e0c1c38781c11d5a04347ba87671e66104c817905f2061104e1518085082640c4812847f22bd305610191168e1f018c0f182a307ca0a4424f830700ce1c3c756801d005e0ac415181e3021a466419b8f751e66083c12f82570ed61db489c874918c91c3e1f282b10546078c042806301c211bc3dc91ad0e86454412e8257066e097c38782d922563a0a24fc1811e650a4604782b1010a0e5c0a182d91ffa097c12b876d22a246c43a491ad0e120a4404a809b03a6010c24f87951cc91ba615181e300c60f9460a8dc71c160434158839705b2097c12b876b2272449418181431ffa466437483371dea387260ac3e5101e3054756808900ce0ac415181e300c604348cc83370e1e070481886e923a6095a387c2a3010a018c070846f229644e489283030e1e3cca60ac80f07ca0a8c0f18c2904be095c3b5913925063ab2387c0e1222a0df2374c10d22150f960d4928087630e0c1c283571c09058612f8256821f094415181e3010a018c000810f01fe03ec0818d291b0234ec6788c831b160ce40c086e92332097472881d3000a454438091ad093e025a087c2510002043c7808d291cfa1c3c6eb8ecb035a312462382a303c60214031830902c238ec021818510960424391872921721b8c381871b22a243f49119249025a08bc13584cd0b7e0f941d887ba98231dac89c813e8e1f39f4765870f1db21dbe14082108e1f0c243b7817d0e1e0a8c0f180631096011c08487230e521c6c8a890fd0256095c0fc91468edf0a8c0f1917304be095c3b591391cfa018c184884b0e1f38ec0b0c1431df5043e12882a303c6021403180010e1e320c63f8df1182230546c08d3b06721cbc3b786e904ba043c13581d30eda454489691ad0702494c0b04df1857a37c415183071906078c759810d23320cec8218eb3021a3ce46418e5f008640326f8c1e323aa46d46f84c7f8546078c0c087a79e720ce412e876b22721ccc741475985660b72387c2510eb231fc12887a704a2000472690431c9a3acc15181e3203e320c024870f04ae097c8b980b10aee067c1ce82e09c9b078c39791b5021637c671581431d5931fe6c091b51a291e9e70991b51b8d1d6600082510546078c3ac8d590546078c63f82df03c60a8c0be917304be095c3b687a719060e246f88f3902fe44826f8c2a323951d6612882a303c600043ac8d599b020ce412e876b22721ccc68a47598f2a1d6263fcc7f1c251d6615982a303c6018c6ac87591c313566159817d22e60a1c30c4c83836606a479c4c7f867209743928dc6985305f48b980ad1a7601440bf8d048eb302147098e21067206cc23b916e84a3000463f8ee319063e4c3ac8d591cd637c401e80e518520ac48aa8f2103523e1472682a71f920b7c06681031f823a5403988510dea1bec1358251247e1d240ae816103a6043c2cb907c9d2b0fe41fe8fc71f6e0ecc2f183f69c9b00047718f930eb235647358df118523c847c281a922aa0ac4072803d00be020c1838f5b1d2a03240818fc11c9a01cc37a86f70df61ee43818749012e127c0e94e4d81ca00f41fc8f6b07fa39347db810b00b60ecc78383d70e02112404b4e9580023a546144f85872e3e9a796c10309813c1e91f929902b930a63ac8d591cd637c4072803d1f263b8c0008fb3054a0ce40d98f07060e39443748f5b0e021bd404a809700e6097c22483f91e5a39347b58fc102063c8461481d30712164416c80df097d3dae02b925e9e5b47540ed8f1980b6083a783cee31cd645546f84e6b800203ec7358e95856246bc7d34e6b9d2a3e4c7718fb31cd63b8c7c98f211f660a9474a87591ab203b419c8c29071206a437481d31ca21bd400080fb010601cc78391b71eb53c1e1fc859100be077c12e9151235a11bc25084c51f813a5600080fb1f4e203c00080fb02fa3b8c790817f1c9a0144056825f0eb235648c78f5b1f26077c7d982a504aa1dac89c8f07021a3a52783c30b1d293bd60e0837c8af7017c3dc92550af609a483e4ea58ae61b3a736ce510dea01c4735c005000e1cba728c339054a48fc8b68de1002609726f0c339036605723accee300021d646f08fa69c8b0ac41418cae9c3f0e14702c2ed069d37866f880ff1f2637847d9880f872e203a6f0cde1028639326f0c18302160a9419c81b323aa05740ed81df0e6a3d6c8d8804d23ca0962407c2b105bd1d660008ee31f263c847d38759101e3eca1bbc37701c1364e15881c12435)) (q (ReplayFast.packedGroup 6 0x20463fc1cd0311319626585508e7b1f3439e4c4980c61f148a490fd2296003c1144c47810e11f43dc4c298aee433c1ad80e101120682608c5690ac51eb602a80ae8f4f015c10a47a58e061efa3b7c3e90ebb482c03a475180c2214c85d81388e67010c03080e70e42212c397c2030e011c860c2809486d70a7c1c5836a8e27170c30a470d853e0e2c38a83a706d51bae2b881a48dd3482c03946d9809202ba2f9c58b09b615722dac55720dd16be06685c31b0915ee2da86bf0b5d152e04a86eb03a5128607f849d809e4262233c1b7061204e2232c4db0aca160c2ae43bd8546078c8cb433d81be130216cc04100e909462e591a2821f17b42f9867880330efc1de867880030064000810f1ac603b4792410f800200640718f2501ce03d46fd8fe300924182000c019021e03b47658019021e03c4076800105b2006408780ed04a2078c05c87a685b33d14799829185620e5c1f2421f890e0fda087c019021e34a476580f50f2a3c2a0b0c489084a1312087c01904a20004087821f02c2119c0a1833c82c3087c1488d771a2a0434158839703c602dc0b0429181c602e40a180b71e6603d4816814300a2119414382910562078c756810d05b10a461ca839b195a1b3a143c2872511087e148821e88cf33c40738d3a843f087c19ece0b01ce3cca148c2911a0a35dc05b810b03c60ac41cb8d1502c348ec05c80e30ed6058216cccc905b10a460718049043e3ccc03e80f5029e1094816421f872e0ac48ca410f843e043c128801901720cf40a1901f236a3ab210fc2510032043c10f80b918fe05f4148421f8172050c19e410f84a2078c00c80b9021e087c2338f3901ea1e54823446783c646d43d6872e843f36048d48d04821f078c087833904ba1dac89c8733043d0a460f18291067b078c6ac42919c1645cc12f82570ed6407c3908eac843f3a0c0bf8e2a821f397c0bf8f38803309440008019021e0a4410f8fd88677132c2a5421f85623bb41cb833b04863d8c8c983e51bf63f8c01e821f1c9e015c2bd8211042a097c01b885107f210041ec84f31fc9087e74d833b04863d8c1cb82b1232637ec1f28fe31dda060c233808300c606c4892821f1e4a4894250433b86c23bb46488c95057a3a6c0d8833b1bf600f403886f70e0615ec04a80970c560cf4792433b9d3604340d883970562464c3a88f62852300647768fdf03660944154810f0106018c000833b04863d8c3b78dfb0af60a4401e872321721c0c37d9223012e01cc237844907f212747968fe28af7060479244a1807a214404a84a1226d119e01e87230e06489404a433b9dda3f7c0d982a923d63a6a0cec1dd2392440c113410f80323bb412880011ac6043c7ec82b101fe0e5c0a1819d05b23a6c7278dfb04be06c40868043248106760a18e4f01fe3c940bf8e9b021a06c403380630112012403e81491fca067482f82ab1fce331c7f542918e663a6a087c0191fbe00046b182511fb203fc08782df01fe0acc30c862f05c1043e77681431c9e043c6fd818307123c943d28e9a821f050c72781b301fe012403e8e9b02923c943998fe502fe080c20d874319263f8a00cc2510002078c151810f05220ac400c833b1bae00f47878efb072e0f942bd80730dea45b437443e582060b7a19dc01905620cec1218ed91df60e5c8c9433b80323bec07d82b1072e464c76c82b1054646ec92a401987ca0a8c0f1808500c60cec23382430db2382c7ba9033007a1c3406681031e6640b40c0801904be016c10980370e26452c89a9165089201cc1fc83d68e2711dc2399035204a178c387c40907ed1c361588f330302474c00c46d98db20e5c15880850e2a46c4374c70d04ad1b664078103019a0e5c15886d90dd2060400c870d84be0b6a250c4a1093a1c32374c103019a0ac47a58f4508ee11cc7a68cc31e811b661588de71c320b6c23b8e451c41119e19d8466893f11d43dc446783c60a8c24f82570db209741b086b5057a382c799846704d632ac84146d983c60a8c24f825704be097419b82b1072e0b64064929306fa1bd41818071234e00f46e3433b85621b6437d87490676090c91b8389072e3dd479991ab231d0cee15186d90dea078c8b6825704be097435a86fb0e921ba4799870f1cb232ac19d470f856203ec02880ad02fa46e2374c6d90dea0a8c0f1916d04ae097c07d82b1072e0b6236cc0fb0562472491b839723163dd2183c2b1246d0a461488f01060e06dc73e4307821e0a4412883071e0115ee78583f908020a247864307860e090c76c82a303c639f41848c11224d0f861ce86ce860f0a8c8f58e7c8523043c1288001052203ec08183e11c263ce40c081e30546006412f83070e2513468d2809687c3320c15181e3010a018c19c825d0ed61db48a89165227244b43a491ad0e660f846f0800500e63a0c9288eba87c3371c0c08e828523320c08782510522090c15181e3000213442bd8f7d1c263ce40c083e08af70004128810f0522090c26882a303c60214031833904ba1dac3b691512362459489c8749235a1c24399846f1b8e3a0c01e818103a601cc04b859109420fe422484bf1d751346268876f1ef9134615181e3067209743b5876d22721d243998e8b231e0a040be8e8303a20e241704291821e09441488000893f0a8c04280630ed645448b29169235a01c403b914f08de) (q (ReplayFast.packedGroup 6 0x411c88585151c86083c45b8159024e38c471a82411c5d442e45b812720630bf43c6883f0d3d38fe45c868d06b6407c85388c71186145434f88350fbe022404581a1033615ac08e912711893736068802f046e38e445c80d3019e0094045839f072e0e7471f8dcd10ce30a446088cb8c4e232a6e6c61f011a0224045817d1c6640c482386cf224215cc46288c102b2373422680009c7f38e4068839d072e00bc11b88b905d61ad471f88671c66047433e86e521a20bf445b4e3f8112022c80f90a70336231c461811d127d38e6488868d0d6a19f471c861f230d38e61ac8089003a00bc10a82949c6738cc71c83391c7d39ce0448fdf051936fe2e788d7902a1e22437c86b1176235c199897911fa39cc43783590d1a0344044802f011608dc44c86a110761d8c88581f10c5e0a4c15e8397049238e471f83091c4e05fc0c18dbea2170d64044800a91af0ccc4bc88fd023a40bc41a878511ae432617282fc9ce743240f88e73023a235c17282ff0f1a20fc8174e738112022c0cd486b866625e44358e7311f9429e044808b0aea068e09981a2a03f0d6c80f502f8d1a1a827fec69724513ba6314891a9ce7226434688d703f2384e172915a9bab15b4709486b81a2097c06282dd10d537366de8dcd0612375271fc089011639cc71c486b90d61b3435f80d1019e38fa768d155067d380613382611c01237e3c390fa90d70ccc4bc88df10d640bc768868d222e21b2768c08d01a603447688ee90c5a32bc30c4ee990ea056449c4ed18c5644aa6e8c8350f0a43ea435c25f003a00bc6e88ffd10d6083c8854dd181a2097c06280890116373c8538ed104da0b74774486b8112022c13382611ba12196432886b0d1a07e47f190faa2b31a347f551558f3620dc3504e3f870e0e92719ce3322aa06040c18e3ea2ab38cc0448da702fe3772895c6b51fd719f48c34d598a4216da49fc67d0a2a211c37287e31ab124ee314893e91bf0d6c06980d1019e0094044808b203e066c0d08c29023a04cc2b588dd22f61e2c3c687e311be24ec49b91271271237e35a867d2255237635a867d11ca237446f88e10c563faa89ac6b30d7144ae31586b8a24f132c2745121811a022c2b390cea22f05644824e2988ca2412713ce271b3a0604714511589d20bf4886c78d0fc9442e044808b1b963b441318ed2a19f13542b150c986b6022404582950d920682853c01d005e083a73acecf061239d284ec3091a12090c73a4e739c620c247138e73030a36f284cc5790a993b1616f828c8bb7176c33c4e318112022c7628e31030a373283ec7bb0dde1912413c8270f7541d619990009d8f1eec40a85cc9c6702240458dcf1d8e061471950638526034406282de9fbf007401782148c931eec37786489d931ad44054e43811a231423288c69c7302240458ddf9c723f7c72181831bbd38e671c8ec8a0c3188c4234fe38f1a3f8a82fc8350fbe139a824c7670751411e016801d026d410e3d0833e921718a44855035898a11b2819c2e7215940c6016801d0d0e04da817c08d0116490a812c03d00e64694418493b9276145449b501f8112022c808c57103414036265917b20171e2c3f184eaa0031a4c3574ffd84be034406282dc9fe31bbc3dd4feb8a2a132c6b1cd630dc93fa671084e69fcf204440586570b9d3f9634985330da61aba7f1c83f0d4138e671c81851ba93f7e0bf81811b593f660c18de29fa7441409c4fc9855e3f127e3c055016109ce3418785101609cc1804fc583ca08e27e1ce4506ba02ba21bc479075a0fbc8fd8436876f0edc26983da8e1f0ecc3874fc188fa0eb42eb83ee9f6f175c1f64fb3810e11ec3dc4f93855206ec8a54f8581d203cc6724f7d81de03c47b64f758b2616027b5c487098139ae3108e6a9ec7132c2a64f5b8ba641d435043bf89ba140c1df86789e9b022c1a74f4b859a420a7a2c6471e831bbc41d46e98dd20f9a79cc61d0c5a111a799c06b0a191d7623983fd0eba0fb2792c03d0896025a6f6c29b053a37b20aec1b1021a0572790c809108d3c3e31686169e1742146d84f078b22146a780c34706fd3bee084810d1b3d3bd615883849ddb01848864ee380b6085276cc1b124761cc40ae4ecb83be099c8ce4ebb8b8a1a6433c4eb385ae0d6431880a30525030e14d82d301864672756c29b03be098412b4e9b81be033411c802100f90f7624683dc8dc306ac370813e8e7b024c229873d03150b8607d80b085b70b8406582da9d2b43443d84e8b86e60bb41a44e838aee02ac0d24e6d9cda0ea273ec497212939b66c985b69cd716ec2e74e658ae216c2730c6d30d9d397e08881729cb3149470e4e518a6a3872727c0fd09850f761dd83f687a70f4c01183dc9c9b1eec377864c9c8b03f40584e3b80aa11741da83d49c570b943c682fa9c431f8c4234e1d8ace135427b4e198cbe173270bc7df1022173432e84e69c27134c29084f69c17134c27b4df1888211926f3c5cb0071375e3cd90d122f5371e34d83249b1715a4220855c9b031cfc4234d778d36149c2844d638fc213a26acc83709d2194c34f444f8956188c2274d3b8caa1a7a694c4d50ab934560b68cc989b6157a661c3550d9d32de8c6838e996b14842d84279859a09e2659c127031532b635c864f0d3d32ae1c082e722ba0d023fac7cd0fe9325617383409923461434f4c838106) (ReplayFast.packedGroup 6 0x31c03584c520a946062568e6f87f203640639181098a39ba8c2c5731c1546061fc8ea10c1d131e26386a4a2e700ac00d868707b140ae81e83ff205545be033815322c70fe4015801b0a4e0f628afc3f91c5d456e0cb80ac8277061409d515580ce149c0a646e78dce0fba89fd13f07dd44ae1ab838288630eb421851178362443a885c0d701aa0e4c1c250e3906a42fe3c282faa14f080487d509d840e18a42e9413b812e04ec096476f802e001c3b74e7586ae39d2436c62910d9421e37a87bd07cd1e963d28096a0ff00ac00d83d8a0f3139c3108e209fc30b947f050478f0a1ebc821c2d107214066035806900ce355c7accf59048e3e62809c06b00d2019c1fd84011aad3fbe035850a92c3242411089609fdb09041218d6e9eab39ac775c8d705f53b5606c80d500d63b52774c6931dbb01ac269850a9dab142c26d858e9da30f9480c4ea18a663ccc06c80d500d6163c34984db0a153a2e1208d709d070d747414e758ad605b40cf4e4382123bb2720c0d7018e0b7a71fd10d22f538e612282431ecd38de00b83ee9c6b09147f74e33803600a410a4e2f81b2031c2624e298df61f0c1fe91f886d706b41b54e19a10e1a6c00c4dd3a20a04fa6e7c29d22851b6e36d82289b9b06c40d990e29b7b43841c74d1d83ba33361558228996f42d41fb4c8f892a0fda622c5c30c3930fe2f58fc4985311744acc3b5088d25462ab817a929f43c411b494d86ae41fa2a3c54702c50f0e26e83c30cf1250e06380c5076a016401c493b8ab2424a49cc2a3045d24de0db8138887315a421c85f2923f03e403e491d996e1a9248dc1911cbd184e309867892330d740d086eb022205ea48bc3531d15242e033814c920f01a411c802f01c1241641a88110b991fbe3f7818892070d4c367490189a623f634d867891c31b5485f48df8ca6195488a45b38ae216ca46ec6550d41232e31085131c2d231e32e85ce9187208c32648c18f9e205a3e6c7bb0f9a114a45dd0d11026386417e48b986ba18c40558292916f007c91a40b580aa02d243dc08d18cd1ea634188de8d5b204c412442f84423eba129c6830dca434417d40018002094c48f820f11fa1a3421783610d421a3433e88bb1dd2022c41a88330f1e202c359865b191e30fc622830f0546078c0d8810d0f5110be000820f11fa22ec06880c5005e2264164823705ba3a847ca83091fd9094e00088fd041e1b4c21782530d261ab443d891d123622ec06880c5003a00bc44c82dd04260b240fe82211ea921ee48c88bb01a60344062801d005e180c44c891705ba131448d8213059207f42568f6c84a71b4c107802480030004129897890db07f42e94865811a186406980d1011a32ba42bc5bb0cfe41e22dcc52f200110be068826b805e08da129c20f1fc9068e790859c804b14ac8004001841e02340d188b7004a0004436890704d638a4481890b10ae19f435a808900fe022c0ac86b907021d0486a8c650b722404049842f1b9e36f40c5818904a604940908711109516e62b785b884d744844828159011a022400e808b1dd6374c04982671202333476a4001841e068c45b80250d1a0004432826b0c4a4484470867d0d6a1ae4405878d106a45ec34f811d10f314440a7426b8cfa0344044802f0116056417586b51dd6374c73b826b0d721e8419f8309046e3b7a000c1a3116e19f435a800112b218a435c878d118623922a4c4b70b6d00060d188b7041e00942a488650b72000436586d5041e0344067838707450006046808b0c3619cc2b180008b7302340448031003a18b47214549834622dc1078025117215bc2b286c905d61a3433e86b500020234460887910f6132c30d85b920f1000617586b50d1a19f4068808d011200bc045861b0b72170c11f8001118e18ac04986e520f2374c40985490b9a2542463c93b126e41e4265893891731b24175868d0cfa1ad40468943117215a44a784cb0c3625642dc862920f122e6018801d07b5009680f890711720092462c7e309cd230e10390fa918318a4440419b8aee11b2012c2eb0cfa1ad406980d1019e0094044808b06b606840cd8c290ad6047446e82fd0f1a1ae4315893a91730d6c85348b7916e2534890859101a60344067808d09a6163c293850921461a5c31e861c916f068c33e86b50a2a22dc346869f106a189440548b78a2a19f44858867901620d435241a3841e22e40d1886690df14c42844867918621bc4338089005a007404588b7026e049c7208e37030236aa437c68d203e231c43784cb222e15ac462486f8a2a417c34f41a39172083c0688089005e022c89088c5046e21bc0d188b905d61a3404581591cee3b7c1848ed090df448446282eb0cfa1ad404585750ae6219c4608159119639dc76f86b90612410a0d1c86706b6068a435d01303ad083e199897910d621bc71c88b905d6034400e802f011608dc4498dcd1c7e219c7178e350726083c45b8e33023a050c82382fd22421e0c462915d02b20cfc73a909d1dba091c68e4e3585d61a3435a8e35118e1b548858feaa22f023404584c90996158c462510b811a0224018801d0c3e232c36788c10d0e390e23684b707b138d634680d3018a0234044859122b2187c46588c108da38c44618515221538c61e584c49c5f0bac34686b51c5e230c2b988c111963faa717c86711260074017808b09ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3b40d58841048a0a748f583032216414a1beccfd1f7633fc10c85a307fe2084034802906fa3a147538e970f4e091414e8e8d098e33a46e4826d1121131e1ff80691d2e077407680d500ba0d5448d8e7f010606a48e486f5223e3e243dc437d99fa33fc10c85a307fe131c1fc80d500d200ac00d802906fa3e7479787a701da06ac7b791c90dea1bec8b6874903a6075c1c485a706aa246c77b83d70302118c70345a782fa01a47ce8ce906be381c19b8fd505463b2a1beccfd19fe08642d183ff098e01a401480ef0b4e3c8c3d381ab1ebe010412380710df61d240e981d707120e2c7da837d06aa0d0c6748ee5030237ca1bec0d701aa01a448d837d1dca0c0c90145a78432168c1ff8cff19fa169c224845510b2118c12f8d3910ba021c70d48598432216469f4d498c52081c6a3c3011137235c2e948598432091467f83f900ce054c42c889a8b4f0fe42d34d3f848a224269cc29d048a0ffc014844908aa21746f18e1b0f4e11e48608de890bb0914077803d1a7d20861fc917307c620841fc88bd0d9d20861ff83fd07f2419c8c0907e8b4733f47dd8cff04320f8c2d183f91a711c26151914e8b4733fc03385a302a5169e06c80c70981168e10c8fbb19fa33fc2d385a307c60fe403587091e863ae465f80ed0356217445e86cf00d63ae40348fbf2216411415491eb048620847c048bd81b2031c8aa485d80d63ae40348fbf0606210480480d7018e48ca0cec24303391c2606383f901b213042248fbb19fa33fc10c85a70b460f8c01491730f4e11842318709117a217244dc2cd113521761fc8cfd10b200a43d3885c9a7f49ac41848bd857a091480c485d857a226c166828d11792166199860e8e131b3c06a806b00d21c244818393073a246c7fd8f991d463cac7018f691de60c24076803d0486480a384c06b00d239047cc8f2b1c063da407691c90dee1c0c41882671fa1169e1f183f900d6416c200905722be16c21f1c0d700d61b541f1870910b2169c1f2900690b301ac720900308024012384c6d501ae0ff41ff87090b4e390480a47099da241921f1c3f901b2031c034805d005203bc38483fd07fe2164122885d20ca3b043d384c11f1a3d442248463008206ac1f18e2290bb1b5406b80d50b4e3d3c75f884106060c241c2904c90b33f342d38fca8e1301ac03487091f7a169c7dc4709848a22c210cccff1f7633f41fc806b00ce00a438482191f721e9c6a38d390daa390469f8d688433019c1fc80291a9236542398cf10f4e35342db806900ce35740ee8d1701ae035402e86d51c8234f46b781ab01ea0a7412082191b060e14181822722d221748a54219853a06ac02e83090716089c42c82189a93019c1fc806900520fec6ad87a71a9634e436a8e411ada34fe12088b09a7316dc678c02b003613d42b783d48e1333fc033815307f20364063870909811dee3a7877a99df160c84243e3853a077413683e299d3031c00d915a87c7453404c83e30e0a45a41144ce3873a0f9242ac2411b9d1c2667e8709104300a43d34709898e33f47dd8cff1e66112422a846308c20fe48b988550e12035c063882105be019c6b8482199fa3eec67f8f3308aa118c23083f922e6215484880d5004e006c6718357026e2084672c58302e9338e42a82bd098e33f47dd8cff1e66112422a846308c20fe48b987092122035448d916f1043019c7c28133104201ac03480671aae34e46778d471a4e09040c08860904301a40338d191abe34fc6c88d2d053a06ac0438479221d1c2667187090b4600a4470882099c7019c848839d1ae121561fc917308c2118c22a84491f7633f467f8f330b4e168c26380d500d601a403380290f4e461c481870921220e4c1ce891b1ace35a46a98d351a2235ac6768d2108f2039c6c4470987120af43848359052d1c268c580671f0a01ac02e885519c633943848d471a1634bc6a481ab19ce11e4889470980d2019c02280990e0e1c243a4878105a609046988d0d19cf06ac0eb4ce580d2019c14e829b1aa1338e0338f8500d601a402e8cef19ca339c6788ce919c637b40d5824108f21de28c5c0672316339c1308cea917b22f41688890a32b3f8c864518799fa0fe48b984611f7633fc799909101ae0f9401487a708c6461a8c5c26304da35028c3d16f2303461c7748604a2df019c013801b026e0d74468916f19da350c6b0c2671ac145be166892ea2bf00ac00d845f09ea0f528aac461098141760b682ed069533fe67f8fbaa0b3090c7bb50138caa0bf27ddc4c712b93ee603580691f76404c7dc4d07a0b2100482e4d0387f241fa67fc3f90056006c29b83d899fb0fe4015801b22aa0f624b8c06700d233f406b80c705520a7468191af19fd131e0338591095a131c4b8915f1a0d361e3e191492172452c006916092e3164426384ad07f20364063806b00ce25c42628d8692e3131c1fc80d9018e13144b84e8b8ce619b42854d999d16357a4b8c4ad1d42036406b806900ce356c8b78d950a32462c4b885d70c7a36628b7c067095a051c6bc50558ab2163a263d16f2302051c2634f8987c608a2263c4ad20aa0ffc2638f88a32716ec2e6518f855247aa7c4d05507fe460425683f91d4203640638069005213147e587a71f12090c45750559d42415428c8974a0ab12b41fc9054a31714642898947230f1a5c76e505581b2) (ReplayFast.packedGroup 6 0x3d6c84e8eeb8caa3baa2cec1cd0b3949fe341873b0e82434435c865b05f949ee34c85c70cf149ce1038201142949b6339866f24d949c67d482451af149b61198600a4d719f464852698cea0d22933ce1d24cb0ed4930c05907ad280e8d9868b1405497e34b8ebea4bb0bb41bc8348a4af14e427b4e2b8d0638aa92ac2c721051bb637686a0a4a70bb41a852518c52202a462c2011fc1205e46288169417081c1008a0aa49b0f04926493f824e24fa926c5330a09492e02d83d8a493132c7f452418a2a2cda70fc1751c3e0d3291dc1f914c948d61008a16a44b16ec3459076a1d70d8487551fd91ae0c02427c533109d156e2ad86789fd31a047f451fb8212360a871d0e309b147e634d8508a3d31a5c1f98504a3cb1a2c35051e38a2a46ca8eec20723af0b9417d491b92361ae28ead1d317e538ae71586b8a3a71454274c12709d1473602980aea397073490b48df8a2a13a646f84e8a38b198427551bf83e20bea8dcc08f052d46de3c5878d0fc61ae432c84ea920b189c48251b5824e405680a84eaa3671a0c6484e219c4213b270fc1751c3d438e17290e2a35f1a5c33c51aba2f60bf41728b16a35303741c248bb91761b928d3c67d0cfe2c228d1c2191265466e080807ca3331884433519785ca0bfa8c6c6850da21b3a8c5c4dd0071461e34b8504a3031a5c30051738d6a40ce3419032a2df137c01c44e98d3e20d43c287df09d1458e87186a4a027202c372883521a2404c350515f839a06328adc5bb0c423b1a86bd0d709d5455e71084eaa2ab12b46f6514f90461912899d0d1060142a609390a8a22700e417a910f89be19e2885ce17106943b626f811aa15307348648e959d2a0e4283fc0230429419e16b82969cc31a147304c95992a433487d50658cfa1a0457a505ba1a24322370c0610dc1236610c88d8a0af144c28a89d6a0ab0b447265045906a1a7a0a5c14f083e052a438c21910e140ae0e68186a033044409b44e989d2405633082fc99571ad465550078d1a2aea802c5130a2a2b92801c1cd1bd924662b889188a97039c2a54ffb81e2455a714c0f11c513e4e0318f929fcb03b40e9473d8c561cf27bac4751ee91d76078875c8ea306e43a84fbb81e244ca410c6211f75099604482648a8f011441041b5836a151a480c68712013ede2408fb69fb3040c7b54ed9821a3b62390c0430e41095615282549fa311e4854485380ca214a428c03d10a139be0df8e6e9f9b06fc2d54d959baa3652678c04319e13f2e0e091f09f8703f47e14d158ad63452143c0fd050d212e030884a909303fc424483181ca20c24a8c1bf12a1396e2ef8e5a9dd3149477440258da2009248fc049123d1f461998fe48b6b06fc2da47718bae1b6a228c083010a325213dc8f90c3e1dc43178087010211443e8877704f53efe35989569f7b1a0c35a87ba84f7020404288d312da081c13d48bf83ca08da3b8c96d0ee218bc45f47718c3e0214040820704f61dc486887770d060bec32d86b8917f18b445f4fbb8402173a7dcc5310a193ed6157823c9f1b20443b04f898066007c10a4f8583ca08ea7acc6210b993d4606083ec9e733ce430b4f4f81de1b6a7a1c677064d1dbe8828072816703f4059476984c21da236dc76f0db53cae24b8f218382163a49cc1e312713b4602b81369b9f373c7ec8ecc9b2f15b427b4d07820615ea40fc0ff05bd0df61be8d97103e366a1bec37d1a0d254608c895084cb019c07c82648db303e436c4ecb89aa157a760c1bf1cbd3afe33c920d1d73171c01c4e97870e0e141a9834e991f178c6474e8d8232156c0bd4cfb9eb2091467d4e6f891e41524cbc62d0b9210fc30a497b92f639bc4ca8201132d39be0fc81fd134925ee4bd898d040e25f2731c6970bf5396e33686670ce643c472bc2af047139068d981629c5f189c2e649058d1616ec48286a0999b175c6664e238aee069270dc6f500e121560ee88548433458c10c4e038dda1a926f6cf210b4116ae2ac81748b5316a42d54d838356360a2d5c5ab0d9d21ae0d5886a9b9f06140bf8dd89b2b01ac28680d901aa38742c74d918da216da10cc219023a242a6c1c0f31dd935ae1c885a110121ed26b3c66f0cee0caa6afc44907a9356e0d58d57821245826a8c1b922c134fe8c686a49a7306e409c4d05859a0e42396c27f0e59340e0db918e9a0311241eb4cff8c421ae267ec56908d933ee1218f688e5b006c3964cf788ca05d2678c18501ce025a674c5751c1525c6184884090bb1a5c287482184da02622c0c57d10061caa10cc82107f200ac00d82190a4e0f5210cc85d1042051c410852d043239ba257ce4107c30e7c1f04219843233a423f885d00ce0ff4257859719f512be0338971095e16024b8c081010e338422e8d048b03019c4b88cf7037201742c0871699d321744108ce900d6398c35483f90c1d33a642e81471041246e3c6830090bb21741fc88210a5a38ba42ec82100d6019c68184f31a02395c1fe8e5a8b03200c2c048598cee19c42874821843215e479945a78d42168e87682fc87c71ee477686f5000a01c21bec3ff07fa419a10cc3f919fa3eec67f821907c633c41be85b707f233c48b983e300ce22f4367815301ae338a1bec21919fa3eec67f83e306fa16da263c1e322850df667e8fbb19fe08642d183ff104201ac034837d20563d4c7e78ec32036)) (q (ReplayFast.packedGroup 6 0x19dc3388508a73b11142ae539b89be142a9ccc05b2669393e22c8e4e8fef1fdc2a64f4f853a3d3a9cbc63105b54e56878823aa72717ac38752198202019c0e09218a72311e41d683e68217042c0d4815ea71f16540d78fe4a71b03f42428459015e008c2235381a7021eba765c5671d95453e2568621229d4e2e0778074a71308047aa53878df601ca9c2c5c326ed0d2e0b6867706954e0e1b18d94a7031e646ca537f824e432292bc5750266495a6cac2e7067d24168b3807291b715d440348d981aa009c48186cf06b605ca2d1d3810d2e25cc9bf869711b20864499869b0a460f2c6ca811d11b60b942d191e491b723fc482890891b323ac46c83cb11b62414473537fa6fe25749c0868900ce053408e89490a2a1a7c41a87df09d94e063498974a6ff086429889329e833d043504d759aaa175c6ba537d85d60d8c187537b86aa0d229bcd26926ef18bc30b5375865619dc2854e2988e638a29b7c69326dd15262b78548a5db15ac97652c38aea4b0a132c1c104c948761aa921c8a8f03a42a34fd9881e3f62390c0e70e4133262b28cc8a5f315ac97c51a78d06469a9b9c6950da20cc42a04dcd83523732386c1ad0e19361e0308d868277010c09d475b8eb61bec038800704511ba671483fd21720c2c00a80050dd14dc60419116a50301348734e9584e24a02139ce9522f509c635b827104e64a4a940c80b0dca1ebc86892810721494633f92509c431a047104fe78cfe3f9a16bc2d705aa03829b7c52b0d554db61689082a6d7049c8bd45418a821aba9b4c05907a94d9e296857aa1a7434c8bd4d978a6e365a833c09f20cd4d966958edb1e063b9473f8243231d4d8e045808d0ac54d86285932b0a114d7e98d8c90a6bb47e49adc6771b8d4d66337867102354d5e1ab808b019e03441d89050a6ab03e405853478ad64d1a9a9c69b0a150c9633a866d06494d462968e8aa69f17d433c534d86b61baa9a5c4cb09d54d260e08382a68f4c0c2b185f3037e03829a2c6990bfd4ca69948ba8a4130bb49894fcf8d3648227c7cf8f1b36090c7e74cc98b06332292fc4d324bd4d0e2c185b096e31acc35a8b70a66b023499a4fd583820d2a7b2cf651faa381c1338f6e85770aec0704f659eca09841368dfe9ecb37a41318f64a6830d8c55d533fa63623f297cc16b25f123f626d88fca67b49142b0533b8566185a99cc2c704994cde0de817aa66b0ed401c53338782111a998cd7b1fea09147d550658d064192997d3131b8e0ad411c532d9dee0e2c766532b89260fda994cb7d06c62d02993c1670abd47ee043847d23f54c96020875ca6471a6498d8678a64300fc039531f83563bb2987ca35148a0d8c5294e3983f232526a2d30f1a8a38e47ab510f83f20922648c69b221d2cfe33e8b3f19214c6e177931ea4c70154931530fa6364c3a98fc2f1007112fe24484be913f086444f531d856e08e2273c65309cd4c6e12382411aa94c660b3819e9afb35f47fb9317848a3eba988c69b09be0bc433c5005a00a4c4298acf2b238d4c4e34d8326833702ac0cd43238d3619dc1914cab8d0632aa988cbbb17c6144c5fb530f9f2a38e46b2530d85ee4832985c57123192d6e3118b5aa613044c08a8678a60f0b4456e53059b36214471253038ad6157258ac2e705ca2c52980c2e70a2a458a97fc2d114554bf604f81a0a5f7038404f8918a5f3138c2af52f78a2e2bda97ac3631fc10dde1ba8376a5e718bc2b888e0a5e30d7404f82d705254bbe00d802b07b5435e86b854c8bfb1a5c2fe489b91360bea976c16d0ac54bae06580c907094ba62b886d10a5616da29ec6910da214f4973c6030d551526368853d0a9147de25b91f6896712e425980e0a5cb14545ef52e385ca46cc28892d109ed4b8628a8af69dd73bac2e74eb98b8a3ae28ccc67f23314b7e372881321a20bec32f85cea5bb148c70552db80b64a3a75dc4dd1d751c2e38584b0a5b319fc84152d7a1aa3d8a96ac11d2599029e0538e22a5a7204c73552d1823a42b291ac20724694b3e46b8820a59b149470552cb8c06207291ad23515094b261688646a58f14bc35852c585a212b441552c3826614ec27b52c183f229ca95fc3310d5d20ae415864ca56f4adc1c646ad8d5a19328a7c8cb229d433e2ba816d219d4af610092bb85ca3d5295cc5090a16124c2c752b78dde1eca95ac2c90c8d2a4634a92b4859712ac32642bf85960afc9114a0f95220b4450752b58a5e4ace19886b0a56314540d152af9076206c2ec52ad85ca42b2955c7df239d41ee83d8f62a553437457b52a78ca63fa2656ccad0f1a0bec32d865519214a9632d82faa0bf4a841a75005a00a2f7428c8bb0a00b145428b8bb69607417c3524ae58cea0d3a570cae115ca2c0c2898af495c34a94802851915c14a96571851715e140d6044808d018a034c81a52a3a5420d2259fc68d0d162cfa56fc4ab095a2b7a433c67d10cd4146045834ca09f0d5c95080391e7f05a41a74f3b9e76413c2cc8f3e9e7716542c98f3aa09b3cf4826859720a14a8617982f5007142b634190ac995b20fc6565101825a44040e9529f8266069294ec1f905f54a6e2a190a0a53307e48eb51b38d1a46ca924c6b324914a5e40592938f5e0e42948c1cd251349fc0c652878c66191a941c03905e63afa940c26d060142fe83b88350cbe42fa7adc2070c4a) (q (ReplayFast.packedGroup 6 0x3d04326439d873a2ae40fc8a88873b08040fe8a7c872725a4467820711e509ae13580e08667010468642bb808201ca0ecc7490efd05762b6815d0d0e1b5436793ab1baa33bc19984f303b20e4c1d0821905750c6e122875a8577016430d83b90b9604bc4354259847a08e4109c31d21e107662b684f30d0e0f840a9415d873a0ccc6968cef0712164415d80e703b21d14381911d0daa15b46ea84f30b6e16c424484f127561a1c3658461117a33dc1d483a506360cdc26080c519f6223c91e8d0b02ba0964088834704263462685cea71a220ffc751488f88c2122402c84f109e6039c4474cfb80b2403a447c33719f63614685888f0bc2142a685c70322a20254003803d04b6350218dc56d0daa13cc2d886cb0d0e16dc2448cf7074a0ea4278831a9a0300f404a488f811e223c7b2431b88c2122418d84c0911f353c1ff8f808637032c0e083870636142a1cec39d1a5a0ecc6ea805901ce0aec1c4859103b21d14381803d1a02025a1cec2bb073a407c447439d8ada1b546ea84f30b6216dc69685830b12422c1d98489217a01ac1c485910576039c0ec87450e061d1c89c84f127561a1c693812f0766122485e806b00b2039c01c839d0356347a1cec3b300d6016401c8489217a42ac6858153073a346268fd161000a043404a90ab1a3e099c68d4d2780b20444941817a8667039c1c48591057607643a39165276e34b43f48dd509e64eac27283330d3a183c6934333857634b46ea84f32756054c099833313ad34b61c485910576039c0ec87470fd2459436a856d1baa13cc2db93ab09ca0fe420c93b71a4f146c6cd4cef8ada1b546ea84f30b6233bc2db4d25a1561e9a690c63b0c2d3466022923d1ac20252689c35b03413426247855912b1339624789588bdb0ffc73842bb857637521b6c54502e90aee15d93ab02fa06041b683f91ab21b541c4856d0d0e13cc2d88489038217b468c833706a6240c1d4825902223392109c05907f23424109803d01ce344c1ff8ce700e2075c7518e990dfa02f4131878105a5344e01e80e700e2075c37e80bd03561e047538e9d04c60b4a684c03d01ce1d1c8b2807100b20fe4109c21319f718741dc83d684270fe41868ebf0c5e17842fa83d7006e084c67d83ff1f1d09661fc846100b2039c2c88d090356075c3a3874522ca454412c904b1a2509666908d1f04c60a6c12c4d19a7560aec2798d1907270e4c0a9477d8efa0b4a68cc56d0daa13cc2d8817d1d821a1c6ac836d01ce4eac0c082bb00b20e242c886cf08c234240d581d70e8e44e46924d1380b20fe401e8d1307fe34641eb80370f4d344e01e80711de6344c122912f1dc1349623081c109120fe409f8303070e032c2604d0987f2412c68445ed872a33da15dd3ab05763754279815285771b542b68cb51baa1b54343856d1ab20db41fc817d09120e741d283531d821b54343856d1ab20db41fc93ab030212241ce83a506b216942c882bb0bd934666958ef71a1a3b6a435c35300720cb410745ed80b20fe4073838907ae00dc1d98f19066634240d581d70e8e4594689860f0bd90aee27880590daa1a1c2b68d5906da0fe49d5818109120e741d2835306b2169410c8389079212e415d8333065a183c00080390bda34644354d23a1e24d9268ccef91e0a3a047848971217a43c4773486b87f2183c69645ed9e220ffc69642bb8b4a0fe42c8802d020e044c4358489217a422c33c85890bda17c415d486b81ce21ac6844d139a4e3b5c779803d1a1b091c0384d099a1239fc1ff8e7a873b0e7467bc6cf08c23cb23a5c74903ad0db66ea84f30302039c9d5859109ca33dc1b68d091cfe4edc72e86fa86db1b5469186cb06da37541d2856d09e616c40e093ab00b233dc6ac846102fa023c0458e5f06ea1d2c25a93b3201e0a323a5c0e7005222f420c87a71a324edc37a916d1d523a7c7568e8e86db16441c480e7275637542798cf71ab2348c23086cb0ada1b542d88489030205f408184c108320db49db86fb0e92075c0d68153072e3ada1b6c56d0daa16c42c8836d072e054a1b6c3891a260db47608d0886db0cdc828836d037e0d321b6c103091247cc0d681d70e960e9c1b682a91a1933de6ea84f302fa4eac1c4859109ca3494088856d0daa16c47e681bf19ed34960d5818101ce34949da4e5d8fd6146a691c6d50ada039c0c08dd509e616c40be868712063b0436783890b22139469193b70df61d243f581d7035a06ac73c851b02fa397273cc3931cf1348e36a856d01ce4eac0c08dd509e616c40be868712063b0436783890b2213946958d23035a34960eb87470fd2146a1f4c3ad08f20fa2691cd250726348a9dbc03d00e54ed60738d2b1cfe00f40d58905920a075a6acc6d50ada35629d9ca9901262eb29d6c01f27594ec6175833ea75f06fc0b952479b52368c9238da6a75b00d41eb530d806e00d498652018356480409c53ab8daa15b429b93a98f2a16da826c35d0c5e4c2a649c0f519253cee79d904ca74f03fc8c853a58022005c8a153a38566478484a4c5387f6314a9b7c48308ee166a189c06100c60c4a388c31327460184388522d8882304285fc2b7047939760c281811cba3b0477f4eeba17e194477550bfa17e1a8210bc05b245a085a963c6d126dd17fe34992c68b8b17141fa85fea7470c3c18981b722c14e862478446a73f) (ReplayFast.packedGroup 6 0x11d423b8dab1b5a36dc6dd83971f95467614d82610efa49bc8ce545383723672648c2b5184200cc08b94530cf2324434b823ea8a700cc15a85ef283608faa28c4151b71513e27e8db4a89b004c114544b882a17ac74d83f6a893019c07f80e0a88f0ff41ff8db30b4a36d2a22c337288705f40b95441835a0a7c3dc543f810a0a948a5543d8546369aa1dc227220601da931c06918420ccc0388da3007607949315107a20e075aa1cc29b1b4d50de1fd9412a86b19046d4543384c2369aa18c1e5285f0d54005542d872e36aaa14d429004250ae205807ca8530334205803707ee509e2f58db8a82311fca088db6a84b19046d9542381e201d2a10c1b71b39507e24083eca83b22fc6d1541b863236aaa0cc40b20ad131e04284c6a82f1d546dc5415848209146dc8da319c219043aa8db2a82736d43b8c1491b5503de07b82ab048a0ff43b8541188f211cc6d88db3011a48628f5d1eb1b39503e1238da2a81b45241f6540b8c8236eaa04c3372339498e90680388bc30a0493145db8bc2176aa03c409191d50161ae809f0349500e5cd8515171950060fc8b0aa7ff2cf45d1836316f513fe27f84fb0cf14ff6280850321e14fee26c8b3c95532e445cf851517512a8e5588aa90a2a2a8a9fcc0ed03a14f7e1aa93de939f2e3c4e7812715b54fde35a90ac9b8f4c6c6e353278ad64c9a9fac7052272356a9f9cf6118254fc601183f6a7df06ac09f53ed80b60f6a812c0e520494fae02881369ec301543438f60a7d3016409b4f61876a3d829f3cfc905294f96342833519613be602a8ef8a7c73bb46c393e1802a0f9a9efd0c5037a0d229eec1bf0aaa05da99ec58f267a03829edc11702e54f665968b6906c62e429ebca1d141629329eac6930a4a1aaa9e9c1810a952d6635a8b588aa703fc82b445b88b6154c6724f19806e3c628e2c127238a42b29e8c1cd21dd46be26991ae9b9f049c85646f3859a1bca447cdcf111d4f3e30f887aa79b0b349e5c67d252d4f26339861aa67b034c067808d01164cf29e3c62f10f542063189080988b02346224f4b8c4a3d2a9e2c6b5039a4a5a9e1d14927213d361768f4ca783022c9dfc2ed21894ef63c291d6a777134c290850aa77306040e953af89e60f62903c08b10a70d4c1a641b590a6481c0da4c11806a138460893af0ab94ed61aa82b1069e06f407053b386aa4a8a9d5c355243a4d7e14a80fb015d209e33e8826a6ab396c30b4c9b8d0e49e464d52218d8a1aec910522f983648bc66951a5a34a20c27c7c3fd1f1d000633586c70d8602247a6829300013e3e7c78cbea45f0ff465f5227882a142a8c0c0f101de327a887c109027908ae0ee824304554406342860f1961425e4ff82011325384e3468e12a0af013c03e413b8a22047409d814ca01f08044c848c18c4e114c46085d2987b197c17d4849840220a2208c0ed00e504ee28886c50cca1aec334813b082230f43ca8c430b6e334c6ad81ab22721d1c649817d109234b6205850a987b108461249d3830a25ea424c6850d0e2b84093905713ee145c4e944118a221994343866918b2013c93c850a8277144433286850cd204ec62c850b082a183a09dcd2d1092403c2cc85110cca19a428585090822247c6128c3119a6310c0738101097e0424224813a882310542088cd2984b1a1430748499092425c6368c3d0212356c391872b0e361fb4880891f184a010c0c2812ca2030fe4213851b0b3231a284bc5110cca19a482583f9212e310c6ad872b0fda146c2cc922f19a5425e210904b84221b1c3619045923e1d9c1494c4b8f7a1f9a424c5110cca19a462c8c4b0422013428586c70d861054424891f052534b628886c50d7616442db90451a5a31643aa8c4a9a5b04048259227123e01f4612803b01ce06146968c3ca08b144436286bb0b6e16443428047208a412c48f860f1862039c0c28d2d1885412e1fc84270a361f9c1018d5b188541163428c59084e183a807c68717ae298c1008af09fdf08047eac6210ba620643c692a521653e3e02d8ef89f0307745d7c29d0451274e5d7812713a53d9684b93909ec311741ed4f4188c61eb23d2c0eb2722112c3d24f2d8812306a784c5bb1d8d3c162c485b09df31a1c92d44b59de61b1435d85b10b6e162425a4ef38cca19a47f74eeb8c4e1f32773c6650cd248a21b7c3a706dd3b8634c832a8bfb17f48c083f30c1d3b5e2e186169d6f460c8874e9f86c61ad48414e9d98223a66760855c9d03081c7754e179c2e411273dc6330c95363e0108d8e9cf301647054e5f84023baa72ed35f00711ab635685d29c8b06fc7ea4d9b89b64cca6cccd9b1b32353a6cdcd9b048a090c7b84d9b9ec2091c7cf477b81de0a6c0ef804104c2091c169877b0415361602f80ef0536488a6bbc037005e00a4010835725451df619982470ef9358626993529a831a1c2b386ce812b061402180e7012a18ac6784d2d821206ac8804d2780924d5268fc0531c8934662698d769a1b01646ea455b8ab60d3a685c62f069a0d2433a81171f9a186a00bc26d002e00243ab874f041a18842de8ec699f71b1c362819e8ee312043b84cf7835a03d438b4cef8d1e08849be46f3a0d60d8c3794a7d9ef63fdc1208fae92d31a0440548cf8da214d435548bd814218f2447cdb51c7a0604723486b94ea28a41038a148eff07e40fe8b0889e3)))) (q (q (ReplayFast.packedGroup 6 0x9149c54de18962112484988018a8a15f23e2c2b322ed1f0612094171b450a9ea2983fd0bd2120403282a7010a488c38b90b90f8e1f143e085d71b4a3ed41818d9d27c234e23e0c085054e120403285e90f811f1603285e90e2e1f1c8ec476f88e6123c1978db123b61f144008da7054e18da28fcda703b612761538256865f175424e8da5055e3ed416f8607065e36aa24ec5d50bae39f46dd44679b0e0f9a0d3c3b32656069c1a8d4271b49069e2498d9d0a024cac2ea8067001a30843ca8db3034e17a46dc85dd0bc642dc6dd82ab26e231546cf8dad009e022c1a3807d264643d20d3c7951b6611dc6dd8c8f1b7101be87e8938801b003424e8ce0801b00341fc8de11b6617a41a88daf00de369406e84011b6a36e438784fd0baa178c6db8dbb1b3a480c1558c5526e236b40de8d9e801b37846d9800d08ea36dc1a88daf289e01bc6d28de11b66003423a8db7038236b46ce83091b4206fc77d85e90b321dbc900400d9bc236cc0d384671b5a06f40e08d9d1df636dc0068db522c21cac4018f74801b003491844678a3e119c6ce476f8192036c1c4838b05be36a2233c06f1b4a37846d985e905530aa462a400d9bc236cc2f4806f1b4a3edc0418003001a367c0de8d9d1b5a1dbc2334fb79b720d446d780dd1f6e36eca33c5e30e1d3ede6f08db30bd201bc6d28063034e0aac8a5916500e600147768d9c8bd303d46d0451f8baa0d446d780dd0e1e36e21a8cd9d1bc236cc6d0847301ea1ba467094131b4237846d983fb08e601bc6d28063034e308c07a859906a21cac89c87c70fb61fb41f38fb70962147c008862322960a74413435180de36949f783510bd148c63b88ce09bc33784a33520388fe480c6d74de19bc236b40de8da11b3a3bec9189461a1720c2a918cdb91bc236b40e08db7037a36840768419246236bc9018d9f010601bc6d28063034e51849115203890611ec6dd92031b6151860379429a87a3692918cde11b5a06f46cf80831b4203b40e08db71b3a01bc6d2847f287a445a6f0cde11b39480e1dd8c8e9cc7189483e4de180de369418481a7027e01bc6d283090552069c06d8729074e43f46f082451b5248c41f24de180de369418491471b4d22fe22a84c08bd30c246d644ef81e636821a8c1a7037a0d446ce43af81de0cca182d41b1b5909a62f5823880df01bc3b8826880df36846ce814d19c201bc07683051b7651a40f28da31b4e010403886f50dfa080c3c083af1b5a1da473143af834e51aa1a8cefb22c10c1667080ed00de069c2f484ef060a000c0029460860b01bc27780ed034e0c14038800d1fa50c1602f806f034e03b427792032262367c15681bd1b5909a61348c21029e0c5c18e8305003251b2182c14f1b3a09a41818da127de1c8c394911d074e1434134831706320c0c6d0806f037e3bec0df8d9f1b5a369c1a8833922f237840e68589147d09a603781a70192036c60f8c23184208f411b88bf0baa00840ed81ed03d650a46d38da300fa36bc1fc8d9d28de07040df8dad1b3e3bec1a8833922c228b4391872b235e16348a887c7147628f412a83eb099609a41d78304a8df036c11b80c9004250a47dc807c80df1274037546da89636e2a35d161037a3bea24ecdb9019212721cfc4811b7501be06d806f047a36746d58319073d01be6ce8db90bca36ec2f58daf090233840378ce10192036c11b81e51b46091c6d482df19c236ac1238da9072e0e7e1cf8da080df36bc6dd85d5034e0c0c09f872b0f8e0fb41f7806f00220054a30d461028151a606d9455a8aa08e2a33c79519c1398ea348da899c71cac3e383ec8bd312042418daf09fa36da277c3031b4e0a9c04280db046e07946d181ed004208f431981a7019213bc03e942907f236bc24093e301ea36cc2138e6289df33848608db9090217ac6d7439f9b7233840768dad034e037406480db00be3084a338303117e08dc11e8dab1b46008401b81ed03d6369c2f585e90bca091c33c8daf1b7636a4240943f22ca0aec1fc83ff07fa36d46d984ef07ca338c1ea839f05ba41c426254679b7233840768dad01b63084a328da3048e36a4a348dbb055a519c6d785eb0472369c9fe80851b6e120c37054698192036c3ac82df06b2002aa33c2ad0902518c370546583ca3b8aa19c8bf1b4650cc3be5463810a369aa30c2a71b4d450e18182369c37450c3dc80071c3549be1538dbb053636a4a2a926ea8bf0a7c1568da91b76040c24591f2a3b317548ec545d891e36da919c0ff055e48cc6d54c55836e0184184800f229605048b48013045d003e006800f18a90ca614c82af056236946d681e306120ca4117545b9b76037c06584770902120c6d98daf1b6e0fd41f985c31e72160c262545987161ee43a18715074e0c0c1b591791b3a0cdc6cf814127f2041ca21545783563672a2ac5e51b7108a60ef82a3048608a2881d10300e949be07f8ce11b42040c6d980e3019649bc6d2945728aa08e2882d1052381515e07180ff19c2040c6d98da124de369406594591b5e515c11c54599b4203fc67081031b66038c374545781c603fc67081031b6636849378da503d607b401b81ab00be033461083f709fe0fe46da82bb0b321bd437d916504061d24a1f813f19ce36b4181838925d55156610847308ea36bc9fe8db6a4df02140d582a304860674860918f0606) (ReplayFast.packedGroup 6 0x450c0078da5036a0ad46ce81b9269e041c1a8946302810d4601985f8836b003c6d28033036a0d442778da9055e17e639a85d504710d466d681071b3a06d469c91390372018488241b5801e369418180070af204f46cf81190066217411d400f9b3a003c18487311b59003e0da8da9000e36bc1a88dbb0bae17e46ce81b9269e041c39a800f02811cc60da8da9000e36bc1a88dbb0bae17e4006830324ee36aa2fccd9d020e0ac46d38dad0612442469c44c7852236b21a8c1b51b5236740dc934f020e0acc2fc94631dd90ca62eb941502c506d627794631b3a4d3c0dc81a7820e3bb20b1cc49274a0fba09ec3291b5a00b40da8da902c6009c006813d1b4a055c0038daf1b3a00d400f81a7282233846d0884106060d420d3c3291b5a00b40da8da902c6009c0068157006a007c0d3830328860e1a0d3c0831b3a06c40da8da909de069a194c1b5065236a20dac1b51b76367404180071b5e4d3c013802d001a0acc2fc84c701c2040c6d98473222d131e0da8dbb1b3a06c404180071b5e01849a7846f0922122c38b8db11b661f1c1d6943707cd0d461c392a11d2d0ca60b184ef027a36946ce8d89000e36bc6ce8027005a0034237847301c236cc0808ce112e236820b1c4ef036a36ec09e8da502ae4d646ce81b1000e36bc9a78107001a0ae46d68da706120ce4398835102c611fc23985451b6e36cc8ba84df22d506d609e8da51b3a06c404180071b5e4d3c2eb8481036a0ca46d484ef10aa1d6c6708309098e36b2194c1b5000e36bc09e8da50bae36741948da6836b001c6d7813d1b4a175c6ce8107004e00b40068751199a038c2f484ef0e6a03846d98da9061212242428dad1b5636dc6d883971e8e06d2666c0071b5e120409e8da50bae36740d8808300c24d3c38a871721fa1f1c72b8da9282a333272bcd9d027a36943ad8dab061236b43a8800d24ed38de8ed8db08eb7001c3ad8dae8ea3001c6d78481027a36942eb8d9d0362020c9a781070606050439ac0071b5e36740838027005a003407185e901c236cc24484851b6e1d446d8413d806604f439a84ef1cae36a239ac157027a1cd40198e3706a11cd60038daf006612046dd82b70e6a08fa09ec033027a0ad43b8d41b046d04f66dc813d09de36a42508ce10bbf03b46d0413d9b5a36e42ef85e5027a001c6d78dbb0eb712041a8cd9d010606c40d3c107269e050209ec0071b5e36ec2408d9d0362020c030934f020e00d4019830321da36a42778237235a037c6d3911d0672058c2a28f38800f36748e18d9d000e1dc46d28dab061236b40d38ce106a204f42ea8303269e0034263875b1b5249de1cb83848eb736740d38ce1027a17549a7810709de091493b875a898f0ac46d48da709de09142634771a84e04f20d3c13d07e600d400f81a700fa033485e84df0ee214221a8d3e106a236b29f0c13d000e0c0c6ce8033061236942fb945b046d0d461a88ce108de04f4013802d001a4f8407082b928b54f86a288101034e36cc23a8db686a30d4409e80071b3a36e42f585e31b4a36ec184824508ee36b46d482911b650d4605d80bf027a17546ce934f020e458485c875b06a11f166ce8027005a00349f0413d806a04f41fb87c5080a36ca9f0cd93020636b48f983091b491f166ce87c5238706ac6d047c5806a470c67085e90f8a11dc6dd9387a80e36e28e1c035027a102c1fb47c5806a04f41fb83f91b3a4d3c08391611dda42e40019386827b36749a7810708de124c24684871b6e36c46d981b9010e17a477640079b3a4d3c083800708de124c24684871b6e36c46d981b9010e17a40a04007803e4f840038db3027a466c670413d8f8a36a4277803527c20fdc2ea934f027a42e418d83508f8b001c6d9803527c20fdc013802d001a470c08188430f8a516a003c03527c20fdc2ea934f0bd251b46db84fd1b6a069c6709455027a10046d487292172505c87e86fb1b4a01cc003822ea8ab51b46db84fd1b6a4d3c09e8729217243f420086fb28d251546d2546d8bd200d49f083f70baa137c6ce934f020e30840dc84750282020c0078d9f1b4a045c2f85469a72636e2a0bc033001a470c1579416a8ab091473e8007044d04f66ce81070279470e6ce8061269e041c01a9455055e0ac46d28dad1b4e06dc04291c3229617a46d9946928d7103c6dc546987ee175449b9109a21224e2a2acd9d269e041c01a8027005a003461080e12892038c6708da1035604e40a090b90106000c37d8d9f00e6045c08c83f9216e36e2a0bd1d91b7617dc11c50ed855e00cc8a14e37860608ea39ac2f121d91cc639a83a723621cc48b481e30612095411382c722f1215627785d710aa368c32094171b65333671b8ccc85230a446d545f9804e00b400680e30bd203842458db28be317c42fc8678a89f00cc11c534fa8520a64019823728524d3c6dd82ad060950de1fe943719c14d3ea148299006651522f7c5ef269d510e95090eca7c310246dc537183da4e4c246861ca463181c6dc51d988ee120423e8db31b5e36c40468842a31306ac08380051df6510c8c45177836e459403085e9220b50fc6d350f5836e20e48828fc98bd2308403983fd080236bc6dc8db51cb613fa41cc1b700c217a40018009000a010409c8da30e5644e47e487c70baa20e46d785f71b763ede23b82ad22953dd6a108dac9cfb)) (q (ReplayFast.packedGroup 6 0x147e197846f01be0364069800d016e486c2428dbb05ba36dc6d8825f0a3e36944168da68a3f0eb41f68ce107de1efc3e191512172147c18194532382367228fc51f21fd16d61fe9422865f36e419792151b7616d46d285d71b5e175438780df05bd0cbe2da8da50baa36e4197875905ba36ec06f85d707ef1c3c6d7432f9b7217b419784091b5d0cbe2da8da505aa0fdc6d9825f1b7211cc1978da71b6e17a41f68ce100be021415181e3285a36b40dd91708bdb17543048db8841b090c0ee8041284608343a986fc87ef17546dc800d016e36ec2eb8daf090e210c207803107ed16d62ea8db9055e3ed42da8db307ca1824918842321d116d62ea8db91b4e17b46dd85b51b5e0fb467082a7065e36da2f6c2af0eb20b7c1ac862f27cd16d615783ed060a33822aac22b098f010488144af80fa3a6c9f8445785ba097c24e4437a8ba36c21f6cdb9086e36ec1f68daf082a0ecc64743ed894236a4a1c8d9d07da36cc6d085e928260dae23981ab07f60dac00893e2886f12846d483ed28490dae1fd836a87db013c16743a782e6367a1b5c1ab08cd0ce66dd84911b62125c6db9437075a021c03285e908de369c14d945322350c1618284951b7209a69b88268860b0c140068906863b124ca34422d9b560c746d482a5010a03b4181822d1b3a36cc3708103055e003423791d923e601bc6dd431d854a0214a2b80ed00d2017c003800d057a0c741238db91b4651640f2846f00b64cd49c98db108f236ba18ed457060636a42778007001a506c6d6838b06720dac6d5831d062e367493191891fa50ce66d68da70116367c929833911310daea2b830309de0cdc1b583a722823672182cfb5020636cc144cdab045b0c0c18c83171b3a43d46d641b5876636e432094071b75058e6ce81b723d501d602084ef00ea1bd48b68ead1b4d02de6dc8dab086e02dc6da8423051102de6dc85e31b5e17540b1810119c206d46d4848b07da3694122829d1b4213bc319849b183e308c18280771e9e1bd437e80b7223e1e042578db7045a0e241c583031f9636b221bc16309161c9a1f6c0cb0bca18f20b1c48b1b7200341f681b51b520a746dc84371b563684277848b08ae36d421186a9098a18342d285d50bc636dc6d780b7035e058a22bcdb9036a36a421b879519c23684277848b060a01dc37d87490832115a257ce6305a5115e277848b001a1314450889f0b22038415c8dad035a02ea21bc48b001a0d446d282450f8233821f6cda506a30adc2f28906860b0ffca338dae847f0ecca0341b59b72122c61081030566106426081a71b56040c1f283e10c620b720d3c4c10ade13120cec2af0ee104f63178296827305ec6cf4119835e3eca05dc38b03ad02de23f8daf081e480a007cda119c202dc0078da9098e01ac6d784791b6202ec06080691b4a36ac06b80c708de3084184819d1b460b743968283095e424422b84c2816f01bc00680b70566486a037c007005e0074018808d1b6236e423c8daf0bc6103c65b400f801e02ec05f8007001a01a40358da51b5e21044b8824508f208641818dad1b6201dc7e586fb071201bc1c387491df6367c19b81d70b22046205bcda119c236a400780bb017e11bc05b8da5027236b41c581a7060604f42c885a52402075c31e80050e8e17dc2f291651b5e17b4208413d860636841c58ce1001e02fc09e8d9f23821ca41d391791b4d069e6d6838b19c2003c05d80c1286504f661081a68273368467080b71b4a003c6108139027a069e7378db108f236bc2fb93fd047104f6006800f1df6367c08c833728360e1a09cc46f001a1694259830d0bee17d46d784791b62366c28540b7801e02ec05f80c1001a21044b88dab060636b47e5838707120e6419b80b71df6367c08c859103ae0c343a485d50635046605f8f2b0a8a390418540b7800e30841a3806f1b6211e46d780b71e56140428185550cf2184448140b7a69a0c342da810e80df39bc9a68fcc801f0adc15c8da512e236b2003c00d005a009c01a8d9d000e36bc09e8d9f001e11bc240847f08f211cc6dd8db71b6236cc2ac84471cde368425982b705660ae46d28da91b5a1e544b88ce0801f36840379463001e36dc0da8d9d269e041c98f406f823236940038daf1b3a4d3c0d3806f047e36ec2eb8c551b5a0ac46d48da7282a19043848db30ebe1f1c7e08f0a80df037c08c8da5001e36dc0038daf1b3a041c05b85e909de36cc6d487c5056604e46dd8da70e52175c037423f823236946ce934f020e0ae46d68da7036e0c2490741a7823236940078db7027a367c6ce934f020e15646d88087034e08fc6dd82b91b5a06dc8f3423f827a367c0078db70ab236c42a281191b4a001c6d785d7086d069e06f800f1b6e367408380b70bd213bc6d98da90f8a04e439187cb047d046608c8da7010a4d3c1578da909de367415a8dad036e069a11fc13d1b3e001c6d785450ab23f446d84119801e36dc09e8d9f0232045c6ce934f020e00cc61081b5060a36ec2f79463047e0c0c0a081b7192236b2182c351000e36bc6ce8107006617e467083fd289e17541f687c3217208dc1818937060917e60198237246650d21a8c00f1b6e06d46ce8db31b4206ac0078db7027a367c6ce934f020e3bb40438db10ab242120dac027005a003407185e901c212246d9400f8066003c6d281b5056a) (q (ReplayFast.packedGroup 6 0x36cc6d081ab28c61ee437a8075000a3bb203ac06f01c60fb4670807308020ff402d8db51b5e149c93c40079b3a01bc07180cd07da338402f8dad036e02dc6d481031b66001c6d2830900ea36e2003c0b71b52001c6d680f787da33844228da3008201bc6ce81031b6606dc071805f21fe07ac6d3943f22ca3f2205bc00707da338407b8247048a02dc6d181e51b4903de03780e307da338402f8d9d1b5a06dca31914b22d244e409c8da5061203dc00989368273001c1f68ce1027201046d181e500de032c11b41399b3a36b40db83ed19c2017c03780e328c644c207bc309044d02de03780cb07da338412282371b49001e6d680b71b4a518c1818d9d036e01bc07183ed19c2017c3dc914b0e8644e407b8d9d036e01bc07183ed19c2017c003800d1b66040c6d08da9224a0e2c3868d9f288a4fe207bc3ed00de126c08283ed0512338205bc3031b3a36b40db806f01c603341f68ce100be463c1228db91b52040c6d98075a8c61ee48a581410dea45a4002801300e608bc1fe85d507ed01be0378db3016e36bc0da81a680df02dc6d7920501ee36c405b8daf090e00340b1820f1b4e01d46d281e300de069c14e83ed19c2091400387090eae45443e5825d066e130422484350a8a056c09c420f81ee36c4043820f016e48146d7420f80de069c03a8da5053a0fb4670824509de017c70d4163816e51ac6d740f7816e36bc24382dd1b7101be05b8daf01ee36cc037908a81ef03dc6db81a700ea369414e84ef07da338412281631b5a02dc6d7806b08ee11c46dd8db1011a331a037c00d016e36bc035806f1b7611f46d8945b227501be07b8db7034e01d46d2829d09de0fb4670824502c636b405b8daf00d601bc66340f7834e01d46d2829d09de0fb4670824502c636b405b8daf00d6003423a848308f636cc6dd8db1057244ea05bcd9d2386069c03a8da5053a13bc05b8dbb09020ca205bc0f7016e36ca07bcda700ea36941f68ce1034e091414e847309de0ff436d85d501ee36ec1078dad043e36740dc830d1b6d087e03a8da5010a11cc1f68ce107fa069c14e824509de017c6c6420f80ea3694042847307da33841fe81a7053a0914277805f2842363203ac075056a36b40d384ef057a083ca32924707163682107c3ed19c2091ca328da280eb01a40d384ef07da338402f800d041e36cc89d8db1010e087c6d7807508f20eb412380b71b4636ac6dd8fc5225e0a842ea8dad1b3a06dc373421f841e36cc034800d090e03840188db90bd6103c10f4075841e36cc03481a707da338400682291b6e122407080b7045a0fe403a8da3188a3f12116c48907da33842629447114108a61078db3034e02dc6dd945305420eb423c808709de0fb4670805f229645241f782a109de0fb4670805f188e1bd42ea8fc50666368a107cdb9034e083c2f2940a841f083c6d781a7057a0034a1a8339120d083e13485eb001a125448341a787da33846d48db9045a069c6d282af0bd60c120d3c1a71b6636a4116806b001a08a4107847708e236ec6d882b3011a0382107c2910452369c151808507da33846d581a71b6617a46d4822d00d60cbc02f800d229645a449c8303054e36ec159921501c2083c1cb9206854f36a41978da70546069c6d985e907da338402f8291010a1c5c3d58636852336ac6d4880f1ee908a66d381e305460fb467081a71b6617a46d4822d00be037c2378493092a36dc6dd9453010a1c548d88456834f36a40068db9045a121c1538da50522369c0f1840f098a069c05b8dbb1fb20cbc16d939704be08a43ab9151093908a616d83ed19c208a449c8da3060609fc6d5918d06690a9e15785eb120d0a466dc822d090e103c0d383511fb108b66dc822d054e0a4420c84c1034e0d46230851e852310dc6dc82a7045a0a446d882dd883222fa148c3ed19c2177c04382a7016e36ec1558daf09020fb4670805f05220b6c12f8f751b4e1c540f19258854f369c6d7832f1b660e9c16e8da5054e367216ec2dd045a36e40068e5b06a218721d3c2dd1b6236bc6d983a7086f46446d243a7865e0fb467091db0f7e45440f182a31f7648546dd8f75093a0ac48dd42dd9b5e36cc23983ed19c20ff42f4832f00be0b746d382df056236b47ba940d287d0b76116800d011a47cc6d28daf065e36746d382a788e60fb467085e900be36ac1cb8dad1eea0c24a1f9169127108b66d780df045a0b7c237832f07da338416e8da51b4203b424c8db3054e36ec24b8491074e36dc6d89149010e3e4ca168dac854f0fb467082ab1b560e5c6d38f75054e3eec21b449987da33846d080ed08de037c06c80d300be003405b921b090a50f46dd8db71b6206bc0439144874f0fb467080b7092238dc6d942dda3da1b343648db927ce17946dd82dd074e36ca22fc84505290e9e20c845f097a15b41e942dd9b720fb4670876f0bdd08b606f849905ba11bc06f83ed19c2017c003800d04be16d436582df0506369c6d1808503be090c6d28dab072e36840d28dad01da06b411682a50e2a43fc8d8943104aa0e9a2dac0df05be147e61085ec89330cbc6d783ed19c2308428f8db309321d6490a84911b62476c3e386ff0b6a01046d182830bd912666d783ed19c2147c6d98dbb093236c424785ef9b6e0a9c6d345ed87c236aa24ccdaf07da338428f8db31b7636e4216876f0931) (ReplayFast.packedGroup 6 0x122c262401784820774031826d008a02043ab80170e061d3c36e923d0a8e082c1748623023e42b22f7c6970a1517b65c8812713a117a631089cc8bbf4d1c22180e10b1a4c9a2e8c09320e609f22e2c6850d26366c33c45b5810a45c22d7c059275d119626a85210b0611941da85068aaf47f4735451f8b7638ba24fc6811ac5108e2698e0b00b20f5c1d9850a87df108c1f7849f155d0c3e870830e893f144424f84f98da641d224fc2db142e127c54244ef8c5a2532273c1cd1055133e726880b0b324a4a24fc201093a084462f449d840242ca237c823250d108e21183ee88af08041d84423884610ee1688a16886f136c6c544238fa22a5a1f7c59115450ec634192de86e72e3c18fc3310a664002184c84f0669026e7ab8f7306123a22015c02b0d86026c15c81c1086e10ec0458497063e0dcc2599220863f00ac36182b9038210dc21d8497063e0dce7378cae863f199436186690572125c22b8cae8057026c1d882b9038210dc21d802b06b606940ab86330af20c7c1c3816d068e3cac36a830d07de1a5c30f85af0cf246bc26484f90b6e126c08e87d106e6191441188250fe220dc2a682dd0d410dce5f790d717c50c7e15c81c1086e10ec015835b034a04441b9933701360ec4045869b08460c342d788fd063e1714098933e88471a6c15c81c1086e10ec015835b034a04441b9933712a2026c1d8830d0b5e178c28584f30672056c1e9425b884612f204dc2b9038210dc21d802b013645d42ab816d070e1a6c186895d06b606943198133067224cc4b5914f1291026e12d82b9038210dc21d802b0daa236404d862f08de187c4ba88d111ee3a044b5446f818e0d6c21b84971cc23a84368830d0a7a18b43178759098243641d4409b861a0ae424b806b00d21a5c45e402b886e0ae40e0838306ae10ec0b68f2b034a026c7e5869b00d64eec063811d26e64854015829308de25944668d4911dd11be46888f71eb625aa015c02b003618b41ed425b8a5a3bca04dc30d086e0ae40e0843b01163f2c1c1816d02d20d5c0d28f2b0762026c17686c31d761b0c35e81310a5a4dcc01c8eb9264616dc11985010976183c9a2409b8baa0ec407182b9038210dc21d838302da3cac2c88fcb092e1a6c1ab81a502d20cdc1768303011605f42e189010c3611bc224843f0966016499a81db046648240a19221020a3afc16d850104be0f641fc809b093a096c3b5876d22d21d2449c8ddb092a370a24ecddd1bf237f46758dc5093311cc374409b90a2026c380870722da1d2412d8d331a1e12560d581d288df1a6c99984579276484221dc1a11a2644aa21bc56b0ae23caa1d8c1c10572331c04583b11a26407c2b59174886b0b9c44d43f782e605e40df855c87eb139c34f43ef8daa240a1f6c47f0b2a0f9c625851a833f0684028819e87c7078c392825484131b9432b85cc822b04548c541f78b0e15ec243850c838f144c34184ad0c42232c8a790b11fd237b4726880526de07dc10484cd099e073c0e382c522310e9e74c924287473604877439f822205d21a8c051015d0ce629892288667186c14a849118510a46100829106010cbe19783331a6a090c78e4333848e0904698432f9e2e34bc1228f1486531ad4935431d8d06420a18dc65720ed0c161ae819e85bb19543288beb15fa0a9e5378201259e0bea148c8d70ba10a2626e83f50a1509d636086cd1e0909a602b804d02a109763108e5e845b4adc32342298c7e190c80e4227a63a185a10fc6d506b60e8a107c5271c1507ae13a917f05f506d63c39298834f0804538419d8c5e186a0cdc3c90072058e2e5815b888211aa09cc6b301ef1a0483d40c18c62066a05fc0f5093d01d602a933480df18f4248861a801f10ec006c62d0e25001e006830300ea36946ce800700de003c4228da324de369a007c00f000d0036003800f00ea36940038d9d00de00346d68da724de368c0f2819c801b01bc0818db300ea36940068d9d07da338400380c101c620e48bb8070816f0cd4354814c80eb50f4003400d800e50a400380c100de03141f68ce1001a01d46d6829f28be36a46d9828901ed01d600380c102b5003ea1c8da8800f001c0b18da907da338412280751b49001e00383ed02c601bc082800f1b62368405b8daf1b3a338405f8da502721bd4101911f28d60f742ea944d0615003e6ce83ed08fa11ec00741399b4202fc6d28d9d07da33840b1806f020a36a400380b71b5e038c038800521161754a30831a817f02fc03780cb283a0fb467081631b5202fc03780e30196003419986f50dfa45b43c08da70ed204e46d6407582c636a400383ed19c201d4a074163800e02dc6d7806f019a032c00691d91b7636e42f19094817f001c05b8daf060602fc6d2816308ee11c46dd8db107764e1a0b1cd9d00de0fb46708db3020636844208da8817f0c0c05f8d9d00de038c1f68ce100ea368c0b18db3020636a46e9833282c702dc6d78475063a36da05bcd9d07da11cc240847f1b66003e6dd800f1b6d01d60f2806f019608e46dc8c3f0bca0e7c6d74007800e01d46d280b702b7506c6ce806f01c6032c1f68ce1047a42246d182471b5236e408185eb1b6636843748dae8273077c8ce407580ea02dea318d9d00de36840d580e307da338402f83e280eb367403780e307da338402f8245048636a46dc8da30206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd541ae80a3074e050434486970d36068c58289f916ee2f7458a86b51b9d068e4ee906503461ad461f8aca8347068c4e88add127e2e420d1c1a31356478c4f341a3839a2cfc90b851527b105061d3835906aa0d7405184db0d9a05042af85790346277483284db07022c144d58add15962bdc0e686b525610e061c089f916ee20745ee4381987e1ad41c0880b100a20d449f8b910b3a401419c91e517c10e064e389e70d6a145495391e283470d641aa835d01460e9c36681412486136c2af81a30d8e149c107812f026a24e408e9335070242ac21e8add22e62d4221ec35d06aa10f44d59173138d10f633e8355087a2c145658abb039a166e35a8363242d10f61aa843d16ee2c549fb443d86b2073493f818d011e0a3415e93cb066a313a0d1c579140a2fdc5878ba916fa073434182e70d6a068c1fac51125a238721c0ce1d09b61b3402c83b526c61b1c99f86c10b962e3a0b9d0f1238d05061ae835513b63b041d3814115962ddc56c8c3e82832e1c33e835506ba276c2c68173020e1564760857902ae0e9c1ac80a30d6a0e048ae83f513a22b746558d95054a0504288852718a905064988b9f13a219f4423873f1016201470e8b91155217b42fc91b31c5a166c73381ad039605021fac0a3170e19f41aa835d0d6a202c40289db1d8215e41fa8b051356167428885151c3a2bda1facb8702ae028c21e85110a4e1ad43d481f10cfa0b9c37287e1101620d41ae8bc307ea279a21ec6b501460d541ae8b870f5207c433e838122ba055c6ca836105ce276c2c693db1d82136c2858e1d178627e421e89e70a2a17c45014bc38cfa211c39f835d1b9e31240c493cb177f023c15e828c970f0d741aa89db1d8215e40ab83a706b2028c5028bf7161e2ea45be81cd0d061ad40d188470a221cfc70e85f917c52b662938e1c93b7136c284853113b527765028b0f16fa2f8c40ec6b51039276e26d83550a12144405189dd0d4a20d456c8511074e0d541ae89db16ee149c61f49db8146276a56cc67d1d922b2a4eec35906aa0d741d380a3161e14443418a0517ee2ea45be8bbb039a1ad48aa49db8d6a219a4a6ce5f148924de1b193b0887b0d8c4dc43a7874e10e634984db0b0614ac28443a786aa0d7421c80a306b210f4565835906aa0d740518439087a1b0436683a716d210f44e3848d891a049c28fc65b10560bf2246c683108e1f8c8e2443d8d821b341d3843d13561ad42468af70d022c14252d2ff278912365678ad515a21a043dd8815091a2b349658ad70a3e2b62246c969100a1a0425385131c4216840c287cc887b10f41d3c69309b64b349ea852518220e9c211848d07e61c3a21ec6b5063e10f484b87a8887b0b9c34186b51b9e1ae485687b70bda31249ec838e88731b04427835506ba14cc25284390d9a10f434984db0d8e141c2c6922d27b624da283c4db0a0d20760939032894b10e434986c12596253440e40a38d82308c18f89db0b060d746108623014632b45e640a38d8e0d541ae8c2313b6163425289dd0d9a136c0518b8708aa490a5c3c69b1d824f6c298814d1c32142a051c6c706aa0d7461189db0b1a277434d84db0d9a4d8c365922d08824f6c0b98cfd0066009c0518619198e4c74195494d89b61c3c20e850a894b308c26d835906aa0d7461089db094a15e42c186c1063e188c916900515de2ef44a644a58b1a1a6c36393db02e6007c25249dd89b6170c91693db11f925365e189dd177e2e1c576894d0b3932b65de8aee992324ec5854c55972213a456e4c4b960a13a45ee4bbd978a277c8e98bc08e5b0b44256872c93b7308c1ae86cd1842188c4ed4aff95fe26940e68ad68be31b1c2f8832a93b7136c2ae91f90a6614442208621178e276c5de84e915d531265ee81cd13cd311e09389f8988b434c2fc4c3f938e2da48e98b7c8a0f141c2ae4c239842188c1ae835506b2308a0a0c4710281308e3108bc91746136c5ef89ff16f62c2c59e8127245a46ac0ab878322ba4e0a610cc1f0d9a0d541ae844109b63a741074c1f8c4618845e44c118d26142a5c7c4db26c6149c107934312662a8e2d18edc8a0f136c28349718ce2142a4b2c31506fd253686f84ec92772f7c8ea89fe9273168c76a4937a16e142a1fbc3f70ac5045e08b8178926704bc09a80388f5706a43d543398d2e0ce21b5c0f506d5241e0d591c092071a1c8d7443d887a304246cc3551a1523460428d84919b0d6c833443188f210c2465c6d51cc922fe04491f4917b171c69048a181ca4eda44fc5271ac1226e2428e4e821705fc08548998ace34a242ec0fd1e812156343925e908b019c94048438d0632b241cc3bb249920ae34091b6904b15bc8fb480f8ad64c623e2c2ef24f516062c08d568df3101437c47c180ae439a3d5c0e727711e1e22e8e3b21ba1b623b8c2631a011dbe02a83b508ba0f5a3b4c485117d0e561ca839b0d9d1d6e3378f428eb30ad411e47538d4a20d440888370cfa08223a8c7bb1016205441a86a10ca2173239ac5151c2d1cc688586a48e5b07346b547278a4a108a392c53b257d1c5e26a92568e2b15b4211421f8daa15c41ad8e6d043d1c367a286a08dd315c42db46e78a2e473a36dc63119851b4e31286e48c7f15b465a46378c064a6a276c12709d917e609381868beb16dc3ca814c85d347947648834823f2fbc0ac8a0480c7) (ReplayFast.packedGroup 6 0x2bba4e3c7830f1a435441f854d0ca6132c3508be293871ad450289ab12ca0b9c85688250c46277a4b2c9e70a2e276249fc6c1000e144436685b0911f1b0418f888e927312744e1488f81460d545b8884114862b2434185f5023a2de410083010f1a33fa2fac0070a221b3436085f490830d545228acb16f620a472f4831806a008c09b48298c422dea402c1d9060109ae34d826a8b5b053c0a9804b026d04e61ac835502721db440288290d821b341ae80a3000e14442d68dd5023a2d445d482fd0f0643544e88b9902b216c42bc854d0ca6169a414c2e305ca0b9c4808b10903b240438a931a900b170c09c80070a2219b436086cd27761fde84585b68efb4cac745476d86b22b7238ac3b3113d16b62698693258e304420483b30a124cac2ee87150b6e4214235459d971a12745234139800e04e428886cd0d8216c21b9c159024e31121b7c5ad080a143209cc579000e028c1ae835506b21b041b78373063e27445a88b9917222ea40ac8517170212dc5c4862302710dce05183550af20d741ac8372887b056426582ce86e72c7c4e88b5115ba2e645c885ed099605642a6905b0fe50dbe003851106131b3436085b6859f1fdc9d842b596224dfc55e42858d3a0cd2003c6cd0d8214b400385b684ff424c999850a84eb0dcc56d8b97139e0502135c50b26b60ad43ad426581a24c6c40241d99596271c0938b6882ef2aec4dc81271659012602d927880772e6456e8b910bda0502003c35501460d740d981770a5a001c77f803b06aa028c1ae81b302ee001c2968ef104fe0d6412f8049060614b473f8edb03be3b348cf81ab1e0604fc15281b78e46454412b404986aa028c1ae81b302ee001c296803b050a376413f8edb008a040c2c883590d9a1b0412f837f1e0616c47668587035a152c073888f02864d9403482af04d500ee1aa80a306ba06cc0bb852d000e00ec73f83031dee16441ac825f1dfe076402482651a5603bc3be8275036e04fc1b7872884eb3bfc78183191dca091451b8829143909960a18ecd1c7a03cc084920083b30a7c14e8f0306323b92024c35501460d740d981770a5a001c01d8e7f06061b34360825f009234ac0a185b11d9a4cb471e87331e0637649c68265087901261aa80a306ba06cc0bb852d000e00ec73f83031dee012478183191dca2104766404986aa028c1ae81b302ee14b4003932c807714b41aa80a306ba06cc0bb80071dee16441ac837f1e063bfc996829f06b21b0412f81d9061209d469582cf028639fc766803b009206dc6ec888f0a9509d612f80ef0efa091476d94651dc9076614f8ecd035a07620d9c52d04e9001e360852d0d9a16c429681b3000e383c296800706ba1b042ce815283b303cc16981d903ad001e0d9852d06ba001c42e8de2800f164429685890366001c1aa835904be06a4076876d1b924a143918729227242e48a890fd0e8e1bec0eb881d1c0e09fc6ff8de903be472412a8df31c2a0abc1c1481d86aa0d641d7838b1bd23854897837f1bfe37cc1818245228d1db61ae885c800f06cc2968591000e20c43b690b9250a2072418c52d03661d1c89c928506ba1b0468b859d1b911db62c8852d0366001c3b6881d9d0a06a40bf81d301e637241428ea68edb1db408e81b30b1214b42c8835d0d8206c40a6881d0b3a055c1aa835904be378c44781d301e6381c6ff8255233e385240ec1b1023a055c2c8881d1bc6223c0e980f31c0e09fc6ff81df1bd1207608e814d06ba1b042cec6d9104a247a003c831250a44e43a38007106206c440e81431c8e167407981d2903b0d7442e8cf28b3b055c1ae885d111d001e2ce8143000e0a14729459d99e60a146b741b3836614b42c8835d0d9a1b0412f859d103a06040d487ab0a961d1c021803d22724a14418ce2d0286345a40ec52d1d0a4a1439190b90e061bec2fa81431a7a20c4450844907f2432c9f448058d36448c6e341b386ba0d541ac825f0a5a1b0431f8dd51d8216440d981431dfe14b42c88dd50d8218fc0d9814310ba383c6ea81430a5a16442ceceaf250a44e43a387ab1e6906ce42e84d30d8e054c40281b30b390f8e0728e688367134c035850321160ecc0d985c30cf106ce0a9812f12ca0f8c49990f103650f8e01782f7062e06ce0d98dc91c2a37fc1f18df2836706cc40e8d171d0a00f49e9481da50a44e43a387ab1e7a3c9c1f18f22900b054c42e8ec1025e134c73f8ecd1bb206ac07388050a06422c1d9806b103a259449c802f05ee0c5c3d39364927304bc36389330f82348a40ec59b1e212016269859d9822227c19a459b89a6240c2ee85ee836706cc0d88eb487eb112c1fa443d9d9a39fc7868ef723f63c4a1fac47122990e9e2ee870e8653134c84641a3a24e05643ee87e322ba20f469d833e828338fc89340a3814614b436086cd2686028e1ac835506ba028c1d381410d36068c21e868907ea2c141948b7687eb0d642cd83f515b9166e366835906aa0d7426d80a3074e050434d81a3087a166c2ce83f582821a6c1ac835506ba1b3405183a70d12068c21e832916320b94107811d0b4d0ca635a82e707ea0ca22ced3411595166e33e837f0b3a26ac2cd8adc8b3b20145a8859d163d201633e837f0b36271c4dc859d8d6a4b8a2cdc1cd18a2472a21eca0517ee2c3c5d48b7d16820734341859a8703047410741a386b2)) (q (ReplayFast.packedGroup 6 0x5cc26fc62117190cfe3108b7e82e70544092884122f61e3441f878322ba001c051835906ba0b9c35a90ad0d9a1b1c29183cf25ba0f2c55185ad09be1ce44e68b95125a056419f836102e51ce631391e512522e142e1881c8b5b45ec3c5873f0f06435417386b5215a0d741ac868d206218844e68b9517060564877818b0b2a11342a744df963a189c58d44d9913e34640c383b30f8a4caa1fac531029e16b401984df02260ce499743a3800e2fcc3108151108204948b9436f8cfa404a1b2c68d23290b3e1d9932a8347134c3e28187841e227c1d9893282a30d5456582cf000e028c1ae8359024a0d5436686cb04be054456a836f15f22bc4265815911c61ad434e867d09d61f743f287e321aa1d0441e884718ca15340c3818b085a11342bc847b011e2ba423683a307ea05e40d18e3d15c2145c812841b19f1068e0e4851109b2068c1b28e2687eb137c84685110d490e8e0e4815927d2137c088908d0a22051c26c81a31cee0d961b286e086df0b3c00380a302a22be40ac88e506b22b544ae86cd0d8e134c107812f0a4e04d41b783a3106a0fd440e902f156d0fd6472895d1d72479458043a38f321fc49d8833f156e198484c91f886df23944ae836106c605cc55b415181462bf41ac8125059e05440e6876c82e704d4269869b113e20741d9867502e624ca0a8c6b50cfa43bc1d1873b0e821cfc3f0880d0f6a0d9c56e838f07220d8c0a88af71a322aea1b3c515224d0b3e1ae89aa824b17c4003836f024a06269708b04824b17c4003836f06ba049462589a2824b0dbc0518afd06b20dbc56e82cf06de17c457b835d04be26ac47a812502b20734352891d106a20f441f836506ce1ce43f888090f6e062463285a1072203a41fa488ba63600e42e589008be31b341c0436f823a1b34107836f06ba0d642f6436f859e047433e800701461b342f892dd06de049c445888f087a05645e88e5f14c124463108b2a911f0dbc08e85f10d9a4b74093888f0c422992447c0a3023a0b3c2f886cd25ba0dbc093888f0c422f42447c00706ba1b2c44782011921223e29890fb0f1a20fc44786530d41223e87d878321aa05642a685510af210b4851861a91171ad4414cbd7093a298a3e6c1cd20851e5e7bc8ff504823eaa1b7c11d000e0d74366836f0a22382c4fc851513cd0dbe1ae80a313e204741ae86cd041e0dbc4f345f181460d742f88797024e0dbc4f847978d9a0474107835d13ce028c366811d041e2f542f882cf0f2e05640e682e70d4a458c41a883f03e21ce43db8c7f177e0e423cbc00706ba311c00386cd023a083c5ee45f18d3a001c366811d041e40122a5d381071d10f635a93c50f521ae415e81f10e820a340478c7e862f12b480142cf823a1b34107835515960d541ae82cf01460c5c09389bf06df132c581431786aa0d74366835902720b3c1aa835d137a001c5b181cd147634fc82142cf8d9a0d641aa835d0272028c003811d0a22382c1678b6316c226f40e686b314760c5c16893ca862f0d541ae8007059e047436685111c1618845b242cf8a2a27040938ac482a315e4321859e827304744dd8abd024e083c5a2411f8546078c12b40f7866a053a003c0a306ba0d5412f800702720c5c07b8151059e047a175c2031ab50b3e36086cd0a222dc408e8dd520ca1e5c21e868d06c60bac2f889f112ca279c2658129059e37342db8591093612dc4ef8623242e152c3e642cf859e15e41b745f1823a375421e83630be220d4817443d86c6144436686c113562bf457b843d0af216c23fbc491088d1e5e08e8dd5161e2f8c0938a04823f03dc09c815106c60bac18b80a306ba1e5c58782fd0f06457408f93b08f2f03dc09c815101460d740d9868d06c61a8441a8799276226ac0ac8afc83671a340d9415181ee0d5418b815116fa1a348ca8aca82ef132c805415186aa0d7408e8dd503b103de07b835506b20d74051800702a22c6436086cd0a221b2c35a8b3513722aec488817702b20b9c8bd90ad0f061e2c86a915d0e7e0cfc0c585b10af215342a784cb085a11349ec8b251a1a3754097861b0792379a18bc0f7000e1444051835d06aa1b3436386c1062e2c640bb87970b6105de08e8dd502ed1e5e2c38579157626e459a8159258e1a4c8bd878321aa15342648c11261a08fc1d38f38862f04e4051835d062e0d8c3fb89ab15fa28ac0ac879727611fde17587f7132629bc0ac93830f36434417e936b023a375453347f786c61fdc16890971fc11fde1b185f10f5e45f22f8c2eb0f0a1e6417e93b1023a05646ea888e862f028c1aa8b7115962dec3418a450402475c86888290dc90c261688a3082a303dc09c80070a22028c1ae83551e6615e40a88ee91242243c4a4888b12aa0d8c21e4151800e14441aa80f7004e006c1ae8151023a04dc76e8921121e25d447b868903670bac2d341518366001c288806702a106ce1ac833501ef001c28886cd0d8203dc44f87f70d8203dc31f8587113e001c28883b31baa04bc34d8edd1a1a134c1aa81b3063e0d6436386cb0f8a00e499a80d1195e0e0c2f88675061217f418b89918f2a054a49fc2d1132117d61c1935c81ef03dc08e85f4911f2f540938afc81ef028c1ae86c1063e223c003893f0af2270c07b8bd517de0b7457e8fe326d503de35a8159138e45ec5878af70a2e03dc3118ae7104a) (ReplayFast.packedGroup 6 0x449a0c5c35903162b721a0c62110ad062e36086c706aa045c0c581b3000e028c1ef8340836706cc9ea43df8d820f7c18f8a19144a288c50d81cd02b20e8a1efc6c1063e0f7c201c6b30d6a2b0a0d9c533063e1a4c2698c1103664c3420143df85a2104c1ef87af07220e340e68363156d0f7e3cc83df087a2be455b8159126d10f616881cd07221ec43c98ab919de2c1a209c2d1158a2b040e683910f5e25a43108ac68807102499543df8cfe1884764434186aa0d744ce8117134e062c360897d05a20c7c4cd8363082633ba167c3631b7a33ba0d9c69309a6068e2928508831704945874117824a045c5878359024a045c5d48125022e0d545be81250146045c5f781b30146001c092811703160b3c0d190d327a1068e4ae895b17d2056418b81a316710c5e86490cd126d0b3e0c58007024a028c08b81b306aa0b3c5ba8b6f16ce073418b87af07220b44521431789961f7c27542cfa2f61e2c39f81cb02b22fba0e5d02b17ed062e09281170366049c2f88be28283083c5ed41178366001c05183590d9a1b0436582cf0d660d0418b81170282062c08e8127259a20a43668359000e06cc1678341062e1b0408b86cb014605040c5811d259a049c0ac8683087a07163108bde8317056420141418d2e056417386b3259605048bd87830f16435439f90ef0316023c0e28a4b093a2e6a0e2c5110d6616548568f630a9a153c264842d09be1c9c284908f08d9045e18b834103660b3c359800701460d741aa83590d9a1b1c36083df022e050608e8127259a167208bc11714962e6c10086210869045e0ac814122f61e0c3c5915d0e7e36548778361038a072c5c885332002213c34b84d3259a30442cd81431a4a17ac08b936487bf0b3c0d9831702b20d0400383df0807100c869902a8807056435986830d820c7c8bd878321a2457449b872d166d0f7e16781b3062e05641a080070d9a1b0408e8127259a0f7c18f8b2914c60d8c4248bd687bf1b3408e92cd068206cc09382cf062e056434186c1039a0c7c21e83a312210c5e1a081b3059e001c1aa83590d82097c1ef84a5062e1acc20143178d664b2c0e686830b3e0c5c26c86211481167e51c849d16ad12965a486b325962d0c2568913122a1a0c5a58621093a211c6f6907d1c9a20240e281cb05424dbc3bc43df86820b3c359835506b20f7c5a5849d146d0f7e1a082cf0d66001c1aa83df080728fc24e8b7287bf1b041a081b3059e4b2c1aa81cd0d662914288868305a2410c26787b50c4220245ab8513095a170c5b2859f120615e49cf434183660b3c359800706aa0d643608341158a2af41ef8a1b158e0b4433f8621099d0f7e55e81cd25962afc26c8a1a86830b3c0d981590d824b2c003835906822b8c56681cd07460c7c5594341859e06cc00380a306ba0d541ac834115ae0d641aa835d0146001c0d986c1059e05641a08aff07460c7c55c434182b21acc36085ad06822c1433f862109490d0634b85110d5619fc56a85130c4212b45688ec90d721b9472684d31822166c3e487a110260f7c17185d308061dec1a045ad95ba056436086970d9a1b1c2d685e909a614949668c1127aa43cc2cd8d250bd6045c76d8ee50486050c69545e98cfe1acc2f48af1099641e2396c6210dc917a639685ad82b21b0451281cd07460c7c50c43a386c6439449b42cf81460d541ac82cf168e2b4c52486b5093a2e52167c6c10366001c05183550d9a0b3c965831f0b5a2dac5978a6917ca0d8c1d145ad839a16b45b68a6b16620b44854827307022f422d6c683039a18842d68a3d258a2d522d6c6b5278a472c184c36306110b3e3608ac315f21ad418f8ab506c62bec310867f239506ce1ac80a306ba06cc4e489a1024a27bc1aa89bf0d82262418f89b106c60e8c4f541b3824a001c1ae86c1059e06cc18f89f6838f0b4412641b38d820d541ae8125059e16b435981b3259627144fe8621201e1ea20d9c6c106b20d7409281b3059e16b435988710bd22224443888513ae068c4f281c713f917a6360831f059d068e36686c7034516b618f89a889b30b442568d6a859f0d641aa835d000e06cc16789c1134626cc1b1898b13e60e8e16888c4859f0d641aa835d03661acc167899d13360d8c4be89a505a2188496c42cf86b20d541ae812503660b3c4e289b706c61a0c359893f21060b7631089fc859f1b04366835906aa0d740d986b325960b3c4c082e705b90b3e359835d06aa24e4167833f893a26d216ec98510c6217c4c68621038e42b496a8986859f0d8c1ae82cf13aa0b44256838d0f664e143778e7a859f1acc24e41b38d66267c0b9c9830bd2115c4e64151913e0b3c68c412582e6054442082e7024a001c05186cb22f61e0c86a81b3067e169c329868b05ba05642a8842d18ce2fd219fd17b0f1a20fc35141b3800e0d744fc8151024a21048bd878d107e1a8c0b9c15110820b9c35a8125000e028c1ae86cd0d8e0e8c0b981b3067e16b426c92dd079642b43b687391102189c43a476d935e189c4da47398a462a8c1e383cf025e222a26cc4d310e221cc26c89ac8b5b45ec3c5873f05ce1ad49e890ad0c422faa19fc151024a21040b9917b0f161cfc1d180a30b5a4f4419f45ad824a05441d1835d11be210417386b5215a18844f1433f91be2f520b9c3a302a2210417386b5024a0d6485688df067e))) (q (q (ReplayFast.packedGroup 6 0x9e33b85ac8037468c719802900d6243c10c892f01ae031c034806700ba009c22482df0142216c43b8945114a006c1688621065e40bc346870d039a072441f84f108ee1edc258838d0fb60da467b40a18796009e2cd8285121e00a4033859b00d6006c29c814d023a0cd4050802701ae031c16f85430a79009e06b80c705be01a406a88e711522584172842b18ea42b200dc067004e006c2f489468a8700a4487859b00ce14e40a6811d066a0284215854310d2220c95e88608a8724bc0e6895d0da215b42db849b0a8617348c98657115a115c4754543925e2064408878d1046432432682d1112914f60348067065e22bc77488a488571884311893c805300a42cd80d508560cd4050c603014110ae035892f0cfe0b4445288ad0e2e0dcc45340d5925e0b4445440b786ba10aa035c0d50be2243c2cd892f00ce01ac2e086850c061a9c05b811d059a0b4444a88ad112222a486490810b761e2445188151c5d10ae0558631052d01ae272806b00ce14f421580d9096e4bba29ec59b0a860cd206cc5a300d614c476a8fb881ab17c4014c5310b8201ac745817d121e24bc06c80d701aa031c00d80290d263a8416f850b0b2214f433b8973070a18f42a482150b8a22c4035806900ce017419782211d223e646a98f971f423e6c0d5848101da0da40438f868bd3150c2f445f18a6213940338027003617a609b814c8ba7189c39a45c1866a166a2d6c06b0b3f14c49a9454d8a7e15322cec1af03a5166e8d185310a9b019c0a940a180d601a434880a08a9716ec95744e3848e35720e0d0c5069a19d417681c123e24dda26fc67f22b5136625684ab16a5133e41582fd0cb619848ab44c58d2a1c92233c04b00f90fbe1f7813e80234f8c0088466895f1a6c2858e8b0cee12967e78e5c887b138c21e4469867213748b743058ae20c1221ec4e10071104e50a82cd14a10fbe2408ce287470134915438f87ca037c09c43738d66456a1b1c4690f590d1e0ce849126ed0d060298214867f1ad45be4257854a095a18bc62f0b96185a188c355249d0c3e20a944b0bd600dc25780cb04710c260de834727b50b761fe8f4e859f032406e84c4856b16ec41042758b92172c49942739ba21a7a112c6871d49088e1a9834883ff1df485141cb94e206cc5f941b7a46a28ac0d9c1fd03fd063602783da8317136c2844177a0be0dfa0b9c0d3088615842b18cc70ce61872038c03f01da01c20a0c0850536452a09cc103098904961f78a9e8247460c126411b82362f1c3158aac823718a43138a9c822f080421a40a385e2046a01dc5cb03dd001e1ae83550d9a097c0038125022e062c01d8123027227144448a0105ce028c4f2820f023a45ec3c1878f22ba05cc4db868f06c624dc835831126fa4a141118225036d028e091835506ba049409c89c50d6a001c051818b0d0600ec4fb814113de492449f84ce8283048c1ae812505ba04e600381250146048c01d818b022e0d5409c8b750d9a05dc5ed818d023a05020c6cbe902b2256c18b8173167105de5f48159024e4dac3c5873f039504e609280a3024600ec0c58355039a04e40c68177208e29b20c6c1b302b200ec0e6812502460d545219047031600ec09c8127039a0c040f8934b0fca1edc3a08391177e06320d9c18b0272049c01d81cd024a028c09183550bf21cec86887e1269605de9b58b6e827304e40bb8355024604945be41778d9a001c08b81230076073409280a303160b9c0bb8bed12a629b40b98b330d1e08841b1827482ef00ec0ac81cd000e049409181170d9a0e8c5a0897902e7054439c820e827304945f181238076062c08b83550d8e1b040d98123027205cc0bb827316d109d6187838e84e71b041ac8355022e062c01d86c70366048c09c817302ee0c7c0e6815927b2152a0bbc1cd06e6049c265900b024e4324180831f145a08048d5417382721acc01d835d0d821b1c1aa81170366062c18f817702e60cfc4bf417782ee261a0b9c2e50d66132c139827502e624e213ac49d13f509ce4c7868f068226320bbc49d13c504e601d80a306ba1b041aa8117027226fc4f68989063e26c40b9c36319de1e4c3d8917c8273048c36086c706aa045c0d9803b014604e45b08bd314c20734360831f059e2c9a09cc1230076073405186c106aa062c093831f027209cc9b587850f5e0c241c74139962628f416890a88247028c003835d0d821b1c1aa8117036600ec0c5812317ce2dac53489e9179e4dac3c1878f19de0c7c59741238d821b1c0d98b770d661b0409c89e113ea132c091831f136645ec4c587830f1e33ba091c87f10fa0b9c341812902460c7c4d9868f06c6262c67787910f261e143cc882f0f62475c83585c10b7e1b7c3b58ead071904e6360815902722f6418f8b2927061e6c531879319dd00ee0c58117024a001c051835d06aa0d6436386c100762d245c989cb173a06cc5c58139a6d6049c0bb403b8076028c1ac8b9880770d64092803b022e2e94359818b0d06456c5d0403b822e00ec1ac86c10d8e0d540d98b908077132c359835906ba062c08b83550d8200ec09c82b504ea05ca15acb4d063e2c445a582e50d1e0d0213ac15906e64dac2ca92d70f0504e60928359175100ee1ac835d0146097c1aa812509ca1b34360803b063e09d484f403b8272139401d4139937604e415a83dfa21a) (ReplayFast.packedGroup 6 0x22c683488b0921b188c3108bc692171b4435749098d661ad45b748ff8b92229485a863c91ef10fc23548f5891e18622f9c4430be523be35a8b7a91d7189431186211535239e025909a8033006428548e5a51a0df2300c6970c9a1802471c10311bf122426048db837e143227fc5dd09fd23661d990bc91ab170c48148c5806a0f62458cbab09562ed2456c8ad1aa922be2b688e0915b3e941fe8fa8915301bc30b48a7914a425403785c92169229630b8619011a035a271c4e31fda35341228f6e89c73e742718f5e914701641ec489981ce4442133cf571bde099c7c8489581da075a448c7610499062e34d852d0315223e3128fea9117145c27444b9815a12e42db4889a4822caa104c6a1106a20dc4088208910f0224831488583e23f9a32ec65d09d5220e0448294910307c47094465879611922e0c0890b81168e1228f288183168c060487f94164f5c0fe8a7e85ff145417f487d86b24bf2194c52106511dc607287708637193c18d487787f23e3a42dc0f510b5126607684988dd31b5437447efa2421fba43ac621232505c61aa817090e716249b348718d063a52199c3330c2d082633f820890d3017c89847278d261c9a2fcc0890bf1177e26d85de86371adc18d486381e6510205fc1af017d1556121855490c318bc9d544b58a5212d242fc5691d39216e2398c528f531ad43d448398d2620e22e6d0510b99215e906885580b20f6a427c6bd0d820a3a229c08f08a50b8614082e090931b542db4847944a1454510477d8a6247a229cd20b07d113de29c877d09ed210687d91d7162d20f65f0851517e92026404828e844b18c4112482f8b1218fa415c5270f211e6e329820e8abb134c2b3855d0ac61e6c2c693da9053014c02b81a4900f15c436a8806904b1534989481d84720abc14748138196037c261480d8d6a2da2404d1cd0525096615782588fdf14e43be8e1c8fbb0d6c94f47c9829e054c025919a8f8327fc557809317911ece02a81a48f371a1c26a86788f3339e401c437b86f20dec0704793800e0a523c8c5730f2213dc1e486528f230f441a5478fa0ae05321a0c28f06820a4a2e8c62b0ba11e0e31293cc8efb0f1c329453f865a14fc10f477b87e6227a3bcc35526f11db62b9820e8317160c0c5476b8ade16da3a9c35d015615dc0d0473d97722b9c3108e5f14b51ce639c8bba87531b541d44739818e2ee4590862122b1087e80f821f11951cd631c863b01c11c9633f8ec68dbf1a1c46d42e98cfa0ba22a8c7ef0aa10cf6065833c85af059416b43bd9c2200f407283bc845b0d7411644afa4720a3a15ac8d70569006e00d84ae887b006c21e44a580361292234c01b08d109d600d8274830f006c0c346cb8036222a34fc01b0f81194e00d893282e7006c0b94265803609920bbc01b02ed177e00d85de843f006c10f411580360452326c01b1d7101d600d80748c3b006c9cc45f980364ed22f8c01b276517a600d933c8ba7006c88945cd80364a8a16bc01b05ad170600d904e8b5b006c42a45a380364cd22cdc01b267d0dde00d83768967006c259454d80364c6a2a4c01b25f5150e00d92a08a7b006c94145358036331a26bc01b1b25038600d80e08073006c01c434b8036135a1a1c0d726ed0bfe2e986510ca6205c71742858a2a210a116c63101560a520e0c68b1fd5066e1aa81c082e349a40ce40c78d662ecc11684d5126a2d64063922d02e2006c1e8819a818f1acc5d9822d16b22eb417f8bb7097a12ac1a580c7219e0d0c29a40c7975a031c1428b588a6b2ee45dd86b3176608b45ac86b7219e499c288875286970bfc25e8bad176e12ac3598bb3045a159c26a855d24ce14943078cd485ff1acc5d985830d662ecc116856709aa157429b9266850b23644ec8a99012602d4616422d97622ee41e9822d16b2031c3598bb308820a1446c8a9913b2196c35b865715ce049c1038dbf05fd0a161ab834b25d908b6359843717650866339846a818f1acc5d9828508561acc5d985350ace13540638bb7043224d45ac8bad095614949338e1d219e158c08e805913b2055c0b880d70e7a08b229ac2850d662ecc1e9842b8c5a11040ad86190b860c32142c2190d662ecc21b828511320d0e2929266850b1acc5d9843707a509463498508845b067454c40c78d662ecc2c186b31766159410c86d1018e14d42d840c78d662ecc10c8b59018e0d0c66440c78d662ecc3688685018e0f4a10cc6b31766196c3278bbb0432144411690051c3a04742d38ae6845b08b43598583176508b610c85110d662ecc1168251200908b610c85110d662ecc1168bb104a3135444c8d8b24cd08b63598bb309ca37c41e9421997722eec35b87528393006c21e939d0071036633c80d78036094206ac2d10459031e2b4927480bb18bc367401b80361f4402e88b0814340a47d585d7207d01ae33b897080bb468c02e80d880d30904605405d80ba01a4486801b0daa235441288ff0c46397c48440698a9a0cb400d405d8a7e242c08e8975205e20d43c290c911ed00a61ab905c804f1514223401b80361a6c2cd801b066225d40148973125e22c416891e5107e1edc8d1801b00d20e341b08027065500a64b5892f11620b44458859b003600a4198892f00ba23bc100838d0f5e019e4088785187a208202ec8b10c42397c47b40298036468c03483611dc2)) (q (ReplayFast.packedGroup 6 0x23121e1c3c3088d18f634a890a8917122c31e447f9f4a11fc7d645d1a33e0a4a2d0c2d1059a2842163c2c70ba113560e685a0843f0f2c3f784d5004242ac488414f8a5a087c0a741878ada061a1fbc56908820fda0a8c7c102a1218602d8038908718947f892b4902f1a0c51347c993fe2c2c0938bde8f8b4cec45345f58c5e111430d437385b6183c7b8414f829e0dcc6ac40d3a6e6034c06880cf011a022c299831f0d7e1b049228f4d0be91e0e33f87828f83134c3e281868947128c1eb435b86b6029a2e4c2ed26f507fe2e481fe8f07231c32b8659102e173a38bc35512291ba619c846904661d6a339c6310506028a1a5c56d069513de38b92570ce61ba21f8cf891da109ae9c2861b0c724cca132c26507e209aa1a5c34b09ed1d4621f8038839315ac97c81c885af0b5c18847318e6a3c3a053c131014d1cb622092ec8dd318bc30d861709224cca36fc03720fd17e697883768bb3084405941d986aa4874a1788f7011202a42a185cd1226076229fc67f0e590e061c083648a6f170c0ad42098c420822142c441050a05c228fc67f24f90ea69c2863b1239028e05183a917910dbe179803a81470dbc1d4853f0a6e188c28f831b023a1a6c269896f0a4e227c68c8ad925720ecc0df814d0146013c365451f8a3e176443083a9016619f44ff93ff11de472c5f945d98a3e0ea44ff8aaf01262fcc0e685272512047470e8beb0d661e0a29fc36f0c4614dc6ea811d063514de1d48b0a86df188c1d489ff17be0dbc585451f81660ea45d144e9800e0d7a229c6350bb10ea61d4862109d22bba21bc361057a1bb2215c54521250ea631382098cfa0824328864f1d8d0bfe31082fe86e714dc4c8414f8a5a232c3e4814f10921b341d4436f824e0c6e1b7864f0cb6169a17fc62315d50966122825885d319fc1b942dd8d023baa165c6b509bd072647381c8850b10ac21b425988e60b720b9c0cd02e5076607d85f88367096419541179112219a059c28508a618842748453050a06cc05983590c4219f408b86b51cbe29c48308fbd0f9e1bbc165411788a60a140d980b305d212d408b868706b215d43178b77148a12ac10081d907c23ddc7bd8419097907663178297011e230208bc31b03b2297c08b8b5e83b3076453382ff14e10c6e3138a5f178a2d7c5e0820126010ba60d98453050a188428f831b129a397c35a82e914e225848ac8a790a3228d43bd8a5a8a3f2184059431b977a07644c98a6723a629c20ecc6271cbd06ce2298285016606cc18d81d925e618844a686b51cbe299c8cc813b0a3d076618d80b30366114c142862103b113a672f8a5e83b3076435a82e71cbe264c6e78a6683b329140ec82011a8d114e059845317e6307c2748b7b0d6a45644338feb167a146428a868b17722f7c3bd8bf889d312d44304453850a02cc60f831b16f61ad417381b317be373c43390ad13fe04ec979431b81660c6c43042cb8c5e0b2c2558452896b18bc90e942f119a022405282d706ee0d1c33a80d702d2431218dd01f25e619ac33384e8850b2c2c577831b050a2c1417f92a8850b0c6c58580b3050a2bbc36a862f0dbe2bdc979862711f60b543988511096a1ba2274c62f119a4874a1783470bf20b5a18dc31b016506ce34381b286372bbc58586270cfa218456586b50ea10b5e0b888530ef2124416b42858c5e25ca0d9c62f115d02ce05981b311d63d6c72f8a1682670c6c09941b3816628ac0d9831b11d604ce33e90af0636173c3288fea816724e44758b0b14ee2abc0fc80b3050a210c2888132850b2c2c34e8bdf065a3dec274828517e513a629f860e81672abc49c8b0b14ee07e447584e912e202cc5f988430a321dec5dc40b3927213a43e08aaf161629dc0fc80b3065a37924b8caaf14ee2c2c4758bf90d1625c2059c0b31ab113a64ff8b0b17be13a428b88cb1771254e16482ca9273254c49c495591ae42724a9c9550366261418d9251106a254a4c2c1b3063623ac8ac8a8a92ab2c2c59e8955155d254e3508f5b200d24e650b8a771eb628aa25dcc6d1912090c60d4105897601ec082462b927218aa473c08b011a158240ec95310391ece09887b28bdb17b456e48e384660caa465c32d07e91ba637488e3119504ce19681330fba349c0aa47dd8aea1f720a7c14f0a5a239c0a9414f8a5a053a4c1c32d02a525fe99d88a891b708c4454417b91b605ea28fc51f06dd25f6093900b26fd25d631182ca88a70af4229829692e70d6414749718d4220d43c2929d0cb63faa4b5cf791af6091c7fa496595ce12a4577496190ce257635a8a4492b746941f1486190c20154a17495583f2384a4a9c231095d2526311936c9273189c3148a0c8c5728443158a5c8b0306e42c044139272104a2eec5dd1d15251e04480c501a23b124a2c81307c9047e8a39153023d24fe05985b6927b41bc284493985a224e2170c05305c124e61648a94926f18943108a1089cf0b44273493585921c32499c4b321491b9696986e4925f0af48dc492d8c42189454649298d662fba490c67f1e1124561a78915073d24761a48385122b0d240de834e91bf18943108aac8c23172c30848a591be16c2308c6111149244e06f91a89113456444448c78f763fa440a88c691ef172447b48ff8196033431e461181ae184406888fe92234d7c14745078b06141a487c3f10a1d) (q (ReplayFast.packedGroup 6 0x3ea407182630892112c7d383b519ca093c2a28edf030206a40ea815f021a3a4a0eac47300ca1664896923f24461d0c16281d484c7004c7d484731e3e03f47d580bd0132216c3eb87d522921f2c3818e4901f237bc78f8cf11c96038c064809704c605f40c08545021f0e7c76f40fd8902107c07e810e890303f47d28f1f1aaa004c12d8fa888fb3b7c218cd091f4d098e07180c919e2025c2188262870f3c7c12dc4991d2503f627e80bd817a3eb40098fa9017f165c78f40bd9f5a02f47d2825b1bde3c7c040806500263ea423a809901c606bc1c380bf22961f4c1dd84b11aaa11242258fa7009e3ebc21080fc870f0e1c0d780131f5211d404c80e3019a0eec3eb87fd096211242258fa7100225621ddc09922ca228212dc0bd1f4a3eb478f81af01f63e5403280131f5211d4071825b22ca05047c8425b9e3e06bc07d8f9500ca004c7d4847501c63e440a083bb2292096a1ddcf1f01f2355404c83a78012104212dc09900263ea423a83e6817b0e9c7d6825b017a0e1e6aa80ff127a3e5205ec3871f4e02f40098fa908ea026407183bb0dea1bfc3fd87db1bc10eee04c88a0870f004c7d4847501320e1c3eb9165127a3e5407d80ff090237ba1c3c09900263ea407184b1089637bc07d8f9505420e1a12dc25b074f37bc07d8f9500263ea43208fb11f5e178c47f425b80263ea47d684750132038c0408e9300c206e412d43879f6208fc7d7425b8f721ffc3e9854509621124225825a8133004c7d480991f5610041fd8d551f4a3ebc07f823f1f2a19047d842639c96046608c8fa6813302647d7425ba1263e9a04cc25b047e096c1fc80131f52038c0668c791f6211dc1318fad0e1e0ecc1d384ff0bce3a4c03081b9013235541dd8f9501f637bc78f80810b2e103472584f300b24c241c393e91f4605f4156886a881b061460a8d5a870f032406580c50a8615341c343bb9f62004c3208fa88133004c7d4847701c603fc07c8f951bde3c7c1508081226e026214dc6411f29098e27e825b87f2004c456810f9f4a040e03280131f5211cc78f80f91bde026438180ff1f2a3c7c07c8def0102038c7c8829b10d246b207ec3b507ad0266027809908963e9c1da8860813333c40a28e4a8027038c08180fd02023e546f78f1f1aaa020401e805f08fa3ec400983af00e60f8c7ab83f910d2098c98b933101323e9439087030c1e3e4443d829b1f4e11e48d6409988fa3ec40818f950202355407e8def00260f8c98b803d01c601cc131933107f2178c299860c802711f47d881011aaa3c7c07e8def02063e5407186f722ca1c0c00983f910d2098c7d589391c96026408784f30766228a087cd5500be11fc45740999aaa098c7d5803d0b4a3ebc12d8449021e0262131c3ff04173ebc11f8fa4823305f40c08edf022216aa087c2631f21004e009810102a5004e78f8869125e004c7d381190c01004e0818f9501fa37bc78f81011aaa11f47d888691272392c497840d1d261bdc3a787030dea080c01e80cd018a31e41dd83dd191e42f427d810f1afa458408980130d3e149c29688a71eae295452b8a59247a09b48e9820a82333c7c07181031f2a04046aa86f500be046449ec29b1f2124e637b8703030a1dc47c8492f9f4a1bd410181011aaa017c07e8def02063e54497847908fe3e9c2d28e93250a39bc76f492fa2ca22be4578f908c0313f47d644819142355223ec1031f2a0a840808d5500be03f46f7803d01023c7c071847d1f4a12043008fab07fe104437a88690f711c8602d803d10c23c6412f80990e42112472584f307a5180678f860110d306ac749460188fa3e9424081031f2a0a8431981011aaa017c07e8def007a020407191ad0e0621a420b81011aaa03f46f78f1f02063e5406293171a8a016c43080350c021822430c3d70b5e11246788e4a88fb040c7ca82a10202355407e8def007a020478f80e3019a031463c8405076642f423e84fd09f63eb47498483035e21a46c18d45020e42ac430447d880a03341d990bd02063e5415081011aaa03f46f7803d01023c7c63c892f1d2624e423e8fa708aa42142c184bc927306ac1d980e3018a21a46c18d45020e0a2c430492f8202355478f8fab02063e54150805f01fa37bc04080e301923eb42ca8483035e3e1c3ff817d0302151449e8ede92371d0c077859905a2075a48acc3b0d9d23ee0b688fa9223084416d8f70921707343db8741072224bc8af48fb83363452267c681099d239e47f909510111f8e317937b0cea22a232ec7e30cb921ee22a90850ed212f46c783d3275a250c728486b81da3e1a226c87b0e690afe15b88a8849f15649d041f58e0e113423d808701ce1c8491181d103ea093c15f82768a971a2c2a591e48eff21ac473877f24e62a0a473ca750efe2ab22a0c6d10a81238e31292b48cdb0b241108eb7253116862d0866c8cdf19dc33788e28cdb29341648a92864b0d5470f41b38cda19d40d9832491b703b403b48cd8d364dd200bc1dd002e09045d7487f90fe4f5c56b81f91525232e550923b15e5231e044808d08d91cb628090b68dcb188437242198882086439642b5856a429a462c683123523060038139052d0a2e28185012155014e0298fc31a3e0a2c84848af81d20502113c8db044d229e299884c911343748c287ac860f0a54183828e81bf037c8f047c1803e) (ReplayFast.packedGroup 6 0x3ea407a81d30e8e1d348b287db01f63e9403284731f0e04346aa88ad11b60aec08182c31eae0b847ca410d9f5203ec7d284731e3e004c2c8817d01ea05147d583fb02fd03ee00180fb2832355207dc08b1bde3c7c0c78edf0352004c2c8817d1f5203d40e9874d0fb61d1c8b281970ae2000c03680fb11b60aec7ab91ff231a040c1708d7d0812183a081c44908ba075425840fb87663ea41fc84010b5e3eaa045c01302fa164407d8d551e3e022c7d48103080214b47d5410381ca228408186fb1f5a1d242ce408b821a3b7c0c88f1f01f635540098c7901163eac27984170b5211841e9408b811603940be8591000604640a08fa507fe228437b86fb0e061d240e9938f035a3eb47d184d71f221dc47ca4141880a3daa08cc03d01ca31e42248461012e42443838fad0e924e3a086cf1f01f6355401e80e5011e004c2b8817d0b22000c0ab87ab03421d1c3a286c122ca44e438188a1012e0fe42248119114a004c2d28fad1d2604346a841198ae216dc2d984fd115903ee78f81411f52004c08c8003028a3eac0be859101f63e941fd847302ff3a4c0afc1ab092a00543a140fb881603ea0a0c003028a106c07d411981ce3c7a089c8a101ca134207ec44b1bdd004e00980fd021f10847d74105903e3e5200ac7bd04060f9c00a916081fb03f40a9410381ea00f445086f70df61c0c3a480971e4a1eac224847c81ff10247d740fd8a62004a022c60f1f5d004e07e8fa5002605146aa80451e3e3a4c24c84bd1f51011600980fd1f4a01146aa80ff1f5214cc78f84631bde11547d38faf08f20eb489f8d5501ca00f422480590f7e1c0c04b817d0302406476f40ff81fa03e61c38fa4802703f47d28fab01f2355407f844900263ea478f847307fe216c3eb914922ca0e9c1f3401388c611546f780131f4d03fe07e8fa507fe01140019369076a3e9c00993911bde1f0c3d6818f0e923c7c0be8edf271e06a47d68c93097e3ea207ec059008a496a07dd05702a501162938153008a03e60018466818b000c20084671aa901162699257008a149c7d784091f4a0f2c1fc8fab1f52139400183511bde0f1c2108d551c52004c85c87eb1f4e146c2c98fad049e02f676f92851d2501160228003017a121426140bd817a0fe402280030df23e942798fab09ca3e9c0628fad0912130a062c3ad07da3c7a05ec4bd008b000c0228fa5090e38c205dc26d12b5011622a8fa708f2118c6f780650a4e11247d78f1f1d2606ac073800302a6431c2508f571f2a0114136893d229902669428ede80270ffc1d68479210e2282008c44b1ec9001622483d2800700146f780f91aaa03ec7ca80031f5a3c7c0098fa90132038c7c8805f035e165c23a88d102821d248b281d705a2236a002c0031f5a3c7c0d780131f52165c23a809901c6004425887d90e92074c05d8e4b1e3e0014064817d0302043a05dc0131f52000c7d68f1f0b2e11d404c80e300860614008870b012d004600280131f520334224844b12b23e9a002c545000a004476f80bb1bde060c7258059017a151400280111dbe02ec6f781831c96044c0018ecb1e9102ee00180bd0a8a00447658edf000a05f478f817f1c96044c9f54011800a05f40098fa900063eb423a80bd06123e8c0dd8f91002237bc07c80fb1aaa3e5478f88d10b2e0e2c3a48894802302f4002817d06123e8c7c880031f5a06ec0098fa908ea038c0088f9501fe355402f83bb287d004605e800502fa0c247d180031f5a06ec0098fa901c63c7c2cb80bb00063eb40d780131f52165c23a87430ff615fa002c0131f52000c7d6847501c63c7c2cb81af0afa200c3a681d28007004c7d4800308ee11cc1058fb08007004c7d480031f5613f40028d5502323c7a002cfa5083e040a001c003000a144405e86710cee0314027850b0766150c2a690f6800b000c6aa8e9300263ea478f859906c202640718c7718f606ac002872b227242e43ed87470df612c40eb894911b5001678f81ab017a02640098fa901c6241c18592850606001476f8f01071203f2001cf1f1f46026407181ad02be355407f8f9507420a7c0018fab09fa3e940088e928007057c6aa80ff1f2a0e2c14f81ad000637bc04c80131f521664040889912560414493415f835a000c6f780810132004c7d480e300be00f408c8fab01fa104437a82030f720da409f8e92800702640098fa901c603e407d8d551f2a3c7c1c581ad02323eac7fd80fd0006098a08cc4fd04b503f62cc8904817b02640098fa901c602f407e8fab02be355408c8def01f63e5478f8599076e0a6c18684111f461bec1c581ad0e950ede63c847708e611c47d88fa51f4e14042818612861b04646f7805501fa3eac0af8d551e3e004c7d4859901f63e5405e809901c631e414d84110dfe19043ed8fb11f5e12c41868449076e176a14dcf1f02be35540098fa9000a0a6c7d8843104b7096c7d24431823237bc78f80fb02be355404c80e3047e3a4c6be8f82853704646f780131f5203ec14d426380be06b4431891a83ab11c47d341199e3e057c6aa803d01fa3eac05e809900263ea42cc84110dee1bec37f87030e921f6c3d58edf023211242258430823302640098fa901c6032467880970962392c238811882bf057c7d280bd019a31e41d9840b0e5a3eba0afc0f91bde020478f80ff1f2a03f47d580bd0026))))) (q (q (q (ReplayFast.packedGroup 6 0xfe01f81128027346c76782451da5002601680330035000e78f8013008a3ea407a80431f4e11ec0d780870012392c0018e431d25000e7498299008a004c7d4859701ea06bc00180531f2a016489c8747220d01660048d5b1c95014e0048e4b0212004c0228fa90b2e03d40d782c503ae1d1c89c8d50808b004c0d780091c9601147498d5b227242e43a386fb00a60a6405c81d107121e546aa805900e1014e0098e930012392c084805307f2010c7d3847b035e021c7768d8301da3e542a98d5480b30b041f28f9480a700247258e9300a6355401f80ed00e60bac37a405380b23eac20b80431f4e014c6f784630a5a12f202cc045002606bc0048e4b0b2a03ec01f841122ce3f92022c00900b2392a00ac05f21f21042009c0131f5a13f403280450132005404588ac81333eb4032800309123af2045c91f1bdd01160228fac802b002472581850029011627e8fa500863e9c00480451c95019627e8fa500863e9c0048e4b07f201169c88e932176356a021c013011601146f740158012392c00a81091d2500560048e4b00863ea404c8fab017a019400a8d5511421bdc38d812d09ca214412f81130892085c0478266802b000ca0c8fa901323eac05e80650012392c0218015089202fc09687190e3e48fc3f680c51f5a164c28d40c5876a0024725824f19ca3b7c2a2810b1e3d02fe05e83b5002a112402784e5021e0f5200acfa9017a03ac0048e4b0086025c382871d025a1394087801480cb0fec0328fa4817b02647d58fa90012392c02180031f4e112c05e8d55017e0fe482b40bf8012392c0218fa91f563e9c22580bd1aaa000c3d294191f4902f6200811281333ea40048e4b1e3e3a4c04c80eb0086112c6ad872f012d02660228fa681170234001845d1f8e1eb402a80990116101c1ee84fd212618bc0e488bd0bbd026622e80030f5a0024674845d076a01541ed408b8116149c71d4045808a101c045c41f082e3e946aa83871f5101161da80091c96011403284fd1f5a3a4c0dc8d570e4642e438186fb114235540278f1f0a4e357c678404581163ea422a80451e3d022e07c8d550a4e005671d8def01160ed47d28473009e0f5422480091c963c7c7498cf103560054380408b876a126c7d280091c960fe41fd88ad1f56013c3c3852707aa37bc78f844919e24fd4749406587f2000c04580650231022e7d683f90006022c849854501321da47d440998012392c23a8e93017e1602045c44908ba37bc74980091c9606e46ab87230e0633c478f406587f2000c27e8fab08023ea484284550ab2332425f40539d2606ac0048e4b021201840c280e70086021c0018c7718f6356c2068723227242e42c887030e361d1c678812d02561124272804f08360f5425f83ab1f5a07d43714045890a000c0228d55084a1302022c0091c9603b402286fb0e92014c02cc17d030a21746f74053890a000c26185910b4a074c0d78fac808b03b40048e4b007e1214001807307f21302009cfab001221e2008c0f3242500260328013001215940228fa500a600447d3908508b615ea029c0451f4a01947d583fb07fe03ec7d44045801213d402980ff27d10046029800300120d8c6f780130aca164423c83ad1d263c7c1f381ab01ce057c3e18d87030242e43a48edf27de339c1cf8369037a3e8a004c0111f5200247d280651f561e546aa83ff00223ea43ca8d5500a621746f7805911421bd437d82030fd601142728137022202f2022c0651f563c1c009401180123e940328fab08e60fec00887d31d263c7c0d58014802300247d28011008a01947d583fb08e6016400985910116355407884b108920f6a045c0091f4a01947d583fb08e6126c00985911d26212478f836b035603d414c80150e86339c1628104808b01947d583fb08e6014c00183b51f4e01143eb808b1aaa415c1e28f1f0f5a03f442d408b80261644078810301fa12c2022c0651f560fec9e140119f4a01947d583fb08e6014c0098591000601141da83c91f4e1eb46f780eb002101162728fa500ca3eac1fd84730026164428d87e70fd21ef43eb93911f4e14342c1848f274230a42248def01d612c2004c0651f56014c009859101fe01146aa840b27d2139474980091f5215ec062851b0fce21cc2c18203073e0262004ce9301fe014c9f48013001237bc78f815d18f20434194846108ca42442c484e9073e0cdc76f81811db10116009808b1f5210140128044821b101424380030981022e0048def01fe0ecc0328013011611242258fa721263ebc2048506811701947d5840111421bfc3ed86fb0e92039402980130b2212c423a84711f5a3e9c7e6808b1dbd00260328fab00a6000c1a8885d08ba11247d48fa708e204346aa80f10802040c3eb87d522ca1f2c03980090865043602c8003285503fe001810702223a4c76f81b1021a37bc07f91610e561f6c0818119a0ae3552081c05310ba3ea4001835100ca3eac009859101e21004081410d9d26044476f81b1020e004c2c8916122721d1c045c7ab1e3d0196296801280a7022c6f78f1f031e3b7c0d4819700a205f4009800300ca118c0a0805301f71e546aa40539f4a164463c80ed03a61d1c3a4916500a63d5c15d83af07fe3e547d582870b51014e2318c790bc2014c7ca8f9108fe2342032c08b1bde3c7c0c78edf0352020c0be80130b22) (ReplayFast.packedGroup 6 0x230431786d711620f84307903881b3227c01682ed006a002c33a83d11baa18bc00390930c2a18cc02d83cf00aa08fc0518297021e242448688b1057a469c32440ad8c2e1fdc30d400b800e029402d800a806b00b417882ef006718bc003803311061c5401c4033805a0bbc10a402d9202172c317869b000e134c34390dd0a4e050400a83cf042a220c06c401f8dae089200ac531002a1a6c0a6840b083e4e6a00ac035005a00cc32987c10066007c10a869b0a624e6c2048a91081600b4019801f08d2005401a8653039e0cb445b80eb0472032c15780ad051a0032075c44907f20bc40838033238e003412f80071d1e3c6c6a781d5035603b481282b1246e03ac94a4015806600b401a865305e2007c0f881c106620cb43e08469116e07448e38015000e18c40ea82b1246e1e4a0eac631068107460f8801f006608e406582af015a0a3400a41c18382073e1788035003e00cc01686530d364e6c99783f307b1070601a85310b5d06f661b86ce83773ed414741b992aa47720d8c05b094506be984854305ed02b605680af000e44f20c0c181275906a633f8816832f14d41d24191a2f62dda0c3c98d13020b2c4c74185a0b235e20c1c49d14b50606019802d0f221f020bfc69125cd057e1ae805c82bb049c1008301052219743c54151a1a220dc46e82fa829f07e43d440598c4a01620a3c6bd052905161ef90c8812b091c04a4011835a0042004c01f001102461ae80908283170c0ff40d38662034a007c639001d04ce2e381ee80a3014425c412d8c5e0cca00cc4dd003104ae0a190488247189413c41198b861842089c26d04de4a42088c6bf02a1043e96686bf27a9043618081f11215042e34186d303f244ca082c37b0b91040e97886c910f903fe16481f902464a7207ec2910cae127207dc56d0e4d03e6726849b1b2103d62b786da81df4cec91b40eb9bd637d41218cf4818b0e7450c8a09040e28ca05fc1b714ee500455740bd87921e6205cc735270902c61a9837506990266196814e812b03bc7568041243d02460528292811715bc8c640719afe09147fc40659aea35fa030c3610cdd016634181b480a7188410084570cb63d5201fc20105a218847f38890801b0054006803f008b18840994015836e003610882db0b42003478b91a7007e00342d0887f07221ec441b86a10c9e018494b400d802a183c1fc8607001a168401f821105b6011402980591a8610642048f6d1ed21264743405990fe01640fd8a11040a289a02cc511029a016407180f501ce03b40e78d6d19da072c02884b7016101661fc85d500b201940388d111ae635a42f293ef1aa61ca439581dd21fa1f1c7a8822e80e3175420885550dea080c03885e527de3aaa038d3ef1d2101962ea85e30bd635cc2aa8fa080b30fe42ea80591a2206ac1f783f31ad101661fc84110dea080c1fc840900b2241c75140598f7a1754a0f40538a220844181868d066a1a847b381551aca20ec41f887f023a017c02080ed08221bbc3db836522ca0e345138a8111d206b431289351f6e41b2022c0150842183a00ac00d0b4200fc8d3821105b63dc47fb8ca710fe0cd400a804514ee3aa4029814300b1014e1088ea91ee207ec6b88d99046603b4181806500a601ca032cca704223dc420085190a2e39340e588cb279e061a02cc511234e053403685d500b201863128aae80b31ae48418e4d104e1d9423b80f50552092a029c6f50406241a022c2db0b423cc200ac2111ee200541c887b1106e1a843458aab25822c1a00ac303194e00540228a73126e0702022c2111ee2011455581f9160d01167fb8d7102863954754884b2172042403082111ee2011c653868b23ca20ec4198763049608744478a8111921ccc17c86e31c1216fc48f8d270cc60f2c26688ca802b3fdc1088f710a2201b402f804101da0534754811d0356011410d83191ffe3f5c04282a500a601645408b070c4a1a2c38684f10c6a100400a405983be07e4555868b23ca169c41d85b50cbe206c229405394e624dc860868b0c6a1c32022c06d1b323e7c5398d030d161bb2006c5a1007e0b6c352883f0f6e011443f8e03072200343038ff7194e406c19a814702920c0c72a8ea91ae2212c39190b922a21bec43380710c4a2a040f982571fad00362d082db001a3fdc7fa85310c1d00362ea85a1007e1a9441f87b7008a21fc1c8883b0dde0b6c19a830300a6183c653901b028e052472a8ea91ae2212c07687230e5242e438190fd0df608ac15d8f9f10ce23ac04a8e0900b2192c80b863308b2003202cc22907fa17dc804405380a6329c20e8ca280a71a9441a87df0a62219c9e788eb0c4a170c02983cb1541014e65091cf154a0f341e2859a808b168410882db06e63dc420e8f6e808715bc2b880a2807f0844209877f06e6237c8d3803f008a104c16d8c5f00a6010c1d88a28808716441fc8c5f07622b6c47688f10085014e54184571429011620982110efe0b6c1b9803f0b220fe446f91a7155a29d44b389631742010e62f86b904ee49544218e4d0f6e1d943bb82a508ee126c682824d04fa3df40d6886b0122005201fc2db0422104c3bf837307f2317c46f91a70d721eec02180450f6e1d943bb878d0dde2ab45848a7517e23414126827d0602254c0e6803e808b0b6c10884130efe317c46f90b08087294456d849d1741)) (q (ReplayFast.packedGroup 6 0x7401880d11e9a247433a86710ba61734067838483f3168c69b41f5a1f620120f5c357231907161ab85cc81d7081c075414f8c4a053a0bdc82111ae05ea0a8d0ad0cc2127a0a0c621028104ce8368adc8103011441a867d10161acc0434045808a02046ea811d00161a8432a865102662abc7ac88190f1a002c17e8a84826701140408dd5023a1a8432a864f0ca204cc58586250e4904ce31290ac810307ac03080450d4a14643bd873c80c31a84345820917f10116350868b0c9e19440228bf90c421c92022c6a5008a0204350864f00c202660e2821880c3145c0c18bb8808b1a9428883f3008a13749a9404583f207d40228061000e220c1f986a50a221a84344806b2736026401c82330265026602187b3079a028a030c62f03e901160fa93c703e201140f883f301321a942888ba314ee4d4c585815100b61ec4234806122f908665ef8a671cbe2bda0fcc6a50d42193c0fc851517be081653381fb893a2bda0fccbf314e2127458241f5813206ba0f9c20925ca07aa04cc32d01321a9428886a10d161a2434e9005107a0fcc7fe8fb92736136c26e935b0eb63c8411990b500f2260a0f5c20917e501fe03f8f8683bf01fc38841d780fe360a0eac07f0dc1072603f86dc837713645bb41a3a3a210ec54b419591fe1da430d417b893a080495241239f0a06ea075c6290761033606580cd0a9102b6821862104023f9c3d7408797d62bf4537849d0cae196c15340858d2a4aca041caed1352024c5414081a5ee2b9a03fc07f12da22cc12e88f8801300240bd407f83ae24c4040807f11a50206459808103f223e2040c8f90d060b34040808503d6196c0fa407f815a01fc04180870102255c44680eb129631943fc8741039103ae4bb812312be1b442b680ea824701fc44681d7015a25dc04180870102255c4988c83039a1cdc2a890d50992132c2a7894b0af21a4c0d140ad91f207544bb81d7126202b4368895f1906073439f87b5208622ca056c12312460d540eb893103aa02b44af8c83032a1cec4a590d10fc246d2056c12312460d54056897683ab01fc446419584f63502091c07f111a25dc091819512be394408e81d4832b020c040894b032a1e7c39f81c9996623e2091c12319061cdc8ae81948247075c49840dd8cfe33fa056c56504f6463203fc97703ae077c03f8931015a3efc040808511a623e434181f2815b02b403f82191262257c46980870102021409187750f9e0812056c07f11a6248c041808511f238e4459407f815a01fc041808721ba07ea056c0dd015a05943a940ad81ba1d4c06e80ad039222e410e8ef4839335dc0b480ad01ba0d7434284ef0392030402d81468393115404381c881bb01fc06e421d810202141988df683ab075447c407f8ad602b41ae81a1010e01fc05681c9810202146fd407f9cde15ac2f984db015a05ac03f9303088a18bc2b5835d0d0a069409881c905260c5c84a821d0529087e317816b023217d210ec6910d3d07ee4918957129631943fc87a1032b114447c40ad815602b406ec083010e03744af40ad815a15ac4af8195015607ec255894083f7020c0428eee832b226c92140ad832a1af405681fb02d6085e052820b8232186a102c44f128107fe08c819c83f7257c0558083010e0376040894121ba255c4a5844f0fea3192056c0ad032a39bc35e80a50156037497c81c9088604640f385c481bb39bc05581fb1cde424c342869310b2143c1e180dd1d1907ee05580d9014a01fc0b488390071059e04f80a5015623ec0b28169243a02e406c81190f8902b60ca8e6f0d7a029405583b5109e02b40e480df088d02b604f80ab015a0c5c0b38443089a42520cac19506ba1a1413d86ce83bf07ec1ae81de83f7075c47c81df06ae234c0418081010a248c2288c950f3a07e43b98123113907d6040808503e7048c312907283bf09ec98541dd8c5e17e20ebc7d112ed07566eb845083a3179498e41af8d3a00320c8c4b70ed505063128a80825b064458240ed8282023408383c908ca34346ea800b000e134c343812d0d2e170c46a80ed035d04b6083814108aa01d43b7808d0a4211943188dd50016001c1ee86050e720df413a82930ece04b20a0c1070c6237540a0808904ea186a0a0c1070c62001c2b6868708da42441944107820e01d493092650281073e06c821483830ecc93041078a4e375408390dd00ea002c2698e1d275a07040e881750a1a073c48983b32126121c1eb805b014607540b8932883ab377c79d89f683a303740e7c50d11b214220e0ce1d1baa01d4861878e820f041c03a92610ede05061dc819c820f437436c808900ea002c2698dd50a4e2b6444481811b1e217402a90c300720ecc8c387390c160df2076d0ab0b9604b2075c007044a01d439340d9806e02b203ac00b00ea03ac35f84f50a4605340a5842127aa0cd2056c62f0b9602b203ac52309f20f1c26983cf21ba0f2c075856701b2028c4868929067201d2075c62f078e0f3c1e592dd025e046407587ef015903ae31783c721ba0f2c0038687062e186c0568443043e1a5c47340d98c5e08540f480ac80eb2ff44908bfa8067150c862402d841229da005c02d05de0bc40058032806b02343a8400b826a00b417882ef05da19d4317869b000e1a1c6ea803507a2002c06c85670aba39646a085f300b64b7403a80a3052e) (q (ReplayFast.packedGroup 6 0x1aec3618669244e2452034c06900c502560a18c38809f013c332866910dd01de0a18020809f1a1c03180210cca19a4034804f24b61412034c1490041018e0318cb108420082031c0690042018c01086c50d0e1b0c02783d307b20ed448f846c80c704040314069a20201a401086c50d7632c421485b680d3008488084271961010633286690a1100860748095000a1a1406185d500d200846068c8d18e64604384911f0dea01dc1fc860f194900863428069018617540748095000a1b1c361804104220d040ed8137230200846428baf223e1bd403b83f90c1e334a010c0052302063c06386c3000a1b1c108834103b6008414986df1f12175403b86f5223e2ebc08f418f8d0a0fe43078876826f1b0c00286c7008208441a081db05261a1403480c30baa03a404a8c17181619045d78c1b183a1d7c30785e30f8e0fe40f14069818617540748095000a1b1c34286c300d2084414981b5026e306c30783f918363cb420e8f61181e306460983ad031e301209bc6c3000a1b1c108834100420a4c36f8f890d0a46041228c851912183c08fc3f91912175434380491ec24fb463e8c810156476c09b87c7023e30ca0dac6c3000a1b1c074806904220d0401082930dbe3e2406185d5012a1a143438c9f181a4604652860f07f2326c7b093ed193a02ac8ed81370f8e30d408fc6ff2641010634280e900d2030c2ea8095000a1b1c36181b50082305c60586411f02306c60e875f0c1e047c2f187c707f20a5c0f1cc0f07d24fca020c0c30d0a03a403481b50baa025400286c70d8646040208c850c823224645860f023e178c1fc829718fa0b6437a87bd23b63d84640404181861a140748069036a01042ea8f810eae447c38186f51cfa0fe4143860f1df209ea0dac5d501d202546048c5b18d209643208c6318da178c6384069836a01a4604824518b501a61238068836b00146068c5d048631ca08fc0c30baa1a1430783f9023e03a404a8005126e06d46068c5d18e646042aa82d90efe1a3437a870d223e34720dac5d50c8202fc6048c5b18e209642f18c62823f03a404a8005182e321464f8c69230209142638f80818703a404a80050d0a181c60d8ca519a632243208cdf04c60fe4342860719a6001465282450c860a748c08c97036a078c10681f1023e2ff453a8e6b10321e3406183032875030e3428a29000a32949f2838921f6030a08fc6850c0e325c0da882d023e4894071420d836a001436386850d8631b4147820d04121dfa074c095000a1b1c34286c3043603a43038c1b194a334c0da946518da0a3c123877f14262844320854a836b097c1088005194a31b41308c9681d306d404a828d05220a1c13381b5012a03a2143c0950d0a0fe4307922e81d308442ea80e90bca334c65f8c6d048e4c92074c685001a0e2410885d501d21904638824700821d7466040e999ae32f463482a1048e010414386f50dfa1ef43c083e901d233147b08c2a852306d404a85eb0bee334c3208cde84cf06d404a8267051b306c2f28c1d0c82305a133c1b5012a099c65e8cbf0bca19046604267836a175404a80050d8e1b0c14685e519a648bca32829718da3d84020828704ce332a146c1b50baa025433386650d0a17ec30783f9000a1b1c3619465052e3d841468c69198a010429c8286851b19046388ccf00820a1c133d20b23b506d600286c70d865194147800528ca02fc62e40bb922e003204ac0bb082e099c05d81b508320252143c247271502561fc8005194a0254636427b98da001465286c70d0a1b0c14b8c31001a1dfc2ec84490a8d099e3428c1b0c0e3b9c05dc1b50d0a099c3078c6d000a3294123868707a6118c22480bb1861099e342860f1835088e09d8914812b025464b418f9f12084400286c70d0e1b0c09d83eb18061f0c76890b905264a140c78c06836b016c00286c70d0e1b0c10886df07b6118c1494005844606d400282670cca19ac19383971dc109e6342826f8852183a111c1b504ce088c2f586850cd2167c3074223836a00141968cb0836b088c1048b0b167a220400281b50446082459e902f106a1e14585868717be4dfc4ff822d0165088e34282231962183c13c826684471a145fd8621161e29ec10080050cd60e5c111843516f906d634281d5036a2c3c53d8b41156247743c4881510d906d610886850efe2ffc46f867b14ea2c2455681b5167507561048b3d017e038e7098b0a800b09bc07181d501be1b0c3638887237a1a1413386670cd20ac4a2483e5246e117c2fe80051f961df2137c68501c60cd465481d50cd64dec994820927fd07563428335042202fc63040e38cd6038c15882af238d038e181826707ca0b7c91b881f01c609bc13c80c7184a3164669922f196217dc18c8cdf1976310c23b82ad03a909e6334833884df19a419c80058d0a003412f8687018e183c6698c31183621dc25d800512b5099e33386c312fd098e063928d245d097699d924e83d715c40f540858a760212063c0c715cd096e0b6808681af027c05285c905da0dec862834702d2035a0eecadf1609031e0638bb8830707742e18346818f031c0c140e981d209b4169425785b63d9a127c68f22fa438486d422f808a20d43c2814121f624b2115ca0714fe1f344ca4229811a11aa112c2f3069d045e1048116843b100c40542199ce63f7c3398882803b) (ReplayFast.packedGroup 6 0x14c418181430012006430380111ea639c476186d90e66389200cc5310d360a240c6401182fa1a740068107012a00240a185310606181c7a98e711d86443c89c87470032414c008862f0366406a00cc69d001a041c04a85310d360c5400c818c812b0034298830302960fd40a9817d0262099440f8e730dd2181c7588f37207a3fdc0d5813f01e644e43a38c9303a6004481c85952046486482040438d3a003434d852d03ee062c13f80430b12428c040861f0c35010e34e80ed000e14b40fb818b0d36010c10f86bd110e05d40b982ed012a00640708855280905ce34d852d0316001c34e80ed0086087c35e888702ea07dc13f89190a9202949e48173060e088c11a881c844714b49a991c7076615320bac1750145010e36480430ae2221c0bacf890dbe05d4768814d074601340b086d91ace00cc2e8421f800e017204ac0cb012908761048c90812b4d5c04a421b841200820d9c81f274e0ac4159933b1ace4e140d940e381c62cf20ffcb6722e62bd2089c11310e24a420b9c07b0429044e138915f0e761cfc86887b50602044c1c8416d82d207fc0ce86190122170c9d1410382da15ac47d8853020605cc1bb411f8c6215bc08f4217800e01aa109c99312fa132c106c439010d07f643f8a2f149a287495d8a4e83eb43ec0f8822c803b0d5402e4001800200720f7c00125b50446000811082bf00040af41b3800206ca0f1c0010e590766000828a80bb000402e41d78002215a00cc001003107560008806838f000425241bf800213ba0dec001072906d600085d2832f00042ad4191800234920c7c001210105ae000939482c30004422414980024c4209dc00111f904de000853c823f00044704109800243c2080c001129d031600083be80f70004855406b80021b3a01dc0010cf1006e46292ad0189002601d869d065a050c03d840b00123ee4006862f27821724082853511e900267dc810100da011441a800900d61ad428f801a80d72ddc28a8b688037500c08f8a76801301ac53b810100f601e4288806d008a20fc3db883b0ec600240848b50801300042888045106a1e1434e90fb03e200343178947000e167c00d90910011047e2888045107e1edc41d876302130b448be824b06c2086c466406b808a20d4035895d0a3d01ae022804f10690026000802f09b601ac7458045106a1e140fb887301c208c46b3837b03de00240f88211060a07d2080c40b113d00ee28881010076013419681431fbe042408f8210821307c40c58081008a20ec3b1806d0212062c30f8623026e287c0e38ace821304245104137810e144425b857b0af2011441a87f1067610b4205813680770404288832d00f2050c03d803b096e06442bd85890d821a7400689470276497447b884f0a9a467c9d391c682771a7400689470a2207dc0704137a6a2186a01dc0010d3a0cb400689470c5e028c17f835d060a1bac0b38137101e087c0b582170a9a00e47468213007504de02288350cfa087208fc34b0796387406c41018d3a01b41968079020200340c483cb09ee028a080cb050a2a011441d876303e21a6c08088470213071c5684101800201d4269928e81eb15a4043404b84120016002802180422cf2002d0dd0096031c0028021136a2ae44458b2a800b2e8c58581af0c5e0d7400293ff01ea4fec41a883f0f0a1edc420838d03e244a2002d3570202145c595868d000a384a080d3fb106a2f7c47d92ab010d012e0ea80170412031c02581010212028c0f8811f0a32384c59b411f814607c410490e31679042608082090096005c084857307022cf2084c2091275040602580170412031c59e8bf30a321a8c41a8785020202ac3ee8bdf1d061d4c955811d010e45ec0b68b7a8203031c5f986a3106a1f7c3c285190d1a02cc0f88273232e2dec08e90dd1cea2f7c37380868097012c07bc00125e5012e36a8359002e082459e82e50d1a384c2d381f1023a1f2402580a281eb145c5ef40e9809e0b4446140c381ae50ba002c1f1243a10dc002409585da0dec1a440778952031a034d21d06aa50bc0ec925d246d019e312808080c7000407a404f8402019a025d0711b2d01060fe93388043005c70981f101460d9408e82090eda1f2200bc209161500163178355069a0764a1781670145000600280010a22005a002cc25220200840a180010d8a1b1c35d86c3044500060208cdb184a00040208cdd000a3284010804b084e1904668404b99b6010602080210096018c08085a502c1012e13c8020808301040008005004205240278cdd1942310466c8c5702120a8424181d6808332c401080410202109c3aa8021000a1b1436386c3123e01f414b804b00ee05240278c6b185e01a462b40778d86001436382970d8a1aec63081bd184e3134034c1a513a501060108685008209bc031c001000a337c652864119a5013e01081490129005e01086650cd234b2000c6670d860004046861a8003013c034811d002e0004031832d004201ec0a484970d0e1994335853506560adc07081bf19f617b409d8005197232841c58c568003008403d80630292001436386bb0d0a03dc0008196802f01a409d806300420014342867b029232846008cdb0c16247c82585d50bca30bc6358017190d01a603180210d8a1b1c35d86850d8601a40a1860f122901a6034806300ee008436286650d8e)))) (q (q (ReplayFast.packedGroup 6 0x138404341638ad6021a0b0c567010d056e2b28086818b136c043402f818a078a000c02f0001035e9e381828113022406b41178c424b22018c031022d02e69e380b882a709047c0414d8d2e0a220a5c62f10c9034e3e880d282330d5c08c41498cfe1b920a0c6210d590146028893e817b15cc05e413fa40e0b5a09eca67146a084c51540818372020209dc1cb10fe472c4bd4139960a2ddc0e587a8825b2394063411f894e031a08dc2530021046617a8f3e822f00dc4154113839a044a002c00503fd04560028bfa810700140414105800a2ff2081c0050efd03ce00288b081c7001448640e1800a237a06cc005067d0356002811a819b00141c940c3800a23ca060c00512f102de002851c816700145a740a7800a2662051c00514f502660028aa68103001459c406f800a2ea2033c005179901860028b7c809700145fb4045800a2f8a021c00516b900ee0028a8e805b00145214029800a2812010c0051505006600289a8802f00145584011800a2c3a004c2d1163d0016008820911de002400b80050cfa018441a8019183e202a00cc35d015608b4771862f0b960c5c12e806e802f004400482090d3a005c47780190c4a00340a5862d027e075408b401984122aba00bc011041223bc02288350cfa202c05f822e8023001400c801105b647bc84a821100120d5c05981bf132e0e6c05381c480230014004801100761a743038019002e00b40108211029606fc53e8399005100ee11d87591aed008634e800d003318bc004817d000a00b434e860710ca040c030883b0ec6006425a8021117202440e7402183e2097c15e82d50502092412687e3072e0ef47ee40198d3a001410486070c5e00440048357024600b419a8bf9085e2cf2008c0110c5e18b40a54011800a002400883571e9a006200bc00906ae00140258f4d002e18bc00cc0c324ba3e24454805b0231005e0258011922e06ba004c20900420044003821900161a6c01d8009014600647c486df234201e40b084db039d002601d8045106a1f7c3c280110016001c002869d0a620fd400b91a10012181c10487c91ce1005e0088219002e082408e80f322f60bf41718717202a2d9201dc011001600ec41888a280770044005803b002e082449d80070c5e047c296814d123e41140d9813c8077004400583d2802306bc0028061106a1e1401d8011029500ee0028061106a1e141048b0b0f9202fc1804011805a08241e5804b122e041458582e716f5003e1688a86800b0014008814a800b0824007800500221a7401d84b70ade14a4424800c807708240078005079607cc31680110412003c76b8633005a4fec41d86ef01c100a61e683c50389004600885c306aa1a5c014803b05e63b8c05980ee8053170c008819d06aa4f1c104800f000a10fc01483cd023e150c1d4402980224f1c34e8029031e02ac45c86d707360b5a014c209001e001403a8c90802308240078005002200a41e5811f167a2fcc5ef902f106a14dc02180868053082400780e30023003c014806701b200442e182370c764dda008c209001e4ffc2e1869d002217f2033c029001e1a7410d818f0dae0d740558131278e18bc06682df052500a62e1815b001e08249ff9385002318cc01682091746307c06a400f8022003c03382f105da19dc0168081023e026401483f68133019c2e18229016e026406340b7879a0f142a64099808a02dc04c8087106a1f7c37340818412019c176800f016e18b41718045106a1e142e1869d08d6003422081d50102050411782fd1196049c4bd40b7801e15bc2e1822900ce0bc417785210179003e03382e3008a20d43c2802d020a00440078067022a002c1048c910d3a0bc4177818f0dae0d6c10a80c1027202da08ac677067104161048aaf253a2c2a008c06705de004477180b281c3238c557403b80760d1c0ce933306aa065c0ce406782a6019c0988007001e170c114813b010e240c02288350fbe1e14104811501c20324082821d0aee02ac0d2811d025a0d9c5ef40e182a6019c09881150b86240c09885c30452003c07082090d3a3acc36b818f192104c62e182290196036c398411582a6019c00385c30d3200ec08f862d045204ec0a48115026205e40b191c70466071c05481731266187407741738b12070a0b1c5c30276052408f81310c5a0e0c9a491bd000e170c09d861b249e14b49c6857a82634f7c19241158412047c2b780070b8608a40a48045107e1edc41a8785015608b43a98e2303e220a408e8115060219bc56b8131266d019e2e1813b0412019c55741538296170c09d86990076170c317826a82971a742ec800c827f0f2c02540e3816607c40714029808a20fc3db88350f0a08245d18b0b22fa07d41b0802916f504c618890eb0b9103be317828f01de0a52066c0c9019903ce1e682850882058c21e885e812b3f7c4a340438a2a4aaa008c0110d3a010c051800d0dbe041c9254043802243741e9401180861a6c34e8531001a041c008814d003204c404a894701e60a241f9833908d21534286926d09b608cc98a40f38d3a00340218531020e00440a6801902fa047436b800704be0fe430380f3027e01740cc9304827f011441a8785025a062428a831b22f62d6a079c69b05da075a04ac69d001a1b7c7ef87a703d2153409d80d880330fc405140118d3a0034083809504be) (ReplayFast.packedGroup 6 0x4405180fd0229003e000800b80520112000c00f0036004c293800b09a61b7c0d8800b00261b7c7ef8001001e183c29380070ca607a40f38903002a49843188617032a04b200ad0450d7a04aa007c2110017003c00a849b1ab20004009801501e615cc0058007005a083a005c00100260054005849b001e356400c8114801f000408a801b001e375408e8092801f00040708527002a126c00980f30ae600c431691851cf206044638275017a0084007401b8002041c00380ed003d00660d78018802b006c00980150ae6149c73c818108aa118410540158036004c25e80150002041c6ea811d0126045200ac00100221b5431f81750d66375408e80150002045433f88ba805b18c44418275052a117430d40218c5a150c787836f0b5a0afa007c11501b2003a00dc001003606e4051401b802600040464019960a020404c40158002038a009c52309a63ff400080750796035408281150c0e16ec00081150cfe040c10885cf18de42ba007c1032161000626985250d26000408780210002043c30484d30a4a17bc0008525230a043c96681610d9208fc21587128003134c349852509f2003c0008095025e04d43268007032203ba000c4d300021a4c292801300624d82009c0010d26149430486ab0d7e108a007c00f03520844097813509a64b0c00086930a4a13e40058013002a1aac35e86bf126e1424285842309260ecc81a928b026e0dfc4ae930f02763dfa00ac0190026003c26992c30a4a04d4000811d0d26002c0b085730d6614242858493005e067406786090c5606a427c814d0a861eec35c801b002a04e437787b7026608aa00cc5250002134c30486930a1608fc2ee8f0f0845004e007812f026a134c9618001023a1a4c29284f90da2233c07d80310ed61824230808b06be04dc44b88ab1a92224a007c211025e134c96186930a4a13e4272800f0b221b44467856d105e01449d4863f0b0e05d428582db06da4e4c271832f016e1f9c3f482030e8e02fc00992850f563702007c211025e134c00086930a4a002c01680bf001e010c0a180190d56366435f81010212108c06880bc8033000426986930a4a00b405f800f0086142c10882510926050c01782e30c1217ac271803b065e00642cc81ab01fe2c12021c21105923d9a016c52509f20b6a007c211026a0004349852509f2002c269802d028601f4285884d1ece4bac187809b001d00b6108812f00021a4c292800b09a600b400c803b0202042406880bd067900ee00086930a4a134c6cc8d450d4e14242858493005e124c26992c30002149427c81c109ea115423082cf00d649141a2835e805b0844000852509f200b427181ab065e350c2cc8a0e805b134c3498525001605ac080810901a20534329401989a6000434985251a963db4122850b1f163d742f5860880031a4c29284d3000200849ea400180ea1a4c108852509f2134c00586bf0d820f1c00c8ffd02d600041b7879a80331a4c29284d300322134010c4090a15006636880750d26084429284f905b6134c96183cb11d6002c35381431ffa05ac6cc81a912ba4c3c0fe81392396061a00ac1bb22e60772005c06f0d7e0c7c005869b09a607bc037857502c21b3400c802105da346400a8e4506d90056293806f0aea00540c040218aea4f7468c401980de15cc0058575016a01bc2b9800b01aa15d408a8021003200b405340218016040c010402d840e02240b0402180de15cc00580d50aea04540b086b30d9a00b41d88020805b469c0418e050d6600ec0218de5065a00b416380b2810703540ac8dcb0f52020a037c06f01a6131444f808508120442046c60f1f1501be037820f025e227c1d98135001603843658115124a033421a80c280df002c05d400d801a0d5c037825b02c6019c1128d13033e1702037c06f022a1acc075801081131acc1d8406f8056005a033c1730316065a006c02b0019012e0d2924880570d5c02580f70ae24d5c033816502d20234037809106f2022418882df10520d0c015852d1a0d024631793571dea47c4048408d809603dc076937b0096019c12d815701ee02343f9862f02da10b46328044811b4344025801105c6019c07b91bf00df18bc9ab8167285d019e1ab834d009603dc0cd8753009603dc2b883570342027c9df891300ce13049b34067809615c41ab819f00ce03dc9ab834f02ee19c4487406789ba012c07b935706ae404405280328097012c0b180670dae057a033c04b02c602c4046404b8d6602c408a80ab00ce189c02583570c5e43141a682e306c2035c08d801100de07c4894831c816302ac025816504b6170c31780b9068e186c04f80270dbe50ba025c1150156019c31381050b76012c06081990162208c4088f5881630464317864512ea18cc15e809181220d0a055c62f015615dc0df88b90dae06f409f408d811a02c443e8179030617a20ccc4ab009502360b1825b06ae0664043808d078207160cf80328333096c0b18198812700446a48016807700ec0498042805300440938028838738347f9826d1eed06e608a8201002101ce1fc807283670fe41f340c787fe031a0d7c4ad018d06ae20080c6834b144c063419d8a8a163a043c55f010d06662b08086832f158c043418d8882021a0b7c16f010d062e22280868313161404341838b16021a0bcc58d010d05d62c1808682e7)) (q (ReplayFast.packedGroup 6 0x940018019161a3fbc5fc40198442006c00c4025917e4f9a00dc3212412025a00ccabb00a62cf200bc015003600a404e8056802b003c00a8083011a01dc03080870052000400b82d1035e020401281a50f2a01aa00bc015011a01dc0418061010e0004014800f1fea32640d28032802b0054586804b001e2fe416886211932115a00ac0a300de003c00c80030442023c00a8ff50f2e4cc40508009009a085415c8085064601ea00ac6090056003c00c8003044201bc00a806d00aa02140308079109e003c001822100da015406886df1049005604786090056003c00c8003044201bc06d80cb1a8a01940f88f89057200dc00a8099079622e47688154802b026c0498abb167a005400b8f54806f00ac007822101a2016c10a803700e2026c55d8b3d056a2c62038c00f00e216640fc408f8812182200cc08f0d821af400c802a80df01bc11c823d03da021403086bd044d01be0078003044202cc037808500123fda059c0b30842182202acabb167a00fc02a40b3801e351402d8215005607a431788a880e32c140298bf280cb000c03280708133003c0128099097a204c058848b005602cc00180a3081e109c03880b500cb01942eb8e34816b2f2c5868bf90096188c074402b842202fc01540b3847a3f14042884f00c102c603b808c80d74cc4a32896a80af06bc01240218042279a019c1fb17bd00461aa80570dbe3e241418ed10066064c035400980220022057c011095d01a60088068800b05fc00240ad8022068a055c0111de902a607c8004814f004448840a58022037a051c84d0009027e00891bc813b00441c7409b8c7a001204cc0111289025e008919e812b00449ff4093a09a0012048c5b90009023e8008004811b4284002408b86620012044c6a70009021e3688004810b1a5400240838d220012040c011172101f60088adc80ef180c002407580220b6a039c6a9000901be358800480c31abc002405580222c7a028c0111745012e0088ba680934ba4002404582c6087a01ec02113c500ee4b4882280734b1c0024025800a004401d80390c0600947bb800f017e00f481d804904022fe40228ba280930014008803d207600ec01c80251eee02fc0078603161a2b74022c2d11fe618bc9aa8003030a175c20a9026807b0014008800f007600e430180251eee4e8c01e8ff304024c1a01ec0050022003c01d80390c0600947bb93a31fe609042d080030c5e074485f81ed044d00e600285ff00750096002803b0a5e0094286803b081240e2012c005007614bc0128693007239bc816803d03b209a410a403d8422097c01c803b204e016c23c83ad042a06cc0ed81e500f61efc7ed800312a2454415194088073001445380391eee02fc01c803b001e00f40018421030900f60028039007618dc31780070022207409140399fbe1b7c7c4821100b600cc01c81db03ca3f6c022803d001d0116210803a807b004412f803b1dfa35e49388ff3237a0a048cf8e0d2042039401e825523be01ca01dc0050a66001401d86910d5e1af43608045123e012414a8005002200ec02286910d5e1af436080491eee247c2a0903705b6072c0e181a500020492024d0450421011600080050076428481b8d79018e409c2f58003047e40ec2ea804924b63ddc0c280551a3a383488f86f507c500ee3049038806f00dc2f8402b8022068c12b400f805628ac0078a77005b1884246400f802200144c9802d14561a0c5298045001e1b040038357142e3d2c18f930e801f00b44c98045007628ac53b8621001e07c41d8400f805a01740078a71045a297c25582dd011e051a01dca2b142e189401d8a76808b001434988b50d6625741ab825b15ca019c112819f0369010e0088211017e068c16d8c5e8063004410880bf03460b6c7b7402d805a00c44c9402d8022001401786bf008605fc53c8a2b024e1b34364800f14e2294c3418a770aae188401681b703e2297c485913501e9010e0088a2b024e1b34364800f14e2294c0d2804314be03d4359912702261f9450b878d0219010e0d2811f09da437c26a4031801e29c42bb816314be00c4311804a806300140b1802f0d7e05fc53c82e914ed00be2998004801f29dc0188a5f00861acc0ad895d1456003c0174043800a00c452f8a770c4e1b44515802f0ae2057c01dc0bf076100d62958004806300140089373146a28ac3688a53000204f4974846108c607ac522837f261e063c50b81a305b61bcc70092f4805f264c015802d8c4e1232015c00114cd00a65828bf3034e3f52005c623001500865ef802117ba009c3598204804f0834002402180222e440e68020804706bc273402195ee02b4533401b804a001200bc2e705ca2c62008c7d1000900361ab90510c5e50bc25a81670699002e03b9054800b00040088005001a0182002c337002e002c0024017802e00ac03080a3003606e43d440058036133c0024017801a005c051814f00c1007e34186b90f1a43ec71581ad0f761dcc462827704fa04a415280e7012e0dc43d187008037188408a4019868207944274013a6f60bcc17a877902e212441aa834d0c5e2194009801502de00640548034803302bc0118026802b4dec17a877902e212441aa834d0c5e02e41b69095031a2022009d37b05ea0d541a68171019202741b6818b0a85003e062817504b6021a006c00d001e) (q (ReplayFast.packedGroup 5 0xc0c7401180022f82004c00117bd001e0118001007a001c00a89ff00262f22003c02313fe0004011803d000e06940048bf2800f000400a8027004600f400e800f024e00949e78011039a00540938025000e006c00b80310006049c0a280250c3e03d410b4017800600649e7800700362cdc098856f002e1dac2d88189096500460018001004e005401e812705a2001c00d90431c8e3cbc3d780750f0a00648d5801100d1009e0288023802a3fbc007400d801a008c02840138c461232006c013004627fc00c8015001e009c0118b3d0056093c0f8800c802700640be8015001e009c0118b3d0056093c0f88361012a004ca1740278032003c0118015155e19b459e40038006001a011c01500a6003a00ac015001d00763048006802b2c2c003801d002a01dc02180bf02922c3200ac07d003a0054003801b006202fc54281410356009a00ec007003a01dc03e8b0d10ea206440887b71046045c319917d06c21de41658aca803b000400380030cfe01f400e8af70c42006455d802913563a7c0118acb160a0d5400b815b00b900a60038003031e00041e9402790da3e34020402180ee001a00ec2d100f9002600b8026800f0004007800900fa0b4457b868100322aec5858621000e3a7c5654007800200240078b0b0052188400e807d15ee006400386330076045a00ec00f001201f416880190d6e1ad456580431616001c1aa862f0c66329c32382b3104622140574009805a195c007801d001205ec028401d805a010c35a86570d66003c043815b02f600745bd4009805a010c0a586b50cae1acc004800f05a200840bd8bf316f642a41aa803313fd008600086b3101a00841aa803384b6058c03381c4805b0004007802d093a2f7a016c00f093a00b400780390012016400c8bf300a22abc1688fe11c5642a41b08095183e27fc6bb8e830f4e08b2016c00f0072002400c81f1017e08045f9805105a242a44ff822d183e0c74006c361001a0252015c00f04420b949de876104920b449c48050805302b4014402180020082004c02b0032003c00486b70d6a2c640218b3d000e013c237402b8032003c24e8b3c805302fc053402582a2196432d9114800f0c5c31783550ef2001c1a040038112000a00dc073000500660458002802f1acc26580170032000c340808b01ba14fc26f86210de21f84859872509d6194432f81e10b7a011c0908abb006a0c4c0ef81c90eae054c0548e4d0ade259200ccb0b002f000c045802d024e132c04384cf12fa40343118b23162e18940318a88802b0b341688a06800700bc0014007813e02aa001c00f002a005c058809f014a01d404880070d7a) (ReplayFast.packedGroup 3 0x20084006801500062fe40088621001e08043c1400397f2000c007801504020044013805f05a2188402780e90ec21ebc41180f1049245f48218117055606b42cc847702ba01fa001c02f004e00040078005002a003401f8bf88003001c00086b30006010a000c0130012003c000800702fa0054013868305a2002c00b821100ea02fc5578f170c4a007c7a54017823a3a0c5e440138012003c0038015004e1a0c005810b155e004c5e44009802a12740074001800e0054013800f00121884074849b035e0124000400380060112002c003000900060008bdc8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34671 : (runProg 6 (evenMask 217) (s34671,get4 s34671 0) p34671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7712,(R u1 Z3 1)⟩,⟨Z879,Z5049,Z879,Z879⟩,⟨Z1836,Z5939,Z1836,Z1836⟩,⟨Z2665,Z6983,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4100 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5202 u90 90) u114 114),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6426,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7186 u52 52) u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4328,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z6738 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z4907 u84 84),Z654,Z654⟩,⟨(R Z1602 u127 127),(R (R Z5597 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6850,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3550,(R Z7550 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7736 u28 28),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5078 u84 84) u90 90),Z926,Z926⟩,⟨(R u98 Z1860 98),Z6030,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7026,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z288,(R Z4144 u84 84),Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5271 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z6518,Z2035,Z2035⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7238 u28 28) u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z447,(R (R Z4418 u63 63) u127 127),Z447,Z447⟩,⟨(R Z1388 u75 75),(R (R Z5453 u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2269 107),Z6768,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3422,(R Z7417 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z702 u80 80),(R Z4944 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1653 u80 80),(R Z5641 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6886 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3596,Z7587,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R (R Z7766 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z971,(R (R Z5109 u84 84) u114 114),Z971,Z971⟩,⟨(R u117 Z1905 117),(R Z6218 u75 75),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2888 56),(R (R Z7072 u28 28) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R Z5330 u90 90),Z1187,Z1187⟩,⟨(R Z2079 u120 120),Z6650,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),(R Z7287 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4551 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5508 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u76 Z2287 76),(R Z6794 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3458,(R Z7468 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),Z4972,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R Z6903 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,Z7618,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4050 u84 84),Z7837,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5149 u84 84),Z1077,Z1077⟩,⟨(R u98 Z1962 98),(R Z6362 u28 28),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2947 57),Z7152,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4284 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7325,Z3322,Z3322⟩⟩,⟨⟨Z623,(R Z4674 u114 114),Z623,Z623⟩,⟨Z1553,Z5543,Z1553,Z1553⟩,⟨(R Z2345 u125 125),(R Z6818 u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,(R Z7499 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z821 1),Z5014,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1766,(R (R Z5782 u63 63) u127 127),Z1766,Z1766⟩,⟨Z2644,(R Z6940 u80 80),Z2644,Z2644⟩,⟨Z3710,(R Z7667 u85 85),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7716 u52 52),(R u1 Z7 1)⟩,⟨Z884,(R Z5058 u84 84),Z884,Z884⟩,⟨(R u98 Z1847 98),Z5974,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6990 u52 52),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z5216 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z6442 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R (R Z7205 u28 28) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5406 u90 90) u114 114),Z1358,Z1358⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z6748 u75 75),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨Z3378,(R Z7381 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4913 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5607 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u107 Z2434 107),(R Z6867 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,Z7557,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7750 u28 28),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5086 u84 84) u90 90),Z940,Z940⟩,⟨Z1864,Z6077,Z1864,Z1864⟩,⟨(R u62 Z2790 62),(R (R Z7038 u75 75) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,(R (R Z4166 u84 84) u114 114),Z292,Z292⟩,⟨(R u7 Z1146 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),(R Z6534 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3117,(R (R Z7246 u52 52) u75 75),Z3117,Z3117⟩⟩,⟨⟨Z460,Z4428,Z460,Z460⟩,⟨(R Z1392 u75 75),Z5466,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2273 107),Z6773,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3428,(R (R Z7434 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R Z4950 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u80 80),(R (R Z5652 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2491,Z6890,Z2491,Z2491⟩,⟨Z3611,(R Z7592 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7783,(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5119 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1924,Z6271,Z1924,Z1924⟩,⟨(R (R u56 Z2902 56) u64 64),Z7089,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4231 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1195 56),(R Z5338 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2083,(R Z6665 u52 52),Z2083,Z2083⟩,⟨(R u126 Z3207 126),(R Z7298 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4586 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5514,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2313,Z6800,Z2313,Z2313⟩,⟨Z3472,(R Z7476 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z772,Z4983,Z772,Z772⟩,⟨(R u98 Z1743 98),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6913 u75 75),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3653,Z7622,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1083,(R Z5165 u84 84),Z1083,Z1083⟩,⟨(R u98 Z1968 98),Z6382,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2952 121),Z7160,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4291 u90 90) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5366 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),Z6718,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3328,(R Z7332 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z631,(R Z4688 u114 114),Z631,Z631⟩,⟨Z1558,(R (R Z5550 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u126 Z2382 126),Z6832,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),Z5029,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨Z2648,Z6955,Z2648,Z2648⟩,⟨Z3727,(R (R Z7676 u52 52) u85 85),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R Z7721 u52 52),(R u1 Z14 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5067 u84 84) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1851,Z6005,Z1851,Z1851⟩,⟨(R u117 Z2746 117),(R (R Z6999 u28 28) u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z264,(R Z4122 u84 84),Z264,Z264⟩,⟨(R Z1125 u85 85),Z5240,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2019 71),(R Z6469 u85 85),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7216 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4368 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5418,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z6753 u75 75),Z2242,Z2242⟩,⟨Z3385,(R Z7393 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z684,(R Z4919 u84 84),Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5616 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6872 u52 52),Z2454,Z2454⟩,⟨Z3574,(R (R Z7568 u28 28) u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7756 u28 28),(R u65 Z30 65)⟩,⟨Z954,(R Z5094 u84 84),Z954,Z954⟩,⟨Z1893,(R Z6094 u52 52),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z7055,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R (R (R Z4186 u63 63) u84 84) u127 127),Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R (R Z6562 u28 28) u52 52),Z2052,Z2052⟩,⟨Z3121,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4467 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1430 76),(R Z5482 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6780 u80 80),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3445,(R (R Z7442 u52 52) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4958,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1680 u34 34),(R (R Z5671 u63 63) u127 127),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R Z2503 u80 80),Z6895,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3616,(R Z7596 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7791,(R u65 Z66 65)⟩,⟨Z1025,(R Z5125 u84 84),Z1025,Z1025⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z6315 u80 80),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z2939 57),Z7122,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4250 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1200 56),(R Z5342 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2100 57),Z6674,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3302 126),(R Z7308 u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z4628 u114 114),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5520 u63 63) u127 127),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R Z2320 u46 46),(R Z6806 u85 85),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3491,(R Z7483 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4990 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1756 98),(R Z5762 u114 114),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2584 u34 34) u52 52),Z6921,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3679,(R Z7636 u85 85),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4074,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1092,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1092,Z1092⟩,⟨(R u7 Z1981 7),Z6398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7168 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4307 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5375 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u98 Z2171 98),Z6725,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3339,(R Z7339 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨(R Z1579 u63 63),(R (R Z5565 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2390 126),(R Z6837 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3530,(R Z7520 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z864,(R (R Z5035 u63 63) u127 127),Z864,Z864⟩,⟨(R u107 Z1793 107),(R Z5841 u114 114),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2655,Z6965,Z2655,Z2655⟩,⟨Z3735,(R Z7691 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7727,(R u1 Z18 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5073 u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u98 Z1856 98),Z6014,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R u117 (R Z2769 u85 85) 117) u125 125),Z7022,(R (R u117 (R Z2769 u85 85) 117) u125 125),(R (R u117 (R Z2769 u85 85) 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4136 u84 84),Z270,Z270⟩,⟨Z1129,(R (R Z5257 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2024,(R Z6495 u28 28),Z2024,Z2024⟩,⟨(R u121 Z3059 121),(R (R Z7231 u75 75) u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5430 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2259,(R (R Z6762 u52 52) u75 75),Z2259,Z2259⟩,⟨Z3412,(R Z7405 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z696,Z4935,Z696,Z696⟩,⟨Z1639,(R (R Z5631 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2472,Z6877,Z2472,Z2472⟩,⟨Z3591,Z7581,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R Z7761 u28 28) u52 52),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5103 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z6154,Z1899,Z1899⟩,⟨(R u117 Z2863 117),Z7059,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z5321 u90 90) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6586,Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7276 u52 52) u75 75),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4524,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨(R u76 Z2283 76),(R Z6786 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3452,(R Z7455 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4965 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2507,(R Z6899 u52 52),Z2507,Z2507⟩,⟨Z3620,Z7613,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3923,(R Z7825 u52 52),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1047 u53 53),(R Z5136 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1954,(R (R Z6342 u52 52) u80 80),Z1954,Z1954⟩,⟨(R u57 Z2943 57),(R Z7131 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4266 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5347 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z6690,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4652 u114 114),Z609,Z609⟩,⟨(R u126 Z1541 126),(R (R Z5531 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6812,Z2336,Z2336⟩,⟨Z3501,Z7494,Z3501,Z3501⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5001 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R u98 Z1762 98) u114 114),Z5769,(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,⟨(R Z2635 u52 52),Z6928,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,(R (R Z7646 u28 28) u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4084,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1100 u30 30),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7179 u75 75),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,(R Z5390 u90 90),Z1296,Z1296⟩,⟨(R u107 Z2216 107),Z6732,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3353,(R Z7351 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z650,(R (R Z4732 u63 63) u127 127),Z650,Z650⟩,⟨Z1590,(R Z5575 u114 114),Z1590,Z1590⟩,⟨Z2401,(R Z6843 u28 28),Z2401,Z2401⟩,⟨Z3545,(R Z7527 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z875,(R (R Z5041 u63 63) u127 127),Z875,Z875⟩,⟨Z1818,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1818,Z1818⟩,⟨Z2659,(R Z6975 u85 85),Z2659,Z2659⟩,⟨Z3741,(R Z7696 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7713,(R u1 Z4 1)⟩,⟨Z880,(R (R Z5050 u63 63) u127 127),Z880,Z880⟩,⟨(R (R Z1841 u34 34) u52 52),Z5958,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2700,Z6985,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4102,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z5206 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6427,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7196 u75 75) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4332,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5401 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6739,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3373,Z7366,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4908 u84 84),Z657,Z657⟩,⟨(R Z1603 u127 127),(R Z5602 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2428 107),Z6852,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3563,Z7552,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,(R (R Z7739 u28 28) u52 52),(R u65 Z23 65)⟩,⟨Z932,(R (R Z5080 u84 84) u90 90),Z932,Z932⟩,⟨Z1861,Z6031,Z1861,Z1861⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7031,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z289,(R Z4146 u84 84),Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2036 56),Z6519,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7241 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4419 u63 63) u127 127),Z450,Z450⟩,⟨Z1389,(R Z5458 u114 114),Z1389,Z1389⟩,⟨(R u107 Z2270 107),(R Z6769 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3424,(R Z7419 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z703,(R Z4945 u90 90),Z703,Z703⟩,⟨(R Z1655 u80 80),(R (R (R Z5642 u63 63) u114 114) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2482,Z6887,Z2482,Z2482⟩,⟨Z3606,(R Z7588 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7776,(R u1 Z40 1)⟩,⟨Z973,(R Z5113 u84 84),Z973,Z973⟩,⟨(R u117 Z1911 117),(R (R Z6226 u52 52) u75 75),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2894 56),(R Z7073 u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4216,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1189 56),(R Z5332 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2080 u120 120),Z6653,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3204 126),(R (R Z7288 u52 52) u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4564,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1476,Z5509,Z1476,Z1476⟩,⟨(R u76 Z2288 76),Z6795,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3469,(R (R Z7472 u52 52) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4973 u114 114),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6904 u75 75),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3647,Z7619,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4051 u84 84),Z7839,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5150 u84 84),Z1079,Z1079⟩,⟨(R u98 Z1963 98),Z6374,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2948 57),(R Z7156 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4287 u90 90),Z334,Z334⟩,⟨Z1235,(R Z5356 u90 90),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6714 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7326,Z3323,Z3323⟩⟩,⟨⟨Z625,(R Z4685 u114 114),Z625,Z625⟩,⟨Z1554,Z5544,Z1554,Z1554⟩,⟨(R Z2346 u125 125),(R Z6823 u85 85),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R Z7506 u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R Z5015 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R (R Z5788 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2645,(R Z6942 u80 80),Z2645,Z2645⟩,⟨Z3713,(R Z7673 u85 85),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,Z7718,(R u1 Z10 1)⟩,⟨Z885,(R Z5060 u84 84),Z885,Z885⟩,⟨(R u98 Z1848 98),Z5978,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6995 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4118 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z5221 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6446,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7209 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4348 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1360,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1360,Z1360⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z6750 u75 75),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4914 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z5610,Z1614,Z1614⟩,⟨(R u107 Z2438 107),Z6869,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z7559 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R (R Z7752 u28 28) u52 52),(R u65 Z27 65)⟩,⟨Z941,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z941,Z941⟩,⟨Z1869,Z6082,Z1869,Z1869⟩,⟨(R u62 Z2792 62),(R Z7047 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,(R (R Z4168 u84 84) u114 114),Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5298 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),(R Z6545 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3118,(R Z7247 u75 75),Z3118,Z3118⟩⟩,⟨⟨(R Z461 u12 12),Z4441,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1393 u75 75),(R Z5467 u114 114),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2274 107),Z6775,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3430,(R Z7437 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨Z2497,(R Z6891 u28 28),Z2497,Z2497⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,Z7784,(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5120 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1928,(R Z6294 u80 80),Z1928,Z1928⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7097 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4232 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2089 57),(R Z6666 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7301 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R Z4587 u63 63) u127 127),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨(R Z1496 u125 125),(R Z5515 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2316 u46 46),Z6801,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3473,(R (R Z7477 u52 52) u80 80),Z3473,Z3473⟩⟩,⟨⟨Z773,Z4984,Z773,Z773⟩,⟨(R u98 Z1749 98),(R (R Z5746 u63 63) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6918,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3663,Z7623,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,(R (R Z5166 u84 84) u114 114),Z1086,Z1086⟩,⟨(R u98 Z1969 98),Z6386,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2953 121),(R Z7161 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4294 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5367 u90 90) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6719 u85 85),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3331,(R (R Z7333 u28 28) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z632,(R (R (R Z4690 u63 63) u114 114) u127 127),Z632,Z632⟩,⟨Z1574,Z5559,Z1574,Z1574⟩,⟨(R u126 Z2384 126),Z6833,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,Z7516,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R Z5030 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2649,(R Z6957 u52 52),Z2649,Z2649⟩,⟨Z3729,(R Z7677 u85 85),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7722,(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5068 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨(R u117 Z2757 117),Z7003,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z267,(R Z4124 u84 84),Z267,Z267⟩,⟨(R Z1126 u85 85),(R Z5241 u114 114),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2021 71),(R Z6470 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7217 u28 28) u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4369,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5423,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,(R Z6755 u75 75),Z2253,Z2253⟩,⟨Z3386,Z7394,Z3386,Z3386⟩⟩,⟨⟨Z685,(R (R (R Z4920 u63 63) u84 84) u127 127),Z685,Z685⟩,⟨Z1633,Z5625,Z1633,Z1633⟩,⟨Z2459,Z6873,Z2459,Z2459⟩,⟨Z3575,(R Z7572 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R (R Z7757 u28 28) u52 52),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5096 u84 84) u114 114),Z958,Z958⟩,⟨(R Z1894 u53 53),Z6118,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,(R Z7056 u85 85),Z2825,Z2825⟩⟩,⟨⟨Z297,(R (R (R Z4187 u63 63) u84 84) u127 127),Z297,Z297⟩,⟨(R u71 Z1165 71),(R Z5315 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z6577,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7259 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4510 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),Z5486,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6781 u80 80) u85 85),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3446,(R (R Z7447 u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),Z4959,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5686 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2504 u80 80),Z6896,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3617,Z7599,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7792 u52 52),(R u65 Z67 65)⟩,⟨Z1028,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1028,Z1028⟩,⟨(R (R Z1950 u34 34) u46 46),(R Z6325 u80 80),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u57 Z2940 57),Z7124,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4251 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R Z5344 u90 90),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6682 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3303 126),Z7309,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),Z4644,(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R u126 Z1530 126),Z5521,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,Z6807,Z2323,Z2323⟩,⟨Z3495,(R (R Z7484 u52 52) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z780 u12 12),Z4995,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u98 Z1759 98) u114 114),Z5763,(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z6922 u28 28),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3689,(R Z7637 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4076,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1095,(R (R Z5178 u84 84) u114 114),Z1095,Z1095⟩,⟨(R u7 Z1984 7),Z6406,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z7173 u75 75) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5376 u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u98 Z2177 98),Z6727,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3341,Z7346,Z3341,Z3341⟩⟩,⟨⟨Z646,(R (R Z4706 u63 63) u127 127),Z646,Z646⟩,⟨Z1580,(R Z5566 u114 114),Z1580,Z1580⟩,⟨(R u126 Z2391 126),Z6838,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,(R Z7522 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z866,(R Z5036 u114 114),Z866,Z866⟩,⟨(R u107 Z1799 107),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2656,Z6967,Z2656,Z2656⟩,⟨Z3737,(R Z7692 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z7728 u52 52),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5074 u84 84) u90 90),Z917,Z917⟩,⟨(R u98 Z1857 98),(R Z6022 u52 52),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R u117 (R Z2770 u85 85) 117) u125 125),Z7023,(R (R u117 (R Z2770 u85 85) 117) u125 125),(R (R u117 (R Z2770 u85 85) 117) u125 125)⟩⟩,⟨⟨Z271,(R Z4138 u84 84),Z271,Z271⟩,⟨(R u7 Z1132 7),(R Z5262 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7232 u75 75) u85 85),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4400 u114 114),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1374,Z5432,Z1374,Z1374⟩,⟨(R (R Z2264 u12 12) u43 43),Z6765,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3413,(R (R Z7409 u52 52) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z699 u80 80),(R Z4937 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1641,(R Z5632 u114 114),Z1641,Z1641⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6879 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3593,Z7582,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3862,(R Z7762 u28 28),Z35⟩,⟨(R Z967 u84 84),(R Z5105 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1900 117),(R Z6162 u52 52),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2864 117),Z7062,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4200,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1177 u85 85),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2074,(R Z6594 u52 52),Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R Z7278 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4528,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1464,(R Z5497 u114 114),Z1464,Z1464⟩,⟨(R u76 Z2284 76),(R Z6787 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3454,(R Z7456 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4966,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3627,Z7614,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3935,Z7827,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1048 u53 53),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u98 Z1955 98),Z6350,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2944 57),(R Z7132 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4270 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5350 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6694 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,Z7316,Z3318,Z3318⟩⟩,⟨⟨Z615,Z4668,Z615,Z615⟩,⟨(R u126 Z1542 126),Z5532,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,Z6813,Z2339,Z2339⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z5006 u114 114),Z811,Z811⟩,⟨(R (R u98 Z1763 98) u114 114),Z5772,(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,⟨Z2640,(R Z6933 u80 80),Z2640,Z2640⟩,⟨Z3696,(R (R Z7647 u28 28) u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4092,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1101 u30 30),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6411 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2965,(R Z7181 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5391 u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2217 107),(R Z6733 u80 80),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3355,(R Z7356 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z651,(R Z4904 u84 84),Z651,Z651⟩,⟨Z1591,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1591,Z1591⟩,⟨Z2403,(R Z6844 u28 28),Z2403,Z2403⟩,⟨Z3546,(R (R Z7529 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨Z876,(R Z5042 u114 114),Z876,Z876⟩,⟨Z1823,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1823,Z1823⟩,⟨Z2660,(R Z6976 u85 85),Z2660,Z2660⟩,⟨Z3750,Z7698,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7714,(R u1 Z5 1)⟩,⟨Z881,(R (R Z5056 u63 63) u127 127),Z881,Z881⟩,⟨(R u98 Z1845 98),(R Z5962 u75 75),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6986,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4113,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2007 71),Z6430,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7198 u75 75) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4340,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1353,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2236 107),Z6742,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3375,(R Z7368 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4909 u84 84),Z663,Z663⟩,⟨(R Z1604 u127 127),Z5603,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2431,Z6863,Z2431,Z2431⟩,⟨Z3564,Z7553,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,(R Z7748 u28 28),(R u65 Z24 65)⟩,⟨Z935,(R (R Z5081 u84 84) u90 90),Z935,Z935⟩,⟨Z1862,Z6046,Z1862,Z1862⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7032 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z290,(R Z4150 u84 84),Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5286 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2038 56),(R Z6526 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7242 u75 75),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4420 u63 63) u127 127),Z458,Z458⟩,⟨(R Z1390 u75 75),(R (R Z5463 u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2271 107),Z6770,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3425,(R (R Z7428 u80 80) u85 85),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4946 u90 90) u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1656 u80 80),Z5645,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2485,Z6888,Z2485,Z2485⟩,⟨Z3608,(R Z7590 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7780 u52 52),(R u1 Z41 1)⟩,⟨Z976,(R (R (R Z5114 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨(R u117 Z1914 117),(R Z6255 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7076 u80 80),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4224,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),(R Z5333 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2081 u120 120),Z6654,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7294 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4566 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1479,Z5511,Z1479,Z1479⟩,⟨Z2295,(R Z6796 u28 28),Z2295,Z2295⟩,⟨Z3470,(R Z7474 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z762,Z4977,Z762,Z762⟩,⟨(R u98 Z1739 98),(R (R Z5737 u63 63) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2547 121),(R (R Z6905 u75 75) u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7620,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4052 u84 84),Z7843,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R (R Z5151 u84 84) u114 114),Z1080,Z1080⟩,⟨Z1965,Z6377,Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7158,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4288 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5361 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z6716 u80 80),Z2136,Z2136⟩,⟨Z3325,Z7328,Z3325,Z3325⟩⟩,⟨⟨Z628,(R Z4686 u114 114),Z628,Z628⟩,⟨Z1555,(R Z5545 u114 114),Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R Z6829 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3515,(R Z7508 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,(R Z5817 u114 114),Z1777,Z1777⟩,⟨Z2646,(R Z6949 u28 28),Z2646,Z2646⟩,⟨Z3715,(R Z7674 u85 85),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7719,(R u1 Z12 1)⟩,⟨Z887,(R Z5062 u84 84),Z887,Z887⟩,⟨Z1849,Z5986,Z1849,Z1849⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6996 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u85 85),(R Z5229 u114 114),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2016 71),(R Z6450 u85 85),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R Z7211 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1361,Z1361⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z6751 u75 75),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3382,Z7384,Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4915 u84 84) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5611 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6870,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,Z7561,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z942,(R Z5088 u84 84),Z942,Z942⟩,⟨Z1871,Z6083,Z1871,Z1871⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7049 u75 75),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z294,(R Z4170 u84 84),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5301 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),(R Z6546 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3119,(R (R Z7251 u28 28) u75 75),Z3119,Z3119⟩⟩,⟨⟨(R Z462 u12 12),(R Z4448 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5472 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6777 u52 52),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3441,(R Z7438 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z4954,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R (R Z5662 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2501,Z6892,Z2501,Z2501⟩,⟨Z3614,(R Z7594 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z7787,(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5121 u84 84) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1934,(R (R Z6310 u28 28) u80 80),Z1934,Z1934⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7101,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4246,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),(R Z5340 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2091 57),(R Z6667 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),(R Z7303 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R Z4588 u63 63) u127 127),(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨(R (R Z1497 u85 85) u125 125),Z5516,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨(R Z2318 u46 46),Z6802,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3475,(R Z7478 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z774,(R Z4985 u114 114),Z774,Z774⟩,⟨(R u98 Z1751 98),(R (R Z5752 u63 63) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R Z2581 u34 34) u52 52),Z6919,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3675,Z7627,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨Z1088,(R Z5170 u84 84),Z1088,Z1088⟩,⟨Z1974,(R Z6394 u52 52),Z1974,Z1974⟩,⟨(R u121 Z2955 121),Z7162,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4305 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5371 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u34 34) u46 46),Z6720,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3333,(R Z7337 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z635,(R (R (R Z4691 u63 63) u114 114) u127 127),Z635,Z635⟩,⟨(R Z1577 u63 63),(R Z5560 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2386 126),Z6834,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,Z7517,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),Z5031,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z5830,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R Z6959 u85 85),Z2651,Z2651⟩,⟨Z3732,(R Z7688 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7723,(R u1 Z16 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5071 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1854,Z6007,Z1854,Z1854⟩,⟨(R (R u117 Z2766 117) u125 125),Z7005,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4126 u84 84) u90 90),Z268,Z268⟩,⟨(R Z1127 u85 85),Z5245,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2022 71),(R Z6471 u85 85),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7221 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨Z2254,(R Z6758 u75 75),Z2254,Z2254⟩,⟨Z3388,(R Z7398 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z687,(R Z4921 u90 90),Z687,Z687⟩,⟨Z1634,(R Z5626 u114 114),Z1634,Z1634⟩,⟨Z2461,Z6874,Z2461,Z2461⟩,⟨Z3579,(R Z7578 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7758 u28 28),(R u65 Z32 65)⟩,⟨Z961,(R (R (R Z5101 u63 63) u84 84) u127 127),Z961,Z961⟩,⟨(R Z1895 u53 53),Z6126,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2831 56),Z7057,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z298,(R (R (R Z4188 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨(R u71 Z1172 71),(R Z5319 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,Z6578,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7261 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4512 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5487 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2280,(R Z6782 u80 80),Z2280,Z2280⟩,⟨Z3447,(R (R Z7449 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R Z4960 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5691,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2505 u80 80),Z6897,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3618,Z7601,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3907,Z7823,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1044,(R Z5128 u84 84),Z1044,Z1044⟩,⟨(R u98 Z1951 98),(R Z6327 u80 80),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2941 57),(R Z7126 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4254 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R Z5345 u90 90),Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z6683 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),(R Z7310 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4646 u63 63) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1535 126),Z5524,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,(R Z6808 u28 28),Z2325,Z2325⟩,⟨Z3498,Z7490,Z3498,Z3498⟩⟩,⟨⟨Z782,(R Z4996 u114 114),Z782,Z782⟩,⟨(R u98 Z1760 98),(R (R Z5767 u63 63) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨Z3690,(R Z7639 u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,Z4080,Z164,Z164⟩,⟨(R Z1097 u30 30),(R (R Z5181 u84 84) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),Z6407,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z7174 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5380 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u98 Z2180 98),(R Z6729 u52 52),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3351,Z7347,Z3351,Z3351⟩⟩,⟨⟨Z647,(R (R Z4730 u63 63) u127 127),Z647,Z647⟩,⟨Z1581,Z5570,Z1581,Z1581⟩,⟨(R u126 Z2393 126),(R Z6841 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3533,(R Z7525 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z869,Z5037,Z869,Z869⟩,⟨(R u107 Z1805 107),(R (R Z5846 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,(R Z6969 u52 52),Z2657,Z2657⟩,⟨Z3738,(R Z7693 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7732 u52 52),(R u65 Z20 65)⟩,⟨Z921,(R (R Z5075 u84 84) u90 90),Z921,Z921⟩,⟨(R u98 Z1858 98),Z6026,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R u117 (R Z2771 u85 85) 117) u125 125),Z7024,(R (R u117 (R Z2771 u85 85) 117) u125 125),(R (R u117 (R Z2771 u85 85) 117) u125 125)⟩⟩,⟨⟨Z285,(R Z4139 u84 84),Z285,Z285⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z6510,Z2031,Z2031⟩,⟨Z3071,(R (R Z7234 u75 75) u85 85),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4404,Z440,Z440⟩,⟨Z1376,(R Z5437 u114 114),Z1376,Z1376⟩,⟨(R (R Z2265 u12 12) u43 43),Z6766,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3415,(R Z7412 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z700 u80 80),(R Z4938 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1643,Z5636,Z1643,Z1643⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6884 u75 75),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3594,Z7584,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R (R Z7764 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5107 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,(R Z6178 u75 75),Z1902,Z1902⟩,⟨(R (R Z2876 u120 120) u127 127),Z7064,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4202,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5327 u90 90),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z6634,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z7281 u52 52) u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4530 u114 114),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1469 u30 30),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,(R Z6789 u80 80),Z2285,Z2285⟩,⟨Z3455,(R Z7457 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),Z4969,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5711 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z6901 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,Z7615,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3971 u63 63) u127 127),(R Z7828 u52 52),Z88⟩,⟨(R Z1049 u53 53),(R (R Z5142 u84 84) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u98 Z1957 98),Z6358,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2945 57),(R Z7133 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6698,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,Z7321,Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R Z4670 u63 63) u127 127),Z620,Z620⟩,⟨(R u126 Z1546 126),Z5540,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),Z6814,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,Z7496,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u98 Z1764 98) u114 114),(R (R Z5773 u63 63) u127 127),(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,⟨Z2642,(R (R Z6934 u80 80) u85 85),Z2642,Z2642⟩,⟨Z3707,(R (R (R Z7650 u28 28) u52 52) u85 85),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4093,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5193 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z6422,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7182 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4316,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2220 107),Z6735,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3357,(R Z7357 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4905 u84 84) u90 90),Z652,Z652⟩,⟨Z1600,(R (R Z5586 u63 63) u127 127),Z1600,Z1600⟩,⟨(R Z2423 u43 43),(R (R Z6846 u28 28) u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,Z7533,Z3547,Z3547⟩⟩,⟨⟨Z877,(R Z5045 u114 114),Z877,Z877⟩,⟨Z1825,(R (R Z5868 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2661,(R Z6977 u85 85),Z2661,Z2661⟩,⟨Z3753,Z7699,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7715,(R u1 Z6 1)⟩,⟨Z882,(R (R Z5057 u84 84) u90 90),Z882,Z882⟩,⟨(R u98 Z1846 98),Z5966,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6988,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4115,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5209,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6434,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7204 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨Z1355,(R (R Z5403 u90 90) u114 114),Z1355,Z1355⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6743,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨Z3376,Z7377,Z3376,Z3376⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4911 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),Z5606,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2432 107),Z6864,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,(R Z7555 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z5082 u84 84) u90 90) u114 114),Z938,Z938⟩,⟨Z1863,(R Z6062 u28 28),Z1863,Z1863⟩,⟨(R u62 Z2789 62),(R Z7037 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R Z4158 u84 84),Z291,Z291⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z6527 u52 52),Z2041,Z2041⟩,⟨Z3115,(R Z7244 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z459,Z4421,Z459,Z459⟩,⟨(R Z1391 u75 75),Z5465,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6772,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3427,(R (R Z7430 u80 80) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4947 u90 90),Z705,Z705⟩,⟨(R Z1657 u80 80),(R (R Z5646 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2488,(R Z6889 u85 85),Z2488,Z2488⟩,⟨Z3610,(R Z7591 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,Z7782,(R u1 Z43 1)⟩,⟨Z982,(R Z5117 u84 84),Z982,Z982⟩,⟨Z1919,Z6269,Z1919,Z1919⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7078 u80 80),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4228,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5334 u90 90) u114 114),Z1193,Z1193⟩,⟨(R Z2082 u120 120),Z6655,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),(R (R Z7295 u80 80) u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4582,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1485,Z5513,Z1485,Z1485⟩,⟨Z2310,Z6799,Z2310,Z2310⟩,⟨Z3471,(R Z7475 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z768,(R (R Z4978 u63 63) u127 127),Z768,Z768⟩,⟨(R u98 Z1740 98),(R Z5741 u114 114),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2548 121),(R Z6911 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7621 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R Z7844 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨Z1966,Z6379,Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7159,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4290 u90 90) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6717,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3326,(R Z7330 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z629,(R Z4687 u114 114),Z629,Z629⟩,⟨Z1556,Z5549,Z1556,Z1556⟩,⟨(R u126 Z2380 126),Z6830,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5020 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5818,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2647,Z6953,Z2647,Z2647⟩,⟨Z3725,(R Z7675 u85 85),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7720,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5066 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,Z6002,Z1850,Z1850⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6997 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4120 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1124 u85 85),Z5233,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2018 71),(R (R Z6455 u28 28) u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R (R Z7213 u52 52) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4366 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6752 u75 75) u85 85),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3384,(R Z7386 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4916 u84 84),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6871,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z7562 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7755 u28 28),(R u65 Z29 65)⟩,⟨Z943,(R Z5089 u84 84),Z943,Z943⟩,⟨Z1876,Z6086,Z1876,Z1876⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7054,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z295,(R Z4182 u84 84),Z295,Z295⟩,⟨(R u71 Z1161 71),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2049 56),(R Z6547 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3120,(R (R Z7253 u28 28) u75 75),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4466 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1427,Z5481,Z1427,Z1427⟩,⟨(R u107 Z2276 107),(R Z6779 u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3443,(R Z7440 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4955,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),Z5665,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2502 u80 80),Z6894,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3615,(R (R Z7595 u28 28) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3878,Z7788,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1024,(R Z5122 u84 84),Z1024,Z1024⟩,⟨(R Z1948 u46 46),(R (R Z6311 u28 28) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2938 57),(R Z7112 u85 85),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1199,(R Z5341 u90 90),Z1199,Z1199⟩,⟨(R u57 Z2093 57),Z6670,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7307,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),Z4624,(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨(R (R Z1498 u85 85) u125 125),Z5519,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R Z2319 u46 46),(R Z6804 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3489,(R Z7479 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z778,Z4989,Z778,Z778⟩,⟨(R u98 Z1753 98),Z5761,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2582 u52 52),(R Z6920 u85 85),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3677,(R Z7628 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,Z4068,Z160,Z160⟩,⟨Z1089,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1089,Z1089⟩,⟨Z1977,(R Z6395 u52 52),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7165 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4306 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u98 Z2164 98),Z6724,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3335,(R Z7338 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z641,(R (R (R Z4692 u63 63) u114 114) u127 127),Z641,Z641⟩,⟨(R Z1578 u63 63),Z5564,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2388 126),Z6835,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,Z7518,Z3524,Z3524⟩⟩,⟨⟨(R Z859 u85 85),Z5034,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1791 u43 43),(R (R Z5837 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,(R Z6961 u28 28),Z2652,Z2652⟩,⟨Z3733,(R Z7690 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7725 u52 52),(R u1 Z17 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u98 Z1855 98),Z6010,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R u117 (R Z2767 u85 85) 117) u125 125),Z7016,(R (R u117 (R Z2767 u85 85) 117) u125 125),(R (R u117 (R Z2767 u85 85) 117) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4128 u84 84) u90 90),Z269,Z269⟩,⟨Z1128,(R (R Z5246 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R (R Z6486 u52 52) u85 85),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7223 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4376,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5425 u114 114),Z1369,Z1369⟩,⟨Z2256,(R Z6760 u75 75),Z2256,Z2256⟩,⟨Z3390,(R Z7400 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z4931 u114 114),Z695,Z695⟩,⟨Z1637,Z5630,Z1637,Z1637⟩,⟨Z2463,(R Z6876 u52 52),Z2463,Z2463⟩,⟨Z3589,Z7579,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R Z7759 u28 28),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5102 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u53 53),(R Z6130 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7058 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4192 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5320 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,Z6579,Z2067,Z2067⟩,⟨(R u62 Z3181 62),(R (R Z7263 u52 52) u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4516,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1447,(R Z5488 u114 114),Z1447,Z1447⟩,⟨(R u76 Z2281 76),(R (R Z6783 u28 28) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3451,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),Z4964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5692 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2506 u80 80),Z6898,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3619,Z7612,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,Z7824,(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R Z5131 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,(R Z6334 u80 80),Z1952,Z1952⟩,⟨(R u57 Z2942 57),(R Z7130 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4260 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5346 u90 90) u114 114),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7313,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R (R Z4647 u63 63) u127 127),Z599,Z599⟩,⟨(R u126 Z1536 126),(R Z5526 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z6811,Z2334,Z2334⟩,⟨Z3500,(R Z7491 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z783 u12 12),Z5000,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R u98 Z1761 98) u114 114),(R Z5768 u114 114),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨Z2632,Z6926,Z2632,Z2632⟩,⟨Z3691,(R (R Z7641 u52 52) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4082,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6409 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R (R Z7178 u28 28) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2185,(R Z6731 u75 75),Z2185,Z2185⟩,⟨Z3352,Z7349,Z3352,Z3352⟩⟩,⟨⟨Z649,(R (R Z4731 u63 63) u127 127),Z649,Z649⟩,⟨Z1582,(R (R Z5571 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u126 Z2394 126),(R Z6842 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3534,(R Z7526 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z873,Z5040,Z873,Z873⟩,⟨Z1814,(R (R Z5852 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2658,(R (R Z6972 u28 28) u85 85),Z2658,Z2658⟩,⟨Z3739,(R (R Z7695 u28 28) u52 52),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7735 u28 28),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5077 u84 84) u90 90),Z922,Z922⟩,⟨(R u98 Z1859 98),Z6029,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2772,(R Z7025 u52 52),Z2772,Z2772⟩⟩,⟨⟨Z287,(R Z4142 u84 84),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5270,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z6514,Z2032,Z2032⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z7236 u52 52) u75 75) u85 85),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z446,Z4416,Z446,Z446⟩,⟨Z1378,(R (R Z5442 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6767 u85 85),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3420,(R (R Z7413 u28 28) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R Z701 u80 80),(R Z4939 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1650,(R (R Z5637 u63 63) u127 127),Z1650,Z1650⟩,⟨(R (R Z2478 u46 46) u64 64),Z6885,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3595,(R Z7586 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨Z969,(R Z5108 u84 84),Z969,Z969⟩,⟨(R u117 Z1903 117),(R (R Z6195 u28 28) u75 75),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2881 56),(R (R Z7070 u80 80) u85 85),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4211,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R Z5328 u90 90),Z1184,Z1184⟩,⟨Z2078,(R Z6646 u52 52),Z2078,Z2078⟩,⟨(R u126 Z3202 126),(R Z7283 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4532 u114 114),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5502 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2286 76),(R (R Z6791 u52 52) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3456,(R Z7458 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),Z4971,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),(R (R Z6902 u75 75) u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,(R Z7616 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4049 u84 84),Z7834,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u98 Z1961 98),Z6359,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z2946 57),Z7139,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4276 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5352 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6710 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z621,(R (R Z4671 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1547 u90 90),(R (R Z5541 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2344 u125 125),(R Z6816 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,Z7497,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5011 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1765,Z1765⟩,⟨Z2643,(R Z6937 u80 80),Z2643,Z2643⟩,⟨Z3708,(R Z7654 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z4095,Z194,Z194⟩,⟨Z1113,(R Z5195 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z6425,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7184 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4326,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R (R Z5397 u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2223 107),Z6737,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3359,(R Z7358 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4906 u84 84),Z653,Z653⟩,⟨(R Z1601 u127 127),(R Z5592 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2425 u63 63),(R Z6847 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3548,(R Z7537 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z878,(R (R (R Z5046 u63 63) u114 114) u127 127),Z878,Z878⟩,⟨Z1827,Z5899,Z1827,Z1827⟩,⟨Z2663,(R Z6978 u85 85),Z2663,Z2663⟩,⟨Z3754,(R Z7703 u52 52),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34671 ok34671)
