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
private def s21988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150539923744552026166) (lf 90117) (lf 90117)) (node (lf 35737416622121) (lf 7674539170375017906196) (lf 35737416622121) (lf 35737416622121)) (lf 15101321375) (lf 3441021)) (node (node (lf 918828892453707908) (lf 116561923440716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564735) (lf 891797393312579610) (lf 1564735) (lf 1564735)) (lf 2023603) (lf 7084369465202851627036)) (node (node (lf 118759605043336) (lf 7305541231908302716936) (lf 118759605043336) (lf 118759605043336)) (node (lf 14564270279) (lf 891813892429758502) (lf 14564270279) (lf 14564270279)) (lf 3244303) (lf 918836583665713192)) (node (node (lf 1351717) (lf 1044939576281907208) (lf 1351717) (lf 1351717)) (lf 14832803989) (lf 3408193) (lf 918834384642424884))) (node (node (node (lf 1335443) (lf 7822320309438543102010) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 7969786154746709934100) (lf 3691421747) (lf 3691421747)) (lf 141302345490641) (lf 1008892084880637963)) (node (node (lf 3288473613) (lf 123159932829786) (lf 3288473613) (lf 3288473613)) (node (lf 860289795624386718) (lf 891802890870751264) (lf 860289795624386718) (lf 860289795624386718)) (lf 2039929) (lf 7379562406379015110684)) (node (node (lf 981886983952621714) (lf 693629111150755848) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8560262142083443769480) (lf 127557845057578) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3277083) (lf 14227767336)) (node (node (lf 127005875298467) (lf 7010429357724455305228) (lf 127005875298467) (lf 127005875298467)) (lf 66526963769429) (lf 3211601) (lf 1008911876090232884))) (node (node (node (lf 1220741) (lf 126456320278586) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503578662) (lf 84664543035414) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15638257863) (lf 13422878792)) (node (node (lf 1543675923) (lf 936825696562053132) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231119024) (lf 118759604551712) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2105533) (lf 9150539909450900865052)) (node (node (lf 8117414155484147122316) (lf 101164196823048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712209) (lf 936853188446388286) (lf 1712209) (lf 1712209)) (lf 3309863) (lf 8264961094718503436332)) (node (node (lf 26941055131685) (lf 891789696731185164) (lf 26941055131685) (lf 26941055131685)) (lf 14564368585) (lf 3440987) (lf 14227767348))) (node (node (node (lf 900799099506311300) (lf 119859653066816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11585104751532957909034) (lf 891809487940616214) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1892527) (lf 1116978477548240924)) (node (node (lf 14295474325) (lf 936845487771353136) (lf 14295474325) (lf 14295474325)) (node (lf 12027628456416746422278) (lf 7305703376888051138596) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3547567) (lf 100059182432296)) (node (node (lf 53328528777233) (lf 792708304429465608) (lf 53328528777233) (lf 53328528777233)) (node (lf 1728595) (lf 1044949476047454278) (lf 1728595) (lf 1728595)) (lf 3473717) (lf 8265060173910305767468)) (node (node (lf 103365704188044) (lf 1044931879968833548) (lf 103365704188044) (lf 103365704188044)) (lf 14832853197) (lf 3539313) (lf 7527136373262611120182)))) (node (node (node (node (lf 155659) (lf 119858981978166) (lf 155659) (lf 155659)) (node (lf 3288703017) (lf 936830091722489876) (lf 3288703017) (lf 3288703017)) (lf 53332690018385) (lf 3383707)) (node (node (lf 647215) (lf 126457528238156) (lf 647215) (lf 647215)) (node (lf 96111964126363120197550110) (lf 7969741122048971030554) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 958549) (lf 8043600157037493141532)) (node (node (lf 85232590831888008332066826) (lf 666607513118081032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128107132035271) (lf 127555698212902) (lf 128107132035271) (lf 128107132035271)) (lf 3195157) (lf 1116994970222805032)) (node (node (lf 11611185315) (lf 1044943974328483848) (lf 11611185315) (lf 11611185315)) (lf 14967054535) (lf 3522881) (lf 12214255668))) (node (node (node (lf 1409359877) (lf 8265060181606887161914) (lf 1409359877) (lf 1409359877)) (node (lf 12282388643) (lf 936849887495585812) (lf 12282388643) (lf 12282388643)) (lf 1013431976714764496) (lf 123154362794024)) (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028256) (lf 891803990382395424) (lf 175926223028256) (lf 175926223028256)) (lf 206716307144792) (lf 105563585773596)) (node (node (lf 15944730714125) (lf 101164196741128) (lf 15944730714125) (lf 15944730714125)) (node (lf 182526178623565) (lf 127555698294832) (lf 182526178623565) (lf 182526178623565)) (lf 3490077) (lf 15033172008)) (node (node (lf 1035927981531652230) (lf 8191020978444014092300) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1549304248956297288) (lf 3375445) (lf 918844280247222324))) (node (node (node (lf 188423) (lf 8265042170506912530496) (lf 188423) (lf 188423)) (node (lf 105015777091751) (lf 104457765650454) (lf 105015777091751) (lf 105015777091751)) (lf 16577781959) (lf 1117015861950873696)) (node (node (lf 12013707411) (lf 104461859536928) (lf 12013707411) (lf 12013707411)) (node (lf 14295867593) (lf 127556100014112) (lf 14295867593) (lf 14295867593)) (lf 17249018049) (lf 9150566931048665137180)) (node (node (lf 2214846487) (lf 999873890375434248) (lf 2214846487) (lf 2214846487)) (node (lf 6510223437) (lf 999907981276201030) (lf 6510223437) (lf 6510223437)) (lf 3195179) (lf 8043618180232095678508)) (node (node (lf 26941055082509) (lf 7969732107153134878732) (lf 26941055082509) (lf 26941055082509)) (lf 1558312547588464722) (lf 3342687) (lf 15033172020))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 104466222637234) (lf 114361557975062) (lf 104466222637234) (lf 104466222637234)) (lf 24696946736) (lf 7822194192156302082076)) (node (node (lf 1252017190627065862) (lf 114361558327376) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12027736546106338197510) (lf 891813892295540772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3227913) (lf 112155286732840)) (node (node (lf 87046201075363972919820304) (lf 7010555456314998652936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295916691) (lf 1044957173836922968) (lf 14295916691) (lf 14295916691)) (lf 3408183) (lf 8265096202707324796972)) (node (node (lf 3288719399) (lf 127555697999884) (lf 3288719399) (lf 3288719399)) (lf 15101304989) (lf 3375481) (lf 7527172402059630149686)))) (node (node (node (node (lf 548883) (lf 126456051843126) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 6494001592850987663380) (lf 106114751783085) (lf 106114751783085)) (lf 1585320401457315920) (lf 123154362793995)) (node (node (lf 1433745) (lf 119860995244116) (lf 1433745) (lf 1433745)) (node (lf 106115691405487) (lf 936849887898239002) (lf 106115691405487) (lf 106115691405487)) (lf 8121147447) (lf 100066027552796)) (node (node (lf 120407060603027) (lf 6493920521460625080328) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638077641) (lf 1044943976341749798) (lf 15638077641) (lf 15638077641)) (lf 3211543) (lf 1008916274136809512)) (node (node (lf 30239724216359) (lf 666609712141336588) (lf 30239724216359) (lf 30239724216359)) (lf 16577716423) (lf 3260743) (lf 954865381221548084))) (node (node (node (lf 9463472261) (lf 8486457139288823463994) (lf 9463472261) (lf 9463472261)) (node (lf 837769598262853778) (lf 7969885233938512265236) (lf 837769598262853778) (lf 837769598262853778)) (lf 1153045214430691536) (lf 1008900883591462956)) (node (node (lf 9731940489) (lf 74775045259272) (lf 9731940489) (lf 9731940489)) (node (lf 106115691389105) (lf 108856349114400) (lf 106115691389105) (lf 106115691389105)) (lf 1153058410315186392) (lf 8486403079600620503068)) (node (node (lf 1279038238836817932) (lf 127552475807752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14027432077) (lf 7969885249331675054128) (lf 14027432077) (lf 14027432077)) (lf 3244321) (lf 954857684640104492)) (node (node (lf 26940786663433) (lf 792710503452557324) (lf 26940786663433) (lf 26940786663433)) (lf 1777877) (lf 3490133) (lf 1117002666804314164))) (node (node (node (lf 1368199) (lf 8265060184905422045248) (lf 1368199) (lf 1368199)) (node (lf 1107989974287311014) (lf 90162772344854) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16712016103) (lf 85765396955164)) (node (node (lf 945853788618653843) (lf 936838890701586468) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1646725) (lf 127557308121120) (lf 1646725) (lf 1646725)) (lf 3187075) (lf 123155772080156)) (node (node (lf 4228112411) (lf 828752500516749320) (lf 4228112411) (lf 4228112411)) (node (lf 123709085556937) (lf 127557308973136) (lf 123709085556937) (lf 123709085556937)) (lf 3457325) (lf 7822284272944942678060)) (node (node (lf 11068532859376786292772) (lf 7674593209172499939340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14967087323) (lf 3514795) (lf 7379535399074901999670))) (node (node (node (lf 81000834017446539126980612) (lf 8265123239698251857992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104466155454618) (lf 936857579513495574) (lf 104466155454618) (lf 104466155454618)) (lf 974931) (lf 819740897712701468)) (node (node (lf 14563844233) (lf 5460866824533992112136) (lf 14563844233) (lf 14563844233)) (node (lf 48933703852103) (lf 7969930278730879074340) (lf 48933703852103) (lf 48933703852103)) (lf 3178765) (lf 837769590141796392)) (node (node (lf 2617548835) (lf 855785093397463048) (lf 2617548835) (lf 2617548835)) (lf 1744981) (lf 3391803) (lf 119858310889516)) (node (node (lf 4228243495) (lf 1044943974596919308) (lf 4228243495) (lf 4228243495)) (lf 8265136760400524181660) (lf 3473785) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 8265006138411358617658) (lf 1204357) (lf 1204357)) (node (lf 97318457409680) (lf 1044926382947483668) (lf 97318457409680) (lf 97318457409680)) (lf 123710025212121) (lf 900805696441352220)) (node (node (lf 95668115996806) (lf 126458065109076) (lf 95668115996806) (lf 95668115996806)) (node (lf 864796144299327662) (lf 7674737332057157451802) (lf 864796144299327662) (lf 864796144299327662)) (lf 16712130743) (lf 8043618171436002656284)) (node (node (lf 837756402579759250) (lf 7674512142180183867400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15638012041) (lf 1044953871946547238) (lf 15638012041) (lf 15638012041)) (lf 3326231) (lf 1008918473160097832)) (node (node (lf 88858040197222780681601030) (lf 6124985642184786214924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 135254830153926) (lf 3391821) (lf 900825483422728244))) (node (node (node (lf 10000375941) (lf 9150566947541339553850) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 1044949472692011028) (lf 1499191) (lf 1499191)) (lf 1900708) (lf 954865384644313146)) (node (node (lf 14026940553) (lf 666609718919331852) (lf 14026940553) (lf 14026940553)) (node (lf 141300197695665) (lf 972874282441244704) (lf 141300197695665) (lf 141300197695665)) (lf 1007675) (lf 9150503880653881835548)) (node (node (lf 103914386186381) (lf 7969687068957837836296) (lf 103914386186381) (lf 103914386186381)) (node (lf 14832738445) (lf 1044949474571059248) (lf 14832738445) (lf 14832738445)) (lf 3309861) (lf 11543150636)) (node (node (lf 1333091880732491784) (lf 828747003226963980) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 16711885001) (lf 3277145) (lf 1117004865827602484))) (node (node (node (lf 9740205138888510980100) (lf 9150539929242110165056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711688377) (lf 101166210138134) (lf 16711688377) (lf 16711688377)) (lf 136355080093896) (lf 954848888546983964)) (node (node (lf 46732801122309) (lf 936839990213214246) (lf 46732801122309) (lf 46732801122309)) (node (lf 116561924391044) (lf 7305658340891777351716) (lf 116561924391044) (lf 116561924391044)) (lf 3350935) (lf 94561490010152)) (node (node (lf 12819095707) (lf 828753600028393480) (lf 12819095707) (lf 12819095707)) (node (lf 1008921229187940496) (lf 1044943977952362558) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3309873) (lf 7822320301741961707564)) (node (node (lf 103915728511117) (lf 7010555458514021908492) (lf 103915728511117) (lf 103915728511117)) (lf 14967070875) (lf 3408241) (lf 8264979114614571089974))) (node (node (node (lf 774704907479523460) (lf 126457259802696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953559213) (lf 999917870841004054) (lf 12953559213) (lf 12953559213)) (lf 811091) (lf 954848888547082268)) (node (node (lf 14496727176) (lf 6124949611188743929864) (lf 14496727176) (lf 14496727176)) (node (lf 1477229061658452038) (lf 7305703377987562766374) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 3293453) (lf 1008906378532012072)) (node (node (lf 11208532131) (lf 999900281473581064) (lf 11208532131) (lf 11208532131)) (lf 1531287650886656020) (lf 3244351) (lf 136350985551916)) (node (node (lf 12819226791) (lf 891794094777614356) (lf 12819226791) (lf 12819226791)) (lf 12913153249393756454942) (lf 3219847) (lf 112162400469046))))) (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (node (lf 3288719401) (lf 7969687075554907602964) (lf 3288719401) (lf 3288719401)) (lf 14967070879) (lf 3473789)) (node (node (lf 647185) (lf 119860458373196) (lf 647185) (lf 647185)) (node (lf 35738356244535) (lf 972862187813208090) (lf 35738356244535) (lf 35738356244535)) (lf 1728691) (lf 7379517370382741323804)) (node (node (lf 1269787) (lf 7674476113383164837896) (lf 1269787) (lf 1269787)) (node (lf 15638012103) (lf 936849888703545382) (lf 15638012103) (lf 15638012103)) (lf 3260687) (lf 954865381221548072)) (node (node (lf 29140078370853) (lf 7674737322161552801800) (lf 29140078370853) (lf 29140078370853)) (lf 990910679573217428) (lf 3440961) (lf 954863182198259764))) (node (node (node (lf 89070240841860) (lf 8265042167208377647162) (lf 89070240841860) (lf 89070240841860)) (node (lf 3959857203) (lf 1044931880505704468) (lf 3959857203) (lf 3959857203)) (lf 123709890961617) (lf 1116978478555529244)) (node (node (lf 5435957261) (lf 9150621008329054142554) (lf 5435957261) (lf 5435957261)) (node (lf 1581121) (lf 936838887815544864) (lf 1581121) (lf 1581121)) (lf 1693419988264583256) (lf 8043645193033766928412)) (node (node (lf 1286173) (lf 74768938352648) (lf 1286173) (lf 1286173)) (node (lf 1794253) (lf 855785096081817648) (lf 1794253) (lf 1794253)) (lf 3293467) (lf 1008926169741606952)) (node (node (lf 819750800901554310) (lf 7305577262904345001996) (lf 819750800901554310) (lf 819750800901554310)) (lf 66526426865737) (lf 3244369) (lf 1035933474257109044))) (node (node (node (lf 1351813) (lf 136351925076026) (lf 1351813) (lf 1351813)) (node (lf 11437512784544503578646) (lf 855768595756695574) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15638257831) (lf 1117009264881107028)) (node (node (lf 1812111379) (lf 127552745070604) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620096901296) (lf 15570763808) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1810621) (lf 116558702215196)) (node (node (lf 990895282651824268) (lf 891787497707929608) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 53331750412361) (lf 972881985465417790) (lf 53331750412361) (lf 53331750412361)) (lf 3457321) (lf 100067101294636)) (node (node (lf 26941055131661) (lf 936825693675978764) (lf 26941055131661) (lf 26941055131661)) (lf 15101272265) (lf 3490139) (lf 1008926169741606964))) (node (node (node (lf 106507) (lf 9150593972437638709312) (lf 106507) (lf 106507)) (node (lf 11585104751532957909018) (lf 936845484885409814) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1884334) (lf 10469310492)) (node (node (lf 14295408773) (lf 972874284387729456) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 7674638258362913259556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3383707) (lf 102258474123304)) (node (node (lf 53330676293661) (lf 101164196904968) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107603027) (lf 1044953874094030918) (lf 6107603027) (lf 6107603027)) (lf 3506485) (lf 8486421102795223040044)) (node (node (lf 846773498580074636) (lf 855785093665898508) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853149) (lf 3359091) (lf 8265006136212335362102)))) (node (node (node (node (lf 286731) (lf 8486511180285328752694) (lf 286731) (lf 286731)) (node (lf 4362477613) (lf 972858889278324756) (lf 4362477613) (lf 4362477613)) (lf 53332690018337) (lf 9060024331)) (node (node (lf 81605370723245044590002182) (lf 136353133035596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11732417495893667069982) (lf 972862187813290010) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 958517) (lf 8264961085922410414108)) (node (node (lf 85232590957989897410068490) (lf 5682263782215928414216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128107668906183) (lf 7674737338654227218470) (lf 128107668906183) (lf 128107668906183)) (lf 3227925) (lf 12482723880)) (node (node (lf 11611185285) (lf 7969930263337716285448) (lf 11611185285) (lf 11611185285)) (lf 16577716441) (lf 3547567) (lf 864793387331960884))) (node (node (node (lf 2483101701) (lf 112162668904506) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 127555698065428) (lf 12282388627) (lf 12282388627)) (lf 1153045214564942040) (lf 136348502523944)) (node (node (lf 3288604689) (lf 136354475212896) (lf 3288604689) (lf 3288604689)) (node (lf 175926222913568) (lf 936839987327189024) (lf 175926222913568) (lf 175926222913568)) (lf 136905775456441) (lf 7527172387765978988572)) (node (node (lf 18143888187405) (lf 891787497707847688) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495254455284244492) (lf 7305766433879904206896) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 3522845) (lf 16643981352)) (node (node (lf 8486322024707295297670) (lf 1044916486805815308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15101272277) (lf 3391829) (lf 954873077803057204))) (node (node (node (lf 319495) (lf 9150485886046581620800) (lf 319495) (lf 319495)) (node (lf 855785096552530086) (lf 108856349032470) (lf 855785096552530086) (lf 855785096552530086)) (lf 16577781927) (lf 15033491552)) (node (node (lf 14161191059) (lf 114357464334368) (lf 14161191059) (lf 14161191059)) (node (lf 1679561) (lf 936857579513495584) (lf 1679561) (lf 1679561)) (lf 17248821441) (lf 119857237147676)) (node (node (lf 4228128799) (lf 127552475889672) (lf 4228128799) (lf 4228128799)) (node (lf 6510223433) (lf 127556637884486) (lf 6510223433) (lf 6510223433)) (lf 3244331) (lf 9150422824656682041388)) (node (node (lf 59926672416805) (lf 6494001588452941152268) (lf 59926672416805) (lf 59926672416805)) (lf 12765696389844703002650) (lf 3408225) (lf 15435874356))) (node (node (node (lf 42334217805837) (lf 9150503904843137646664) (lf 42334217805837) (lf 42334217805837)) (node (lf 855787295844221082) (lf 118759604551702) (lf 855787295844221082) (lf 855787295844221082)) (lf 24696717360) (lf 8043555121041219354652)) (node (node (lf 1252030385236402182) (lf 118759604838488) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 15503794375) (lf 936849888569327652) (lf 15503794375) (lf 15503794375)) (lf 3260681) (lf 119852807651368)) (node (node (lf 10625756967207516225552) (lf 7305703361494888349704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1794259) (lf 3424567) (lf 9150539918246993887276)) (node (node (lf 4228259887) (lf 7969849200743446724620) (lf 4228259887) (lf 4228259887)) (lf 14832804045) (lf 3408249) (lf 7822320307239519846454)))) (node (node (node (node (lf 548899) (lf 136351656640566) (lf 548899) (lf 548899)) (node (lf 106114751766673) (lf 828753600833699860) (lf 106114751766673) (lf 106114751766673)) (lf 1585320401457315872) (lf 1105931)) (node (node (lf 1302663) (lf 8486511196778003169364) (lf 1302663) (lf 1302663)) (node (lf 106115691405471) (lf 972878684917268506) (lf 106115691405471) (lf 106115691405471)) (lf 7986798647) (lf 7084387479601361141788)) (node (node (lf 120409073885339) (lf 828743704423596040) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027399305) (lf 7969930279830390702118) (lf 14027399305) (lf 14027399305)) (lf 3227927) (lf 1117002666804314152)) (node (node (lf 56628540153895) (lf 5682263784414951669772) (lf 56628540153895) (lf 56628540153895)) (lf 122060287918278) (lf 3293511) (lf 981886979388424244))) (node (node (node (lf 10000343173) (lf 9150539925943575281722) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461703204) (lf 8191246162823429537812) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 6913024067) (lf 112155286732811)) (node (node (lf 11879456909) (lf 101164197568520) (lf 11879456909) (lf 11879456909)) (node (lf 141300197744825) (lf 118753161723936) (lf 141300197744825) (lf 141300197744825)) (lf 1153058410315055288) (lf 9150485866255372320796)) (node (node (lf 1279039888305586188) (lf 693629111553441800) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1810637) (lf 8191246178216592326704) (lf 1810637) (lf 1810637)) (lf 3277089) (lf 981879282806980652)) (node (node (lf 26940786647049) (lf 891789696731103244) (lf 26940786647049) (lf 26940786647049)) (lf 15101272265) (lf 3539285) (lf 13422362676))) (node (node (node (lf 1630343) (lf 9150503900445091135552) (lf 1630343) (lf 1630343)) (node (lf 1107989974220161190) (lf 792723697592205334) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638257865) (lf 819740897712603164)) (node (node (lf 1220629) (lf 792724802137096230) (lf 1220629) (lf 1220629)) (node (lf 1745101) (lf 999917870841004064) (lf 1745101) (lf 1745101)) (lf 3227907) (lf 9150620974244193681436)) (node (node (lf 4228112407) (lf 7305649318299359805448) (lf 4228112407) (lf 4228112407)) (node (lf 123709085556881) (lf 127557845844056) (lf 123709085556881) (lf 123709085556881)) (lf 3178801) (lf 9150449846254446313516)) (node (node (lf 11068532859376786243596) (lf 7969741114352389636108) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14832853203) (lf 3539297) (lf 7527109351664846848054))) (node (node (node (lf 95118293082253) (lf 119860189937736) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953559227) (lf 127556636950550) (lf 12953559227) (lf 12953559227)) (lf 974899) (lf 837755296490618908)) (node (node (lf 14564139157) (lf 630578716099051528) (lf 14564139157) (lf 14564139157)) (node (lf 44535120453641) (lf 8191327236412815376420) (lf 44535120453641) (lf 44535120453641)) (lf 3195149) (lf 900819985864507432)) (node (node (lf 2885984291) (lf 891813890416492552) (lf 2885984291) (lf 2885984291)) (lf 1531287650886656082) (lf 3440955) (lf 9150593961442522431532)) (node (node (lf 11879702695) (lf 1044949472155140108) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3506553) (lf 7822338321638029361206)))) (node (node (node (node (lf 1335429) (lf 8486367067296275890234) (lf 1335429) (lf 1335429)) (node (lf 105564995960976) (lf 891794094777778196) (lf 105564995960976) (lf 105564995960976)) (lf 123710025212113) (lf 954848891969896476)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (node (lf 864796144299327646) (lf 1044949473094664218) (lf 864796144299327646) (lf 864796144299327646)) (lf 2023655) (lf 8264979100320919928860)) (node (node (lf 981871590655615122) (lf 7969660047360073564168) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 128107668971721) (lf 891809487940616234) (lf 128107668971721) (lf 128107668971721)) (lf 3162395) (lf 13690830888)) (node (node (lf 88859811084653856798556166) (lf 666609713483513868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 135254830104774) (lf 3457357) (lf 918839882200645684))) (node (node (node (lf 11074117765) (lf 119859250413626) (lf 11074117765) (lf 11074117765)) (node (lf 34638307680279) (lf 8191327227616722354196) (lf 34638307680279) (lf 34638307680279)) (lf 1892455) (lf 900825483422728199)) (node (node (lf 14027202705) (lf 792710508485935116) (lf 14027202705) (lf 14027202705)) (node (lf 869299194305118384) (lf 127555160375328) (lf 869299194305118384) (lf 869299194305118384)) (lf 1007725) (lf 112160655638556)) (node (node (lf 103914386137229) (lf 738665108095631368) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436465223) (lf 8191327243009885143088) (lf 5436465223) (lf 5436465223)) (lf 3162407) (lf 7379517379178834346028)) (node (node (lf 90067113590792198824411146) (lf 7305604284502109274124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1777865) (lf 3342681) (lf 13690830900))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136352328261814) (lf 891803990382395414) (lf 136352328261814) (lf 136352328261814)) (lf 893005) (lf 981870486713860124)) (node (node (lf 10182981046450943836164) (lf 127554489901094) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630279) (lf 7674593222366639472676) (lf 1630279) (lf 1630279)) (lf 3449251) (lf 954857684640038952)) (node (node (lf 14966579355) (lf 7305658325498614562824) (lf 14966579355) (lf 14966579355)) (node (lf 114912656949392) (lf 7969930293024530235454) (lf 114912656949392) (lf 114912656949392)) (lf 3375413) (lf 8265042159511796252716)) (node (node (lf 103365905588388) (lf 7305703363693911605260) (lf 103365905588388) (lf 103365905588388)) (lf 999920078253867162) (lf 3457393) (lf 9150422830154240180278))) (node (node (node (lf 918820095555379332) (lf 136352864600136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953559197) (lf 127557845057558) (lf 12953559197) (lf 12953559197)) (lf 679987) (lf 1035913683047710748)) (node (node (lf 14497022100) (lf 630578717441228808) (lf 14497022100) (lf 14497022100)) (node (lf 1477229061188665352) (lf 7674638259462424887334) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 3326221) (lf 1035927976698888232)) (node (node (lf 12013838499) (lf 127555697967112) (lf 12013838499) (lf 12013838499)) (lf 14295916693) (lf 3309887) (lf 837769590141796404)) (node (node (lf 1433767) (lf 936830091722407956) (lf 1433767) (lf 1433767)) (lf 1576312652513787934) (lf 3375485) (lf 8043735279319965663286))))) (node (node (node (node (node (lf 286725) (lf 8265123229802647207990) (lf 286725) (lf 286725)) (node (lf 4362477615) (lf 101165002129428) (lf 4362477615) (lf 4362477615)) (lf 123160269373598) (lf 3506557)) (node (node (lf 385055) (lf 9150593979034708475980) (lf 385055) (lf 385055)) (node (lf 35738356211759) (lf 7969732114849716273178) (lf 35738356211759) (lf 35738356211759)) (lf 16510501042) (lf 7527091322972686172188)) (node (node (lf 50031738724379) (lf 7969624018563054534664) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490512009) (lf 972878685722574886) (lf 13490512009) (lf 13490512009)) (lf 3293455) (lf 981886979388424232)) (node (node (lf 88253503491431971867082756) (lf 7969885227341442498568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14967054547) (lf 3473729) (lf 1008906378532012084))) (node (node (node (lf 1089541) (lf 109963645616186) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 855785094202769428) (lf 3959873587) (lf 3959873587)) (lf 141302345441489) (lf 109960223064104)) (node (node (lf 2214731785) (lf 126458467762266) (lf 2214731785) (lf 2214731785)) (node (lf 35738356162593) (lf 792724797103849504) (lf 35738356162593) (lf 35738356162593)) (lf 206716307161204) (lf 8265006121918684200988)) (node (node (lf 18143888236565) (lf 738665108095549448) (lf 18143888236565) (lf 18143888236565)) (node (lf 1786060) (lf 936849889374634032) (lf 1786060) (lf 1786060)) (lf 3391773) (lf 1117012562409111592)) (node (node (lf 1035923583015338118) (lf 7674512144379207122956) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 66526963769417) (lf 3260753) (lf 1116998268757737524))) (node (node (node (lf 1105927) (lf 7527172407557188288576) (lf 1105927) (lf 1105927)) (node (lf 105015777091763) (lf 936833390257324054) (lf 105015777091763) (lf 105015777091763)) (lf 135805324288199) (lf 14228185172)) (node (node (lf 1812127763) (lf 792714906532446228) (lf 1812127763) (lf 1812127763)) (node (lf 5570617411) (lf 891817184522125344) (lf 5570617411) (lf 5570617411)) (lf 17181671612) (lf 8265123215508996046876)) (node (node (lf 1302559) (lf 936823494652723208) (lf 1302559) (lf 1302559)) (node (lf 53331750395977) (lf 127556101013566) (lf 53331750395977) (lf 53331750395977)) (lf 3522857) (lf 7527109346167288709164)) (node (node (lf 24741897609229) (lf 972854491231813644) (lf 24741897609229) (lf 24741897609229)) (lf 16711950553) (lf 3162463) (lf 14630469684))) (node (node (node (lf 221195) (lf 123158187999296) (lf 221195) (lf 221195)) (node (lf 105016045559963) (lf 972874282441244694) (lf 105016045559963) (lf 105016045559963)) (lf 7315529777) (lf 7379472334386467536924)) (node (node (lf 954848892909928580) (lf 972874284790382640) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027736542807803314182) (lf 7969786163542802956324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3178761) (lf 105557411659816)) (node (node (lf 10625612834976808796176) (lf 891787497708011528) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1745107) (lf 8191327260602071187536) (lf 1745107) (lf 1745107)) (lf 3522869) (lf 9150503889449974857772)) (node (node (lf 1433647) (lf 891813890684928012) (lf 1433647) (lf 1433647)) (lf 15101305045) (lf 3391859) (lf 8486367065097252634678)))) (node (node (node (node (lf 548875) (lf 9150593966940080570422) (lf 548875) (lf 548875)) (node (lf 4362477609) (lf 7305649324896429572116) (lf 4362477609) (lf 4362477609)) (lf 53332689952801) (lf 105562176487435)) (node (node (lf 1187975) (lf 8265123246295321624660) (lf 1187975) (lf 1187975)) (node (lf 11732412989545260630046) (lf 7969786158045244817434) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 2023543) (lf 8486322014807327686684)) (node (node (lf 120407194837147) (lf 666607513789169672) (lf 120407194837147) (lf 120407194837147)) (node (lf 128106595147913) (lf 7969885243834116915238) (lf 128106595147913) (lf 128106595147913)) (lf 3293461) (lf 12885426216)) (node (node (lf 94569074278532) (lf 1044949471886704648) (lf 94569074278532) (lf 94569074278532)) (lf 16577667271) (lf 3162439) (lf 900822184887795764))) (node (node (node (lf 1409392645) (lf 8043735281518988918842) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 7305766418486741418004) (lf 12550824099) (lf 12550824099)) (lf 1153045214564942032) (lf 1105960)) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (node (lf 106115691421881) (lf 972868784883023904) (lf 106115691421881) (lf 106115691421881)) (lf 141303956185273) (lf 7822320292945868685340)) (node (node (lf 1279039888305635348) (lf 936823494652641288) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1712333) (lf 7969849220534656024624) (lf 1712333) (lf 1712333)) (lf 3178785) (lf 900814488306352172)) (node (node (lf 26940786663461) (lf 738667307118805004) (lf 26940786663461) (lf 26940786663461)) (lf 14564368585) (lf 3424597) (lf 981894675969933364))) (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (node (lf 1107989974287311026) (lf 114354578259990) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 15503777959) (lf 15436144742)) (node (node (lf 12013756563) (lf 792723702625468452) (lf 12013756563) (lf 12013756563)) (node (lf 1745097) (lf 127556636950560) (lf 1745097) (lf 1745097)) (lf 141303889002688) (lf 8486511165991677591580)) (node (node (lf 6375612447) (lf 738665108498317320) (lf 6375612447) (lf 6375612447)) (node (lf 5436416017) (lf 972891881070067792) (lf 5436416017) (lf 5436416017)) (lf 3260715) (lf 102266124582956)) (node (node (lf 59926672416781) (lf 828753600296828940) (lf 59926672416781) (lf 59926672416781)) (lf 1558312547588464666) (lf 3440993) (lf 16643981364))) (node (node (node (lf 80999653353768227677749252) (lf 112163608428616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 104466222637210) (lf 15570763798) (lf 104466222637210) (lf 104466222637210)) (lf 202317387923504) (lf 9150359765465805717532)) (node (node (lf 10256632915856606773254) (lf 972891876976427088) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 126457260597382) (lf 972878685588357156) (lf 126457260597382) (lf 126457260597382)) (lf 3293449) (lf 123151745187880)) (node (node (lf 10625756967207516209168) (lf 7674638242969750470664) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1728659) (lf 3522871) (lf 116559775957036)) (node (node (lf 3154468903) (lf 7674737324360576057356) (lf 3154468903) (lf 3154468903)) (lf 14832803997) (lf 3424633) (lf 8265042165009354391606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379562422871689527354) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864788446912544912) (lf 7305658332095684329492) (lf 864788446912544912) (lf 864788446912544912)) (lf 1585320401457250336) (lf 85764591550475)) (node (node (lf 1433735) (lf 9150593983432754987092) (lf 1433735) (lf 1433735)) (node (lf 106115691372703) (lf 127555698114586) (lf 106115691372703) (lf 106115691372703)) (lf 16712130791) (lf 7379535384781250838556)) (node (node (lf 120409073901723) (lf 7010429355525432049672) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638143177) (lf 1044949473899970598) (lf 15638143177) (lf 15638143177)) (lf 3277079) (lf 13422362664)) (node (node (lf 56628540137507) (lf 666609712812425228) (lf 56628540137507) (lf 56628540137507)) (lf 135254830153938) (lf 3342663) (lf 1008908577555300404))) (node (node (node (lf 11074084997) (lf 116560715481146) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460461703188) (lf 1044943975133790228) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6913024035) (lf 1105972)) (node (node (lf 14026940557) (lf 936823497538797576) (lf 14026940557) (lf 14026940557)) (node (lf 141300197744817) (lf 891809487940616224) (lf 141300197744817) (lf 141300197744817)) (lf 1121531562716496056) (lf 109961632350236)) (node (node (lf 86322065875085) (lf 828747002958528520) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679501) (lf 1044943977012838448) (lf 1679501) (lf 1679501)) (lf 3326241) (lf 1008900880973856812)) (node (node (lf 1333091880732508196) (lf 936825693675896844) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 16711950553) (lf 3178841) (lf 954875276826345524))) (node (node (node (lf 1122313) (lf 112163071557696) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 891802890870751254) (lf 12953526455) (lf 12953526455)) (lf 136904835915977) (lf 837755296490520604)) (node (node (lf 46732801122323) (lf 101166210785318) (lf 46732801122323) (lf 46732801122323)) (node (lf 1679493) (lf 127557845057568) (lf 1679493) (lf 1679493)) (lf 3252619) (lf 126454307012636)) (node (node (lf 6375596055) (lf 7674584199774221926408) (lf 6375596055) (lf 6375596055)) (node (lf 123709085524113) (lf 127558248497246) (lf 123709085524113) (lf 123709085524113)) (lf 3244337) (lf 105564659515436)) (node (node (lf 103915728511141) (lf 1044926382410612748) (lf 103915728511141) (lf 103915728511141)) (lf 14832853147) (lf 3457383) (lf 7822257256844736544822))) (node (node (node (lf 112711552868493) (lf 9150593976835685220424) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107373) (lf 972891874627551254) (lf 12685107373) (lf 12685107373)) (lf 1007699) (lf 900805692213329948)) (node (node (lf 14564139145) (lf 630578716770140168) (lf 14564139145) (lf 14564139145)) (node (lf 48933166964745) (lf 101166210170918) (lf 48933166964745) (lf 48933166964745)) (lf 3244301) (lf 954863182198259752)) (node (node (lf 2886000675) (lf 936849886690279432) (lf 2886000675) (lf 2886000675)) (lf 12544308436063486623764) (lf 3506491) (lf 123156845821996)) (node (node (lf 12819243183) (lf 8191327223218675843084) (lf 12819243183) (lf 12819243183)) (lf 53332690034767) (lf 3539321) (lf 8043699250522946633782)))) (node (node (node (node (lf 1204359) (lf 9150449853951027707962) (lf 1204359) (lf 1204359)) (node (lf 105564995944592) (lf 7305703368091958116372) (lf 105564995944592) (lf 105564995944592)) (lf 123710025179345) (lf 1008892084880637959)) (node (node (lf 1140957193) (lf 8486511200076538052698) (lf 1140957193) (lf 1140957193)) (node (lf 864796144299262110) (lf 747687700647411744) (lf 864796144299262110) (lf 864796144299262110)) (lf 16577781943) (lf 9150422815860589019164)) (node (node (lf 981886983952629915) (lf 8191020976244990836744) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 119311039013001) (lf 15570763818) (lf 119311039013001) (lf 119311039013001)) (lf 3195163) (lf 981901273039798312)) (node (node (lf 88859811120685952352403462) (lf 6493920523659648335884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1777753) (lf 3490125) (lf 954868679756480564))) (node (node (node (lf 1155205) (lf 9150593969139103825978) (lf 1155205) (lf 1155205)) (node (lf 34638307581975) (lf 1044953870738587668) (lf 34638307581975) (lf 34638307581975)) (lf 1612353544697692198) (lf 1008911876090232839)) (node (node (lf 936845489248239752) (lf 101164466003980) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1153027620231151800) (lf 108863999754272) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 208915397509228) (lf 8265096193911231774748)) (node (node (lf 990895282651873428) (lf 747672307484590088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6376005711) (lf 1044953872617635888) (lf 6376005711) (lf 6376005711)) (lf 3227943) (lf 7527091331768779194412)) (node (node (lf 10994466657705893576714) (lf 7969687071156861091852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 2040025) (lf 3359067) (lf 1008922871206674484))) (node (node (node (lf 9740205152083120300038) (lf 8265123235300205346880) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1531963) (lf 936839987327189014) (lf 1531963) (lf 1531963)) (lf 892973) (lf 1008892084880736284)) (node (node (lf 10537312403) (lf 101166881873968) (lf 10537312403) (lf 10537312403)) (node (lf 56629748359235) (lf 7969741127546529169444) (lf 56629748359235) (lf 56629748359235)) (lf 3482023) (lf 1116987273641295912)) (node (node (lf 14966841503) (lf 7674593206973476683784) (lf 14966841503) (lf 14966841503)) (node (lf 123159329734800) (lf 1044949475510583358) (lf 123159329734800) (lf 123159329734800)) (lf 3391797) (lf 109962706092076)) (node (node (lf 96768634421388) (lf 7674638245168773726220) (lf 96768634421388) (lf 96768634421388)) (lf 15101305051) (lf 3482023) (lf 102266795671606))) (node (node (node (lf 918828891648401540) (lf 8265096220299510841420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992669) (lf 101165404782618) (lf 12684992669) (lf 12684992669)) (lf 111830139851395718072385586) (lf 1116978477548339228)) (node (node (lf 118759605043336) (lf 6493884492663606050824) (lf 118759605043336) (lf 118759605043336)) (node (lf 1477229061658451976) (lf 7969786164642314584102) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 3162383) (lf 12214255656)) (node (node (lf 12013854883) (lf 7305766411889671651336) (lf 12013854883) (lf 12013854883)) (lf 14832836821) (lf 3350935) (lf 864791188308672564)) (node (node (lf 1564847) (lf 972858889278242836) (lf 1564847) (lf 1564847)) (lf 15101321435) (lf 3391869) (lf 8265096208204882935862))))) (node (node (node (node (node (lf 548869) (lf 9150566945342316298294) (lf 548869) (lf 548869)) (node (lf 35737416605737) (lf 891794094777696276) (lf 35737416605737) (lf 35737416605737)) (lf 1843297) (lf 3539325)) (node (node (lf 647199) (lf 123158993305676) (lf 647199) (lf 647199)) (node (lf 34638576148527) (lf 828753601236353050) (lf 34638576148527) (lf 34638576148527)) (lf 991349) (lf 7822239228152575868956)) (node (node (lf 85231410240267290920763402) (lf 1044912088490803208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 119311039013063) (lf 999900283486847014) (lf 119311039013063) (lf 119311039013063)) (lf 3326223) (lf 1008908577555300392)) (node (node (lf 10773096719422698307588) (lf 8191246156226359771144) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14564352199) (lf 3506497) (lf 1035927976698888244))) (node (node (node (lf 872488965) (lf 7822338323837052616762) (lf 872488965) (lf 872488965)) (node (lf 12550856883) (lf 891813891221798932) (lf 12550856883) (lf 12550856883)) (lf 9445746397716005191888) (lf 112159246352424)) (node (node (lf 3288473609) (lf 136354072559706) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 101166210138144) (lf 175926223028272) (lf 175926223028272)) (lf 1693419988264583256) (lf 9150449837458353291292)) (node (node (lf 18143888236557) (lf 792708304429301768) (lf 18143888236557) (lf 18143888236557)) (node (lf 1679437) (lf 972878686393663536) (lf 1679437) (lf 1679437)) (lf 3440925) (lf 14630469672)) (node (node (lf 1035927981061849222) (lf 7969660049559096819724) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1549291054346960968) (lf 3342673) (lf 12885426228))) (node (node (node (lf 73735) (lf 7822320312737077985344) (lf 73735) (lf 73735)) (node (lf 101717107957927) (lf 972862187813158934) (lf 101717107957927) (lf 101717107957927)) (lf 128108608413863) (lf 14630838362)) (node (node (lf 10403094675) (lf 12349038624) (lf 10403094675) (lf 10403094675)) (node (lf 6644359235) (lf 972881979022753824) (lf 6644359235) (lf 6644359235)) (lf 17249018081) (lf 8486484144393913319452)) (node (node (lf 2214846491) (lf 972852292208558088) (lf 2214846491) (lf 2214846491)) (node (lf 5436448841) (lf 936857586492899398) (lf 5436448841) (lf 5436448841)) (lf 3162411) (lf 7822257251347178405932)) (node (node (lf 59926403964965) (lf 7674584201973245181964) (lf 59926403964965) (lf 59926403964965)) (lf 1794139) (lf 3318163) (lf 1117015860944044084))) (node (node (node (lf 352267) (lf 126456722931776) (lf 352267) (lf 352267)) (node (lf 105015911276699) (lf 108863999754262) (lf 105015911276699) (lf 105015911276699)) (lf 24696946768) (lf 7527046286976412385308)) (node (node (lf 10256632915856606773254) (lf 127555160989744) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12027736546106405347334) (lf 855785095276511268) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3211529) (lf 109955995041832)) (node (node (lf 10625756950164884652048) (lf 828759097586614280) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698586323) (lf 1044953874765119568) (lf 14698586323) (lf 14698586323)) (lf 3359031) (lf 112161729380396)) (node (node (lf 3288719403) (lf 972878683977744396) (lf 3288719403) (lf 3288719403)) (lf 15101305037) (lf 3252619) (lf 105565330604086)))) (node (node (node (node (lf 286739) (lf 123157516910646) (lf 286739) (lf 286739)) (node (lf 91880723694654925561987088) (lf 7674584206371291693076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332287299617) (lf 112159246352395)) (node (node (lf 1302673) (lf 8486484175180238897236) (lf 1302673) (lf 1302673)) (node (lf 106115691405495) (lf 855785094605422618) (lf 106115691405495) (lf 106115691405495)) (lf 8121147495) (lf 9150404801462079504412)) (node (node (lf 102814874558611) (lf 6124985639985762959368) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564335817) (lf 8191246172719034187814) (lf 14564335817) (lf 14564335817)) (lf 3162391) (lf 954873077803057192)) (node (node (lf 1368103) (lf 1044953869933281288) (lf 1368103) (lf 1368103)) (lf 14967005383) (lf 3227975) (lf 918836583665713204))) (node (node (node (lf 2483134469) (lf 8265096210403906191418) (lf 2483134469) (lf 2483134469)) (node (lf 12550824083) (lf 7674737328758622568468) (lf 12550824083) (lf 12550824083)) (lf 1153045214564909264) (lf 819749699241558060)) (node (node (lf 5436219409) (lf 74774642606088) (lf 5436219409) (lf 5436219409)) (node (lf 106115691421873) (lf 127554489204768) (lf 106115691421873) (lf 106115691421873)) (lf 136904835801273) (lf 8265042150715703230492)) (node (node (lf 1279039888305635340) (lf 972852292208476168) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14832771277) (lf 7674737344151785357360) (lf 14832771277) (lf 14832771277)) (lf 3211553) (lf 918828887084269612)) (node (node (lf 22542605918217) (lf 76968632696844) (lf 22542605918217) (lf 22542605918217)) (lf 16711885013) (lf 3473749) (lf 1008916274136809524))) (node (node (node (lf 1122439) (lf 7822338327135587500096) (lf 1122439) (lf 1122439)) (node (lf 1107986675685277862) (lf 118753161642006) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1108013067185733798) (lf 16644104312)) (node (node (lf 14161240211) (lf 101166076616740) (lf 14161240211) (lf 14161240211)) (node (lf 14295834757) (lf 972891874627551264) (lf 14295834757) (lf 14295834757)) (lf 3162371) (lf 9150593952646429409308)) (node (node (lf 2080595991) (lf 6493992579054663139336) (lf 2080595991) (lf 2080595991)) (node (lf 101553310987325458780586000) (lf 999913478834339920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3309867) (lf 7379562415175108132908)) (node (node (lf 59926403915789) (lf 7305658327697637818380) (lf 59926403915789) (lf 59926403915789)) (lf 1558312547387064346) (lf 3490145) (lf 7084387493895012302902))) (node (node (node (lf 81000833945388945089052676) (lf 116561655005256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103366643826842) (lf 972881979022753814) (lf 103366643826842) (lf 103366643826842)) (lf 1007735) (lf 94568469331996)) (node (node (lf 12416360585) (lf 999913474740699216) (lf 12416360585) (lf 12416360585)) (node (lf 1646665) (lf 7674737337554715590692) (lf 1646665) (lf 1646665)) (lf 3326217) (lf 426024)) (node (node (lf 1335331) (lf 7969786148149640167432) (lf 1335331) (lf 1335331)) (lf 14698569875) (lf 3359035) (lf 8265123224305089069100)) (node (node (lf 4228243499) (lf 7969885229540465754124) (lf 4228243499) (lf 4228243499)) (lf 14832738461) (lf 3449251) (lf 9150485880549023481910)))) (node (node (node (node (lf 1106053) (lf 7822284280641524072506) (lf 1106053) (lf 1106053)) (node (lf 105564995961004) (lf 7674593213570546450452) (lf 105564995961004) (lf 105564995961004)) (lf 1585320401054597152) (lf 819740903148535836)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (node (lf 7084410014100092207262) (lf 7969849208440028119066) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2040055) (lf 7822257242551085383708)) (node (node (lf 120409073868947) (lf 7305577260705321746440) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564270217) (lf 8191327237512327004198) (lf 14564270217) (lf 14564270217)) (lf 3293463) (lf 954875276826345512)) (node (node (lf 56628540203047) (lf 6051198665889813790732) (lf 56628540203047) (lf 56628540203047)) (lf 135254427451590) (lf 3457353) (lf 12482723892))) (node (node (node (lf 1122437) (lf 8265123232001670463546) (lf 1122437) (lf 1122437)) (node (lf 1387172460461588500) (lf 7969930269934786052116) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1908901) (lf 864793392096739386)) (node (node (lf 11879456905) (lf 666609718516678668) (lf 11879456905) (lf 11879456905)) (node (lf 106115557171377) (lf 936845484885409824) (lf 106115557171377) (lf 106115557171377)) (lf 1007707) (lf 8043699236229295472668)) (node (node (lf 103914386186389) (lf 7305604282303086018568) (lf 103914386186389) (lf 103914386186389)) (node (lf 14027432077) (lf 7969930285327948841008) (lf 14027432077) (lf 14027432077)) (lf 3195173) (lf 1116987273641361452)) (node (node (lf 1333091880732508168) (lf 972854491231731724) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1843417) (lf 3227993) (lf 1008918473160097844))) (node (node (node (lf 9740061023700435124228) (lf 8265096213702441074752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 936838887815544854) (lf 16711622839) (lf 16711622839)) (lf 16712016073) (lf 900805692213231644)) (node (node (lf 46732801187861) (lf 101166210834470) (lf 46732801187861) (lf 46732801187861)) (node (lf 1745029) (lf 828753601907441700) (lf 1745029) (lf 1745029)) (lf 3318163) (lf 136349911810076)) (node (node (lf 6375858207) (lf 7969732104954111623176) (lf 6375858207) (lf 6375858207)) (node (lf 123159329734856) (lf 7674737351848366751806) (lf 123159329734856) (lf 123159329734856)) (lf 3260721) (lf 7527172396562072010796)) (node (node (lf 97318390243469) (lf 972854491231895564) (lf 97318390243469) (lf 97318390243469)) (lf 14967070931) (lf 3285391) (lf 8043618185729653817398))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 127557308121110) (lf 12685107357) (lf 12685107357)) (lf 1007667) (lf 918820090991247388)) (node (node (lf 12349243528) (lf 6051162634893771505672) (lf 12349243528) (lf 12349243528)) (node (lf 48933703852041) (lf 828759099599880230) (lf 48933703852041) (lf 48933703852041)) (lf 3260685) (lf 981884780365135912)) (node (node (lf 3422871587) (lf 972878683709308936) (lf 3422871587) (lf 3422871587)) (lf 1531287650685304852) (lf 3162431) (lf 126455380754476)) (node (node (lf 1450159) (lf 1044953870201716748) (lf 1450159) (lf 1450159)) (lf 12913153249393756454942) (lf 3187075) (lf 8265060179407863906358)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 7674638249566820237332) (lf 1466419) (lf 1466419)) (lf 141302345490649) (lf 1008892087498440732)) (node (node (lf 2214731789) (lf 9150593986731289870426) (lf 2214731789) (lf 2214731789)) (node (lf 864796144030826654) (lf 792723697592205344) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023607) (lf 102265050841116)) (node (node (lf 981886983818403986) (lf 1044916486537379848) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 128107132035209) (lf 936857579513495594) (lf 128107132035209) (lf 128107132035209)) (lf 3244315) (lf 1008922871206674472)) (node (node (lf 100617059360931) (lf 828743704692031500) (lf 100617059360931) (lf 100617059360931)) (lf 53332287332425) (lf 3178833) (lf 981890277923356724))) (node (node (node (lf 11074183301) (lf 123157785346106) (lf 11074183301) (lf 11074183301)) (node (lf 65425170161687) (lf 1044957169273520148) (lf 65425170161687) (lf 65425170161687)) (lf 16577798375) (lf 12886007872)) (node (node (lf 1204243) (lf 936825696159399948) (lf 1204243) (lf 1204243)) (node (lf 1153027620231151792) (lf 114361557975072) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2105565) (lf 8486457122796149047324)) (node (node (lf 990895282651873420) (lf 792708304429383688) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6375989319) (lf 891817192172601406) (lf 6375989319) (lf 6375989319)) (lf 3260711) (lf 7822239236948668891180)) (node (node (lf 1417261) (lf 101164465258508) (lf 1417261) (lf 1417261)) (lf 15101272277) (lf 3391835) (lf 1117009263874179124))) (node (node (node (lf 13490069641) (lf 9150566950839874437184) (lf 13490069641) (lf 13490069641)) (node (lf 34638576050203) (lf 96760244813846) (lf 34638576050203) (lf 34638576050203)) (lf 7315497005) (lf 1035913683047612444)) (node (node (lf 14295408787) (lf 101166881923120) (lf 14295408787) (lf 14295408787)) (node (lf 56630151028807) (lf 828759099465662500) (lf 56630151028807) (lf 56630151028807)) (lf 3514795) (lf 11543085096)) (node (node (lf 53328528793629) (lf 7969741112153366380552) (lf 53328528793629) (lf 53328528793629)) (node (lf 123159329702032) (lf 7969930297422576746566) (lf 123159329702032) (lf 123159329702032)) (lf 3424565) (lf 7822338316140471222316)) (node (node (lf 103365905588364) (lf 7969786150348663422988) (lf 103365905588364) (lf 103365905588364)) (lf 14832853205) (lf 3506545) (lf 7379562420672666271798))) (node (node (node (lf 918828892453732493) (lf 8486457149184428113996) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 864795044787617948) (lf 855768595756744730) (lf 864795044787617948) (lf 864795044787617948)) (lf 2023635) (lf 10469408796)) (node (node (lf 14497022088) (lf 828739306377019400) (lf 14497022088) (lf 14497022088)) (node (lf 14027399367) (lf 855785095410728998) (lf 14027399367) (lf 14027399367)) (lf 3211535) (lf 864793387331960872)) (node (node (lf 97867676287139) (lf 7969849198544423469064) (lf 97867676287139) (lf 97867676287139)) (lf 14564368533) (lf 3375425) (lf 900819985864507444)) (node (node (lf 1450033) (lf 828747003763834900) (lf 1450033) (lf 1450033)) (lf 123710025195679) (lf 3416479) (lf 8486457137089800208438))))))
set_option maxRecDepth 524288 in
private def p21988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2e25b83ca84c712e413144a9890e12a21b9c48906e515ae2f7856a8b9f17fc2fe45998bfe1662292c5ff0a4900562f380148b6f179c2db450b8bce142a2c5c5f71849133e2fb84ce8b13162c2c445658b1615922a2c58b0a8914ae2c5852a8b9317442e745b18ba216c22cec5d10b3914a62e885288b8f17742ea459b8bba166a2cbc5dd0b2d15f62be85c88b7715f42dd45a78afa169a29cc5c70a7116e62eb85b88a67175c29945378bf214da25ec6070979180e30284bc8bfb17f425e46018c0612f2269c601097900562698014899f133c00a4c5384be05440f78288978b012c5e24bdd818a01245ee4c4d828e3132602c05118092ffe2458bfe834701440d141ab80a206aa0d3c051034d069602881a4835301440d44061809e0182628c03517212fa605c8be88a8f151c0de4c4f837e0632626c065018604940834c2d881e0bdc61645518bba15425bcc0a716f130ee1dc881c8af707ac05582a5041d13f60a884fd181205922bcc09108c5144e2a585e70a2613f60a8804b1875022e045840d09fa17dc296820b02d514f62e3857a858314f42f3857885770b0426082ba8a3717dc28d4c4b80c602840e4802f00d9312606080e6988f0a8c1454c4585d60e5a621c04f006a018261dc0c51875022e057833d0115140e281808a9827012c6094c418176026229dc53b00e130fe0fb821a987b019c0764c3b847a039a61cc58d09c917862f0858b0b120aaa61bcc0902d52f160f68bc4986b011c02c800705c130ce1d582d898630ecc2184c2f80a207cc04c4c2d80ba2fdc0b54c2b82a201946154541847a1502615c0c5047a03b2614c02700e1178e274854a8a0f011c17982e2847f141c04540e9808e03a211dc23f0476178a613c20904161c32612c4fd011517965e3819a88fb17fc2f2847c97d7011c0d7802b00ad15562748554979f02940d881e90a83011c5f585c70a8206640078005179d2fae02384ed0a2e2faa611c04701d52f560458bd502d5308604780970435307e0df8214982703140a7806704be08f40838c13183b2f9c28f454f8b8e153a2cac57d0b29306e158821a8a7714ec04544ff89fe022a60ccc070555305e059821497c305e45f04c1589d213d2609c0c501cd06ee12f81ba8b7f01442df4c1183ea0a72607c067037530361a184109817034c1ce80f88ae317fc2b84c0997ce14c227dc5a70afa13ea27cc54f0b8e13e25f6c0b303ae2fb2603c5ed0b0530160f981a298071294304c4bd0bd617fc2fe45fb8ac2150e2ee854289bf137c2d845bf83e617ea2bfc5ff0b7d15be2b786090afe300610682a6976b2ed42b745ed8bde17b2282c505011516ae2ff85aa8aa7122c11182348a8f151c2a9820e976f0a9c5db856e97ff088c11944e3890e088c27144d9816213625f9c48b04462fca5fec5f70a8d2fee20e839697f3179c29e4bf78a6213a62f384e896f3012c0d88b7897eb012407440ed809203b25f9c233175a098a5f8c6090add2fbe2458233177612925bcc02900ad13ce2fc84f28bc711f425e8b790bc52fb601d80788a9317e42a44be580962fb229dc4fd0bee13c226cc03100f1135e2ca808b09b2141a268c53b0a82134426b84e50b262f92280c50101152f965f2805a8b1f179c2c74bed82ea066a5f5c0570006039a5f4c035063d135626a808a97cf179c28944d58a26179c28040ed8116140426a851301d9156626b855897cb001c171450f8bee143a5e9c04917a52f8e024802b014a2f0e02b808b178613925f0c1f900a209240d145218bae14825efc1ff03b52f2e5e5853a97bb053c0734bdb83f2093a5ecc5f70a7514762fc851c8b1b17dc2c64bd78a5a059a5eacbc30a592f4e0628bd18116140426a851301d12f3e0738057179b143c5e5c5f709c914262fc85089793135c2a04bc78a82022c26b8504978b05d40cc4bc38bee13f25e0c08f01220a825c3c05103f217ee0bc81a28bb711a426ec4dd0bb515b601b8b86853717ec25e42998536025c14c44e189c215b2271c2630ade138c2f484a4975b2eb42b74bbf82fa121226fc4df0be52ef6082812c977717ac2aec5ff0ab9136e2f684db0b060a9a5dccb9500452ede271857e976b138c2bf82a897670aa41218bb18afe159e3048566975f16ac2ff85ca81c30d941d883ed01c20e0a2afc55f0552136c2c14bad8c12156a5d5c235172f12f45cb855e8b8708840c982408b5b17bc2d645758b8617442ba45bd8c1216f25d4c527174f17bc2af45cd882217b42f785cc974b006416c4ba382f609ba2a9c5f70aa52e8613a826e973f023c2024b9d892e12d22bbc5f70aed2e6e13c84c497330bc44c442ed80a6126c17645158bae1452222c2ed088a12125cbc5ef0c012e560bd84848727126c1c98b9380a60bb240ec497096117162fb85c48ea71d4c13a881c863f013c18f80609723013c05b8060971f013c18c8060971b07dc2314399873211fc1c9441b8842106c2624b8b872a0e4c24d8b8980a60bfc1764b87809e02e41898060970b0cb41924b83897a0a9c2fe85ff0b012e061f78b7f84fa13125bec3ef09892dee25e85bd16f318242fd41d183a212f42a885dd0c052dde1f384c496eb033c08d4b73890e0e9425444a7890e12442534b7186d2008a5b7c45d041611b2130c4b9044a0a0c1304b6d88b60ca2251c48709452dae1a3834b1109) (ReplayFast.packedGroup 6 0x2fac27281970b1531ae1108c6a9b0f15742c08af9841a0aaa56cc05300a2013c4ad8ad903662be26c2c05300a2013c17882f712b52bee028804f12ba2b6c0d98afa9b0706b40d7896e9aff024c0298d7e9b03014c1b283969aff0e5c1b584049677321c59d4d7d877a33a40498053080a125c1b583969af70a8c6b94cd784fa335a6bcc3e3022604f26bbc55d046935d61f683ef05b135ce04a808d043535c668e855295bf06c40d78ade9adf014c028844e9adb02341af4c3589d616441798c3489a313440cd4bb3829e05445d94d6b97620aa26b4c48302fd2aee06680c902792abe55d81b1155d359e19a832496fb09dc5be4d6587b20c926b1c1ed033935860a980e69abf02c40304d5d84fa04fc64b80c7024133661398cd89ab7013c07c4d5980a202626abc273098935561b28d53893e12125cdc4cb1735347e23884731a3d35461f4842c9a9f117c0358d4d8c02166c19546078c0e17426a5c27d00ee077a6a4c2d10045351e1df8cc09a8b00f40404d29891634a26a1c2eb089d35060c0848b09a62e9c1194b1d963a27a40e18b289a7f339c2094d3d876a342a69dc39d01f534e622e85ce9a6f173c502c5eb095127fe50289ff024e267a69ac2c906bd34ce11a85650bea128a698c221046934be24884a49a5b126c6224d2b84422fba65fc3e5197d27660e281c113b134a65cb8bfe9a4f12446014d258bda1292601c4871805348e1d58430995f121c1d0860309a616c46574d2186c60dd268fc375046a34762b285b29a370fcc1e54d198c02119e26e84668bb7176c3004d1784b2342a68ac4b90b9d138624884e09a0315946804d138bd616ac1b944e18486128c27085f49a23088c5d54d0f86c6154c686c5630b620dda685c4970965342626e8600996332c42694d0799860dca682c4b70b9d340e24b83bd099212ca680c5f5094933fe09489c499ef07cc67b4cfd807a01f267dc365190a0e5a67cc48b0aba173c0e7823699ef05e40d24cc9999209f403d4cf586ca114c16c44cf809605c42674cf393d200b45154cf186c60f2a677c20b170533b62348ceb89ba17c264acc9505c133a6029839889f305d403684f9181d339e2e4860299cb101c1d34ce384ce0a62670c0c1018a264a5e8c04917a1178e2f18c0e979f05d46074107829e2f3c28f810699bf010c0114075842609e403a81de99bb079c0b981c1037913560a484d501d50ece1d583b305b10876059807c842f0874048821699b72e9c2c14cd9851e089c1344cd787de01dc0a14cd5858631042184cd387d210aa668c4c90989333e0638118999b115c61d4ccb8c0213742364cc9816a01f2663c03d066a0b62662c2210aca08ca661c5b10c0533061ef8367070532fe1b283ab070532f622d84d28737127c1cd4c7598ea10e265dc365070532e61fe83da849b127c1264cb387c632ca65bc5290c0532d624f83b1072932ce08983da996316b41ba4caf8bda0dd423884a2995b0e841b94cab822632a61b583da994f09d42624ca5980e0aa2651c3ab0855328625e846f0945182630484a2825f058c097459386c60f3a005c04b0b26163c5e485010016066a64fc019031931ce0b28c7300d930e601e807a85c70b8c61c805a993b00b4024809f193217bc64dc50f09e13266095806c8a0b07ac15285050a7a0a2264bc3e90285325661c805899270f741f3811b003201ea217c03100f510a621784bf085132460368c7302cd323e05b8b8f806e2e3a646c153047a039a645c449090932260fa82b1190d2f2e0b88beb17960662643c0bb043532161818b9299070adc2624c8197620a9a5ebc50f17ad31e614e829f04ee31e263fc1f7043131f6021818c87d70fac2624c7b84be05440834c79844e09ba149c293013131060fa815d188131c60ae8c7098ef103c1a74c7580860b62639c4f30a5d31c60fe809898df309402b431f81720c7a636c02700ad31ae119855d0b020a9a634c4af08761162159c2b30989319e02e8c25984a1392632c58b047e13942ca805b18c7001c1704c0998122fd2630c58b17ad317e20e835e98bb2e8c0c64c5b8246039262cc1fd08c5315e00f818c98ab06fc03e4c49811e0a82616c14f018a2fd21e4c55b0b7a0f22615c0c5028e13d427884f717ce146c29980e7020e059411c825d05460a5a614c06d09ea13a402b4c258a1e03a25f9c0b5066e01f22a3c067038205cc2a34be389ea2f3e5f38bf4973312f42c482a896db07f414f46078b3a180a302c36306e517fe24f825284a314fc28a8bdc8497092c2408250811702bc04545fd808e30b22a3c1e70a8d14ee031853a8bcb012c2f244e38922138a222c0530889134602684d08bf305245f1439387260e520ddc067037517de0f88c2a8bdf052462440e9829203a22f3c149179d141e19d85068bbb018c61445d789722fca2eac2f71731016e023805a80af011c02b4059808e016202ec04700b90f3625b83cc879312dc1e4410780ca041a0ccc04b033101c60318070837b019c0de410980ca0422085c06502150b9602682e485c70134171406d80c601b2170c04d05c10ba602682e885cf0134173419d809606720cdc04b033503ae02480ea81cf0124073406f80c601ba2e8c34916d908d62458234846f122c11b437989120de21bbc48906ed0dd624483748467122c11944a5890e12921e7c4b7079d)) (q (ReplayFast.packedGroup 6 0x320a1fdc051142e27ec1938093008a00741f783e1023628244888a0085bf02740138051142e01140d882df12310e2e0468da4869b013c046838a847f0e14045833f0012013c179823f081a243211fc04f07f60d3411f43fb80c60cd4478423f809e190c4848155008a0fec11f408b80120e14029894112fe28bc1a58053009e245c51a8989067a27e40288a15140e022c48784370c2228340d785f88117014c193808b066a268a045c05313f2013c48b898902aa0cf4054804500c6009c281853b0a66022c0b58d7b1439262e19a807a931301440298a1503d207c450e8a2d056235ca4bfc00901e6255226fc4df09510486049801d024209dc08d4911814a24424b6c565046d0026004894185de2554489c3b71ad900264aa8053009e00241bf8913144e0bcc5144009809e0e14028804512da0cfc4a0897514d22c0c0aa8b51086e2bac55f802b035e029402b84e50b1a143c07580e9001200446c482e892830e144b6804f12aa0bcc4a0840d076e192a1fdc57d07f525b61c28053144e2d1c55e840d009e014c4b98a3715792446062891092ab0e141f98ce8923b12945dd82348c1b162c5e884e50006015a210c2f7168d106617a82f316cd0e161778385123a28c4306891d0832108450d843092a706bc5e54915893e33ea309c1ff03622b62210c09500a6132c309891512a610846438b3292a7014c6b98b2f05ee2cc248ac4cb012a0bcc17a8915084235cc59b491596762d92309c2ef011a014402280a70c260bcc17a89150362254c5b28a7916d210dc1ad8af315a60c9c19b802b02920b7c4fa4953899602540498421159e29d42f38239047a0a7c5ad4915962e1084589461380a601443098b0f08422452309c1b10c59183620c891d070a0bbc029804f1436183448a8989086e254c51d84cb1ae628fc4b5460d809e0bbc4aa898b131e0cec518843712ae10c4028804f12be05c44978095012601142658d73128e25bc0a480ad03d206b4306897f053e08e40cc8bf90c261402306c1e90292011411e82a5033218345e34955809e0bbc02882f112ba263421b89551476132c6b9896d147f06b43164a3b886228c600b838107ce0b6250dc2ef011a25e6196835a92c724dc49ac275023124a61fe8b8485bf07a40b881c90a7601c416f84f517f2066a315c14902d5183e6808d30883324741c2804f0c56106420e860e883318ac1c2804f0832183e079897888330e1448e862b143601440278419083e28c407983bf12b224a44a084c51b2e24d4062860f03da258a307c04f05de005c16c83270c1e02b4494814906762f42519c095011a0862518c62b009e2d7c1c24a1b8c56286c1c2462b923a0e1431580511462107420c841f1466029407983bf098a365c51b8a6915222c0c0628b51086e242c5754a37802e02940298051003a0bcc5338b4b1602052421b8ae917d613ac2998c5b02cd28ce02980f3157e0bcc55e4a3180a628c40798b4894630bbc1798a310756005c19682d8946303cc5a7463184fa18c250dc053009e03cc4b94a0f88e608d248ec62b0c95246e2f5855d1a6124560298051161a361458544d596c20bdc5b14385870a014c027891709aa28bc51a80a913f2014450a862b011a005c5038149086e28340158171035e2fac27384eb0a6e14cc0c38167037e048c03c89a3038a286a487c053009e245c17b8a3105de005c61944d580a60e1451984d51b310e16177808d070a0bcc17a890f147a28e462f8a3e921f0e1431582ef121e35b41798915123310dc507491580a2285c0d78628921f0bbc1c282f505e6243a488c1271501243e48783b71475243e65f8051002e0ff426a89fb142e28dc21b82d9083e283c6c68a0914020294062890b984a2faa26ac04f083a03e21c5c35f12310e16315804f123a24443088051121e242448982ef012a024c02286431ada246419d82f112360e141c5890d090a05240568d9109aa2f4c48a82391216099c1504911809e0edc07c4643809e01444878095011a07c40f4891518362442315c04f080e0d2c31586431b3224622c8c5910b1e1454280800917e9190e203862b05de02341af834b1afa02540278d9b1316190c2314d9b809e0d2c5afc0f312e92bc61ec84048c57366c6d080f306962d7c17a8d9f0c5515060f885408c572d7c17a8da706960bbc6be808d00a20d7c589843715e206bc3154b5f9afa2d7c1d2864e96bf0d2c1778b5e8c870e941cf8643093636025afc08d00a62d7a6d3c34b1b4e36a25afc35f16bd36a6177808d00a60d7c5b04da785ea36846cd834b05de0234079835f16cd36861a582ef011a36846d2c35f1471368e2ae82369b430d2c177808d00a636841af8a2e9b430d2c17782f51ada014450b8d7d086e283c0d7862b1b3f17342544d9d85ea2d2a6cdc04f01fe0d2c028801d003e36645a78b0314d22afc5a8838b070a02940a4843715d612145f584e50a1e03a407580c5047208f4548823104ce2d026ccc2ef1ad9365e00e8017026e0392540c063004e01bc27a84f109d22f9c2c580570322039a4ddc9bb150204a44e049bb825604944dd4d95876203e26c9c1d90429364611e81f109a9135e26b82e89b1f053c5e94d8d8126007408d8b7d024123fe2f5855d0465183e02780630c1e0cd447f42e3802600141714931809e24c26c5c04f129535e613b8d789b13) (q (ReplayFast.packedGroup 6 0x24940618927024223cc09c807d124209f4092861e82430d2c004812b039218c448440c389861842057c4c300a200a41798d9914ee297421b8a57035e29340528beb09ca139c27980af0c22298a057cbd900a229740b881e903360b7404589b50272291403280c3099d022e095829680fb023400b833500f902166738416808b245c1778017011624041998611066a0214028804f008a018c47c88fd120e10dc47b81ad0c15011619a8333064e0bbc48b8913010a05b400480d30126013c00e8423128a24fc47a833b1b1602bc0228155029e252449983d90242050c08d4045805a013c028893d03d2011429d81c9086e24ea211c335064e0bbc48b8913010a0024060816d00a2013c211890311f223f419d8628884b0f6408d442382920024060812b17c610921a6c423069918a60a489108c270524314441f82560d0e04f8c72810b286c0b682f3001200a448080511256107c052808506862c5448680570c2210dc57d4343814a0bcc4878343121a2fac49a4343921e0bcc21b8b3903ae0d0a042c2f3010a184c21b89f28c2704ac0528029002e007c309851109e6313c03640858182021405282f300a2274448589c6810b0294179802901820214637861115f502161798029018202144868b79126b1844571441f85de0bcc01480c100a22aac568841f138610dc0428aa2883f107c21b8aa2883f01445558029035e05c419a841e810b05c40d78063013a2fac272850f17b2133c5fa82dd010a066a495c91705de005c1be833305b1246609581251379245e00480d31ab524460f4862981562f42313c2ab082e17242c345e388fe120c129450d864e0b6220fc08d002e01f420f81bf0a1a14e40c34339802e0ce448b4509829213f60608bf489f3301c254441f811a005c03d82d9024613f214bc1c900d90a2610582aa842b07541c5416d852e0024029805102da2af45548215156a0a24519841f03ae2a840d7808d002e01ec02982ef0c22189c1f483590c520d14565441f86721842144c053149603040288aa900520bbc00b89c1013a0a2420f84f500da01bc0df832707162a845f584e70a1213e220fc05313820274028841f15510a2602989c1149603040288aa9012a024c046801d024626ec08c825d12222b140a981f1047a323428b853d05120a8c2f14911803a024c08c825d012a023402982b10bc72ac460f805100a62aa40ba81ed013a303c2a5841f89d22fac550843715990856004829702da014c55e80d300a22aa45bc84e517b207a40d882ef159a01440298aa9009e2ac407c8c6917c905b600482970052014c02880a51436178c10a841f0292296c5388a6106962de40d88a7309ce13ac29b853302da014c0288a5b086e29540b8820b030d107e14b800900a6014420f8b0b14e22cbc487c0c11255107e14b8009014a00a402980510696059c29884e900ae107c4878b79086e2c42487c053086e2cd227ec37101b5085610a890089f3036c1b882d8842b085417780171aea184210ac5e314360a5c00480a501a6014c028804f01ee03e427c890f161629c454c821505460ac427e8b56842b014c5388029121a014c53880511616029404a8093011a2fac577821503ae06fc4f68b1f00da304c6158b5689f30a5c00484f9121f0edc48444f9803a024c08c825d00a6014458584f903da2c7a27cc05314e2014458580a50052005c00f890d17d62bbc0c681bf03ae27b427c8b1e921b030461245e394360a5c00480a5012602340298051003a005c091812b024a243458589ed153201e408c81bf04ba243c5f68aef163e2fac0b881ed0bc5243e00e809302320974029805116162cbc4878b7909ca2ff45e78b1e921b0024095812300a6023400b890d131626ca486c123001204ac029808d00a2005c486898b139d243600480c10126048c00e8297121a046c17b812b00a60bbc48889e513de246430889db125730945bc4919802e0f8448bc37d05b1244604680171315243e02981e903da2c6a486c12300a6023400b898b137524261a5861e92030024069804f01ed04e6049808d003a005c09c893500f1190e60a8b788c270304074441f8c26014c56c81af15c10e2e00b8c568687025404682b904290a5e029804f001202540468973071626144a18343083e260c2118297013e02ac480896b069a0ae46c942978846101c14b834c883f101c0278053125605240608bf517ce14c428c857d0126023400e80ad02ce0a5c091812b024a240449b811b19260f1c262841f130e0cf41fb4343809e014c4958009128605240608bf517ce14c41778d6d130602b41a58167024604ac480804f00a6023400b8079037e2594056804f00a624ac0a480c117ea2f9c29885110a9201444ad8093003a019c0f6817517a2303c1a1825d02ce0464092893687f704ac1fd4425805a0fee04f806e8717013c605438587da32ea14bc04f00a624ac0a480c100a2256c04a8093008a0e140b385310a5e2f9c28e85ef191a08e44be82ad052e09741328c4d126d0e16029804f02562404049808d00a6013c00e8017024604944b18078869b109426242df847a179a11fc3f70afa1462004c95505de005c004808b87620b62004c00912aa03cc4aa83b7047e0e14045833f00120bbc1a6838b1ada27ec0aa82df066a269216fc2ef1ada0c9c16f8a1f07f618466b982b98572) (ReplayFast.packedGroup 6 0x243e10686ee80e70a4c5e381890316243c5bd83ff064a2de424e84611ade01ca5bcc32517562de21ffc437178d01ce1f4827d00460ffc0888073027d0ffe1f48099021a0ffc0118bd386de0f6a5e7c3a30f812f2e22d8cca8f631ec4252490f80ee352c19181f70436023c4874bc784fa07840ed8073187d2dee149827d0312062c21b832517562dea5ddc28318d52eae23f836f004602546b7846296f72de424d83e9090a2aec1184b7987d2118c04a8023022232e25b1c45b0f7518c622d8c02852709f41498b6302260f8c318826d03fa057463c4b6396c60c925b2c20d0bb52d8e149827d00ee0fbc16a8d4b03c207dc0c4821b011a008c087813e85272d942408293064a2d94240827d00ee0b546a581e115022e3421b8d6e85272d8c13e811307c618c41368c7118b235bc22989b485230a441494b6987d22e6a5b2c27d174209a4089832516fa0ad46a54b6384fa01cc10981de96c30244047829e96bf2a842514b5787fa22ba5a7c3e9098e0ed42184b4986a230c21a9c35301312cee11089d1073a2cc41c14b3987421f02135c11304d52cd61d68cba89f713ec1a74b338b7a33c2598c0d314f12cbe081813c963f0ebc65d445588aa30ea25ac3b909692c6e2e78581051117862f0846c962f0d2c26a4469841211a2588c36113852c3e10484d4961b082c2ed4afb8416332a579c1830e4d2bbe24c8aee95e3082c2344aef87722bae12b84b495d30e8469f4ae18692173256cc1fb03452b4e1108a78959f16ac30245cd8b9a128a565cb7b19e12b1600d82d8957f11c45134a05874a281253aca750aca08cc23b84730c112af622e8a44956b124424787fe95632a0413749119222225c1d2886e955720341cf87ee92230e841d18876908f344c25447c7908e215a3d8c48f0f951eae3d587b10f8e0e7c3df47ab955624441d287aa95571ebc1d187bc908f0e944234aa98ffa0e8c3f64aa3950209a2550c491091e204254cc34906961ea2491c92309092a462438d36950308b4117802294f3122c5d54a758bea3282539c22d090929c6069893094d3114425a4a67830608ca530c183141d274624889d0945f12dc5174a5d91c2332a52dc5cf14af16041554a5582c6292c0994a4d839208da498c93108de11dc69944db8502136a209c1630825292e24585270a562e9c25e8477046924c62438930948b121c304493782c624da51fc2271aa928ee0698d30946f060c394493193a2134c2398930946b12742424a0d89162832519c2270932121226dc4db094928c606b8cae945b15945164a2f86c6289a516c473046528a62478786903b0ef440e4a278912341a47fc8ff094d287624f83949437123c2524a178076020250ac3a113a1283e110823292db25b425e4a0d998a12f2504c3a1140f035c48a4a01807601ea4fdc163173127e61d089159a3e24524fac47b06ed27be1b7811707b527b603481e293cb158c2b285b1097a11d41bb49db81ae244e489837693a3122c30449cf99860de247fc22111fd270e24d84849383256c25149bb84f233424dac0090c8126ce05c8060931f131c262498b9832128a4c4c5eb0b5632b24c3c4b9130b122c688498396f6164a48ac4a30bd615742d5891492ff23fc254497d8b9e134c2f58ba7141e1292490c16302650dd6490837492d7035c11b496599860dda042c34b0109258e5d3823692b7368c2f5494381ae250a4aac023045e25261b68484928b0db4068494382c634c44a0ccdb055524de1558c07094924d623282aa9237246c2534933994a129a498cba7046924b624384890f7d24ae5d38d30924f0e7c1d086b2924b083466549238936116230cc0090c31248668e82369233058c0964917818e039248ac375122711ec11a4911873e0e843d8490f87d23572486c09f192117f605485fc89c712e4271408b8156022a485c0a918692426052816692070ec448a4107818a041a480c02d193106ee0f781ba8c3f0f7c30f48f982b62bc247ac15b08490fee01683fa91e705745b648b1816a3322457c3e3195517be02485ee8bbb02742ee4649898e34f2321c0311abd096612c8d028c630f6c241826e8c530edc215461f822604e2305c179034517561dd83988af707cc0d4453b82f2069a26ac46d19d612a2268c1c10af50b8e17184d0899f0574202442f82ea358a211c03f01c9106648c8cff15050ce61f2838285bb02dc10d4297852e26342ea898e852f106426a407d804e01f20b6c0b1085d04e61b383da8243056c66740c385420a7c139826e815f11045c9407d813a30a2022cc1d0215002648b804f008a05b41db800912460bbc046835f05e62932004c3b7008a24040b6800905de014403e802905e602bc19380c3066635b452e89b50c220fec3218a6281870cd4057c2ef014a0bcc014808d00a2005c1ac8a5d14ee0b641be84370c22295c53181af02e22fac27384f30a6e022c0c38c55136901f603e83b7008a002406982ef011a013c00b80af11e604ac0618359125a0b64484837d0285030e0048045009e02bc479812b00fa0edc06982ef011a048448480c282430fbc0a140af809e011445788b1076e0e7448082ef1b3224b419c8931069612bc3088649124e12a42f584650b9d01f648083b7009e01140b6800905de0234057892300fa030e496832d06b101f6027804512020024498834b086e)))) (q (q (ReplayFast.packedGroup 6 0x2ec4d2809b149936fe04d80b711e202ec4d289950bf226640be8149008e2e4c1c682ef134e33ec20784e509d613a428785331b7203ac31589a104720a8c5b04a5386760cf44d18a53135117e6033814903da06bc4a985f90a8208e419e899f134226a415888f2980f07e401080cd090a301c24d81aa9b7b097409181189b77052c0f5858a9b73019c0f785009b6f07b44cd4db583ce266a0e0c1c1133536ce13a81e09b630c145c984471355326e19f8c9b1351016e054805a9b5f054c4c84dad8492267a6d5cbe9135536a64d38da781ea267a64dc33b19362692173c58f05cd36960eb8be2887f10fc24249ff860602ba4dcc9b913fd368e4338841050620421c6c38d070e12126d0c7550e860a0c3a64a53871e0e445df49e18ef21dd41d0876c936302940b249ad84ea27820e2c9ad038a07044d849ad935a070c5294d9f87421e841d080d70d49366e42c86a701ae1e926ccc4b914f109365f9824c8fdf0f8c3f74d9789ea2f9c2844d93829203aa6c8c03901c92abe02080e494472f4429f801105c127865d0815904d127564f089d5120d2866557894a923f288c48f81b11431363606681189b17200c41a828310b5362624b83af09613616093890c87a312e4412433386660f4419249f581ae27d453c4d7b82c62ef2677c36513852ede06b8a78937f082c5db4419883226fa4b0c48714b5253e22e8cee91fb01ac19548fb8972058c52d48f791f6253c47b81c111f9253e0e181c5129d2536093816691f723ec4a681c912c108be13a8aa2822f08bc5d08117064931f613a8c7d1aeb0784059807a8bb7121c2ed417782e205dc1194d2b892234aa6b9c03700c135b61d087c89ac7029402c4d5f866e30e26aec40108550a2e29e828a982717ec6094bdf85062f7c1534b83850612e45c14d4b896e134a634cc69004534f61b583249a6f011c05381e70a05348e00f801b04ee2a8a2aacce90366155268fc36518bd344e1ef84c4996b0d9465a4d11808232fa53ec26d04d2033447a49b99a2229f44dc4d11825626e2683c493032632525dbc26105062eda681c4890b9d33fe2278462937f269c5018127141526e64df8125137129f60948a7c9933326423649d583622752674c02b19d133ee01580588aaf14cc2ab400583620012036c02700d924a61f284cb197e0dfc2158929086133e617a8a3c99e30f1c08d45558aaa083a521c14b148533ae5df8c7099d306cc02b4ce78a6605aa66dc02700b1333e322816a9993023c1ad4cc589960f946914cc3844a098a2a3c99d132e151c4cd4c37829230dc0734cb98ada10c22f2c4510871004e00680130bc931de1788c76995f07ec0d44cad993e199a648c4c7192112d624b84b49957120c2408394852b0a5415d45758aea0f2a654cbbf034d326e05c804f02ba0262484c40b029a24222f7c3fb193617ba198c33106493286650858082730f7c09c460788b6181a652c28317ed32862b88bf6993f035c6984bf78446098a322cbf700b1024e049801d1aae131413d81188c83191400482cd0c81191664f864b1942123402780f901a619141d084a30bd616ac1bc4ca1892e193a64fc0090776190264ccceb0949325611282830481324e13a8268811700b4045490b8676242a648c497192131f613a81da9203027c4804c3587ba30d2088c3e302212ece24c84c704ae31f22c8c147176514160a585048a7f01242c840058a7e13ac02b80050335293648582f30a2a03a400880031929273e0e689ce928325042a941cd8976073467c8a56939f173c2698581174e293415542138912273a108c21304220262648c3b5096132361068b829907035c2a94c7d878a12ca63cc04105b131ce1db842897532ea42a94339877e0ce2638c939150a2a5c5448a47035e1502637cb93072d31a65f98c0688ff120c12640d188fe12040684c5f893e0e5a62bc44b0909315613d8c96989f0d8c1bb4801893a113a3f5c7eb100131360c484389837306c4344c3f95fe06bc4b84c3b8046043c13644db89b617fa61ac3fd195130ce1fe842a986312dc25c883a9293126c4a44c2b85061e225e9cbf3185104460888bd298530dac6a94c259646278c0e48ae6955305ec63e48238042327a410c82110460e8c4174821874220823f5caa9074a1faa2afc55f0465307e4bb8b2703622c12496c48b12592aae555824d03f2069260eca8d054a2a0a60dc8430506204a3f7c10d07b51fae3f587ed07421fba60cc45f0e35305624e8bf309092b7e0a48bd092cf1bf438582830e1925464b3895115be2b5a609c183036920861d28820981f060c5ff4c0b8e4218143934c07893e25225fec75b07421d62304c487154218225f9c22917f92f8e01e8bf292cf2f8c4b34bfd8456008a312c0090c492f960fd81a497c706cc0d68958978f25ec5948bab83622c225bdcd491577127c1b6822b090924464888aba96f32e4c1cc4aab893e093a424c83517fe1f02400caab10011f1e3e3884b10b20e7c43147c78f8e0e8c1d08848957721ec44d839f1155259e57b8adf12cd209e1f4898e8fb3116c41340cb8192032c24243ff844608843ec407387fe10e40c4804300e609f45bc83e3175613142668b7b08c6025401184971576121249ac93508292dee1f184951ade121455d802296f309f41928d6707de352c0fb821b011a008c66b80c7027d) (q (ReplayFast.packedGroup 6 0xbcc04b851d008e05144cd821b03ea26842ed82e71b7105160258c2f1332268c28e899113360cec06888f1012e011c4cf82b11342176c11e8db917f210ba085cc851345016e0d781710056016c0c3853909d903464d580d113460c3405740d1991e26746da899101a226944ca80971b52033e19d814905e2033c0068a22819f0bc406740d1806e0c7a067c14905c9021e0258d588017267c11c8249048e26442ca89a08013002405c88f1010e26744d5800b133206c40f482c7019e10ec21b899702e2066c5ec84e519d1033e2bc80088017024422184628013012c0858087133a07a44d580d1133e265416380cf134e0c6c257835f08b2107421d84411352268c004814d0015033e4d58087133a03442b688f1132a0b1c067805d09d614cc18882c700960d7c3128407013207f44d0814b0089034602580d1133206c429f88f082172664068c1fb1ab1033e17a8144810f26ac05d81f70622021c4cf82b9190d021e1ad83e706bd020e0f98bcc808b0a940b54009867e268c18484d0800b26544788005001226740858083011201444cc899f011a08f44a98997042a184420d832f06b900160258523000900260678083010e004c02580511332179c16f81b1001208e44d0805d11e613ac15180d1054214cc670899304ba05ac2038044800b2654478899d019e020c04380051332056c4d082a5038208e41038407083a30dc0b58463000614c4226844309d2268c67c8d62840f08e44ca82a511e2021c47c89931846145c29e8c53133507064d082a511e2033c04180890381056e4ca88f1000a2664067815b11f2012c0678ce11326011412e8dad0541056e025841d06a63164226844b1a7a0e5a002c0cf0106021c044804b0bce0b7c11c89a111e60a84151825d02b633844c98045080e05ac62c853308760012022c087099e0f1c02280e882b7004c068c8f918aa23d2067c1fb03fa266416f89a08027012c00e899102b6268c068899300260cfc19d89a9134a0f6419288f9132a0d4c0fd81f703fa26644ce89a10ada0b7c4784013932a004c6e088b9132222dc05f8ade8027004c16381f71339004e0098999132222dc05f81fd1342266c0a9823d1879004e067899b00ce22dc0f9899d058e26440fc89a102a6004a067c0d11326033c0668991116e02fc01088b918ae37040d5823901da054c60389a082172e3c4d04013817e2f42005c00b00260ba2068c10b1342097c4ce80d1003a012c28f89990206056c4d189910032153c64d88f1132a179c11c82068a9f042c4d0825f133a034400e804b020600642a782390e0e0a822a7c0651322053c12f899d058e153a085c25f0216267212fc99100ca056c4d188b7003a012c0fb88b9013202ec4d2833b1b1d081e1508a810185042e06882c70a3e26644c885f702b6268c4c8801d00960cec04c89a5017223c416f899481a30b1c28f8999020603444c8814f02b6268c45b80bf009607f44d0899b047a097c103894502160cfc19d83c713522694202836d17f5147e0818a53004207ec28f81aa979b36b40d14945932201940a7854f817e22dc07645238176156228fc22b1289081e291853d0a9e147c5fc8175047a06ec0cc820718a52e3e644899e91730074025809b013122de0ae81e50042371a383ca81128901260a984e90092025c6dc899a8b2b054c0738bcd0a0f025c02c82f305ee268c1c689a681cf054c00380030056039c4cb851919ee165421d8507089a268a2edcdaf134116ee1a78327064a0f1c1fb455983ee026229fc1ad1b56265a28ec43b17190b9629f82e0838f268c0adc9ff1355012e4d5804b028b27fc4d14097815a2652025c991012e26944ca833b015a29344788da9132a025c4d282f10676056c4cc804b028a22e4056840f038e14645f385950b4e16ec170834f0752003422d850103d2176a0e3c15b1332364c0e382e4812f025c6e244d1867e134204bc9ab0622025c268c0af134505766db8998812f025c4d08159132601944ca80a502ba26a44c8815b13320cfc6db8d8e812f26440ad8999047a0514075815b133208f40f88145012e145c29e8bc909a206c44ce8c47190d13460ad8999047a2f144cd42e5847a2682163c0ab1329071e0a28159038e264211dc0a719d1056e11d8da702b508ee4ca899111e22e3c0528dc902f2265c4cd802b00ae1394276850f0ab208ec4d084d118fd08ee0a28dca838f33845fa415b9b6203ec4c881c7047226546c985110a2e147429e8399038e091c1248239132a2e3c0ad8ce102b6264c4d0899b04e2097c6298c7b02c6100438341c7971e05140478097116e22e40d481a30c1610ec00d816f02fa36c44cd899700c2268c17789911b8605740ad89a113263384138825f17ea1bc4288851919de100c2a485950e061c140dd82e506c6071c163823a9b87025c0d1808f003636c42ea8060971f2e3c6e14dcb97ea05646704b8f9356023c5c74dc9812e371e52981a49b8b15b44784dc391e2370c4cb81b318ff2674047809718fe086c13c81e09b8710dc4d541c18c16265c0e085549b83019c4cd45f983ce267452985f89b7f07ac4ce80bb185d0946128819c94a7110c4d545f9816e23c44ca80bb134a026c04885f9133236fc52981a4979b2f346114dbf813602dc47880bb134a26542fc8999012237044d18dbf034937064ca80b711e2) (ReplayFast.packedGroup 6 0xe7400f8085095217ac487839d042609d413e88f1107e0ec430848f1803e23c2487c4871a2a1e5a042c27904ea09f4109801f0f9a0e7424586d7115621a4421887b02c612e404248f189722a4245cc283198522de14186908427084c2f0c49706d60ff41da8394842709d413e8323003e09e4109879704f209d413e801f0646084c26085e1106a084c34f879b8f36035c3cec4770a0e08d23cdc48b0c1b180c2d889f4842713042f0860d0cfe12e410987c109121f2448788fa84271e6c3d0879d042633343cc42139a06172c2448345073e084c20b812b1a9918362f0860c8fdf1a841cf86a48c1b122c25c8207103a183414d85670d52198c34884510e0f341c36a460d8446122c25c8bb7097a29e42c482e90e0e362c154430b81ae261200fc4c10c1a081c18583fd04fa007c22d832311161eec44386bb14122202185c36b0c1a0e6c50e87ef061602ba2f7ca63143e27742f78ab68fdf0dac1cd80531aa610e40c58bf28e0f225c0b186c28c8f035c3684625975204b2308c69f106a2824421460d84f2116c306832310a9183613a827d08b6007c19188810d761eec41587f901ae088414182350ab615745f88581194a0aa40818163186a221a2fbc497072d007e1b584c309820b5c1d8860d003e2f4c62689ff072e0c2424085f68c1b0ec40248c330b7e182e3208d808bf30dac1c945f7886e32bc0bf45e1859a0dac24b8d89075e11446374245848a0a6208cccc9023110b61fe842c8bb719046bf45bf81be038c01142b5828e0ad22cac45d15e1051624d8144819f02b406745598292308a2a7c27514f9151e0338d368a0b0fa428245418996334a29fc09d19b514f61d88d1e8a7302d46af452384ee30ea28fc48b14e9144e22e8afa8a0f12244f24505898230ca276c3e7169113461148a34847f08fc27e403f807e2ee215ac09f129901b60e1806c855f0abc15a84c4835307e40d44467892a113c226c43903f707ec305444b834205fa02bc4cb07d209ec66a8056888f33b4252442f81a62cba211c3a30c090de622e84d286a70f94651432f81ae0de2096c0d702590c6e218856d01f10c3645381050dad0c2624d839685d3216c06b86a8838b026420187ee8337066c0e289ae85cf0d9c1d583fd07250b1e4118422847b1224658421b84360b1c11e42e397620902163c4570eb90af62648d1685630d245e542a182c6178212fcccb0b9e103c52b4247841a1b7a11ec40713c1086e1cf876c842b2164103c257077a342a0fac81d04b5071e18d835683830cec52641af8292059a0d1c443195d066e03481c514a2072452f41998996355a0c3c283109900e609f80390279050601f803b028105c60ba85130375057665b8bbc82b7031c08d407b807201ea0a2c3bb1889042e6b381e081db03b4085893f035e2a92085c1b3035a24f2076ca9f127606c454e40e789722912068c27d0279025e26084c31ab9022645080878f8a12444048089012e224416982cd010e220c4398561068e116c2334097873a123c4528647091a0e8c43982eb072e0db4229844f021610e2044c491101211c425485eb0aba16ac04383731121021e65f8a3f01a6154c41d408384e60af202bc4cb04f60af2024c3b1197500ae06b8d7106f1004e5cb8a60801706cc17e4009896e12245654005801608e401589991322001400480130b7e265c2fc899a8027004c002400b800a004c0158999000a2644004800b1342266c2fc899702f2020a005c0090176269401589990016264406888f1000a022404d80e70092015a025c25b095e03e2015cdb70009002e002815d000a022406888f10096021c4d081eb1b7e26744d2800b0055021e002808901d9004e6da899c800b004c0e3899101a20cec19f89a5000a26a2009c013010e266404b80ed9b5a2644004809b0122034447881a9170e265c0d9899d135602ec22389a5132a29344d14087810e025e6e08991001226540a4809b01a223c4023860c810f034447881af028a26aa009c9910012026c06888f1008e26840a98097133a02ec4d28013133208f404389aa8027025c4ce8013134200ae06888f10b7e265c0158009132202ec4d281530136011c602817d133636e42748506812f004c06888f101da06cc0d88097132e05e44cc40ed8012026c06888f1008e26444d081531b8214045fc8be702b6266411e80ed001e35820adc01301a223c40ad802b132e05e400480910345056e4c889a102a6034447880470012026c6e08bc281db08f40cc40978012024406888f10362068c4cc40139342025c4cc8dc1047226440a980090136034447880470b1614042968be701da26440a980090136034447880470026012c4d280bb132a26745ee82a50a0a264c6de89b081db0344004834101da02f2085c17919bd03b6068800b11e1025e11c89911342054c004809b01a223c40238541036226ac4ce80bb134a021e6e0858b0a0203b42728bf90006003c02c819d05e610ec0854009838e021c00489a4810f266c043899901a223c404b81b103d20cec16382f305c610ec0ad8c591341056e043899900ce0cec06888f105e6025c0f481b1058e011c6d78c64810f26ac04381f91342025c16381ff02b610dc2a382a51329056e06888f10366051621b8996812f267404b80530096156204bc9ab012e0c444bc40979346269419d80d111e2))) (q (ReplayFast.packedGroup 6 0x941ce828b197e034c40f8869046a156c2de86a910c2041421583f3079611c448e4331843e08841118d550f9d0c7e5f98d548617022448e429d84f21e9a145c365192209262fb830308a22e4a004c02500120e7426184c10855083e08280d70c4907ee21382ff073100261f98025003e09f413a8279098207ec10782070d52207c430885b10d204141d1884d06a2215422d8008841f007c13a83f304fa09e41074215820a0d8c0fa420f8fce1aa440f87a710c2216c1748363020a0f2c49585c083f700941ce84c3098210c20fac575198507ce3e78c9f0f15009626184c1076e009421841e9842a1e9442f8d9b0109076624f805100a602541cb829d0bc505c65f9817083771e5c34f80d7106905ce3c481218d22035c401402f90c21e9c42d82e90109009613a801f04fa06ec08e83b702422a4c0128275003e09f40dd811d02420edc54581d504f206fc0178239076e291c5428173150630440a48a9701d607bc018c5110a9206f2017c275003e09f40dd811d02420edc01281d9137a0754542802f0176101c13c81bf05322a5c541814b121a027c20c80ef185e31c2012c275003e09f40dd811d076e04840128a4704722a342038279037e2a4c0f4803103e624e4053855503ea054c075828b0a2d07d65498a9704922a240d886ff0bae1b920f9c0ef1506280c05580c1186d07a60f581e9152e0924544403184ea007c13e81bb023a0edc0908025148e08e40df8031127203bc5418a03193a0cc44de403184ea007c13e81bb023a0edc0908025148e08e45468031152e092454485e7150500c613a801f04fa06ec08e83b702423072012c3b704ea007c13e81bb023a0484546840704f20a6454b8a93183a07ac13c84c1037e07cc0fa81fb12720c7c0778a47150600940188153137a106448641fb837e029c2aa81b1150a07ec54441f383d62a0c0a581f283770edc04b412189820edc261842b076e04840dd89e7076e06ec13e84c106a603fa0f9c0ab041e155c0b541bb82420edc13e81bb0a7227120ddc407076e1004090830b04ea09e40df8147014a15344db8c2d0a22145c5f385150a922f2429884eb02d617744ef81d513ae27240b98beb0376274c4f581f30539177613a827904760a944e489eb17c20a644eb89d3047206c45e2454d84fa14e2185c121076e101c18586090a9a145461685dc8c130edc090853117ce30b413e84c1125e0d4c4db454d880e0edc090830b0a9a17765278147024a059c05589b703b229922a6c54d01a6048420083b7080e09f4260814f01f217741a9810304ea09e40df89c50832059c05589df13ae06ec60889ea8bbb053c0698103080e17744e2841902ce02ac4ef81d513ae05cc4e445dd81a603e413e84c106a705b42768642861717746168be70a620c2c2ee814f0c1203bc50583530156059a304c27d0a7224121a9c10304fa14e420c430b861603bc00281d914410c2e48281d912dd048609083b7080e09f426184c1037e0c2c1a98127028e0ad44868531005a009c5f38c2d0bbb27f4077892e8bb722dc3544353876e293c61685110a2a13cc275831b01de251c2ee853f064e0bbc126cba5155d05c624f8bdb0499048613e827504f206fc1db84c106a632fc090840702e203bc54983b7080e32fc260835302e203bc29c89e7197e03bc1db8407061729ac6168be70a620ad456041718a720d9407f860902e2176a122c09d18d905c61b280530722121407f82450b7e2efc18589b713d6275c0b889d286170c2c463892f149e009c6c248c7985a2f9c29882b5158e2acc0b88aac8c1303fc29c812106ca291c54189bd0292027c30483911712014c677824501be16fc01f8cea8c130d942edc5f70a7a096a185c151029e29ba109c365171502166b88d20803f007c1db84c1098630cc00fc27904ea09f400f8213010a127c18585db091a18243e488c7107d182613c860911921e9a304c4c304f209d413e836b003e084c042849f0616176c30486111193021424f827904ea09f4261801f0426123418585db118e1f74110804901a62472463c4b9044624fc073461198561e5a304c4870532184433f86090f4d1846463881f0c221f9a463c4870532182434f86910c2312e459d460982c623244fd45db8dae22ac3e688691086204c0b1848b1299104e0698048861709e413a827d003e084c042848d0936127c18587c90da220fc44b83ff09722eda185c8f1125a0c2c25c86110f2d0c2e18586a90f4e28c442d430b861619fc50a86c28617058c3048b990742362a042c21304f209d413e801f06d6130c04283db07e6176c478892d06d60c2c3e4867f0f4e1e5c3e0816309722ba2185c4130da220fc18588968827184425c88c70b9e172c2f58a3110b6104c488814514362262463c69f0d8612e41d08abf1429176e13c827504fa007c10984c3010a0dac1ed89450762012406f80e30bb6034c011893d172a231c3d38987103d231e13e8275118e19fc4c3869e918f121c13a88c70f921e5c3c48163129b12e41418b98918f09d4463883f07fe3662463c27902c6292c099806903ba07fc4b0825b118d25161f986d711561f34434884302c6122c11184b91a7e24fe1ce8b31198124f6660804117a502161ec8084927701a40ff81dc810b0dac1ca83bb010923c636b87cd1086226c185c4b9061502161b58275072a) (q (ReplayFast.packedGroup 6 0x940b985530ab616f40048877059a164c44b417382ea057413a800902e6007c41b84b7004a07d422d82d3105107d6243897c82eb057413a800902e6007c41b84b704fa1a6c012882f122a20840ba845b059620a20bac4870c1905ce13a815d004a05cc0fa817507420a743ea83318922183a14ec1f504fa09d40b9802502ba05d41d08697053a20c42478703041a24da14ec27502e600940ae800903ea05d41d08639049220820bac27d04ea245434b816302e907d60b9827502ba009413c89f9102d05ce13a815d004a09e40b981f5053a246c3e7429d84ea00940ae827902e607d414e881b091e0cc4699429d898609e413a81730c6e098e1b284d103f716fc02441f5874a0b3440a417384ea09f434f815d004a058c0b9817582ea0aac4c58581037b11cc6bb417582c624c425485f30b9206f20b9c3a504ea0b34412415d84ea1e5c0ba8009003e00940ae81730f861ef41b1810506ee16a42de859282e705d4004801f02ba1f0c08282790f42192c261836500920ec4071817303ea17ac18f8d2f0f0907d62b8857f1986098c3c2847b1a3628720b9c64b050605cc3c2415d803e1f1413c802502ea05740b1829c82e7038c18f415d8972121c5de815d0a4e14ac29485ad0ba6161c0fa87a705520aac14181730f8232d43c441f5874234820bac27d0cfd00960978009004a05d459c87c882eb009400f87c502ea009409787c104fa19fc08284a90bd615fc2c9412f8986104a012c0d309860124012827d04f20ba2012c1f501ae002426180d3025e2cd40ba8025090e0f3468a85eb03f613e43fe41fb825e05d425c801f0986034c59a83cd1a52060420a81f5090e34542f580d703f6041450d888e879b07d406b801f0012130c069812f166a05d401283cd03022ffc2ad85630aca15742de85c90bea160425384f909c20fcc4488105077628741b083ce89f3002432582491436224a270c1631269129e06b87fd0dea11960b18af8879b04bc1e6841588a610e21e6c1f501ae034c09784c3166a002422d83cd05961c5a1e6c45b079a160c2f684a5091e0b2c43f43cd95f2116c0b182cb10f90926229824887932bb459381ad160907d6069800904fa130c0fa839d19760d4636883a10d8509266268b7a83eb09f400f86cb01a609f4261804903ea1b0a097c01f04fa092409780d703ea1b2a186c459087104be26180d3009209f4361801f0986034c0248891049205d4186810502c6088c254897f0bd617d40c085250b1204bc49d82aa861b002413e86470012130c0698049112d092625080090986034c0248910842b328415441fb897223ec69484bd03fe060429581dd00d204ba0dec465082d05d606984c3009209d43cb827504fa05d400f81bd01ae1a640fac363108d06f613a827d098609e404b817504ea09f434b8009105e058c38184f915f105d6261827904ea09f404b801f0012034c1ce8cbb02ea20bc416869702c612dc38181bd041a25820dec27504fa034c261839d197600240ba882104ea0b2c3ec417587421a6c06b8794804b130c0698049004a09d413e81ba82e70fcc2328414812f034c349878b01ae012440b402584f209f40048025012e367c00f8491094617ac2d5817301ae18143cf417384fa09e430286a2812f007c13c827d004a12e406984c3012e01240174097898609e42508009090e0e7465d87c70a2e173c22d82cb109d00961128491037e0a0c01284a7126613842f585e90a1215c42b3851104c209042a481ed02ea06f2012c27909420e7411c80d304b603ea004c01f04fa09d40df80250012092404b8173061a1304261839d1862034c65f892d079a08542488283044a0f2436584190d860d8c06c81f50b2210c4203834106a21aec22d8b99121a35320fac1f507e607ea1e4c0d3197e085414183c90a2f17ac697421585060e7426184c10cfe1f143e0821507e610aa1e6c0d3197e1f3444d80d70dad0c3604b800902e60a0c1128249003e09f41e687cd046a156c5f8830d19850f3604b800902e6007c13e83cb09220a0c25285eb0ae2330c33f81050f890f2e248855682e7025c13a824902e6210c248860f0f2d0c6e1b18d0c82e709d413e80d3197e06ea04bc09704ea09f400f80250fba1304261839d10121a443c48173020a154c2ad85bd08560fcc1e64249812e00941ce801f04fa09d426184c106361f740b98249085505ce0698cbf02e509261f987890d2220240828c910aa6156c2de83cb06c2092218dc009003e09f418d82830a2e19fc3e286ef020a15bc6614517844a145c3318727020a32942b98ba7046a320c0698cbf0e41145e1418c910a2e0834153858308a215ac383451785060f242c08c00879308942ae8571046a330c0698105197e145a18dcc910012009400f827d04ea130418d83f3186220ec3cb848b04423334228882510821c2c0c9820d0a8a116c41582d3106a06ec1b183c90469151625e8ccb0a8a0bdc0db4575841a1bda2abc225123915562b680fe8a9b083433045179122035c3e244198d860e8c35a431b898200941ce84c3085507666668694812f00941ce84c309820c6c13a802504fa09e404b81d90831109e3c883a30f19106620c8abb155d1066688831e83b30e740ec4353837608da04bc025073a025a145c0fb01fe00cc072400984f209d4004829d06621304261827d003e) (ReplayFast.packedGroup 6 0x4ce2b18173002a09d413e8025010a1a74111812f08b61ae41198181025b10e41658458810b0024012801f002a00bc0b9812f04ea021441e84c3025a225409980d3049104ce44f810508aa0354406412d913e041406b8c830ac614a41d64085804a007c00a802f02e609d40b18085025a05746c38724825b04b4082802f02c6009400a82750e12361c0b9802f010a035c0b182370302313c2d985890a560aac49d8132825b05cc04280d7005e058c012801f002a09d40968527174e16b4627815d990620e2042c08502ba09d400a802510850576004812f002a00bc0b18025003e05cc111815d11461c9406a88070926064c14181e882bb00bc08281630012009400a812f03aa204c06ac2cf02b90216012889b002b00bc0b9812f04ea1304185801502ea021406a81d9106907a617182a883b3130413c8275025e05cc017830b002a05d404280d5040e058c0828d8b042903560b1820f01ae0d8c68680d702c634c410386f1199a13843e84085805e09f42608275025e081c04280d5199a1a0a06ac0d503e607a40ec41f3999a1ac206acccd0cad0216260820702ea00bc00a827d04ea04bc185817303e6195430a86590cbe194c1118283073e098c24980850ad216042e58c950486035415382a9032e184c1fa8c0c83e71304103802f04fa09d4097830b03e6098c2c08691041a0a9c141869e84c700541cf8acf02e907ce35f869703d21a1a0bac02f003e09f42608275025e05d434c86c70cb6081c34481e98506341c2b58583180105d600a84c104ea04bc185802f003e05d4416888f0e3a058c2608207053a1fea0bac015005e058c00f84c104ea05cc06b820703d22504641855d0b0205d415441e98fae1c141068942802b007c004827d098209d4097830b005e05cc00a889d106e1c8c362888d1906156c2b38d07040e201200ac4c1061620fc25b84c103d21af43668363002a081c34585530cba156c2b38d06802b188430e82230916036406a82070d16124c141865d1a0e15a42b5855d0ae211f42c18a0f04c210d421980150a96337415341e98982041404b8893040e1ff465285730e3e15ac683402f82e604bc0128009003e09f413a8279098200bc40c885d0d4a218c1858857012f320c06b831a805f00bc00f827910c100be13c8025005e025c42c84b702e6122c166884b0696346422d82d310a5025e097802f04f21304185885a805f002413c827d02e609d4260802f073e025c0f981e9199a1fba0f9cccd102907a6082820f1906102c599855a812f009413c8868805f09e413e801f037e09d4012837109861304017820703d21d4a017c09706e200ba04bc693012e07cc68e8d2082e709e43d384c104ea09f409781730616002400f827904c6129a185c30b1b11098e2608263040e1b8437686eb0dc6145e0b1810503a9098e260820704c513e625b84b90f250c2e1de8365190a17da131c20d09f2098c2c082ab054e058c141878484c715c413187c30f0a041445c426382c63334131830b073e1f02131c7ad020a098a27cc7950f22058c666878d09c30e7c18544a784ea09f4339812f0cf605cc2608651041a081c33883cd85063204683429d850635ac68342638cea058c3c6879903aa1dfa0b9c0250f9904be012829d0f9a09e4012829d10d2009414e82751086009400f829d114e05cc00f8009004a0a7409783cd04c62ea46bd42638c96227c082845504c6203222acd31175a22e21e6c12f0012009400f829d02e609d41e6883d107220cc0b184550b020aac106870888ab0d8c2d58376879b154c2b18529075a041445343ad923222aa097c025053a05cc06b812f11350926024889483ab0a0c5da88b882eb0a0c2ba4173803e09f40b98025053a1b220b9c025001209f4260817302ea081c3674175898209f4012817302ea1154311824882eb130413c827504fa009400f817502e60eb424584b70c320f3434e86b30696098c3608927010a034c2a68abb1996116c35c8cc7170a0752209c1f7190d075616a82390bde07540118c15034235a21e6c4c1040e05ca131c4c304c50eb6103867c861708341a5862682e7130413e8009004a0c2c0b986ce8617130413e8025061605cc33e430b898209e413a827d004a05d414e868f06161a7434782830a9a31ac0c08438861709f401284c104f209d40ba869d05061534153858508a61374359834b08d50a76260817282eb1a9c0b9c451103905765c9853c804b05d40ae81730446009400f85530ab616f414e830b123a11c40448105079d0c2e2a985650bea2dca14ec00904fa1b440ae802502e6154c2b285f516e605d60ae8173004a007c13e84c302ea0a741e583cd08260b3418542cf875a182c167831e86170d9430c830b0d05104e2a985630a5235ec1668872879b05740128173053a154c2b1852902ea007c2098d7b0799104e012815d02ea09f44fc81730796154c2b285f50c361ab4343824914361afa1e6c9f911210c2e29e81fb09a22e4a0a2c3bb01f60a2c010836d01920514555429d84f205d40ae8173044612e40128a79053a0b34169845b10890a764fc885a82eb0024325815d02e6009400f85530aca17d40ba829d020a21c41e588050492286c44e429d82ba00940b985530aca17d4004864b04fa1abc1e5868b0492286c366417582ea057401281730446007c185417582ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10844ba82f112e5108617a84208a4725ec5a882f31695141e24f83b7050d135e1f184c4858b013416284d689db200c1d187f088f307fc26a437788f20dda238c3a1082d08d633487690e8e058c11a42e785920b9a10ec4530439083e1078471004513861418c00894f1db453087208907190c64781e288fb064c3d14471821e00c2195c06b068e0caa233c45f0119084e1d5821280db0274036442b815a10aa0e0c0a503810e2e229838a88ab100463944358916273a219c45108cd07161b581c4815702ac6dd442b867631da205c4b91a510fd61a38b6e810b2ff404283a50ed1087656c838a83af075c10e419987ba06621e1c3c307e7132c21843e5899613b21ebc49114510f4644c83a111510f0640583a10ffd0eb642a828310550e5640783a110050e2e24d8d4283bf077c0ed4131820604c2046c30b0119001606b800486df1bf418fc8ff0ddd0c6e3e088ff10050c2e23a8372859f0db416742e588ba116c3b142e381da0b8a159cc190dbd0ab615682b285c7094c19c40fd819603f2167c49f18dd077e50081de84c70b5c13142c3955210e2154c3c104a63302153c3dd09890a7607d80ff006626ca147c367090906ee25c81ba81070a3c041422b8456093a14dc45b1a950a460d08800850f0ff4033426b87ce10c203bc07707de04fa133c4cb0585015e02b85408133118404c418784ce1f7c13381871029099e41282830fe10756048835a810309f4040407f816601fa00bc01703a905d600b817484cb005c63441fb802e07ea131c017063d00fe00b803e84a7005c2df4171802e05c2018c0170061071600b81c480af005c02b4241802e337a117c0171829089600b89548433005c5514211802e0842107c0170a45081e00b8bd283ef005c148419b802e2fca0c8c0171501054600b8d48822b005c6204099802e0262076c01716e102560298d268127014c548408d944e11c4522408180ee078203cc0090989014e03c82d3002e0f4425b887300a601e416b808107b22a04138408190da01e425b887307be0b5c02983d113de187c01186b5045a023406a875d01022134035820b042e22ea046c01705ae08ba03cc4b710e60c8c03c887700a60f4443683570692023404a80930a9e1ad43ae806b1a8a2302049c4b710e60f4413b826b07ae31d42408451012502561f9887708de21ec48885cc811b01e41ab887710da0d2447780950816232a03cc4b710e60ff425b8873064612dc43983dd07a2066442689ef10de21b403c84c7115e329c35a8aaf0eba1ecc06b820b00d6231400281f7182d01e625b887306d621ec1e884b710e621bc23b846f19661ad404680d70f65014e03c8053096e21cc1e8836b04b228cc479407980a612dc43983d100f20d9c1ef8139022a09946688a3316d901e603c84b710e60c8c43b8053012a0e741b5849707290256437886d08ea0dcc2d7859b0ba1024e38a887907a228cc65487f10326236203cc4b710e6014c1e8807904ca30d203cc4b710e60f744c74053896e21cc23b846f10f6014c1ce807912223304069808d923a1eca03cc079096e0ff4439407980a612dc43983d100f224441b3861f027204cc4e18c5880f312dc43983dd00a60e741e8836b186a287408a842b09962db2029c87b00a601e425b887310ee0fcc237832315c221b203cc05310ee12dc439807910de0c8c436835706920ec447640798f6621ec25b887307a2245406b88af0d69014e43d84b710e612ec3d9805310de0d9c538833880a712dc43983d1122a034c06b8d790d69008e00b802280a3064c46d4017841e096431689b5002e014a027c22503220a1c1204017841e005c12a8206802f094c00b8617041e00761f4827b0996131200bc04f041e09e409184cb003a005c13180e507ca1312027c095011a0144027821907162544028804f012a023410c838b002e048c03c8253041e132c20382ef04ce131404982ad01da054414d820f0546013c47b819b014a30dc0b580030c890a6e10782550c5d099e00e801707ca0394131c3c31ab509862488c9884a70f0c6ad80d30c9e34bc2f5855d1a6218d2124ca1902562752121c3c70649083e124849f041e092412b864f04c2193431f862d041a286c2fa8589136a092402882a70502090c1294261936a092424e84531add090e2418242849309244da425f84fa209a029c64100a60eec6bf85d4849309246be84c71999092612d820e8487014c1dd8c5e840f0f0c103423585060aa210ac14d02cd083e4da83bb040f013c07f41f38366257a0f4c48f09221bea0ecc507046a11dc23d896483ab032c1bd803e832f00cc03041958972116c694400d94460034172417586de008a0a9c4b9108505460a8814f0292054c53f415182ea051c0a88a4882eb290c520417384ea077a0aec457096904ce0ac82671b1904be2ed869e81ab09cc134408587460e843ad406786d60e52018cab1053100be03381e70a01009605d835e803f17ec0dc401588b60a6a004c27d04ea130c0df8009004a04bc0b9802f002a021434e86d30446007c360804901a6154c2ad856717e203543478493050622e41308243192a30b40ca81970061007e00a827504fa0094042869d0972002400f8173091600bc36781330d9228bc2a6825e8267007c00a827d004a0214364836300121b3c09985b108b61ae4165892706e5) (q (ReplayFast.packedGroup 6 0x12942f585ab00160a7c24884a5084217aa0f4c491094a17ac005805b090e07a413c81ad054e09842138b631a2909860d684f916c62a420f4c00b094a17ac0f485fb18062f3c02941e98bf210820d8c4870b51002e166800b00b609e41d9407f86960bf426a81b303622b6a005c309001615d40ff848700fe0e9402981e90fd2152c5e541e9874a014c0f48d2680ff0c241ab837b001615d403f81ff04c2147c3a087f70d161fb40c1834700d6271a28fc39d092212942f5855d14c2184c30742618ad6153c3c2861b04c1002e184800b06f6185430b87410e7a0d5c22d851f0c3d185e24884a30bd615740058d3101a60ec430b461580160dec22e861480170c24005837a8aeb0dec18483b10c32187431085750c1f183c1d280531a4e1cea307c7410922183c69380d3096e33043b7457586120d5c1048183119a2b8c2ba83a51a4e152a2bac8cd0aea349c3f64575919a0d1c2ba462186ae185430fc61f01260d2c4768a908c3f1d043ad876113a20d1c476461d86ae121c005856b0c362974104872d074a1cd230dc34715321eba30cc30903d20dec21c81a3076207cc1e480ef0c2f3304192451f873a12a42f884dd01260d2c236839d1522147c47481b301ea22d230ac1830a3d184e22d845d0ec1002e25485f90be2165c1ab8093152218242378a991932002c46846098e6a1edc1a38b0e8bf3116c22e872e8a9f116c3db437b87620c24159835706f617e425b846f08ee014c48e854f01a623b466083a50e4517e65488d270df20e94379437b85661bb43738a05065716641954309859a32fc1df84a108720dec22c84410611176e25c870a86571ba436c86e706561942090c12103e9172e69388028aeb349c3fb456b8f6e0e943d444218b56166424385cf08ea014c1b9876d0d860cac440429f8ba6116c22e8667065e1cba0f4c45b08ba0a7c3ab411d89721a6202dc05b064607a203ec2750215016e08e81bf087212840d6829900b615d412d81a300fa0c0c18883190842362c1d085850baa0ff4192407d84b606b414c81bf158a09345d2856b0462116424d8557090a00dc01e836b0bb6047c51289e3151e25c4094807c80b704740d684390942016c0f4836b0aea2b145d28231124515d608e800907670b5c2b841dd8c86323c0ee42f3967e2d04179897083d30474004810a839f130c0f141ad98fa00f46d9405b837e10e4177831506220c6412d81a315da2c145a6805b12ed047608e832303d210e40d182170942096c22981ad158a2e940e782530c25073e21c81e908a606b45d28ac50346085c250825b039e094e4a880370045073e25485eb0b560acc2e541ad83d210e408e84a108a606b41ce8cc104a6178c13f8d130ade13320d6c4390346128412d8217035a0ec41e441ad823a07a421c8453035a18241ce856e835b10e40f4845309420acc38a825b035a073c0e3854f11d22a420e7c1ad05ae0eca0d6c4a103d20b5c12d85f9039d04760f48439042e068c250825b08a60c9416982d50aea25446b98b61023a06b430a856a89b3126c11241ad95ce2bfc0d68b22823b10e40f481a30942096c10b8453064a0b4c2ba89511ae62d8404784d905aa12a41e485eb0bea03c42d58589076e047430ac49b0bc608922bac6150aea1c541d186db0c321bd230ac487095217ac2f685ab0b52185430b845d0db5186622e8d268bf310e40c885e301da10fa2f1c22d0bc508d624382b31a961c9a08ec235023a17e230bc605065e1baa30ac65b0c0a1962309c7150c1b0e8c39046098e2a0e9439445f9937204bc61245cb811a1c820f4c5cb03d20b2c19186090bf108d6306873f046a1d42306c6050e9219ac015873283d307a4186460995421824305cc030aeb15d41d180528c132a8425285eb0aba11743b683a30bef199439d8c9f0e5907a66a2843909420bbc188831904b6068c10b85dd056607a460188df119e22f446b88b30bee23a22fdc5d308ba116c1d187568bf32d7c2f585ab0bf218143b8845d011917e65af85eb0b5617b4243876d08ba16a21fac37307e917de0e4805a861b1284186430b8616173a2e5c4390942172a0e7c2991a8a23ac57689e7168636840e78a90884325c457f8b4115ce108402d456b8ad6061a2f7c45b1919179e2fa85890dfa1c2c5ef870c87eb216c3b6888107ea21ba2f1c439034605fa153c4cb054d177621c8319042e25422edcc3f15cd08fe0aa823e8baf117422d874482db05b407c444788ba111a0ebc03b03ad174e22e845b0ebd0f0654883c118050a8610682a085070a0c64645cd8872172e16684588b83128c52285eb097211d42d583730e05092607a8248888f082422345bf88ba116c3b245bd88ba2c322d7c1ff13d90f062478491078116b625b88a68b53134c0468574853f0e943b0426984d20a7c0acc26902b209ba2cdcbe3192d164e0958a5a8b230c442184585907e2194141880e8b0711743b64575896e22422b9c98116ba0bcc5ac45719aea076a2b7c3fd0bf115ae60d83a31b1515365b5854c8ad32a84252403380662e422a5c54b0fd1156e56882f315990926124891e871b0e3422745579292008a2a7c34b068e1c622a6c86b069221d2292c52516a5152e1a487ec8a8b256458082f3160507ce0f98d8312ae06c457241f395fa07cc56e4541813e2f5229ec0a502d514966ce897a8843) (ReplayFast.packedGroup 6 0x15c0a8417185aa099202bc05702e206920f9c1890105043e087890280370b24154836700362e542b841e987c226ea02bc49f045500ce1db805700650786169800a8377054c2d68227185106c622b8aee833f1174684846881330b540cd403380660264662410f86ca13440fd40dd821e037409e419987421c820bfc553085e2fda082c10509c501d6649807503ed05862308268828b12dc3934121845a05fa05ec00904fd02661df855480670edc04c829d00660fcc2618266812707d423784771239017e0488c49057d00c61aa805f017900ae26586288017002c090802b05ae00c4192402b824200ac20a800903c200f416c403186ce08ba015c093024210540058031094205144888161095217ac2f885ab09ba00ac1fa41618ba617e415984a90bd615742d5837308f6299c0afc45b0ecd051624e83b7050e0c92090c30d05a2002c0cd8c2906490476243811d0bd6128c2378abe823b16ac185411981ae1a82086c2e90f4d042e18c8438813309540a2407f81962aba019c07f076e00cc07f40838452112a03fc3b701f500c60058263064a00c400582d1040d016e0cf8462806310e403f803104f2120c5d28ac501ee01040114031864a00c45d28ac507c631e413d8143007a008a018c07f006210e40058d45061a0d5c02d832501060abc221824a810730a40cd8037052a02f404c405b8062002c1f8843906660f4c4ff839a8063002c131807f0016007426584390106039c02d84530061016e26584a100b61162073c3dd0649024e131800a8107132c041408d9576054203fc255001500c6018832480b70c542c84031974a30d408c842c8017002c070803100b60e5440787f9009e12a202dc00b00fe042c02d407f80621bf4046805b801600c4250807f0df900c62488031094a016c394804f0e3500c6018800b07d22e6c149805b0922129413e85e6806300c402d8491094a17b411a4031801600c41ce850500b6124400584a50bd615743778d3101a600c42cd839d07fa10a2018c031001609f424884a300b60a4c00e85e6806300c4005801d0922128c2f6805b090e024c0738c310566134a073c2d704ee178c10740938062016c1598491094617b42f585ab036100c624884a30bd615740498d3101a632fc00584910062016c15985c08127016c3774031803a0fa413b8113007200c4136405b8126016c073800b021709f4085405b8016039c248827d09ae129404685eb0aba0f8c02d84a1099a043451d80d0821b043413e821103b5023600583e309422e6c04640e78942002c03f805b092212942f5855d14c21d9c24884a50bd61574530804f0ee901fe00e807e80b7016c049c0e10015016e02d84a100160236039807f84b610e40d185dd042e2e94562825280b71244005801d00b603843da87bd009e129202dc00b003a12445b184a50bd616ac0b0404f8bd616642e8402b88ea2a42005c00b00fe10e4015831508a60c6418881a3009e016c04680930ca61a2c34283a10692116c23c81f28127035c504809308b61fda046cab50dea1fcc3fe845b06920f0464c88d1036622d202dc04f001601fc21c802b08a6016c401808d04f206b415380e701ae1a34342848f0239039e049845b0fea343c3e9408d811a024c06b869081271e740fa408d88ba116c39e404f801601fc21c802b08a6121c3c187810f0e116c2478a1b0bd616ac68a877b035a013c0b0408581ae343464f407f801601fc04281ad01ce124425285eb0aba116c0908880810b1244252807f001617ac2ae80930016021424884a50bd616ac2ae84a7193e0d44046407f80560b4402d807f0016021424884a50bd616ac2cc85f902be05866b6808c82bf1cc43de87b50cf20d2447e408580560b4402d807f0109047622d84a50bda121c601829b0239048664f86ba810b021424884a50bd6157421c802b0622002c02d8093092212942f5855d180612dc2538c9f02420f741e141218cd6298432d40938ba6117422d8cac810b124401582d100b6013c03fc2790ae1013e02d85f9180612dc25c87c503321e5a015c04f010a002c25087eb095217c42cb807f0bd616ac19581ad0056116c548808d09721f5203fc3570872068c37087850f021dfc22d807e810b0214005804f00b6024c13c81ad054e30c4090845b0fe61fa41d1802b8fe61a1401587d2812713b4254829f0bd502163c4804f894210e422c800b174a0934562805b03d2021413c81ad090608c4027809304f22b141ce849b0aae121401e836b03c60fc415c81008127124425281ad0bd616ac04980e7892212942f5855d1a6206ec601409388b622045888372809f12840f4800b0f5602140d68357092212942f885970872116421d81a3009e039c049807f0f91039e07386e2809f12843d58491094a17cc2e485e90ace17c42cb85eb0b56153c22d8a990f6a1ba433b86330f521e3c23882f908220dcc027816102be0cfc1624085801610e40d18491094a17ac2f8859703d209842ae832b010a17ec53083088657002c14fc5ab053e1082130c4a10f5617e40498357065601fc30441e98016016c0f4826104f206b41538c31092212942f5837b1806157422d8881193e0e8c355437b9862124425285eb180616ac2ae845b1102327c30286b684c3016c2658491001609841ce85fb0c160f7461943099806183402942618922))) (q (ReplayFast.packedGroup 6 0x11c0a6840d067a151c017853309d205ac106805c801b00045838aa7029a003c581840d067a028404d8031069e16942998167007a284c553800d011e048c09381e6807b003c5818001160e2a9c206833d0142026c016812b006213ec0374031838600361e3800d00622a1c01f89cd0252284c020803d078e00340188a87007e27340948a130192000409c8c5a807f000401e83c7006204e4543800d02462a9c0928a1301923642018c00d0246003c5818001160e0cf401e813315fe055c57a8031139a02c4059895915ee2a9c2a3840d054a14cc29e4031807a0034091813315fe2bd40008b0702ae003c581833d013600c457b80b712b2011c14f8db8806300f4006812302662bfc0008b0702ae003c581809b154e10340228001160e05340078b03081a0cf429685c507f100360078b0300022c1c19e809b154e10340a683f70afa14d40b34001801e2c0c000833b030900060078b0300022c141c4800d12b2022c553400d960200f42408091062e00fc67f40018002003401e80370322066c5e0400d8002256452c800f16062a9c20782810142026c46a88d70292003428c8be70a2a169c29884eb069e05ac2f7805c801b2a9c0a4803d0142003c581809b0ab203a4616823900062a1c67182a300e100065538aff0142026c0a580a712b202dc57b82bb03d6000458283891602003452c4001814e256405b8af7054a07ac0a58001139a02840078b03081e018c2a0863d006218ea053c14b0002273403180a1001e2c0c04d8047004e022c58280711ac61394287858b050a03ac52c40018142003c581809b016202cc4ac8af7154e0a940a5808b160a17f40388001014d022e1c4810880e3103c667403d8142003c581809b00e2022c58280c512b202bc4e680b315ee2a9c2078169015600f46b18aff09d60a940a58ce682d30cec580838f0722121201ec0af139a00f40458b05018a2564553800f1606103c050809b0156358c27785a716120d3c62c832719ea10fa055caa7018a25640078b03000602ac084c23b160102ae05789cd154e02cc06289590142026c4ff8a59178e319a053c047029602ac05340af954e03144ac802701162c1403880a1001e2c0c2078d6309ce13ac2798533056a2a1c05783271ac903160628b0100e20c141158b08818b02c44e68063154e02dc57b808b160a01c40078b0301360aa419383251aca0f1c5438127028e05a408480c514b105a619d804d081e148428d85030a5a08140b442a9801e2c0c19d8aa701162c1403880a10856168c2d0858f09e6318c05889cd015e2a9a0f3c15b150d022e154831703ce022a154c1e716022a9c4ac800f04762c0a153cd65150d02be04d808f07f602bc0374245954e08ee0e08a5883cf0e24038c071160e003c58181c7881a2a9a038cb07038e2c0412289cd154e018c026800f16060cf404d814d03ce140427f829f0a92256405b8af700e22c220f3c23b029a079a14fc0a109d214fa122c1c716022c1c553814d01662bdc026800f16060cf404d824509d200bc57a4245954e05340598af7009a003c581833d01362bd4017829f0b1e091214fcaa7016225640508007800e358a122c0a1001e2c0c19e82e08477256405b82bf15ed079e0078b03067a028404d81e709ca13bc2e285a70b75079e050853e838f2c24220857883870c9c19240a1801e2c0c0508b0505e2061205dc9ff161102be0578a1281432c244ff80a0816b04ac5eb850881430bbc007854501172c04584803f816e2bdc026800f16060cec55380b1139a00fc27980b715ee2a9c05889cd00c6026c57a81e7053e13fa038caf5086e337456b403f806e01c4193803f05b20dfc509407187f603c4509403f811610dc56b400f817602d405c8af7139a2564007823b048a0a9c56b400f8172256455380b5139a02ec57b809b09ce13a4279800f053e070c58282b9142600fc0388b8913fe112421c8387055101c64ac804703ea028201fc95903862c14013841d1612071c193803f00e1070e17a8185961227fc58040af8246049c54380c7084900fe0e18af4801f003c05c80fe801f02ec57b80b5139a2a9c05c8959053e0ae450982af060e2964273853709e613942878027172602bc176838719162f1c5fa80c9001e00fc1d883b703ee2b5c38787110e26312c0e48a0903090afe0f38af48573139c279812b00da2bd2157c4e50a1e02e44ac8047016a273405d8af7055e07d420e8a59185a23e454342af89d202860508af48553032c01f42a7886e2eaa14fc14914b1029e29680a7081e08340b5429d892a12c203bccd704fa01dc0638253010101d6149807482ff058c2c4852b055616bc4904015891612e422d8015097a2fc40bf41d9891207620bfc56502fd077e2bc8b8d03bd0a5609389e882c3121c0b04287892a29a20d6c45d08d1058625e8a2d180501d616a8275064608640c88c59174201d44d6816116ea08ba03ec29300fa0c8c0d6427f88a23242136c5ab0aba276a133c2090326304c53042618f662ffc412425383160624011424d8ab6252a125c485172a0334120405d814a017211ac39707320dac5cf422b871e1112114c27505aa08640c881fd04d108462658b76841f122c4b641fb87220e3c5ca403b807622c420d40a1814200ba02dc05b17c907de1de8b9c83eb2c0419f8b06834b058c20b405785a2) (q (ReplayFast.packedGroup 6 0x1b5406b889881bb0da412981e081a3256c25240cd97fe20fa063c4911a4903160c1840a817f117400940bb84f20faa059c18103c102c622e88df09a502be0d1844c815b09dc06e40ab81e60922054c4b90505029e1d18466814b0c6424140a386320772050c45f11f902760e481cb14a9024e22e8a90811b07fc158408b963e12fc6c4407b846e06040bf407188ba1d72036c87b10ee1ad4504886e80d3122c1bc818312c5019e1208229022d019625b837880c712942f8805d89ba165202cc03300f9007e1048183003e299a02bc45b0125003622b800c809b114414e404786ce31d2022c0430871010654a8295158500fe68882e280771284096800a806f0b2c00540338312062c08b802280630954019402f87ce263a009c48b002500a6245819e804f009c1c5843900ae127c0bd824e804f009c21c8179011a0872013c4390a7605e402b40198012078a006c00d092e0ee41cb836b001d00361dc8497001a019c007c2cb064900361828497077210e40fd8151019603e2000c00d0002003c4e6400785da001c47a80670235001e5c98021003203342ab400180020cd461c8007004e0c045c9832508c20712003c001066a30e400383e30649001e000800700620cd461c8cfd00520c94003811104a6042c080402980020cd467e8c39000e35940684027804e0ec4663400f801e0c04013c317061e2c044ac82451605003e0038a13001e00a41c48b0714b2055427e85110a2a13cc275853f12b200dc55383b10a1a0fea007c00f16060cb40138aa6801f003c4ac83b1005d00c619a8c39070a331a017ccc7139a00bc580833b006e0b64193800714262a9c52c83fb02920044278402f86822c040038a1305de0bc42a28b05006e190c1d882d9139a2a9c19383fb1b2e2962014c2ef000200bc014805c805f2c1c1778001005e0c941e3803112f22c0a018c00714260cf452c81c7047d00be1938335139a29640038a1302aa13f428884f307f62a9a014c2ef00020e2458282f716062e1419683d9186a0d62013c001004e256418e835a804f001c50980a5004e13ac2998029024604ac29c89cc805300041ae8407083a059c0a68b06804f02940038a130052000402c82ef06b500365828d3b000f001c1c08027008a2aba003c03116060034580803b160a15b44ac82f500622c0c2b68959004e14e44e680410a7e1394275850f0b72001c1b880e5018e00ba003c03b160a33940034031801a2c0401d8b0506760bc4018859f14b22a9c0a4801080630034580803100762c14178833b0682001c203803f12b202a4026834f139a0c9c29f8c7909d60c842dc843700160ea201fc00d160200ec58282f106760d04003840714b20fcc55380cf029202b40f280110a5a18ac102804680630dc4580803b160a0bc419d8007080e0e9c2db85a307320ff41928d67064e2734051834e801b00ec5828027000e101c022803f12b20c14557837114b2018c581842900620e9c2da845507fa143c0ad800c80c729640228027155e001c02689cd154e24a4031821305ce106c20080bd02b609745438127020d00fe0228027007e2c0c55782d300c70bfc000835a807f01344e680450076001c01f8327064a2c24181856e807f00ec58282f70a7e13bc2d384eb0a6602740138007080e0d3c19e8b0711ea00fc5434045808a01344e6405d9ae62562026c02700020cd403d404594b2031c543814f017e001c2038bf517ce14c401fc2b5154d00ee1db8006804f009c4e68aa7026a2a1c0a3813b0246001c000803f066e01a401d856d12b100ee5808407014a059c298853309d200ec56b8cfb05ea01b201dc3371b4a00ec57b8af503ea151a01fc027139a2a9c09a8a87028e01940918007080e2c0c05681670a6213a405d8b01009a0cec630803f12b2151402e8cfb066a080c56b81d715ed00fe58180bb16020cec5538007080e048c05680f1160a0bc40454027800e048c203803f12b22a9c0138b03008a0bdc1db8b04808b027429f804509d62c1c2998214804f018c5438137154e00fc4ac8007004e01b61a68b04804f027409184070002009c0348b0105ea14fc27384eb09e614cc0b3890902962c1c57f811515ea01b457b406985fe0d6a013c027013a0c9c037841b09ee2c1c299890880c72a9c01f8959004e0274034800707d2048c203800102060ad409f85310a5e130427484f30a7e01bc177832706b60fa42188d510712151201fcaa700e22c0c0038063000203c45828123080e00fc58082f10676022e52c8149035e0044296403f860a00fa038c00101e20c4c01f4063813e2a9a01ec52d040205aa003c007007a0c64584404785ba2bda008c58d0a1e0b840088bf4807b00f407f4045815a009c29f84e709d613cc299806f056a0c9c153403d8776001e05d8b01000e03c44ac803d154e29640e08357160500f64ac803d065a2c0a01ec0bb001f0914580400781762c04582803d12b2003c193832d16062a9c19d82f50856168c2c784e9000e0b82007c00f18f100fe6b980fe801f0ec407f800f007b00040cb403180020bdc0cb8958801f003c1d88b0906062c0416482ef160a2c0c1b8831912b2242c28a85b9074e10245838d65005f2a1c6168a58801f003c000835c801f000469a400d985a2a1a000c00d139a02c44ac80b315ee00045838aa7001e2c0c050809b15ea) (ReplayFast.packedGroup 6 0x64407e8230812b0d1c029407180122dda036c3e901e1014e029809500da3244228887880a701b4029825700da02ec22881f680a701b412c884d0f6602ec43b81430d6a01c43f88221017601b40298d410bc901c622d807100ee21b20a1c7f10442122c151806d00a6058c003875d0286116c43685e500ea06040c3855e8287122c02985cf0b02119438a40bb90f202560a1843b00da0444412814f09921ecc04a886d00ee02ec0f486b510de025c00840958f6601b415e805301a202520a7c43b028601b408888250e2a014c426820d079a1fc43d9814f10da03445d98876829f0444412807706461ad4008809705a621ba088c275052604420a1c75d00a61c5401487b28233044c0084095876a21da040c0b31a5501b643d806d0102007c2f5848700a634e2040c75d0f6621ec036801f0bd6157404081810016078403e807710de209464186b481030454130406d80da21ec04a87f080db1d7443d806d0fe2020424884a50bea1624151807d030e300438a4081830234ac3d9406d90f61fc4697809500da1e643a78d2b0662060400581e10102046442d406d8bd6157443d87b31a560cc40c080d30016078403687590bee09ec1f78335028501b643d81e1018601dc036409588ba0252068c48b0c0d033e2498c011762170a000c4a104b6000406880ce829b08b413740a9874602a20a3c01f0bd615740058181026a023a09fc4870b9e023c27c40d190b634ac34087e501ae123c06840658ff6019439f413b8cfa261c34e4139805a052420f41378006148a09ac5f917fe175a096c45b011d049600f8568819b03343e440cf819e1b9208ecbff06a5043e39583a506dd03c613b898e818b117406240eb94f211ec11e40cf88fa1df2064c0170871030e1f38b9a816b11740af403d803e17ac24385cf096e00f200fc263003d02a61d28896803f007c252848f095202d444c83a3015221e205ac01f016a030c11740b586da02d4061c18b016f0b5400540b584ca094c04140a9806e00c655d8252803f129424784a90062007c44c8777074621e404d8036803f00c4254801f0b060e8c0798070806312a43d880f3022d007e252846f08e600c4254808f0302121c2698ba70112332c01b80a907460bdc3b6801f0e4102a63ae8a670e2900c612a803109520e74252848f094224441e882eb1a5a17541b584cf08fd026e0c0845d011f0584237847717dd009e22980268113309c1238754810f14ec0754057835605f4061401b9982032401140118036229c008800d10e500f600d88a7002206c4439401b8f8a00f400d8af30ee100f600d8771007a021c25285eb0aba17b422e8487046611dc269403d80361dc422e801110e6228401e82cd112100f61d0811c8037004443982cb003622440058181007a1b2c06b8a09046e0224680403d801606044418293032a20ea00dc011003621ca008c03d114e004425485eb0aba015c0478181141e1f12047c0570e4e00f44538011095217ac2ae800b0f8a29840544057807a229c04780570075023e393803d114e004425485eb0aba1f140c08bff1076015c452880919b221841068727007a229c00884a90be2150c0da818f101217ac2ae8bff1076089c24784da80af202421d8727007a229c00884a90bd6157404d808f0f8a002c0f08891140e1b2c03b877119b2015a04dc8610f8a1c9c106803d114e004425485f50b1217c42a185eb0aba2be4600814b013606040c1800b015307843b8889100ee281c365409b836a2ffc0bb81f1051a0b040ce408f830200f44538011095217ac2ae87c517fe336441d403d877a00f404784c70099023e39382bd10c200f41068011011e114459e408f807a22841a5801105de00942288b6680af303c41d403d8e4e2294008803d11420f145d982bd101221840c9820d195e2e3457e403d8e4e00441a5803d0ee21174104846d0bb209641de821711ca238c2e7403d8696101c393801105de09641de8861041a00f459b8c21080a2de201ec861080e00441778357004a01dc36581631571004600888a707460e9444888a1197e1f1406982d300ae220a008c727073a0af44308011101200f4448839f1142131c02688a5041a1f1413383cd0ee220ec12f803f8012044201ec727073a004440482bd10c2125c1b280e105a61b2c44187c508b60d1c24580a9054220ec4508a73007d00461ce8bb30932095c09288a109660e7c25f810f1121001e22e81631635000e3218d73011e026c05c80b716a2004401e80f1163a2b0c5368b53081e27a40018123000e0102001c149121a06bc0018c08807b35cc56180b70c8627a45158b1d120213d45f3850914d900465a58d7301722d4419d8ac3016e2ca404d80b516a6103c178871514da033c0a48011007902d66b980b916a22b0c05b8b290136190c4f480f114da28ac0a480b516aa2c740968c9d05460a9411c88f3168902d60a4840d016904ce24d844e825b190c07889e919e6107c51541278d1e1984133866c820f1f241ff8106824b1264575411b8f7219f40358736822f2f3c3d9411580ea0162088c07503bd042e5d987c8821300240708cbf1a220b4c06f82530ae1006e07082c900120c9400d849b03bd041e11987c8820312f453c8565044608dc38481830e9503ce175845315760a440a840eb8af6076a074c36518dd02862ce80a081cb)))) (q (q (ReplayFast.packedGroup 6 0x6e3e480030022003c3e587c114360d8c4c44015800a000c09285f109ba0054169800b016a06040d6808f0e7100560028003024a17c426e85eb0aba00ec0c081ad0cde1ce44b5876c80070054001801b0a0e0c9200dc00301e6014c00f85eb0afe127411c843b0036011413180a905b2099404c822f040e05bc0d0838d06c2004453d8b2116320f3c0f68250806b007c2f5855d0016060409a8147121d006e00a843700150056001801503e605c200ac0030132000c1318003185200440798053007a050c2c14003802a005c032804505b2000c00a8053002e02a425485eb0b56006c19180da803700540018053002e02a425485eb0aba01740c08075020e0c8c07e4003802a01740578063086e132c00e8017000a014c022800300360b641918cc7065a0044135814301561b0a00dc2b7042231d2001c005002e000c5618bc701fe2fb41ce803513d2006c33c80410256245c5154063800a005402980af0942096c031806500062f1c4bd841305ee2d42032c43700b9018e250825b00ba10dc1db8b5280bb10540324015806e08740bc838a801f0b2400b4005800a017402983a5001e005436f80a70e1a336404d806480bb017437e803703020014166872107420c7a02ec00f0dbe005400f8cd90be20174386400f802a03c40078015000a01f40c082930942014c377810f04c6020a019c3e30226020200ac6ef00c600cc00b801f0bd6157400a870a80671bbc0198083800a198c504872080c7018c3778033059a024c041409b83020dba049c4a90bd615745ff8181006d020e37780050caa28243814063800a0e9402982cd03320012019c0050066066403185db00ee024c36f40638016060400280330dde018c1d08703032a1c5a031c00b03021bbc25485eb0aba2ffc3854033859a0b4c00581810dde005c00f85eb0aba2ffc0968700802b02cc5ff4005800a098c00a86ef000a007c2f5855d006616ac2a989130e05005600a86630dde035c390403381060b4c0588083000a007c2f684870016026c37286e9197a11bc01980630e71026e0058181000a007c2f5855d0bda121c119823708ee034c65e87190672351c06e801105663412041c0150cc6020c00580330135020e00280750106026e04d86ee810700ec05b808309b1026e002801f0bd615740c0809b046e035c36d40b199b2001200ac01500ee001400f85ed090e02c4008829b0e3502c63948507000900563948005003e17ac2ae801500160acc0c080b9016230a410f82330ddd02e61598b57007902c6002801f027e17aa040c2770282317200ac2cb00a60b4c191801102861c82002c015000a007439440058102005439486ef01620f94002800a816302c40324081802a1ca4061800b01621bba002c71b142e1b7c37e866300d6020416380050e4102c60c08d2b0df9005605880b904fa01dc149872907d2259c377871b002a1c2a05cc663016202e405dc14501e2176a05cc4870dde1bf40638081197a1c8438d80d704520f2c38540b18942096c37e8217090e031c36f808901610276106872080c322640c9872080bf20cc4c387be80b3016421a8a5480b3073449085270a522e9c2c38237013a0aaa023c663010a0d8c013c5e10021006e00d802700c900d600b8053008a050c008832305b1006e0328181095217ac00d80d301ed00b66bc8010803706f44e0401780ca005c01a80610c86314400d818d02e603b401384a104b603bc07a827900be0e0a013c4370005006e00d82d30649006e00b8065006a018405c864300a605ec2508367051e12341768923005a011c09b82a301ea009a00bc2d300a6019416b80c106ae02ec00d8437030202bc02c8017091a0bb425282970bd617c41be855d09ba0ab412681070ae60d2c4c6846b162a0b7c53b4017802e365202cc05312f62d4417b83b116a5006e21b82730322016462e832501aa0f541e38d13055a006c62c40bb876203041ab8065086e0b5c2508053052e0bb41b2825b01750306032843705ae12841df8929064a0b8c1b38b9504b60bb40608b5280cb078402981490022050c005806500ee04cc08b41438746137c211406580160194099c4b7020b0c8c008406583c2002c03280750266002c0f08323002201d425485eb0b56024c302876c80cb07842438105028612a42f585ed0b560524008860500ca124455e876c82930c8c005414383c20414099c0530746045e2c185ca820b014c0f0800b0646004409983a30152030c6c581170832200c08288348267014c0f0800b08720c8c25485eb0b56004430284a113fe03f444b80a301860cb412d82991b160bca07ec4a90bd616ac00886050be213742cb855d0696302c23582fd03662122073c3e10021036e008860501b6302c3b681830f81036e302831a8183014c1ce802d0a49029e1d2845d04162c5a016c053073a00b405481e118860d9400180ef19822e7c1c9405f897e017a016c02d0942011e12d8002805b0e742b684cb07e609ac073402781de128c51e8ad514f627dc2f5802d0256027c0a480c10b560d0c0b285310a5e142c27980db014e0fea00dc011004e0c8c0238045189a05d425f843900462e9407e801b07b60bb4125401b8712006c2ab40fd808e01146268175045e02bc09940f186460162023c4390646208c023824109362e52013c027015e0e2a05dc485172a) (q (ReplayFast.packedGroup 6 0xbe22e845b0eea01dc44340218f921b4400e802301ae076422e845b0eea221c03a80208057116c056400388b6000a011c02f0e421f0440180010016003442d848b0056008c44b8027096e2d92015c00b10b6116c2c18881001201d40158835112e145c082402f8002003412b83bd050e0b3c1454027804e0002015c02f0001008e07682a08027099c34840118c920002005c25900010016000806d16fa0d5a001c0951249000600e80030022002c00280310001002e08a800a8023097400280230001001600282930106004c5b48077007a034402040018022076400040058016001403180c5007d004e01d80130006004407e81d8803f122c25e856517fe283400f401380e60014009803f00060314031401f829618042a8820f03a2074c06c81ef013e01bc146857709e1004600880ff08b601dc020401188ba0044047805d00060194005800f006d00460018011003d0086007883e803f116c02040118076007c08a803f001f025c082400b802600140058003003a0264031802300d1002e0028003001e007422e801f004200f4011800b14962b4c25b80b5016e030c082801100d604c2010c01f0016011401d820b1285003e01080030916003c22e84d3174e00ac698800a801f003c010802b000601a400240218006008404d800500c6099c0054021896e008405a84bb0056000c24d8485000a08b400e803b00c6060c075821d122100ae00e802381fa00ea010c0b7005500760118439006600741d880e10046013c1668cbf05a6024c1ab8263004206fc07d8a7704b605b415189f302722b42010c033003a0b5c02480b909860384011804f059a32fc169809306ae098c1b28d4513e6208c161818d0156270c010809b01aa02a40948a9a806700740278023059a32fc169809306ae28e2011c01d009210dc01182d3009e0102011c0350046013c166801d017212dc65f82d30126116c02b87c9091600cc66581ff039d015e02782cd003a02e425b83ed197e0b4c049835700ae000c0e7848b0119015e25b80b30c0d00d602783ed003d008e26183ed05a60b5c2b88d44803b007406f825306ca0b3400e84370586008c62180911386118a011c01d086e0d9402782cd01c20b4c1618a170762060406989c300fa03dc48389f701de2e4c4f8401d85a6008c02780e101a60b3401a83570126038c00e40358046087c02780d307560424655808f018612dc53c800280470b34677802303aa118a011c04f00460384084808f0702000c22a80df009e0eac0698263085210c406184c1096e33c413780348047013c04080e107620e0406f80e3099a0d941668cef18de098c1768023098a0e6405e824302423594063805704e102060278365019224a402782cd01c603840698357012600760c880830116351404780b3014e180c058808101420072064c9c30b99022e0048570804300841168ba302b233c203ec0f31185013e24b804f08a20324045404f859a125c1d780e88067013c03e40318062035c01940ad812a11b2009c063020e040c005829301fe02b425b80130005040e113827704de040c056810f0076122425b810708ba260a087c2d3048602b2083c293000902b608c80c104ee053401c80ad0045040606d8a2e81d703ac23a837481ef023c07b406b80d6010207fc45d000900d601a8a7881fb000c06b801e8057030c01540f7841e02aa07ac11904ee04f2079c041003e01ae0358004809f353c027405385f6014a078c2f100a503be17a805281db0d2c02940dd85ee014a06dc39f00a503561e3811e80230f6c00840c788060042061c3fd002103061f1801081730f7c00840b787ba004205ac36b0021015e0fc80568167122c05588be808f1c8437e80470ddd00d611182210069017e1a2805280b3058c02c40018002017a058c001027502ae000811a8153000409340a78002040204dc0011159026600081ba812700042a6408f800216fa041c00102a5020600087b880fb00044424065800219b2031c0010e550176000876a809f00043b94045800221a2020c001111500fe0008842807b0004455403b8002226a01bc0010e9500d600087da80670004419403180021a7200fc0010dad00760008736801f000436e400b8002204a002c0010ef1000e3e680018002001403b800b0302003c001801f0bd6157400e80cd00662ffc0184033800a000c00f85eb0aba003c00080770016060400e8035019900760008005003700740394003800a006c000801d00062a8403b84a500661f2401ac04f0f7500ce00d800315421294000800500ee002c0c085eb0aba00740078bff107e00c6027882a803700140398000802f08343f34005800604942f5855d0076003c0c0801715420014223874d17fe1ce200bc01705aa000c02d819b08c607f42ff4017806a003e00782cb064a003c01b8001052600ca00ac1a70352348a007c00104ee000c250845908c601140fe8218800300040078263002d003e0008003001e128422c8c7480030054166800f000600fc000801b0aca17d4092401b8016060408e400f8596000c250845900a60054001843905a6060401f8323024a00442f581430aba2122000c015000600ec018800300020f5c0078797097218c43dd400f802a000c01f40018646003c00a8003000a32bc00d80c3007601d409281810bea00042c486111801) (ReplayFast.packedGroup 6 0x64003848b000a00d400788110042083406d80ed12861b5400f801311120d5c4768002803f002c0228005004203b400780db006a001c106803d01020124596802516b5007600e80e4802f007c65c4015803e1312009c01f16f9003e00e8898800b009c00f8005001e2dfc00e8007001a004c002800f00ee005402c805708b60fa4060810100710056005803d00ee003413e843b0472064c043801b00960d5c5898437014a25740778b931615003e00e8007002a064c249801300ae006402e8099193e15842b185c70b62003a00ac013004e00da009c013004e00543488015003200140038013004e10ec06781110115005600f8019000a001c013843b04fa01dc04380150036131406084b7001a064c005803d0916000c00e83570042005c44080db1625005600c8005000e122c00f8077001a009c3fc8003096e00c2009c019000e003410680130b02176460084650056007c002802708760444049807100d9004e00e812304da008a007c37708790016003800f002a001401380130031005600e8019000a003c0c1802301ae08dc2b084dd0b2a0064007802704ce00da007c0050cde009c0448743003a00140378019001601ac0c98c9f0ac2150c0db805500fe003a002c027003e0104003843b0032122c044800d000a1d0c01d8193079a1d345be80150ece234c0014005803e001c00c800d011201040c1826708ba102c3ee8b7d00521fe4002809511c1007e03c800a8033001c00c800b008a1f2a00cc43b00b6002c01e8047041a006428e8afd0326009c3c44019803a011c00f800b00d600fc022801900821f0439c87cb005a122422e87c9014600bc3c48797032632bc00088d3198e01fc33f89cb0b26284200fc00b008e011400f87cb004e1e241e681110f2d00b600e87c1007e036a00fc20d008d002e005801f005a1ce400e87c1091216f4023402f803a1f04244804717061e22016c4390302001c023820d004e1e2462680670f2e02a402484e1079a16043e580730aba029c33f80cd02c62b2200fc00b09721e5c0138789000e00cc0578051022a1f2c161804d08c21304047400b8016007c0168041171a029c027402d800e0834473400b803a007c23a84b9097612dc005805700be02140ec805d01a600b200fc02f001a0194021800b0066013c6268027034e007c03b8052803f007400f801706ae2d9c58a80db00c1014e00e8043087200cc027807f01f2310c5c98234809f00740058033000e009c03180a10106060416d82530196283c2b085430b2e003400f80f900aa06e402980db009d010e0178041011200cc59e800d003a002c003801f003a036c05f876c8017002c00e802709721f7425d84b7100610e4021879b022a1a440c6827702320532005c01d004e200c005845d08b61d0c3fc8075020a01dc3ee80970d21002e0138007005e203c005848b004e001c01b82b1124a1fe416580ec809f007404e8056809703b404a804e801f012c007407980f2003a035c06b001d00f601e800e80df008c334402780f6003a00cc20b041a1b62008c4b7004d003e019808d001e004401080250155003e04d809f007e016c2318091000e0064058807d001e01bc1af4019800e190c05a83c9003a004400c801f01660224076821b08ba237466540b597d2003c00880168167010404488de80b7016c65740b1983e310c1e4407d81ba03c45c9897280df01bc03e40ab81da003a054c611008d01b603687f8802f03b4010400b8016005a036c00b075900060368000814f09fc00040a382160002026c04d00010226005808880cf002c033404b8016012a050c5e50001027e5ce800081370a1c000409980160432049c00b0b09023e0058268811b0574000408b801604ba041c433000102060058da280e7002c039407d9a16000203dc257000101e6256800080df131c000406b89560002032c4970001018e24a800080bf002c40f405d80161aa202cc00b0fc1015e005885a809f002c428404980160a62023c00b0f4d011622880008083002c10b403f88ae000201ec4af000100ee00587548073002c3f1403780161f9a01ac00b10cd003600680008063030403c402f99220002007c001001e115c00084b5001f00041de8001050e2e4c5a38b4d01de25d40058b51191e2c9421b80a30111001e017800b0002001c377803500621ca4386800d006e1c6c03a800f0e15001e000800b092e1bbc01a80d702460dc4245870d00621ca436f8089042e001c03f88c4806b00d4331803900621ca4377803b00ee034438d403b8dbe002c000870d0dde122c0188729001a03b428940398002125c25b85db04ee04640a68039044900d601d80350cc500ee00084bf199a002c37780d7098600c4394870d01b600dc38d80e7096e348402c85b30dbe159403d403781b6017c1978baf034900d6018872907de030438d803508b6040201ac001097e3332019c3bd000100c6000800d005e002c018871b0912025422d870d065216742ef8b6f0dbe02ec30140318002002c5d986fd0dde131c386801d008e2d3c19b806d0e160a644b38b810dbe022410b89bf13b22eea017c01d0e41008600e801f80160084017889710ca1f2424581d901a6007c443803100061ca2018c4b70972030407a883e803f04cc005886500ee1dd41058327005e048c24584bd129e16241448a37003d))) (q (ReplayFast.packedGroup 2 0x1c000820d001601140028a611112158426e80ac8003001c10680270006002c022800507ce00240208b930022000404080490025004600480030016011400c8007000a1ddc00e801100d1004e001800b007a2cb459580ef002e25a2004c00307ce002400a400f80160114002800e8007009c0058045007a) (q (ReplayFast.packedGroup 1 0x4001845b1111000e002800b008a000c003801b001e00643cd86d4800f0024000800b008a001417280070eed0026013800b008a001440840078032) (ReplayFast.packedGroup 0 0x340058045000a00d40058045000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21988 : (runProg 6 (evenMask 217) (s21988,get4 s21988 0) p21988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u119 := (R (R (R u117 (R (R Z2767 u85 85) u113 113) 117) u118 118) u125 125)
  have u101 := (R (R (R u117 (R (R Z2770 u85 85) u113 113) 117) u118 118) u125 125)
  have u55 := (R u119 Z2825 119)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u37 := (R u101 Z1871 101)
  have u103 := (R u119 (R u101 (R u71 Z2019 71) 101) 119)
  have good : Claims4 f s21988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5471,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1187,Z7063,Z1187,Z1187⟩,(R u107 Z2434 107),Z3876⟩,⟨⟨(R Z298 u69 69),(R (R Z5716 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1553,(R Z7300 u80 80),Z1553,Z1553⟩,(R u121 Z2957 121),Z4953⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6724,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u98 Z1846 98),(R Z7590 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3385,(R Z5104 u84 84)⟩,⟨⟨Z864,(R Z6854 u52 52),Z864,Z864⟩,(R u98 Z2180 98),Z3615,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z7124,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2488,Z4095⟩,⟨⟨(R u7 Z337 7),(R (R Z5822 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1605 u127 127),(R Z7404 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z3071,Z4979⟩,⟨⟨(R Z651 u69 69),(R Z6748 u75 75),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1869,(R (R Z7683 u52 52) u85 85),Z1869,Z1869⟩,Z3446,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z958,Z6892,Z958,Z958⟩,Z2254,Z3690,(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5580 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1363 u28 28),(R (R Z7173 u75 75) u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u119 Z2645 119),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u1 Z389 1),Z6083,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1657 u80 80),(R (R Z7449 u28 28) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u126 Z3203 126),Z5019⟩,⟨⟨Z703,(R (R Z6783 u28 28) u80 80),Z703,Z703⟩,⟨Z2030,(R Z7736 u28 28),Z2030,Z2030⟩,Z3505,Z5215⟩,⟨⟨Z1077,(R Z6939 u80 80),Z1077,Z1077⟩,(R u76 Z2283 76),Z3737,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5631 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1469 u30 30),(R Z7241 u75 75),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u119 (R u117 Z2864 117) 119),(R Z4919 u84 84)⟩,⟨⟨(R u76 Z479 76),Z6515,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1787 u43 43),Z7515,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3339,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z773,(R Z6818 u85 85),Z773,Z773⟩,⟨Z2083,(R Z7825 u52 52),Z2083,Z2083⟩,Z3568,Z5261⟩,⟨⟨(R (R Z1127 u85 85) u118 118),(R Z6990 u52 52),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,(R u126 Z2382 126),Z3832,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5487 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u56 Z1195 56),(R Z7077 u80 80),(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2459,Z3881⟩,⟨⟨(R u7 Z316 7),(R (R Z5746 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1574,Z7328,Z1574,Z1574⟩,(R u62 (R u57 Z2971 57) 62),Z4958⟩,⟨⟨Z621,(R Z6731 u75 75),Z621,Z621⟩,⟨Z1850,(R (R Z7595 u28 28) u52 52),Z1850,Z1850⟩,Z3413,(R Z5113 u84 84)⟩,⟨⟨(R u114 Z897 114),(R Z6867 u52 52),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u107 Z2220 107),Z3619,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1276 121),(R Z7132 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2502 u80 80),(R Z4162 u84 84)⟩,⟨⟨(R u7 Z341 7),(R (R Z5846 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7416 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z657,(R (R Z6754 u28 28) u75 75),Z657,Z657⟩,⟨(R (R (R Z1945 u34 34) u37 37) u46 46),(R (R Z7695 u28 28) u52 52),(R (R (R Z1945 u34 34) u37 37) u46 46),(R (R (R Z1945 u34 34) u37 37) u46 46)⟩,Z3456,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z968 u84 84),Z6898,(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2267 u12 12) u43 43),Z3707,(R Z5352 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1372,(R (R Z7193 u75 75) u80 80),Z1372,Z1372⟩,(R u119 Z2656 119),Z4666⟩,⟨⟨(R u65 Z421 65),(R Z6315 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 Z1749 98),(R (R Z7459 u52 52) u80 80),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u126 Z3303 126),Z5034⟩,⟨⟨(R u7 Z710 7),(R Z6790 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u56 Z2044 56),(R Z7751 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3519,Z5227⟩,⟨⟨Z1088,Z6955,Z1088,Z1088⟩,(R (R Z2316 u37 37) u46 46),Z3757,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5652 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z7252 u28 28) u75 75),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),Z4927⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6551 u28 28),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1791 u43 43),(R Z7524 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3353,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z782,Z6830,Z782,Z782⟩,⟨(R u121 Z2119 121),(R Z7849 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3574,Z5270⟩,⟨⟨(R u7 Z1135 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2390 126),Z3858,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5502 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1210,Z7096,Z1210,Z1210⟩,(R (R Z2475 u46 46) u64 64),Z3947⟩,⟨⟨(R u71 Z321 71),(R (R Z5767 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1581,(R Z7357 u28 28),Z1581,Z1581⟩,(R u57 Z3022 57),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z632,Z6737,Z632,Z632⟩,⟨(R u98 Z1856 98),(R Z7616 u52 52),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3424,(R Z5131 u84 84)⟩,⟨⟨Z922,(R Z6884 u75 75),Z922,Z922⟩,(R u107 Z2232 107),Z3647,(R Z5330 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1282 u90 90),Z7154,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2506 u80 80),Z4226⟩,⟨⟨(R u71 Z361 71),(R Z5963 u75 75),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1637,(R (R Z7427 u80 80) u85 85),Z1637,Z1637⟩,(R Z3118 u122 122),Z4997⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z6762 u52 52) u75 75),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u101 Z1954 101),Z7714,(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3471,(R Z5198 u90 90)⟩,⟨⟨Z976,(R Z6906 u75 75),Z976,Z976⟩,(R u107 (R u76 Z2272 76) 107),Z3713,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5601,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1392 u75 75),(R (R Z7203 u75 75) u85 85),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u114 Z2694 114),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R Z436 u75 75),Z6383,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u114 (R u98 Z1754 98) 114),(R (R Z7481 u52 52) u80 80),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,Z3318,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6796 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2067,(R (R Z7761 u28 28) u52 52),Z2067,Z2067⟩,Z3531,Z5237⟩,⟨⟨(R Z1098 u30 30),Z6966,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 Z2323 101),Z3763,Z5419⟩⟩,⟨⟨⟨Z270,Z5680,Z270,Z270⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z7273 u75 75),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u57 Z2940 57),(R Z4937 u90 90)⟩,⟨⟨(R u76 Z587 76),Z6713,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1823,Z7557,Z1823,Z1823⟩,Z3372,(R Z5088 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6839 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2136,Z3591,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z7020 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2396,Z3862,(R (R Z5453 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7105 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2481,Z4074⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z5782 u63 63) u127 127),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R Z1601 u127 127),Z7378,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z3048 121),Z4971⟩,⟨⟨(R Z646 u69 69),Z6743,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u98 Z1860 98),(R Z7628 u52 52),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3430,(R Z5141 u84 84)⟩,⟨⟨Z938,Z6888,Z938,Z938⟩,(R u107 (R Z2240 u75 75) 107),Z3672,(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R Z7165 u52 52),Z1341,Z1341⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z4382⟩,⟨⟨(R u71 Z367 71),Z6031,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1650,(R Z7440 u80 80),Z1650,Z1650⟩,(R u62 (R u57 Z3131 57) 62),Z5010⟩,⟨⟨Z686,Z6775,Z686,Z686⟩,⟨(R u98 Z1968 98),(R Z7725 u52 52),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3495,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6922 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u107 Z2276 107),Z3729,(R Z5371 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5615,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z7217 u28 28) u75 75),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2717 u84 84) u120 120),(R Z4911 u84 84)⟩,⟨⟨Z460,Z6431,Z460,Z460⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7494,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z3328,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z6808 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2078 u103 103),(R Z7780 u52 52),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3550,Z5248⟩,⟨⟨Z1116,Z6983,Z1116,Z1116⟩,(R u101 Z2336 101),Z3827,Z5424⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5701 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1541 126),(R Z7287 u75 75),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2945 57),(R Z4942 u90 90)⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),Z6718,(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨(R (R Z1839 u34 34) u52 52),Z7581,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,Z3378,(R Z5095 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6845 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2162 u34 34) u46 46),Z3609,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z7046 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2425 u63 63),Z3868,(R (R Z5463 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5472 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 Z1189 56),Z7064,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u107 Z2440 107),Z3877⟩,⟨⟨(R u7 Z306 7),(R (R Z5731 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1554,(R Z7303 u80 80),Z1554,Z1554⟩,(R u121 Z2963 121),Z4954⟩,⟨⟨Z599,Z6726,Z599,Z599⟩,⟨(R u98 Z1847 98),(R Z7592 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3386,(R Z5105 u84 84)⟩,⟨⟨Z875,Z6864,Z875,Z875⟩,(R Z2185 u122 122),Z3616,(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5525,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u57 Z1242 57),(R Z7126 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2491,Z4114⟩,⟨⟨(R u7 Z338 7),Z5830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1606,(R Z7406 u80 80),Z1606,Z1606⟩,(R (R Z3092 u52 52) u64 64),Z4983⟩,⟨⟨Z652,(R (R Z6749 u75 75) u80 80),Z652,Z652⟩,⟨(R u117 (R u101 Z1905 101) 117),(R Z7688 u28 28),(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,Z3447,(R Z5165 u84 84)⟩,⟨⟨(R Z964 u84 84),Z6894,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2256,Z3691,(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5586 u63 63) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1364 u28 28),(R Z7179 u75 75),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u119 Z2646 119),Z4582⟩,⟨⟨(R u1 Z392 1),(R Z6095 u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1658 u80 80),(R (R (R Z7451 u28 28) u52 52) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u126 Z3209 126),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z704 u80 80),(R Z6786 u80 80),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z2035,(R Z7737 u28 28),Z2035,Z2035⟩,Z3512,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1079,(R Z6941 u80 80),Z1079,Z1079⟩,(R u76 Z2286 76),Z3739,(R Z5390 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5636,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1470 u30 30),(R Z7243 u75 75),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R (R u119 (R Z2876 u103 103) 119) u120 120) u127 127),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z481 76),Z6517,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1788,Z7517,Z1788,Z1788⟩,Z3341,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨Z774,(R (R Z6819 u28 28) u85 85),Z774,Z774⟩,⟨(R u57 Z2089 57),(R Z7828 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3569,Z5263⟩,⟨⟨(R Z1128 u118 118),(R Z6992 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2384 126),Z3833,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5489,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u56 Z1197 56),(R Z7078 u80 80),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2461,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z317 7),(R (R Z5752 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1578 u63 63),(R Z7339 u85 85),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u62 (R u57 Z2972 57) 62),Z4959⟩,⟨⟨Z625,Z6732,Z625,Z625⟩,⟨Z1852,Z7613,Z1852,Z1852⟩,Z3415,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u114 Z909 114),Z6874,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u107 Z2221 107),Z3620,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5541 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),(R (R Z7135 u28 28) u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2503 u80 80),(R Z4182 u84 84)⟩,⟨⟨(R u7 Z342 7),(R (R Z5852 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7418 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3106,Z4991⟩,⟨⟨Z663,(R Z6757 u75 75),Z663,Z663⟩,⟨(R (R Z1950 u34 34) u46 46),Z7698,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,Z3458,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨Z969,(R Z6899 u52 52),Z969,Z969⟩,(R u107 Z2269 107),Z3708,(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5596,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1388 u75 75),(R (R Z7195 u75 75) u80 80),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u119 Z2657 119),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z6331 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z7469 u80 80),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,(R u126 Z3306 126),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z6791 u52 52) u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u56 Z2047 56),(R (R Z7752 u28 28) u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3521,Z5233⟩,⟨⟨Z1089,Z6960,Z1089,Z1089⟩,(R Z2318 u46 46),Z3759,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z267,Z5661,Z267,Z267⟩,⟨(R Z1496 u125 125),(R (R Z7253 u28 28) u75 75),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),Z4929⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z6555 u28 28),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u107 Z1799 107),(R Z7526 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z3355,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R Z783 u12 12),Z6832,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u121 (R u107 Z2121 107) 121),Z3575,Z5275⟩,⟨⟨(R u7 Z1137 7),Z7005,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2391 126),Z3859,Z5444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5508 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1222,(R Z7097 u28 28),Z1222,Z1222⟩,(R (R Z2477 u46 46) u64 64),(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u71 Z327 71),Z5769,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1582,(R Z7358 u28 28),Z1582,Z1582⟩,(R u57 Z3033 57),Z4966⟩,⟨⟨Z635,(R Z6738 u28 28),Z635,Z635⟩,⟨(R u98 Z1857 98),Z7623,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3425,(R Z5136 u84 84)⟩,⟨⟨Z926,Z6885,Z926,Z926⟩,(R u107 (R Z2237 u75 75) 107),Z3649,(R Z5332 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5549,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7155,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2521 57),(R Z4271 u90 90)⟩,⟨⟨(R u71 Z363 71),(R Z5991 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1639,(R (R Z7430 u80 80) u85 85),Z1639,Z1639⟩,(R Z3120 u122 122),Z5000⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6764 u80 80),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u101 (R u98 Z1955 98) 101),Z7715,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,Z3472,(R Z5200 u90 90)⟩,⟨⟨Z982,(R Z6910 u75 75),Z982,Z982⟩,(R u107 Z2273 107),Z3715,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5606,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1393 u75 75),(R Z7204 u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u114 Z2695 114),(R Z4906 u84 84)⟩,⟨⟨Z440,Z6407,Z440,Z440⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z7483 u80 80),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,Z3321,Z5049⟩,⟨⟨(R u7 Z722 7),Z6799,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2071,(R (R Z7764 u28 28) u52 52),Z2071,Z2071⟩,Z3545,Z5245⟩,⟨⟨(R Z1102 u30 30),Z6967,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u101 Z2326 101),Z3764,Z5420⟩⟩,⟨⟨⟨Z287,(R (R Z5686 u63 63) u127 127),Z287,Z287⟩,⟨(R u126 Z1530 126),(R (R Z7276 u52 52) u75 75),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2941 57),(R Z4938 u90 90)⟩,⟨⟨(R u76 Z588 76),(R Z6714 u75 75),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1825,Z7561,Z1825,Z1825⟩,Z3373,(R Z5090 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6841 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2157 u34 34) u46 46),Z3593,Z5296⟩,⟨⟨(R u71 Z1161 71),(R Z7029 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,Z3863,Z5454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5516,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7111 u85 85),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2482,Z4082⟩,⟨⟨Z334,(R (R Z5788 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1602 u127 127),(R Z7390 u52 52),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 (R u107 Z3058 107) 121),Z4972⟩,⟨⟨(R Z647 u69 69),Z6744,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1861,(R Z7636 u85 85),Z1861,Z1861⟩,Z3441,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z940,(R Z6889 u85 85),Z940,Z940⟩,(R u107 (R Z2241 u75 75) 107),Z3675,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5565 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1353,Z7167,Z1353,Z1353⟩,Z2613,Z4421⟩,⟨⟨(R u71 Z370 71),Z6059,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1653 u80 80),(R (R Z7442 u52 52) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u62 Z3181 62),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z695,(R Z6779 u80 80),Z695,Z695⟩,⟨(R u7 Z1984 7),Z7727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3498,Z5210⟩,⟨⟨Z1044,Z6925,Z1044,Z1044⟩,(R u107 (R u76 Z2277 76) 107),Z3732,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5616 u63 63) u127 127),Z164,Z164⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7220 u75 75),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4913 u84 84)⟩,⟨⟨(R Z462 u12 12),(R Z6443 u52 52),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1765,Z7496,Z1765,Z1765⟩,Z3333,(R Z5063 u84 84)⟩,⟨⟨(R u71 Z746 71),Z6811,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7787,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3563,Z5251⟩,⟨⟨(R (R Z1124 u85 85) u118 118),Z6985,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,(R Z2344 u125 125),Z3829,Z5429⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5707 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u126 Z1542 126),(R (R Z7288 u52 52) u75 75),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2947 57),(R Z4947 u90 90)⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R Z6719 u85 85),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨(R (R Z1842 u34 34) u52 52),Z7583,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,Z3380,(R Z5097 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z6846 u28 28) u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u98 Z2171 98),Z3611,(R Z5313 u90 90)⟩,⟨⟨(R u119 (R u71 Z1174 71) 119),(R Z7048 u75 75),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R (R Z2426 u43 43) u63 63),Z3873,Z5465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5481,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u56 Z1191 56),(R (R Z7072 u28 28) u80 80),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R (R Z2451 u103 103) u127 127),Z3878⟩,⟨⟨(R u7 Z314 7),Z5736,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1558,Z7316,Z1558,Z1558⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4955⟩,⟨⟨Z609,Z6727,Z609,Z609⟩,⟨(R u98 Z1848 98),(R Z7593 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3388,(R Z5107 u84 84)⟩,⟨⟨Z885,Z6865,Z885,Z885⟩,(R u107 Z2216 107),Z3617,(R Z5320 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5531 u63 63) u127 127),Z35,Z35⟩,⟨(R u57 Z1248 57),(R Z7128 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2497,(R Z4142 u84 84)⟩,⟨⟨(R u7 Z339 7),(R (R Z5831 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1614,(R Z7412 u80 80),Z1614,Z1614⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4984⟩,⟨⟨Z653,(R Z6750 u75 75),Z653,Z653⟩,⟨(R (R u101 (R (R Z1919 u69 69) u97 97) 101) u103 103),(R Z7692 u28 28),(R (R u101 (R (R Z1919 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1919 u69 69) u97 97) 101) u103 103)⟩,Z3452,(R Z5170 u84 84)⟩,⟨⟨(R Z966 u84 84),Z6896,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2259,Z3692,(R Z5350 u90 90)⟩⟩,⟨⟨⟨Z88,Z5587,Z88,Z88⟩,⟨Z1368,(R Z7183 u75 75),Z1368,Z1368⟩,Z2647,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),Z6127,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1674 1),(R Z7454 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z5029⟩,⟨⟨Z705,(R Z6788 u80 80),Z705,Z705⟩,⟨Z2041,(R (R Z7739 u28 28) u52 52),Z2041,Z2041⟩,Z3515,Z5224⟩,⟨⟨Z1082,(R Z6942 u80 80),Z1082,Z1082⟩,(R u76 Z2287 76),Z3750,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5637 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1476,(R Z7244 u75 75),Z1476,Z1476⟩,(R u56 Z2894 56),Z4925⟩,⟨⟨(R Z491 u90 90),Z6519,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1789 u43 43),Z7518,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z3351,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z6822 u85 85),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7843,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3570,Z5266⟩,⟨⟨Z1129,(R Z6994 u28 28),Z1129,Z1129⟩,(R u126 Z2386 126),Z3835,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5492,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 Z1200 56),Z7088,(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2463,Z3923⟩,⟨⟨(R u71 Z319 71),Z5761,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1579 u63 63),Z7349,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z3018,Z4961⟩,⟨⟨Z629,(R Z6733 u80 80),Z629,Z629⟩,⟨Z1854,Z7614,Z1854,Z1854⟩,Z3418,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6876 u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u107 Z2223 107),Z3642,(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5543,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),Z7138,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2504 u80 80),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z5868 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1633,(R Z7419 u80 80),Z1633,Z1633⟩,Z3115,Z4992⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6759 u75 75),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u101 (R u98 Z1951 98) 101),Z7701,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,Z3469,(R Z5196 u90 90)⟩,⟨⟨Z971,(R Z6903 u75 75),Z971,Z971⟩,(R u107 Z2270 107),Z3710,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5597 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1390 u75 75),(R (R Z7197 u75 75) u80 80),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u119 Z2658 119),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),Z6359,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z7472 u52 52) u80 80),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,(R (R Z3315 u120 120) u127 127),Z5037⟩,⟨⟨(R u7 Z714 7),(R Z6794 u85 85),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u56 Z2049 56),(R Z7759 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3522,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z1092,(R Z6961 u28 28),Z1092,Z1092⟩,(R (R Z2319 u37 37) u46 46),Z3760,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5662 u63 63) u127 127),Z268,Z268⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R (R Z7255 u28 28) u52 52) u75 75),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),Z4935⟩,⟨⟨(R Z519 u43 43),Z6675,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7527 u28 28),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z3357,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z784 u12 12),Z6834,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u121 (R u107 Z2125 107) 121),Z3579,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z7017,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2393 126),Z3860,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5509,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1229 u84 84),Z7100,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2478 u46 46) u64 64),(R Z4051 u84 84)⟩,⟨⟨(R u71 Z328 71),Z5772,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1585,(R (R Z7360 u28 28) u52 52),Z1585,Z1585⟩,(R u121 Z3046 121),Z4967⟩,⟨⟨Z641,Z6739,Z641,Z641⟩,⟨(R u98 Z1858 98),(R Z7625 u52 52),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z3427,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨Z932,(R Z6886 u80 80),Z932,Z932⟩,(R u107 (R Z2238 u75 75) 107),Z3651,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5550 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7156 u52 52),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2522 57),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z364 71),Z6011,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1641,(R Z7437 u80 80),Z1641,Z1641⟩,(R Z3121 u122 122),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z683,(R Z6769 u28 28),Z683,Z683⟩,⟨(R u101 (R u98 Z1957 98) 101),(R Z7716 u52 52),(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,Z3475,(R Z5201 u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6912 u75 75),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u107 Z2274 107),Z3725,(R Z5363 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5607 u63 63) u127 127),Z141,Z141⟩,⟨(R u76 Z1426 76),(R Z7208 u75 75),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2700,(R Z4907 u84 84)⟩,⟨⟨Z450,(R Z6409 u28 28),Z450,Z450⟩,⟨(R u114 (R u98 Z1757 98) 114),(R (R Z7484 u52 52) u80 80),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,Z3322,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6801,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2074,(R (R Z7766 u28 28) u52 52),Z2074,Z2074⟩,Z3547,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1113,(R Z6969 u52 52),Z1113,Z1113⟩,(R u101 Z2330 101),Z3789,Z5421⟩⟩,⟨⟨⟨Z289,Z5691,Z289,Z289⟩,⟨(R u126 Z1535 126),(R Z7283 u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2943 57),(R Z4940 u90 90)⟩,⟨⟨(R u76 Z592 76),(R Z6716 u80 80),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1827,(R (R Z7568 u28 28) u85 85),Z1827,Z1827⟩,Z3375,(R Z5092 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6843 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2159 u46 46),Z3595,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z7031,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2403,Z3864,Z5456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7121,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2485,Z4093⟩,⟨⟨(R u7 Z335 7),Z5818,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1603 u127 127),(R Z7398 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z3059 121),Z4977⟩,⟨⟨(R Z649 u69 69),Z6745,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1862,(R (R (R Z7650 u28 28) u52 52) u85 85),Z1862,Z1862⟩,Z3443,(R Z5149 u84 84)⟩,⟨⟨Z943,Z6890,Z943,Z943⟩,Z2242,Z3677,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5570,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1358,(R Z7168 u52 52),Z1358,Z1358⟩,(R (R Z2635 u52 52) u55 55),Z4441⟩,⟨⟨(R Z386 u80 80),(R Z6063 u28 28),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7446 u28 28) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z5014⟩,⟨⟨(R Z701 u80 80),(R Z6780 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u7 Z1986 7),(R Z7728 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3501,Z5211⟩,⟨⟨(R Z1046 u53 53),Z6928,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u107 (R u76 Z2278 76) 107),Z3733,(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5625,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1447,(R Z7222 u75 75),Z1447,Z1447⟩,(R u62 (R u56 Z2787 56) 62),(R Z4914 u84 84)⟩,⟨⟨(R u76 Z467 76),(R Z6493 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1768,Z7497,Z1768,Z1768⟩,Z3335,(R Z5071 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6813,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7789 u52 52),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3564,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R (R Z1125 u85 85) u118 118),Z6987,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,(R u126 Z2377 126),Z3830,(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5710,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u126 Z1546 126),(R (R Z7297 u28 28) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2948 57),(R Z4950 u90 90)⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z6720,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R Z1844 u34 34) u52 52),Z7584,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z3382,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6849,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u98 Z2173 98),Z3613,(R Z5314 u90 90)⟩,⟨⟨(R u119 (R u71 Z1175 71) 119),(R Z7049 u75 75),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R u107 Z2428 107),Z3874,Z5466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5486,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1193,(R Z7075 u80 80),Z1193,Z1193⟩,Z2454,Z3879⟩,⟨⟨(R u7 Z315 7),(R (R Z5737 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1564,(R Z7322 u28 28),Z1564,Z1564⟩,(R u62 (R u57 Z2966 57) 62),Z4956⟩,⟨⟨Z620,(R Z6729 u52 52),Z620,Z620⟩,⟨Z1849,(R Z7594 u28 28),Z1849,Z1849⟩,Z3390,(R Z5108 u84 84)⟩,⟨⟨(R Z887 u50 50),Z6866,(R Z887 u50 50),(R Z887 u50 50)⟩,(R u107 Z2217 107),Z3618,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5532,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1274 121),(R Z7130 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2501,(R Z4146 u84 84)⟩,⟨⟨(R u7 Z340 7),(R (R Z5837 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7413 u28 28) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z3094 u28 28) u64 64),Z4989⟩,⟨⟨Z654,(R Z6753 u75 75),Z654,Z654⟩,⟨Z1924,(R Z7693 u28 28),Z1924,Z1924⟩,Z3454,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z967 u84 84),Z6897,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2264 u12 12) u43 43),Z3696,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5588,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1369,(R Z7184 u75 75),Z1369,Z1369⟩,Z2649,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z6311 u28 28) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1675 1),(R Z7457 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 Z3302 126),Z5031⟩,⟨⟨(R u7 Z707 7),(R Z6789 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u56 Z2042 56),(R Z7749 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3517,Z5225⟩,⟨⟨Z1083,Z6954,Z1083,Z1083⟩,Z2295,Z3756,(R Z5401 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5646 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1485,(R (R Z7250 u28 28) u75 75),Z1485,Z1485⟩,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z4926⟩,⟨⟨(R Z514 u12 12),(R Z6527 u52 52),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1790 u43 43),(R Z7522 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3352,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R Z780 u12 12),(R Z6829 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2115 121),(R Z7844 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3572,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z6997 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2388 126),Z3854,(R (R Z5442 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5493 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1203,Z7090,Z1203,Z1203⟩,Z2472,Z3931⟩,⟨⟨(R u71 Z320 71),Z5763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1580,(R Z7353 u28 28),Z1580,Z1580⟩,(R u57 Z3020 57),Z4964⟩,⟨⟨Z631,Z6735,Z631,Z631⟩,⟨(R u98 Z1855 98),Z7615,(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z3422,(R Z5128 u84 84)⟩,⟨⟨Z917,(R Z6879 u52 52),Z917,Z917⟩,(R u107 Z2226 107),Z3645,(R Z5329 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5544,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1280 121),Z7153,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2505 u80 80),Z4194⟩,⟨⟨(R u7 Z344 7),(R Z5961 u75 75),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1634,(R (R Z7421 u52 52) u80 80),Z1634,Z1634⟩,Z3117,Z4995⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6760 u75 75),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u101 Z1952 101),Z7713,(R u101 Z1952 101),(R u101 Z1952 101)⟩,Z3470,(R Z5197 u90 90)⟩,⟨⟨Z973,(R (R Z6905 u75 75) u85 85),Z973,Z973⟩,(R u107 Z2271 107),Z3712,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5598,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1391 u75 75),(R (R Z7198 u75 75) u80 80),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R Z2663 u113 113),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z6363 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 Z1753 98),(R Z7479 u80 80),(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z3317,Z5040⟩,⟨⟨(R u7 Z716 7),Z6795,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2052,(R Z7760 u28 28),Z2052,Z2052⟩,Z3524,Z5235⟩,⟨⟨Z1095,Z6964,Z1095,Z1095⟩,(R (R Z2320 u37 37) u46 46),Z3762,Z5418⟩⟩,⟨⟨⟨Z269,(R (R Z5671 u63 63) u127 127),Z269,Z269⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z7261 u75 75),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R u57 Z2938 57),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u76 Z586 76),Z6679,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1818,Z7547,Z1818,Z1818⟩,Z3359,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z811,Z6835,Z811,Z811⟩,(R u121 Z2128 121),Z3589,Z5285⟩,⟨⟨(R u7 Z1143 7),Z7018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2394 126),Z3861,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5511,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7102,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2480 u46 46) u64 64),Z4062⟩,⟨⟨(R u71 Z330 71),(R (R Z5773 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1600,Z7366,Z1600,Z1600⟩,(R u121 (R u107 Z3047 107) 121),Z4969⟩,⟨⟨Z644,Z6741,Z644,Z644⟩,⟨(R u98 Z1859 98),Z7627,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z3428,(R Z5138 u84 84)⟩,⟨⟨Z935,Z6887,Z935,Z935⟩,(R u107 (R Z2239 u75 75) 107),Z3656,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5559,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1314 u28 28) u30 30),Z7163,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u114 (R u98 Z2602 98) 114),Z4370⟩,⟨⟨(R u71 Z366 71),Z6029,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1643,(R Z7439 u80 80),Z1643,Z1643⟩,(R u62 (R u57 Z3130 57) 62),Z5004⟩,⟨⟨Z684,Z6772,Z684,Z684⟩,⟨(R u98 Z1963 98),Z7723,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3489,(R Z5206 u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z6913 u75 75),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u107 (R u76 Z2275 76) 107),Z3727,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5610,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u76 Z1430 76),(R Z7210 u75 75),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u114 Z2706 114),(R Z4909 u84 84)⟩,⟨⟨Z459,(R Z6411 u28 28),Z459,Z459⟩,⟨(R u114 (R u98 Z1758 98) 114),(R Z7491 u28 28),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,Z3326,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z6802,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7777,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3548,Z5247⟩,⟨⟨Z1114,(R Z6978 u85 85),Z1114,Z1114⟩,(R u101 Z2332 101),Z3823,Z5423⟩⟩,⟨⟨⟨Z293,(R (R Z5692 u63 63) u127 127),Z293,Z293⟩,⟨(R u126 Z1536 126),(R (R Z7285 u52 52) u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2944 57),(R Z4941 u90 90)⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),Z6717,(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨Z1836,(R Z7578 u28 28),Z1836,Z1836⟩,Z3376,(R Z5094 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z6844 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2161 u34 34) u46 46),Z3606,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u119 (R u71 Z1165 71) 119),(R Z7032 u52 52),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R Z2423 u43 43),Z3866,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5520 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,Z7123,Z1235,Z1235⟩,Z2486,Z4094⟩,⟨⟨(R u7 Z336 7),Z5821,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1604 u127 127),(R Z7400 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z6746 u52 52),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1863,(R Z7668 u85 85),Z1863,Z1863⟩,Z3445,(R Z5150 u84 84)⟩,⟨⟨Z954,(R Z6891 u28 28),Z954,Z954⟩,Z2253,Z3689,(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5571 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1360,(R Z7170 u52 52),Z1360,Z1360⟩,(R u119 Z2644 119),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z387,Z6081,Z387,Z387⟩,⟨(R Z1656 u80 80),(R (R Z7448 u28 28) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u126 Z3202 126),Z5016⟩,⟨⟨(R Z702 u80 80),(R Z6782 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1995 7),(R Z7734 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3503,Z5212⟩,⟨⟨Z1076,(R (R Z6936 u28 28) u80 80),Z1076,Z1076⟩,(R u76 Z2281 76),Z3735,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5630,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1461,(R (R Z7227 u75 75) u85 85),Z1461,Z1461⟩,(R u62 Z2792 62),(R Z4916 u84 84)⟩,⟨⟨(R u76 Z470 76),(R Z6495 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1771,(R Z7512 u28 28),Z1771,Z1771⟩,Z3337,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z762,Z6814,Z762,Z762⟩,⟨(R (R Z2081 u103 103) u120 120),Z7823,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3566,Z5258⟩,⟨⟨(R (R Z1126 u85 85) u118 118),Z6988,(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,(R u126 Z2380 126),Z3831,Z5431⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5712,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1547 u90 90),(R Z7298 u80 80),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2956 121),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R Z6721 u28 28),(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R u98 Z1845 98),(R Z7588 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3384,(R Z5102 u84 84)⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z6852,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,(R u98 Z2177 98),Z3614,(R Z5315 u90 90)⟩,⟨⟨Z1182,(R Z7058 u28 28),Z1182,Z1182⟩,Z2431,Z3875,Z5468⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21988 ok21988)
