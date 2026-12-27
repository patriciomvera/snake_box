import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s37688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035913685262712860) (lf 57349) (lf 57349)) (node (lf 10805829783) (lf 1116978477548781596) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 9150666047623862812768) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 828750302298767380) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 1117004866834595916) (lf 221195) (lf 221195)) (node (lf 12148121765) (lf 8855301945472603127860) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 134700912672800) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960551) (lf 7453250302382673575962) (lf 7449960551) (lf 7449960551))) (node (node (lf 1543675923) (lf 8264843990133075312664) (lf 1543675923) (lf 1543675923)) (node (lf 792728653582860428) (lf 8486457142587358347328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 5682272789415183171592) (lf 62127843418185) (lf 62127843418185)) (node (lf 7382745150) (lf 828755801064947750) (lf 7382745150) (lf 7382745150))) (node (node (lf 84122774184073) (lf 8855446045267516456984) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752191654) (lf 9150539935839179931724) (lf 12752191654) (lf 12752191654)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 999907975907491910) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 94565113888779) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 9150449846254446313516) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 1103475376321282056) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 909808493958610964) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479093893) (lf 1008926169741606919) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368227) (lf 918833287144243252) (lf 1368227) (lf 1368227)) (node (lf 981897982156300482) (lf 134701315325990) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454063665) (lf 7305649331493499338784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 7822230218754297856024) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 8855464081656258527296) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 7231844327605877866504) (lf 1794259) (lf 1794259)) (node (lf 3350935) (lf 101166478917674) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 9150359765465805717532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 1080976068272013388) (lf 106115288703129) (lf 106115288703129)) (node (lf 999919527894007962) (lf 6272586616372495335436) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 4630683653) (lf 4630683653)) (node (lf 7084274890716363292816) (lf 8043735273822407524396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 112713432342661) (lf 134702523580428) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243941) (lf 828752501456273430) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 123154362876000) (lf 647215) (lf 647215)) (node (lf 828759099600830600) (lf 8486511179185817124916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 16443179088) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 999900283084193824) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 7527172385566955733016) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 8265096218100487585864) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 765686710423339016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 1071961177267748926) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 8855301932278463594524) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179870104141854) (lf 8855464092651374805076) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6376087631) (lf 7305676342096147333132) (lf 6376087631) (lf 6376087631)) (lf 3211625))) (node (node (node (lf 319495) (lf 1026930675263766600) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 8855446056262632734764) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 1103478675795738646) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 60480320782378) (lf 8191246163922941165590) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288473613) (lf 1080990361923141643) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 8043681241621995257920) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 134705073422430) (lf 5302214727) (lf 5302214727)) (node (lf 8121139304) (lf 999887085186564128) (lf 8121139304) (lf 8121139304))) (node (node (lf 1252017190694215686) (lf 8043735262827291246616) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 132504104607889) (lf 9150593976835685220424) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843353) (lf 882780300735184904) (lf 1843353) (lf 1843353)) (node (lf 3178785) (lf 130854232637544) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084564) (lf 8265123215508996046876) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197744825) (lf 9150612001129799385178) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510215200) (lf 7453376395475658784780) (lf 6510215200) (lf 6510215200)) (lf 954846692946640920)))) (node (node (node (node (lf 548869) (lf 1080949679992307723) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 7822230229749414133804) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1117018059967381604) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 720657309608706068) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932933) (lf 1008922871206674443) (lf 42333143932933) (lf 42333143932933)) (node (lf 15369412773) (lf 8043681235024925491252) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 1103478676735262756) (lf 13490512009) (lf 13490512009)) (node (lf 110620845065368920025317422) (lf 882806692369694746) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 8855139800492854706200) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 8265123235300205346880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 7305586267904576503816) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952545) (lf 891813892429758502) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893321) (lf 8855464059666025971736) (lf 10268893321) (lf 10268893321)) (node (lf 12752044182) (lf 981896876067078220) (lf 12752044182) (lf 12752044182)) (node (lf 50033282596890) (lf 828743704692031500) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309873) (lf 1071967769371410506) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 864790088797028363) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 8265042159511796252716) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042021381) (lf 1103489669972656136) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 828747003898052630) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918820095555379332) (lf 1035947767908483083) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1892519) (lf 8412670159695316156468) (lf 1892519) (lf 1892519)) (node (lf 119860593516738) (lf 134702523875376) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129386946608) (lf 7231871362397781671968) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 46731190509573) (lf 8486313005409049673752) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226795) (lf 1080969471202246720) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 909820588586516522) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 7822230220953321111580) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526425) (lf 8412697198885266473044) (lf 12953526425) (lf 12953526425)) (node (lf 14832853149) (lf 8781343810401557757964) (lf 14832853149) (lf 14832853149)) (lf 3342667))) (node (node (node (lf 11074084997) (lf 981890277923356683) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 954857686116761644) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289221) (lf 1103469879568367636) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243913) (lf 828759098526138390) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433745) (lf 1117015860944044039) (lf 1433745) (lf 1433745)) (node (lf 101166882275464) (lf 8486529193584326639668) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886822541) (lf 134702925742142) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 7453367399271520305184) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 8412616101106624823320) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 8855392028460266979400) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827015) (lf 792708308187611144) (lf 1827015) (lf 1827015)) (node (lf 3195157) (lf 107764488405060) (lf 3195157) (lf 3195157))) (node (node (lf 17594132414476) (lf 900805694495195164) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575599) (lf 9150621005030519259220) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 8781415867995595816972) (lf 123710025195727) (lf 123710025195727)) (lf 3285391))) (node (node (node (lf 1368199) (lf 109958276907019) (lf 1368199) (lf 1368199)) (node (lf 55528894275619) (lf 9150611975841031946284) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 134700241387542) (lf 15503777987) (lf 15503777987)) (node (lf 16175177901) (lf 1071939182069088278) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 131948912394251) (lf 5435957257) (lf 5435957257)) (node (lf 26391299309604) (lf 900825485704495168) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731143) (lf 6272523563778688778248) (lf 7449731143) (lf 7449731143)) (node (lf 140754200461496) (lf 7453250307880231714852) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10671562903) (lf 954846691000483864) (lf 10671562903) (lf 10671562903)) (node (lf 3557179428) (lf 9150611991234194735176) (lf 3557179428) (lf 3557179428)) (node (lf 15101239497) (lf 8191246156226359771144) (lf 15101239497) (lf 15101239497)) (node (lf 3326241) (lf 891820483728162884) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1080983764853407834) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490593) (lf 8191264172823892541452) (lf 141302345490593) (lf 141302345490593)) (lf 1035911484024225803)))) (node (node (node (node (lf 286739) (lf 810742499986800684) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 8486313016404165951532) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1117024657037197418) (lf 15235342531) (lf 15235342531)) (node (lf 57181383442468) (lf 7453250299084138692628) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 81000834017446539126980612) (lf 1035944469373550603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 900818888634728500) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 134701180911652) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 7305793443383040573466) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 945840594210685075) (lf 7527046284777389129752) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228259887) (lf 8855419045659984740416) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 6272586614173472079880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 101166210678822) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 1080947480969691160) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 8486511192379956658252) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178821) (lf 1071978764487688286) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 1026919677798285319) (lf 872488965) (lf 872488965)) (node (lf 88521223381137) (lf 7822338316140471222316) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926681115943860034904068) (lf 1103503963624030216) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526599) (lf 6125039690877872898070) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139275) (lf 1080983764853276683) (lf 139275) (lf 139275)) (node (lf 11208532105) (lf 9150539922645040398388) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 1103492971191943216) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731837104) (lf 7453250305681208459296) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 86321931657363) (lf 7379562404179991855128) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 8043699260418551283784) (lf 16040583343) (lf 16040583343)) (node (lf 5704925204) (lf 8781388844198808289288) (lf 5704925204) (lf 5704925204)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 810733701947621404) (lf 120407060603027) (lf 120407060603027)) (node (lf 1556650) (lf 9150566961834990714964) (lf 1556650) (lf 1556650)) (node (lf 14832804045) (lf 720652911562194956) (lf 14832804045) (lf 14832804045)) (lf 3260753))) (node (node (node (lf 13221601413) (lf 105560230330379) (lf 13221601413) (lf 13221601413)) (node (lf 2885984291) (lf 8412697176895033917484) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 134702523645972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 882806692101259286) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695879) (lf 125351439925259) (lf 1695879) (lf 1695879)) (node (lf 58826892337187) (lf 1035926877456089140) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062970472097464460) (lf 134703328591940) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007269) (lf 891800692518862880) (lf 2007269) (lf 2007269))) (node (node (lf 7822122132367603810436) (lf 9150485864056349065240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 8486484168583169130568) (lf 12953460909) (lf 12953460909)) (node (lf 14966907031) (lf 999900281473581064) (lf 14966907031) (lf 14966907031)) (node (lf 3277079) (lf 108864000032838) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 918820093004709916) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8412724223781565628506) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 909828289194442764) (lf 14967070927) (lf 14967070927)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 981896874993221643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10773348923200854310916) (lf 9150666019036560490540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 134700510019610) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994217999302828) (lf 720660608143589402) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731940489) (lf 1117024657037197319) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 8043699256020504772672) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 630578719991365640) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 101166076461092) (lf 2007277) (lf 2007277))) (node (node (lf 1302679) (lf 8412697165899917639704) (lf 1302679) (lf 1302679)) (node (lf 101716973625493) (lf 1080973869248757832) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295834777) (lf 909801898499457032) (lf 14295834777) (lf 14295834777)) (node (lf 3162407) (lf 107759119499332) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 9150593952646429409308) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 1026943867457142880) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 1071933684510949388) (lf 1859683) (lf 1859683)) (lf 774704900767711243)))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 7527136367765052981292) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1103466580228128776) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 101165002719252) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 1080980466318344203) (lf 95118293082253) (lf 95118293082253)) (node (lf 1324083581831888902) (lf 8043699249423435006004) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 113813212455107) (lf 134702523793446) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 909811792493494298) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 9150359763266782461976) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468971) (lf 1008911876761583680) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 693629116385280008) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 891803992664358950) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349897) (lf 7527046286976412385308) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515673) (lf 1026932872340865100) (lf 1515673) (lf 1515673)) (node (lf 999920078253867210) (lf 8781316788803793485836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 98963160465419) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938193) (lf 8486421102795223040044) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 1103466580496564236) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857387704486) (lf 720658409120333846) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 385035) (lf 1026943869403299936) (lf 385035) (lf 385035)) (node (lf 12416589989) (lf 981883681927544884) (lf 12416589989) (lf 12416589989)) (node (lf 42336164282380) (lf 1103512762401538096) (lf 42336164282380) (lf 42336164282380)) (node (lf 140753663525040) (lf 882806692772347936) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117108525670547) (lf 8486367048604578218008) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605713) (lf 918844282260521032) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916741) (lf 747672311913824264) (lf 14295916741) (lf 14295916741)) (node (lf 3326221) (lf 891809488611885104) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 8043645193033766928412) (lf 14698111123) (lf 14698111123)) (node (lf 12752076954) (lf 8855446078252865290324) (lf 12752076954) (lf 12752076954)) (node (lf 1826911) (lf 828753600296828940) (lf 1826911) (lf 1826911)) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 954873081225707592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532131) (lf 9150566939844758159404) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 134700107366420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196226605860044872) (lf 7305793441184017317910) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 927837191354318982) (lf 1117018060974129252) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234467) (lf 1116991671688314932) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 1103512763877933126) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 909815092638990368) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957885309060) (lf 8412634115505134338072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833297) (lf 8412724213885960978504) (lf 132503030833297) (lf 132503030833297)) (node (lf 2040021) (lf 855758701360300040) (lf 2040021) (lf 2040021)) (node (lf 3195163) (lf 122058139484240) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682645) (lf 8486457122796149047324) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738289045536) (lf 9150593986731289870426) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332689952801) (lf 7453340366678639755276) (lf 53332689952801) (lf 53332689952801)) (lf 702645113813434392))) (node (node (node (lf 13490069641) (lf 112157300195339) (lf 13490069641) (lf 13490069641)) (node (lf 15369281699) (lf 8043645206227906461748) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 134702523744288) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211047) (lf 828753601236353050) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456905) (lf 7084252369413516525592) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 9150503900445091135552) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 7305577260705321746440) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449862207) (lf 8191246171619522560036) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143619768329) (lf 9150566928849641881624) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819308711) (lf 8265096220299510841420) (lf 12819308711) (lf 12819308711)) (node (lf 16711950489) (lf 1071931485487693832) (lf 16711950489) (lf 16711950489)) (node (lf 3309863) (lf 909835983359918150) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 9150611967044938924060) (lf 4228112407) (lf 4228112407)) (node (lf 1153027619828400288) (lf 8855473106447699329120) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181459523) (lf 675621314945531924) (lf 7181459523) (lf 7181459523)) (lf 954848891969896476))))) (node (node (node (node (node (lf 90117) (lf 1035913683047514123) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 9150666010240467468316) (lf 12819112095) (lf 12819112095)) (node (lf 6644392003) (lf 8855473108646722584676) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 7231844334202947633172) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 1117004865827602443) (lf 352267) (lf 352267)) (node (lf 11611185285) (lf 9150449850652492824628) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 1103512761327796256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960527) (lf 765696604417376282) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 8412417942723020161048) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907620) (lf 954868681233039424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 5903633718300100444168) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018097) (lf 828759099599880230) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268893333) (lf 9150593950447406153752) (lf 10268893333) (lf 10268893333)) (node (lf 12752191638) (lf 8265123241897275113548) (lf 12752191638) (lf 12752191638)) (node (lf 51683154083914) (lf 6124985642184786214924) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178801) (lf 8781650087062056714310) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 1080958476085461003) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 7527172396562072010796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 1103478674856214536) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 909808495569223700) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552835717) (lf 1008926172358901850) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503515811) (lf 9150503893848021368884) (lf 15503515811) (lf 15503515811)) (node (lf 113263389532354) (lf 1103512761730449446) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129789796432) (lf 738678305187987488) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 29138736029701) (lf 8043591147639215128600) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819243183) (lf 9150611986836148224064) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 7305631303900850290696) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 7453367404769078444074) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 1117004865827848268) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305051) (lf 828747003226963980) (lf 15101305051) (lf 15101305051)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 900825483422728203) (lf 4630814725) (lf 4630814725)) (node (lf 8264866511433774596240) (lf 8265096202707324796972) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377215173) (lf 1103490769752735756) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 6494001593950499291158) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 123152416636939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882275492) (lf 1008905279691817012) (lf 101166882275492) (lf 101166882275492)) (node (lf 121509793849485) (lf 16443179112) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 101165808025632) (lf 811059) (lf 811059))) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333678096) (lf 8412670170690432434248) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1827027) (lf 7231916385199915925512) (lf 1827027) (lf 1827027)) (node (lf 3293455) (lf 891820490707484740) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 9150611997831264501844) (lf 1581247) (lf 1581247)) (node (lf 6376087583) (lf 7453250294686092181516) (lf 6376087583) (lf 6376087583)) (lf 3228009))) (node (node (node (lf 581639) (lf 1026930672914726923) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 9150593961442522431532) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 134702523662358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830449360938) (lf 891795196571336726) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5435957261) (lf 1117019159478976519) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 8265042170506912530496) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 134706147213416) (lf 6375989323) (lf 6375989323)) (node (lf 991350) (lf 8781650066171335786528) (lf 991350) (lf 991350))) (node (node (lf 1252017190627065862) (lf 8265096191712208519192) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8855301943827497320592) (lf 8486529204579442917448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040009) (lf 8781532959386884407304) (lf 2040009) (lf 2040009)) (node (lf 3211553) (lf 7305793463174249873470) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489084556) (lf 981870487788011548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691323553) (lf 1035947768177016922) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321437) (lf 891789697402585100) (lf 15101321437) (lf 15101321437)) (lf 1008889888475185176)))) (node (node (node (node (lf 155659) (lf 1116978478555529244) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 8043591158634331406380) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 9150666049822886068324) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 720657311219318804) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 42334217805837) (lf 1026937272333533268) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369281669) (lf 8265042163909842763828) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 134702523777060) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058063) (lf 891813891624452122) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 8412697187890150195264) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 675614716265152520) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952513) (lf 909828290939273254) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416393367) (lf 9150611964845915668504) (lf 12416393367) (lf 12416393367)) (node (lf 12953526453) (lf 8855419052257054507084) (lf 12953526453) (lf 12953526453)) (node (lf 423388398255423514) (lf 7010429357724455305228) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3326257) (lf 122052770775120) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 918833285130780679) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 8412616112101741101100) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1103490769484300296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 7305604289999667413014) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401540) (lf 119855827992666) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503515811) (lf 8486457135990288580660) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1103486374122078256) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 7305658338692754096160) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 810731502924365848) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 1116998268758081600) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 828752500516749320) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 8191264189316566958122) (lf 3293449) (lf 3293449))) (node (node (lf 10671595675) (lf 8264952078723155656732) (lf 10671595675) (lf 10671595675)) (node (lf 16711688377) (lf 8486484175180238897236) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 6051252709085342334988) (lf 15101305045) (lf 15101305045)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 1008911878707740736) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 8855392013067104190508) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125907840311429) (lf 1103472078591655956) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 7231916392896497319958) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 101166882259080) (lf 1026919678201331764) (lf 101166882259080) (lf 101166882259080)) (node (lf 1062970472097464516) (lf 134702925938750) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859795) (lf 882793493264105504) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 8486403077401597247512) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460911) (lf 9150539933640156676168) (lf 12953460911) (lf 12953460911)) (node (lf 1826967) (lf 882806691161735176) (lf 1826967) (lf 1826967)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391))) (node (node (lf 15944663597068) (lf 9150485866255372320796) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575583) (lf 1080980466318524500) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 828759097855049740) (lf 123710025195679) (lf 123710025195679)) (lf 3309935))) (node (node (node (lf 1630343) (lf 1080973870792310856) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 134700241584150) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 6051252716781923729434) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 136347495776263) (lf 3288604689) (lf 3288604689)) (node (lf 26391299309580) (lf 8855337980866691924032) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449862223) (lf 828739306377019400) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 765702101975515172) (lf 2105589) (lf 2105589))) (node (node (lf 1253527) (lf 8855392002071987912728) (lf 1253527) (lf 1253527)) (node (lf 3557179412) (lf 1035937872572366920) (lf 3557179412) (lf 3557179412)) (node (lf 16711950549) (lf 891787499989942280) (lf 16711950549) (lf 16711950549)) (node (lf 3178789) (lf 8191246189211708604484) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 8486511165991677591580) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 1117012562409242714) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304993) (lf 909804097522712588) (lf 15101304993) (lf 15101304993)) (lf 1080947482513244184)))) (node (node (node (node (lf 548883) (lf 864785690750451723) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 810742498040643628) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 55531914428452) (lf 7453277320681902964756) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81000834017453136398098442) (lf 116555346771975) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229436549) (lf 8855337974269622157364) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 134701181108260) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436039342) (lf 7453376403172240179226) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1220629) (lf 8043555118842196099096) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 9150566950839874437184) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461164236816) (lf 828747002958528520) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1116976278525526040) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581241) (lf 1008918473831350348) (lf 1581241) (lf 1581241)) (node (lf 122610245066955) (lf 666609716033650700) (lf 122610245066955) (lf 122610245066955)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893785) (lf 8043699245025388494892) (lf 106113677893785) (lf 106113677893785)) (node (lf 112713432342723) (lf 134699302060040) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 828750302432985110) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 1117012562409111559) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 8265123228703135580212) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 134701986218032) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 792721500716531744) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 8265060189303468556360) (lf 1450033) (lf 1450033)) (node (lf 46734747664404) (lf 828753600028393480) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244301) (lf 7305766433879904206896) (lf 3244301) (lf 3244301))) (node (node (lf 14698127515) (lf 8855247889082935050268) (lf 14698127515) (lf 14698127515)) (node (lf 1556634) (lf 8412724220483030745172) (lf 1556634) (lf 1556634)) (node (lf 14832803997) (lf 8191075021639542636556) (lf 14832803997) (lf 14832803997)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 1080969471201902603) (lf 11074183301) (lf 11074183301)) (node (lf 6644080675) (lf 8486484153190006341676) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 1103489670777962516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 101165136740374) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433759) (lf 1080989263955099748) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 8855473082258443518004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854107422429315212) (lf 134703462613062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 8191246169420499304480) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957885309074) (lf 7822338305145354944536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686289) (lf 981894677043822664) (lf 11879686289) (lf 11879686289)) (node (lf 122059885166742) (lf 101164197412872) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293463) (lf 1071965575314260038) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 8486511200076538052698) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 101164465651724) (lf 14967070879) (lf 14967070879)) (lf 83571943604235))) (node (node (node (lf 9740205138888510980100) (lf 1008918475777507404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 7379562419573154644020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 1103472079396962336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 8781370839695903424538) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1117024658043895920) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 8412634137495366893632) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 630578721601978376) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 7305793448880598712356) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 8486484142194890063896) (lf 1253401) (lf 1253401)) (node (lf 134152768102564) (lf 1117002666804592712) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711852185) (lf 999873890375827464) (lf 16711852185) (lf 16711852185)) (node (lf 3211559) (lf 1071964470836527172) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 8486529180390187106332) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119024) (lf 8855464099248444571744) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 5903633724897170210836) (lf 6913040483) (lf 6913040483)) (lf 810733703893778460)))) (node (node (node (node (lf 1204357) (lf 1008900883591462956) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 7822284272944942678060) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 1103469878763061256) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260036) (lf 1071957876316946452) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112710479126669) (lf 1117009263874179079) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144907794593103878) (lf 8265060178308352278580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 1103490771497566246) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 6125057710773940551712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509587) (lf 7084360455804573614104) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 8855446067257749012544) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 6125039683181291503624) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 91266445082662) (lf 3260675) (lf 3260675))) (node (node (lf 10805780617) (lf 8412490002516081475612) (lf 10805780617) (lf 10805780617)) (node (lf 2039993) (lf 8855464088253328293964) (lf 2039993) (lf 2039993)) (node (lf 999920078253867162) (lf 5903633720499123699724) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 1080962875676033076) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454621) (lf 918828889097732140) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 1103472078054785036) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008761233574) (lf 720658410730946582) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 647179) (lf 1026943867054456843) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 8855419039062914973748) (lf 11879620745) (lf 11879620745)) (node (lf 43985633050636) (lf 134703329247300) (lf 43985633050636) (lf 43985633050636)) (node (lf 974947) (lf 891813892027105312) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 864774698452910104) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 8855355999663247949896) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804037) (lf 7231889363602151653384) (lf 14832804037) (lf 14832804037)) (node (lf 3162383) (lf 891809490222497840) (lf 3162383) (lf 3162383))) (node (node (lf 981871590655615122) (lf 8412580074508629049372) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 7453232280287582666764) (lf 6510338139) (lf 6510338139)) (lf 3277151))) (node (node (node (lf 1105927) (lf 981894678989979720) (lf 1105927) (lf 1105927)) (node (lf 11476967587) (lf 8412724198492798189612) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1103512760522489876) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 882787995705966614) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 9150666023434607001652) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 134703731245130) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 999887084515360800) (lf 974951) (lf 974951))) (node (node (lf 10256524826167014998022) (lf 918817893981454360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460881) (lf 8486511190180933402696) (lf 12953460881) (lf 12953460881)) (node (lf 1745049) (lf 7305793433487435923464) (lf 1745049) (lf 1745049)) (node (lf 3244315) (lf 12348883024) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682637) (lf 954848890023739420) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362469408) (lf 8486529214475047567450) (lf 4362469408) (lf 4362469408)) (node (lf 6510329936) (lf 7453367388276404027404) (lf 6510329936) (lf 6510329936)) (lf 810731504870522904))) (node (node (node (lf 13490135177) (lf 1080976069815566412) (lf 13490135177) (lf 13490135177)) (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 1103489671583268896) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856897071) (lf 8781397861293667696666) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879587985) (lf 7379400274593406222360) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8043735284817523802176) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 7453151213295266594824) (lf 62127843434569) (lf 62127843434569)) (node (lf 7919747166) (lf 891802893152731172) (lf 7919747166) (lf 7919747166))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819308695) (lf 8486457149184428113996) (lf 12819308695) (lf 12819308695)) (node (lf 16711753881) (lf 5534689831825006821388) (lf 16711753881) (lf 16711753881)) (node (lf 3326247) (lf 999907975236288582) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 1035913683316555804) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 9150621011627589025888) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 828747003763834900) (lf 7181459491) (lf 7181459491)) (lf 981870486713761803))))) (node (node (node (node (node (lf 155653) (lf 85770967531548) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 7084360466799689891884) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 9150621013826612281444) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7305631310497920057364) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 981901273039798283) (lf 614411) (lf 614411)) (node (lf 15369347237) (lf 7527172400960118521908) (lf 15369347237) (lf 15369347237)) (node (lf 13490512069) (lf 1103473179177041956) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 7305703371390492999706) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812127763) (lf 8486204919017992585240) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907596) (lf 8855392024062220468288) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 828744803935240200) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018081) (lf 855785095410728998) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954929289) (lf 8486529178191163850776) (lf 88520954929289) (lf 88520954929289)) (node (lf 12349390998) (lf 8412697194487219961932) (lf 12349390998) (lf 12349390998)) (node (lf 51683154083866) (lf 6272559594774731063308) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211569) (lf 1071965570348154950) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 1116987273641295883) (lf 1597575) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 7822320301741961707564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 134702523547656) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 81370840432660) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 1008926169741606923) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433767) (lf 8043735278220454035508) (lf 1433767) (lf 1433767)) (node (lf 119860593524939) (lf 1103478677137915946) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129789796400) (lf 738678306798600224) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 46732801155093) (lf 8264952076524132401176) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 1035933474525855808) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 720650712538939400) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 891806190077001770) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 7379508363183486566428) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622837) (lf 9150666036628746534988) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 7305604284502109274124) (lf 14832853205) (lf 14832853205)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 918839882200645643) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 8412670155297269645356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125907571875973) (lf 134699570298892) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 828753600967917590) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 1080987064931844192) (lf 1187975) (lf 1187975)) (node (lf 96768164659336) (lf 8855446060660679245876) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871693) (lf 134706147819630) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 1071957877122252832) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 8043681219631762702360) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333661712) (lf 8486457146985404858440) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728711) (lf 7305703361494888349704) (lf 1728711) (lf 1728711)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 7822320292945868685340) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 1035944469642133588) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756454942) (lf 765688907835981836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309929))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 1122439) (lf 1122439)) (node (lf 1017906985415508131) (lf 8486529189186280128556) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 127007083520195) (lf 1103489670912180246) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177957) (lf 999881586957221910) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 8412616123096857378880) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 991336) (lf 1071944679627227168) (lf 991336) (lf 991336))) (node (node (lf 10268893331) (lf 8412670144302153367576) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 1026930673317609544) (lf 3557187603) (lf 3557187603)) (node (lf 1646745) (lf 7453376393276635529224) (lf 1646745) (lf 1646745)) (node (lf 3244321) (lf 891817185193279550) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 8855419025868775440412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 8855473103149164445786) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 891789699013197836) (lf 17248821471) (lf 17248821471)) (lf 1026904286984699928)))) (node (node (node (node (lf 286731) (lf 1116978477548142603) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 8264952087519248678956) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1117019159479009382) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7453223277486374420500) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 1026937269984591883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 8412616116499787612212) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514207752328) (lf 1103486373316771876) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436235982) (lf 909828290133966874) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 8486484164185122619456) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 675614717875765256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248821441) (lf 101166210482214) (lf 17248821441) (lf 17248821441))) (node (node (lf 88520954912905) (lf 8855473066865280729112) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515701) (lf 9150566957436944203852) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 7231790286609372577804) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309887) (lf 1071978764487606352) (lf 3309887) (lf 3309887)))) (node (node (node (lf 873787397950718084) (lf 954862086109429812) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 900814490588217388) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 1103492968507588616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 7453178242589612261398) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453732493) (lf 119853881704459) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879637157) (lf 954862084163272756) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 1103489672657010736) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 747685504442744864) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83417800140907063963435012) (lf 8855247886883911794712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 9150666030031676768320) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 7453223270889304653832) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 909820590197129258) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 8412526031313100505116) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 981901274113589332) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 828750301761896460) (lf 15101305037) (lf 15101305037)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1008911876090232843) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 9150539918246993887276) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1103473178103300116) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 7305703369191469744150) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 1117015860944044043) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 1103490773510832196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16376414418) (lf 8191237162221244547104) (lf 16376414418) (lf 16376414418))) (node (node (lf 117110136283269) (lf 900803495471939608) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686383) (lf 8265123239698251857992) (lf 16174686383) (lf 16174686383)) (node (lf 1630359) (lf 891813890416492552) (lf 1630359) (lf 1630359)) (node (lf 3211543) (lf 108863999836230) (lf 3211543) (lf 3211543))) (node (node (lf 17594132365324) (lf 8412634117704157593628) (lf 17594132365324) (lf 17594132365324)) (node (lf 1564847) (lf 1117009263874359380) (lf 1564847) (lf 1564847)) (node (lf 15101321423) (lf 7453277316283856453644) (lf 15101321423) (lf 15101321423)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1117002666804314119) (lf 1122313) (lf 1122313)) (node (lf 55528894275589) (lf 1080958476085968940) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 1103512760656707606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 6125039693076896153626) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 136348502524010) (lf 5436088337) (lf 5436088337)) (node (lf 24741830492172) (lf 9150485886046581620800) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893198023) (lf 7305541231908302716936) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 8191120070829955956772) (lf 2105581) (lf 2105581))) (node (node (lf 10671546515) (lf 9150539907251877609496) (lf 10671546515) (lf 10671546515)) (node (lf 29140413874196) (lf 8855473093253559795784) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101239449) (lf 8781541966586139164680) (lf 15101239449) (lf 15101239449)) (node (lf 3195173) (lf 891820485338775620) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1008892085552283676) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 9150666044325327929434) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821409) (lf 8781559983183671934988) (lf 17248821409) (lf 17248821409)) (lf 1116976279532273688)))) (node (node (node (node (lf 548899) (lf 900814488306286603) (lf 548899) (lf 548899)) (node (lf 35736342749213) (lf 9150395803058917769260) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 57181383196708) (lf 101165002522644) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 81000834017453136196747268) (lf 116557293109332) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8412526040113556504708) (lf 9150485879449511854132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 1103512761596231716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 891797393983979546) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029715) (lf 8412490000317058220056) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 7305604282303086018568) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 10268876937) (lf 9150666008041444212760) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 9150593979034708475980) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1035926879402246196) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938201) (lf 8265060173910305767468) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907571876035) (lf 1103512759717183496) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 7231844335302459260950) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 1117012563415990362) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 8412697181293080428596) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099844) (lf 1103503966308384816) (lf 43985633099844) (lf 43985633099844)) (node (lf 1153054011731837104) (lf 792721502327144480) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117108257235091) (lf 8043645190834743672856) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688749) (lf 8412634141893413404744) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734747664404) (lf 7305658325498614562824) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260685) (lf 7305793455477668479024) (lf 3260685) (lf 3260685))) (node (node (lf 10671579283) (lf 9150395794262824747036) (lf 10671579283) (lf 10671579283)) (node (lf 12752076954) (lf 8486511196778003169364) (lf 12752076954) (lf 12752076954)) (node (lf 14832738461) (lf 6272631652368769122316) (lf 14832738461) (lf 14832738461)) (lf 3162463))) (node (node (node (lf 13221666949) (lf 1116998269764829248) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 981879283881033772) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1103490770289606676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 101165136936982) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1695903) (lf 1080989262411497483) (lf 1695903) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 9150620987438333214772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 1103503967784779846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007221) (lf 891800694129475616) (lf 2007221) (lf 2007221))) (node (node (lf 7822230218758660702340) (lf 8043699234030272217112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 8855419050058031251528) (lf 16174686381) (lf 16174686381)) (node (lf 1843413) (lf 1071957875511640072) (lf 1843413) (lf 1843413)) (node (lf 3326231) (lf 111063023091786) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230797) (lf 8265096193911231774748) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362584112) (lf 1008926170412744794) (lf 4362584112) (lf 4362584112)) (node (lf 1008928926708908190) (lf 101164465848332) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 116557292929035))) (node (node (node (lf 9740205143287027277830) (lf 1008918473160097803) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185315) (lf 7527136372163099492404) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1103473178908606496) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 6272631660065350516762) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 1117024657037197323) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577771) (lf 918839884214009920) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 5903624711100845686792) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 882795692287361060) (lf 1941725) (lf 1941725))) (node (node (lf 18143619768341) (lf 981868288764755992) (lf 18143619768341) (lf 18143619768341)) (node (lf 134152768102548) (lf 9150666034429723279432) (lf 134152768102548) (lf 134152768102548)) (node (lf 16711950537) (lf 74773770665992) (lf 16711950537) (lf 16711950537)) (node (lf 3227943) (lf 909835981749305414) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 1026906484061798428) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119008) (lf 9150612004428334268512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181475939) (lf 828744804740546580) (lf 7181475939) (lf 7181475939)) (lf 864776894657298443)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 35736342732817) (lf 8043645201829859950636) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021443) (lf 1103472077786349576) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260004) (lf 891794095449096212) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112711552868493) (lf 1117009264881107028) (lf 112711552868493) (lf 112711552868493)) (node (lf 1324114368157466630) (lf 8412634130898297126964) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 120410282221763) (lf 1103492970520854566) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 6272631663363885400096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122323) (lf 7379508360984463310872) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 9150593972437638709312) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 6272613635771236352008) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1071947978162110502) (lf 3318163) (lf 3318163))) (node (node (lf 12416458905) (lf 8486276978811053899804) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 9150611993433217990732) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253801626) (lf 828744804203675660) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 1080962874132037643) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454617) (lf 8855355984270085161004) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 1103475376589717516) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387475110) (lf 8781370837496880168982) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 385055) (lf 1035951068658057312) (lf 385055) (lf 385055)) (node (lf 12416491657) (lf 9150566944242804670516) (lf 12416491657) (lf 12416491657)) (node (lf 121509793849541) (lf 134703463465030) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 909828290536620064) (lf 974931) (lf 974931))) (node (node (lf 86321931657349) (lf 8855301930079440338968) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446929) (lf 9150503904843137646664) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832803989) (lf 7305676339897124077576) (lf 14832803989) (lf 14832803989)) (node (lf 3211535) (lf 1071953475720249392) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 8486367050803601473564) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8486529211176512684116) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 828755799320117260) (lf 6510338127) (lf 6510338127)) (lf 3318163))) (node (node (node (lf 73735) (lf 1008916274136809479) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 8486511174787770613804) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1103472078725873686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 60480320979018) (lf 882787997316579350) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1140957193) (lf 126450951569419) (lf 1140957193) (lf 1140957193)) (node (lf 95669055742114) (lf 7527172407557188288576) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376005711) (lf 16442523728) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 87967910199328) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 8855355973274968883224) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174817457) (lf 1008916274808094792) (lf 16174817457) (lf 16174817457)) (node (lf 1843401) (lf 7453367386077380771848) (lf 1843401) (lf 1843401)) (node (lf 3277083) (lf 130854232637520) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 8855392004271011168284) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 1026940568922259546) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510329888) (lf 882782498147827724) (lf 6510329888) (lf 6510329888)) (lf 864774700399067160))) (node (node (node (lf 7379382255801213173892) (lf 1080976068271767563) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565667) (lf 8412580087702768582708) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 1103490771094913056) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211023) (lf 7231889373497756303386) (lf 7584211023) (lf 7584211023))) (node (node (lf 792721505079361672) (lf 7526974227183351070744) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577741) (lf 8265096213702441074752) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 666607517010395144) (lf 62128917192783) (lf 62128917192783)) (node (lf 7919747134) (lf 90166933454884) (lf 7919747134) (lf 7919747134))) (node (node (lf 17593863929864) (lf 8486511163792654336024) (lf 17593863929864) (lf 17593863929864)) (node (lf 12416508055) (lf 954875278302806092) (lf 12416508055) (lf 12416508055)) (node (lf 1117015867118911640) (lf 5682263784414951669772) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3195179) (lf 108858631127110) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 9150620974244193681436) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1080987063388291168) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 6051252713483388846100) (lf 15504023779) (lf 15504023779)) (lf 1008892087498440732))))) (node (node (node (node (node (lf 286725) (lf 85769020735499) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 7527082324569524437036) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1080989262411546724) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 7453205263087864905748) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 7822320306140008218676) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 1103475378200330276) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 8781442897289941483546) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 702645111867277336) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 9150539929242110165056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 7231799291609604079624) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 882806693175001126) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805780631) (lf 1026904285038542872) (lf 10805780631) (lf 10805780631)) (node (lf 104465954029718) (lf 8486484170782192386124) (lf 104465954029718) (lf 104465954029718)) (node (lf 51683154018330) (lf 6493920523659648335884) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244337) (lf 999910174259544138) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 864790093561856052) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 8043681230626878980140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412128261) (lf 1103486371437723656) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616135) (lf 6125012669280108625942) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774704907479523460) (lf 1026940568519524363) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503581351) (lf 8265096207105371308084) (lf 15503581351) (lf 15503581351)) (node (lf 119860459299010) (lf 134701583761450) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129789599792) (lf 828753601639006240) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 29139004465157) (lf 8412526029114077249560) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 9150620994035402981440) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 720650714149552136) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 891806191687614506) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 7527082315773431414812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614280857) (lf 8265123246295321624660) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 954868679756480523) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 8486457131592242069548) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377247941) (lf 134699570495500) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 8781397859094644441110) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302673) (lf 1080987063388209163) (lf 1302673) (lf 1302673)) (node (lf 101166211170440) (lf 9150593965840568942644) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793800333) (lf 1103490773108179006) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 7305793446681575456800) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 8265042148516679974936) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 954873079279550536) (lf 11879702701) (lf 11879702701)) (node (lf 1728663) (lf 792708306576998408) (lf 1728663) (lf 1728663)) (node (lf 3178773) (lf 107764488208452) (lf 3178773) (lf 3178773))) (node (node (lf 17594132414484) (lf 8265042150715703230492) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953575583) (lf 8855473099850629562452) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 765688909446594572) (lf 15101321435) (lf 15101321435)) (lf 3342697))) (node (node (node (lf 1237127) (lf 109960223342664) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 1026915280154820652) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1103490770423824406) (lf 15503794375) (lf 15503794375)) (node (lf 16175177933) (lf 82470352060438) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 1117019159478976523) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 8486403099391829803072) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 5903588682303826657288) (lf 6375989319) (lf 6375989319)) (node (lf 17249018041) (lf 828753601907441700) (lf 17249018041) (lf 17249018041))) (node (node (lf 10671562903) (lf 8486457120597125791768) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 8855464086054305038408) (lf 1482805) (lf 1482805)) (node (lf 2039961) (lf 891787498379329544) (lf 2039961) (lf 2039961)) (node (lf 3277089) (lf 891817186803892286) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489035404) (lf 9150566931048665137180) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197744801) (lf 9150621008329054142554) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321377) (lf 909804095912099852) (lf 15101321377) (lf 15101321377)) (lf 1035911486239457304)))) (node (node (node (node (lf 548875) (lf 810742494416699399) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 8412526040109193527340) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 9150666050922397696102) (lf 14161600707) (lf 14161600707)) (node (lf 57181383442500) (lf 828753600833699860) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 81000833945388945089052676) (lf 1035944471588290644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 8486403092794760036404) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1103490771363348516) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 101165405175834) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 981890278997311552) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 5903651732698609958920) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1157561459784024256) (lf 999900283486847014) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 101715631349909) (lf 9150620972045170425880) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 8412724216084984234060) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 7305577262904345001996) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 130849266532432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 1008905281637974068) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 9150485875051465343020) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 134699301863432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 4353927054535982596134) (lf 8781343815899115896854) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 918828892453707908) (lf 1080983766396960858) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416508069) (lf 8855392017465150701620) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 1103490772168654896) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541484) (lf 747685506053357600) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 83418980732527781374738436) (lf 9150395792063801491480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 7822338331533634011208) (lf 16040452263) (lf 16040452263)) (node (lf 5704925252) (lf 738665112659066888) (lf 5704925252) (lf 5704925252)) (node (lf 3178765) (lf 101166881570864) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 8486313007608072929308) (lf 10537361555) (lf 10537361555)) (node (lf 12819194011) (lf 8855419056655101018196) (lf 12819194011) (lf 12819194011)) (node (lf 15101304989) (lf 7453205258689818394636) (lf 15101304989) (lf 15101304989)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 1026926274868150283) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 1103478675661520916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 8781442895090918227990) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433735) (lf 1035953265466703883) (lf 1433735) (lf 1433735)) (node (lf 58827026571307) (lf 9150611980239078457396) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 134703328395332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 882793494874718240) (lf 2040053) (lf 2040053))) (node (node (lf 6641530511650192507012) (lf 8855337958876459368472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 8412697192288196706376) (lf 132504104607919) (lf 132504104607919)) (node (lf 14161600663) (lf 101164197216264) (lf 14161600663) (lf 14161600663)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 8486421093999130017820) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564831) (lf 9150666041026793046100) (lf 1564831) (lf 1564831)) (node (lf 15101321375) (lf 882806691430170636) (lf 15101321375) (lf 15101321375)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 1117002667811340360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773132750418740527108) (lf 1116987273641803820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 1103478676064174106) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 828750302701420570) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 136347495776267) (lf 5436219409) (lf 5436219409)) (node (lf 26391299260428) (lf 7822338327135587500096) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966972619) (lf 7453115184498247565320) (lf 14966972619) (lf 14966972619)) (node (lf 2105565) (lf 101166076264484) (lf 2105565) (lf 2105565))) (node (node (lf 1237139) (lf 8265123213309972791320) (lf 1237139) (lf 1237139)) (node (lf 3557064724) (lf 9150620998433449492552) (lf 3557064724) (lf 3557064724)) (node (lf 16711852233) (lf 909801896888844296) (lf 16711852233) (lf 16711852233)) (node (lf 3227941) (lf 999906875724660804) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 8855446047466539712540) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 8486529217773582450784) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 76972793921548) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1116976278524854283)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828891043889196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 7379562415175108132908) (lf 53328528793625) (lf 53328528793625)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 999900282278887444) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112709673787525) (lf 116555346771979) (lf 112709673787525) (lf 112709673787525)) (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1103478676869480486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 891797395594592282) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46730922074131) (lf 774702705905336344) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 7453178234893030866952) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 891803991053746214) (lf 3227907) (lf 3227907))) (node (node (lf 12416393365) (lf 6641602571436743295004) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 8486529206778466173004) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 666609717644263436) (lf 120410684874907) (lf 120410684874907)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 98965107064884) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893777) (lf 8412634126500250615852) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 1103463281961631756) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857387704518) (lf 7305631311597431685142) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 253963) (lf 1117012562409111563) (lf 253963) (lf 253963)) (node (lf 12416508041) (lf 8486484157588052852788) (lf 12416508041) (lf 12416508041)) (node (lf 43985633099788) (lf 134701986414640) (lf 43985633099788) (lf 43985633099788)) (node (lf 140753663541424) (lf 8781442900588476366880) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 99516339626131) (lf 8412580072309605793816) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 8486421118188385828936) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704810516) (lf 747672310303211528) (lf 5704810516) (lf 5704810516)) (node (lf 3293453) (lf 882802289357127728) (lf 3293453) (lf 3293453))) (node (node (lf 14698143899) (lf 7822284264148849655836) (lf 14698143899) (lf 14698143899)) (node (lf 1392794) (lf 1008922871877861460) (lf 1392794) (lf 1392794)) (node (lf 8265136760400524181660) (lf 7453223273088327909388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211615))) (node (node (node (lf 13221798021) (lf 1116998268757737483) (lf 13221798021) (lf 13221798021)) (node (lf 3422871587) (lf 8855419034664868462636) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 134700107169812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 1071957876451164182) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695919) (lf 1117018059967332359) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 1080962874132480052) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 134703462809670) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 909815091028377632) (lf 991351) (lf 991351))) (node (node (lf 7822230220957683957892) (lf 8265060162915189489688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 9150566955237920948296) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745097) (lf 7305766411889671651336) (lf 1745097) (lf 1745097)) (node (lf 3162395) (lf 111063023288394) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 8412670146501176623132) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 8855446081551400173658) (lf 4362584096) (lf 4362584096)) (node (lf 1843297) (lf 1071957875780075532) (lf 1843297) (lf 1843297)) (lf 123154362793995))) (node (node (node (lf 10268844169) (lf 1026932871938015243) (lf 10268844169) (lf 10268844169)) (node (lf 12148056227) (lf 7822284277342989189172) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 1103478676466827296) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211051) (lf 6494001596149522546714) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805715081) (lf 6641530511643681980440) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 8855355995265201438784) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 140753864851676) (lf 891802891542118436) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 13745439023113) (lf 8855419023669752184856) (lf 13745439023113) (lf 13745439023113)) (node (lf 134152566636692) (lf 8043735291414593568844) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101141145) (lf 999873891047030792) (lf 15101141145) (lf 15101141145)) (node (lf 3260711) (lf 8191264204709729747014) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 8855464061865049227292) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231053472) (lf 1035951066711900256) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181492323) (lf 675621313334919188) (lf 7181492323) (lf 7181492323)) (lf 918820090991050763)))) (node (node (node (node (lf 1597573) (lf 1026915279751708683) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 864785693569187884) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1103473177297993736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 891794097059708948) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293049477) (lf 1117009263874179083) (lf 95118293049477) (lf 95118293049477)) (node (lf 1324114368627269638) (lf 8486421107193269551156) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 120410416439491) (lf 134701315129382) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 828752502127362080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 7527082313574408159256) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 1026926275271098432) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 828750301493461000) (lf 14295916691) (lf 14295916691)) (node (lf 3326211) (lf 7305703380186586021930) (lf 3326211) (lf 3326211))) (node (node (lf 12416393353) (lf 774704904928591900) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 9150621000632472748108) (lf 12953526453) (lf 12953526453)) (node (lf 990912328639266970) (lf 6125012663782550487052) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 1116991671687872523) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 9150503889449974857772) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 1103478675124649996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 6493992586751244533782) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 1035951066443415563) (lf 647199) (lf 647199)) (node (lf 12416589961) (lf 8412724202890844700724) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871749) (lf 134703731900490) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 101165807829024) (lf 974899) (lf 974899))) (node (node (lf 99516339658901) (lf 9150449835259330035736) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 8043735289215570313288) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 7453250292487068925960) (lf 14295802005) (lf 14295802005)) (node (lf 3244303) (lf 104465953325118) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 864776897476165660) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592287) (lf 1026937270387376212) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 7231889365801174908940) (lf 6510338079) (lf 6510338079)) (lf 3342687))) (node (node (node (lf 188423) (lf 1008916276754251848) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1103473178237517846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320978986) (lf 891795194960723990) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 2214731789) (lf 1080990363466727526) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 7822320312737077985344) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 134706147213392) (lf 7449747535) (lf 7449747535)) (node (lf 8121139304) (lf 1071944679627030560) (lf 8121139304) (lf 8121139304))) (node (node (lf 1252013892092182534) (lf 9150503878454858579992) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16174686353) (lf 8855446071655795523656) (lf 16174686353) (lf 16174686353)) (node (lf 2040033) (lf 882780299124572168) (lf 2040033) (lf 2040033)) (node (lf 3293467) (lf 122058139566174) (lf 3293467) (lf 3293467))) (node (node (lf 720662262378037388) (lf 9150539909450900865052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 8855464095949909688410) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332622835744) (lf 882782499758440460) (lf 53332622835744) (lf 53332622835744)) (lf 918817895927611416))) (node (node (node (lf 106507) (lf 1117004865827602439) (lf 106507) (lf 106507)) (node (lf 125906229436579) (lf 864790091615698996) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 134700912476192) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210991) (lf 7305676349792728727578) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 8043483061248158040088) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 8412670166292385923136) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 666607518621007880) (lf 53331750395977) (lf 53331750395977)) (node (lf 7919616062) (lf 1071946878650482724) (lf 7919616062) (lf 7919616062))) (node (node (lf 88520954929301) (lf 1008889886529028120) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819161239) (lf 8855392030659290234956) (lf 12819161239) (lf 12819161239)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 1071965570347958342) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 1080949679992946716) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1117015860944126048) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 6125039689778361270292) (lf 15369789635) (lf 15369789635)) (lf 1026906486007955484))))))
set_option maxRecDepth 524288 in
private def p37688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef63de87ca8f771ef43e247938f921eea3b3c7c90ecd1c563e887148edb1f443c9471f8fa21db200bc71f002d1c6e38d80168e2f1c5c00b47158e2a005a388c711002d407e030901ea07b041402f903ca1f307ac87c461d8da218721bbc6d506ed11b6035846c80fb019403e461b8da2186a311c6d10c45187e368861e8c431b4431045418da61502374c6cf0dd10dce36a83729f73012c7dc50f98102040c0df81a4a1ef1c3c37b504781ce411a87ac3ed0dee19ac1cf8294a1e719bc18150f1862203ac1e9833ea1df19bc26550ed8bd643ae2f686f6a1d308142f38242a1cf1754872c5210b3d1e363de878c8f531e3c3d447578f9e1d5a871c07f01c20b9c01d808ca1c30adc1c450df820205d40ad50dd8052115a86dc20101b14366015845682cb059408850d78c4a034c34750d586561a5a869c4f30c7d43463068c028537018414d50cf841e0e22866c6db0df51d0603290cc81871d0406150cd8ac2157403e506180c2418282cd0590121432e27a80d8a1930d2c06c50c7869a0362862c0f901b1430e34f850ca1831e6439150bf87320e0280fc315203d1e9e3e887a6a17b0c7c06c50bb81ea036239dc05d01861cec3e7872300e6001c81050b986b2036285bc0fb048542c602880a88f3b152c1c2473f81861cec39f87cf0f9a1c8c3ce90b108b942d6034832101b142ce23f850aa0d307d40409068a163002403950af809e02ba856c5490c7542ae0188090a1531c9c3bf50a589b2017420090a4a14f0174852c47908bd428e3d5850ca14303d435c47458e8a030a84fc0c30e761f3c3918072a13b0144053415d80ba05e40ae509b880e12a27d5c5d91f55426639387aea12f1cec0615021a0420a6a84ac3bb0711423602e908ca1270c6c3bc50918e4e1e1a3a5c05d00e21c8c3e7874b02b9423e072807580ba01d2846c03500dd422e0bc80e5061e1de2844c05d006e1204038508787a60d0a817c5d90a211de602e904b0f7a1de414c8011000e40ba825c05d0e561d4c825508580ba05e40b05083a08a1d6a81bc017018640dc38a47818f7a1e02840c3250d2d1e563e687948f471e3c3d15059a0b2030a39ec73d01853eae06185111f561cea83fc3250d5d41f621a827ea0f71c9c39942d381060b4a83cc7b30f1e1ce239bc7810f7a1cda831c0f505f6418a38ec71d0f65241e483811f024a276a483c9690256241a83bc5170a6141d633986388e871d0c061507387260fca838c6390c7613d4349506f85660e22836c393070541ae1fc901781e6405a834c1050e31419e35c8692a08303c482047758f9a1dd2832c7650e4f1f34393504780c2419238cc05f0e311d3e06a84a88e33030c39f87190e9e058a3bec77d208e0d020c6c04703194196019806e8e631f44398501ba0360d02831c04f014d4186061873f0e321dd414f505f8ee641763e8877ca0b708ec1fc504d80c2413282cc73b0f9e1cba82bc0510155415607082e70681410602280a68ee3011402381e48e431e8c38ec0c30e421d12389c7710ef21c4c38e87230f424102829c73f018541068208072a0a31f343ce504f8ef21ef43d0504d84aa0a6a825c06f000a056a824c731208f1f443c25043a086030a822c7cd0e9d410e3a787cd0e7d1e2638e8788a083002422f501783ae405a81fc7cf0e9540ce02f9032a033017c01a80e502f201bc06190190e451d763e4875ca053018481480c2a05740ac3b8503d83e6056a81dc7cf0ee11d663e887588f331f3c3cc5039834e030c3ac90378fa21cf281ac761044940a68148742a0670414818c0c30e7e1c643a7815ca05f056c037902d8e9640ae3e787228e931f443a450298532409e38e8778a04b17d432e50239faa154a810c77901861c743a1501f84aa0a6280ec33f2037030c3c190198f9e1cea80bc04d014d40561548638a0271b6c37e501185123f4a807c6d70dc1403632986dea01709843664fe98b6a3fa2804c5050bb5401e1ad83f880f301e4246500584361772801c6c50b0940060b583849fff026c26a4ffd8db2192c36f4ffb8dae1bfa1bac6d506e93fe619983d49fef1b3c38186e89feb09740164ff38a2e16121d3c13f074d3fc611083d6874f1b3c1d3837486c3087c1eb41458da605141ba434f86c20d3c06c4fef804e00a43034fed8b6a026c11c81e29fd70cac16e4fe9846e026c0f14fe7864e0b727f2c5b10cd6111c2654fe38856005c3c887cf0e213f8600d802908a13f7e12d83b69fbb0ecc1db8fdb84b63f6619482dc9faf1bbc2d682450486080c1f94fa7881a3e9a7eac4ed081a12a27e9c6d5073e0dca0bfc17f1fa3041c0a74001800e0004187829b1f9f0d043b887cf0f053f3606580d50485063603280f7031a01f27e5c79f0ea31f243a84fc981a200b212ec25d0d993f1e27784a89f8b1abc35c83251f8713dc06c4fc18b5a13427dfc4d90a1d3ef62dd85de9f7703dc100818504853ee607b80650336122c03e4fb7832215f23dac7cf0f693ed60bf810702a1092e2d684d4848b092c06382449f67034c1234fb181f60d8a7d7c50b1f5b1e647d5c7cf0f553ea6099827b00593e9e27684a084ff0a4c13f802c9f4b16d437b4fa38922160a7d0c6c90cde3e7e2d686f69f3b0aa41c2458b8b82162c27286fa9f3712442c44f998a3a147c0164f9786761aa27cac33b05d13e4e28085051729) (ReplayFast.packedGroup 6 0x49be041830d0e8549b625184a924d7169c8df5269810a138c3e25267863607f4829526581ea0bcc055526381f648ca930c5ad097e1bda92fc0fb24bb081406c525b809201f292cc6450c29495e328864d16d92d9e323864b0c862d9a92ac64d0c29494e2fa8612a4a312bc2568d8ca49f0cec1ea5189a3121172926c0f31b25492e26d847923261182924c69f0efb196c3be5247806212bc047524385c6490a922c05302a9490e046873705a549063ae8735011d48fe0f98105034948f628b8fa2a2334464399523b89e6036291cd07b011948de19480d8a46b1c54392523384060362818c05f206142a685482d2a463015c016522f84a20b94169522d81ee066c03e522b8c061b32914c4e90c4e117a913d0490681489634f8342a42f13b490b504383da410c0b052238cbe48861dd921f859a0ec290ec6bb0df5486e2aa855d08a1486617e80f50155239e1e183b091c316d405281e691bb12b42ed48cf8be6184245fc3a506e922a6140837291231c1c37b41598b561bda0a9c1590036054a401c6770df91fa603f88a9100602040e481cb23a2239c3f488bf043623723f4c8a910064744473856b0af2224409087e89153233c45491d111ce47542af88be91bb159c3f448cf8b52021404188dd119e479c47048cfa3a2239c3678703119e1bda90bc40d08d9485638186f6a42701fc041921184d60bb2907c6c30c25483633286b888b3021403f84b8889f113c00f8458a417193c354520980a21304903c40708a148162dd85dca407109425c52018d86183a8ffc51b0a8147f603f8083237947ee05284d4a3f3169c05291f7836607928fac4470a8147ce0b58552a3e31c2c1ae86b0a3df1c2437b51ed8d96187430d8057081211428f5c4470c4147a60b58382a3cf19dc33051e583660eca8f1c70d04760fd28f0c3bb0765477e2d491daa3bb17fc30d51db8366166a8ecc2630d99475e300802ca3ab020404285878b76161a8e9c081010a46828e8c6d70dc5473e385835d07f1473638586f6a39714c435e86e2a39308842f051c78292150287fc60121fd471620c84d4a387146c2cc51c1836646fe290859aa1730d2485c422d847208b406c51bd86760baa8ddc12b039546e61448372a36f0ea41fc51b587760f5a8d9c25b05b946c6042807f235546be0428083234546b61a883f2a357140c25b51a984260fda8d3c08100fe469610f81c8919f02140418665119e23748d1c5f50cc5468628b8588a33f01843d09051204e414c006829a89cb021427287c4a33b03cc06c519b894a12a4203824aa3331cc43cd5197880211ec8cac45f232743040395191a07e1cba1e0c31107a60f028c7c03701ce1204039518d81c212c401e9020a31716bc0f35189a18201c2764cdaf09663b228c3cded0c5a37828c2c5a30b5a06ec00d80a8a307011405451818ba214842cc517f8cde134a8bec0cb01921a4a344c69b0c4e1a228bdc5470b314406366825d220145e60fc815aa2ef14842d185c70b311df617082510ef93e1e10083e304913dde01a80729eeb3ddc26e84e71ee93dde7c384db1eed45d631886cca2e7181c366517187d203ec80b81d7009a0bf417d80a922a216c43699166a2df16cc37b516d8822103c366516b8f461172815d02b053545a68878450a2cf0fbc37b51658a2e160a827d04f0539458e244807ca2c31c8c8afc4dd0f894576018847f096601c48add07b011d40a618a8255010640a28acc3512081436e03390daa2af0374018806ea2ab16c437b515384223f0a8a8c37302b1453e1fe845ca29b015c2284763844a023c3988762a297443c22a51498536005422f513789ee44da7e1c3311f85413e8278460a28f419411251458966023a8a1c62b1bd54506883908ca27f0bfc37b43e187c21bda89ec40508a144ee0158452a273002422e50358f8a40d2851c7c5214544de1988694a26b009c14a5133826e09dc016513182b6420c0d3512f8e6e0232896c25d052944ae3938072a25313d4893c40508d94496391903b0531448e315908b20994486315911f87fa117a3bec30d0efa0b5288ec02706ea0a52889d1130e65446e3938074a2331c9c0375117880a115288ac06f0e4640fc0ae5113a08a056a888c1bd2081443e20584090d99443602782ff099202aa885c1f70f894426037902d2079441e3919105a07e056a137c26f0ede1dfa881c5010969440614a90ff8bfe00b287ec517083e14ba87dd04502c5437e3bb90b38ea2058a855c1792079429e3ba8298a12f0a7c845d04f08bd41660828162a04301fc82c501980c24082389c0630e253ea60f69018828305047d4508781d242ca817c4dd205d41a618890869faf0c6c83447d18b6a3f5a3e7c1ed21bd05760f6815c8f9b07b484547cb89b6429a3e4c07f215501ce02e807280df0174037407180ba01c20d2c08103490a660308298812301fc048409580fe025216ac08305a9069e04081a6835302040d4445f80c6117a046c07f0119125e042849688bb018c22e446380c6118a230c06308c10a76030829c853f018414f416380be058a0afc05f02bd058602f816082b7017c0ad4495810a1252047c07f011d024e03f80928f8f140c25a47178f9a1c5a3e1c7cd0f851dbe3e6876e8f8b1f3c84b47118f9e1c423d2c7cf0f491e3e3c787c68f7f1e3c3df47b38f1e1eca3cbc78f0f2d)) (q (ReplayFast.packedGroup 6 0x21ec3f5806b1eda11fc7be487ba6a24c1c465806b00ca22e46b547eb9c3a1fac983846f00d60194999887a8fd74c1c70e846f26661faa70fc6bf06d538760358065264a33e667c8e1d0906387a9abc5b10a32150245cc64b11714c9699284791c4b11ec71248b98ca222f497d88b8a64b01949928cfca6ab1e7c828875120a6002c0ad53518bae4d429a9c4731abd4d4628385da905b1fb47fe86e50fce1944416534f8bfa18729a6c06505894d2e010801902aa05449a4c6d51f494d069a0846f260e4ccc9a2934788ea3dc29a2c06b1ef94d0e0f68778a68311bc240847b260e01ac9998f68a67f47349985339a396223a998c0cd018a4cc2736c1ed1cd9394672881791d714cde7a18f63890211d47a84f439e8611ec7a44f159e9a3a4623a8f468fd701ac7a6450780d601943f5850710f735343efc4831ea1141e3ef847f09061fac27c84ff0a0e1414237930700d6019c99b8173267221ec9998e5911e705e4763487ba60e0334062806b00d2019c0128019048609240e781d907da0f7c43d857d0da61bdc47984531cb23c547b18fd71d2121ee36886f70cd6199443d5339a66e1f7c24187eb00d6019c99c81771cc54ce63f587df090601ac70f48f38cce23ca99bc7df0fd6141c99c9337090601ac0338e631c3e06740198101222a3b5299ec10122294cde2419307266d47d628c85b123e94cee36b86faa6731f7c2419307032e4cde37287eca2630c6c82147df8fd601940358d69266e13e428387df02e6065c0ce8cf91a46019403580671a1207b408080691a6a03440669031062a0c6c69e8d570baa15fc1d791311a294cde032806b01a2033404280811aca34543f2c5950ba91f7e03587eb00ca01a469a80671a1213e428380cd018a1f7c691824304920f7c6ab81f906363f5c68a81d1039e33b467c807f02021c623efc46f260e01ac3f580650afa019c68484ff1ad611f46ad933319f205d43f687df0ca2111c3f253178cde47ea3f5c5050fd611dc98388f38dca23ca3f5c47908ee13e427f846f260e03440668065262e354c99b857d02e61fac2ea533788ee11e4032930708de11c46b0933319fe4c5c99180d1019a03142ad93370e1609242ea932102ea1faa99bc06508ee11e42388d610a7611bc68c933598661bda68cc0250032199c33284528fd711dc23c8065260e11bc2388d61266633fc9918c33262e03340628d1926420674121857d04921fac2d983ed0ded4cce0cb853f0af934660f6857f020244c40ad8d190e9a16543d3932f1ae14cc60ce8248a6570344012932aa65f100424a503383e640ca996c5170a5d4cae33384a2a6534c6c6a6532780d601946a684771aa54c96035806519fe11dc67c5195802a001c8ca532380d6019c0328d0d08ee3422990c06b00ca349c23b8d22a63f199430d531d885a1db439247eb8fc61fac27f86670fbd33de033806519ed4c6e23c847f1e854c66391879908b946668cc808ea62f01ac03293171f02120c6b4531788f211dc6bb53158cda1bda989c1250a6d1fae3f185050fd54c461c892fca61f42441a0530d8db637d633c86fa99ef37d49868cf700ce01940ba8d04a61b019c6fa80651a3d37d6986817902f637d2986ce0102ee38ca985d0df053520067d28800a613342c0ba8cfca60f0e6c97e53058b5206cc0f05303820240c26fbc17902f637da980c47b1ccd20b697d87e48fb320b43ec52ff8b521bda97ec06900ce0e1297dc06b00d24be62fe863aa5ef1ca43cf847908ba002403852f584be0d5416e43c183de0f02389c71305354bce3658264a5e3093c977c31d053544ae285912b0f5d4bb602280f100f94bae7e4846ca5d313d423652e781aa032c0c38248a5cb1304921c40709411d7e08181c3034d1cd61718735034a001400892428e6b1d7c3ae87810e6a0b4c003808ca5c7029c7d280aaa5c316040d45243861a490a82cc1f320b14b7e02f81fb0e854b7607981d1014d4b6e29184150d994b6602a853f08ad4b5e19082f304be0b72359c6b30dda1ada96ac1f902c54b4e2d3849b230144c60f98105037e05d489852d1824214c2967c21907ad4b3627892cb882a128a964c22d25751f861c983f48fb71f6c3f08903024a275a3f0c11f025625923edc927135a048455447d98fb21f8409587da905b20b43f981250ff120b6090811f10591b7e36c86dea58f146436652c58c9a403a961c70d0ded14ce21185330d82184a960c6c306d94afe21192bd8bea183a95bc16b0aca4ada95dc5af0bdd4ae61c78374a56f14842cc92170aa51b8632686110d761b8295ac203246d4ace95386c10cb914b6360852d0c254ac61d59292a55f1bd40f181e1009a02aa956c5fd0c35481e30e861b00ae481a955c08b09754806900836aa55319dc81252a78b76160a952c675254717dc32e44458cde02941824435886a111401650dd80364372950cd331e0e11d4784529f88ce18ea94ed02b00e54a6e0898530a533140435152978d96154a94ac5030bb54a4e38386e8a5230ccc177423d847a0fe2947c6650ded4a362da84d0a51707040e185e1096614da6fdce011bf607046c4528982260792943c5f50c214a162488662a507145c940c1250a6149fe28d859ea32f13848cb527d8bfa1b3293dc5170b763e8a93cc6d50ded49de2dd8584a4eb1a0480952738dd649c63668263076d) (q (ReplayFast.packedGroup 6 0x120c78b8f391ef6411c0fd91069ad305dc035806900b63c647be8f3b1f020c3c074904703f645826afc7d700d601a46b48f191efa3cec7b3830f01d2357a6b4c06b00d2120c78b8f391eca0c3c0738d5e8faf01ac03387d69acf0cec1ed44fb9ad213ec6b34d6987d211bc0358d691bc73bd423f84811ef935a606780c5004a006468c83630cde19b42294d6787d24cc42f583e921d64cc268ad0ed266113ee237806b0fd613ea3dfc4f90f7e01ac768806b09063b523ebce5f0906398a3dfcd150a0e13e424187d70bc6039401987bf1acd141e2eb85069acf01ac0338e629a2b13e42f1806700d6397c080817b19db039401991148faf13e42f1817b01ca0314035806900ce00640de81c5037e1f5c78b8e5f1bc63a540f680a705be33b483182f31dee3c94846824f062a42a2676c06700d6397c0348d151e2d1f5e27c806b00ce120c73184f9090601ac0348f190bc606f427c848319da071403587d71bc934d62d384d08faf033401081bb09f2178c06280190152029c69a906305e6120c23f806b1ad238942608d671df63c9c04287d69c4b120c23f8e249ad301ac26e84d91ace13042ca8f6a9acf01ac7bc4d3583da05ec0728d158ef201ac187831b062a3ccc1d78f1e99db06fc0358e968faf0c547d447bf83da3da22f2c1ed01ca3da227dcccd0902335a27cc06b00ca178c6a684f91a4613ec6b385d700ca01ac0338d0903da04040ba815b208a1d943aa87bf185603340628021003203b411281bd038a06fc6768d150152029c0dd91850cde15fc37b85e51ad213742e244fb80ca01ac0338d090bc6353427c8d2303da04040ba815b208a1d946b380ed0a0e08940de81c509f633b2283c5d90a0d13ee076806500d6019c68481ed020205d40ad87530f121d440348d35018a016c00c80a705be4cd469e8f4305e6141427d8d450fae0c3c061533580ca01ac0338d0903da04040ba815b0e9a41740348d35062a09541694f43818a006405382df00d201ac0328d3505e6351418780eb068116360e2858c9aaf00e42c6c0df011d13e6035806500ce342408093351ace4cc4032806b00ce34241ef8d5703f201a469a83e91a8a0c3c99b80ef09f21c647eb807f1a2a074467644f980ca01ac61580d1019a137427c84d909f635a46b288c50baa16349958f42a66b17b499b85af08de1554993806500d630ac99a5337833a01a403380cd018a09041ef838891e7009400c85ab11e54cd673286f68ec707143b14cfd8d9615022f1ccfd0bc64c9e0358065264e356c6b3847d1ad54c9e03293271f163582993c47308e24c960328d74a52f11f46b3514780d601a431d504d88e2342a7c5c47726a53db62388d609ed305e48a3806e9e8747bc99f4cfd9e86120423f8cfd26893d3e17380909e8733f42f1806b1deb3da42418f6c9d7719949564e2580d63db267ec47b08f211d42f18f7099f305e472e45e388de398467c81970a7e008400c815506e2009422a8ebb0bc616e47794cf99dea33e47128cfc87d70fac37b4cfd80ca33f277accf900ca11e423b8cfe8e3b1c742874cf980d6019477a8cf89e2b1d143df85c49df3093c14c4ef59cc2178c2dc846f004a008400c853f1d76065c22a815506e23bce30e8ec780d6019c94b4e6180ca3b1c7798e611a9d3bce7638479264d3b1e032806b1a9a1f7e3ef8f4c9d83087c2f04e1d81ce0c3c3e290310e4600140374d7784d60dba6b9c3152099357e0fc877891e716b422848b980d24d3243dc6690ded1fae01280190da61b4422a45e390f61fac70e8065117223cc6bb8e1d0fd621ec45c88f308de178c2f28d5f08e201946b98d611d7714fc7324d7380ca4cd26afc8b910f6019470e87eb1aea23ce2378065004a006423b84731abe35cc6a7853f08a239942f28197269522e643d87eb1c3a11bc0358065004a00646b38d4d1ad2065c2f288b908fa3d3c6ad48b990f601940358d6a90f71fac70e935110f6155423a847f083201ac033802100323c547bd8e5f032e179c0aa81511da20dc40de80e502f207b44798ef690f73874035887b032e22e47a68e6188f63d6a45cc06b08f21f7a43dc7eb26a2387445c85e508de01ac012801910f63d3c7a1487b9c3a1fac9a888b90bce179473085e310f61554072846f00d6019c010801902aa054436a8371037a1bdc7328ec108f2396475d8ef29d8303940338e5b1dea3aee0f688f29ccb009400c84550cd61142730c46f00d6009400c8e611d7614fc22a8451032e399275dcebf08f23aea730cec708f23b2a45cc46f00d6009400c8e611df211e445c8f6f1d823d3e29f84551cca1142760c19703223b0245cc5ed11713be6035802500323dac7a78ed30a7e115422881970bda3996335934a9cc321ec0358067004200640728e651ed63d3c730853f032e07b40aa815106e206f44798ef89ccb11e423d8f8a91e7451c846487b88de01ac0338025004200640b9887b0a7e115422881510da219ac7d285ed0bca22e40bc8e6108f2399245ccedb08f23b4a43dc06b00ce21ec23c8f6b1cb2179c479487b9ede396c2f381791d951fae9a8930711961fac7fe88bc8fd71fac9a88e1d10f64c1c4658065264a22e46b084711ae94c96465846f00ca4ccc45c8d5290f711bc0358025003211e49a093370a7e4bec22a47eb8fd63874035887b264a120c9a09336a64b) (ReplayFast.packedGroup 6 0x3cb47949057003201147918d3f08fe1834431848d069a48ea73ec083010a1bb46edc6b70ce619826d2cd11106620e47b28f431002369406482dd04b60d7c6d7c6650dda0204042807f1b5e369c6db83af1b9b204c07b82c49b5f03c41624da5906620e47a188011a223d94332800d0172021403f8da51b7639f46e68daf04b60a5416e8deb0092015c1958cef1bb637b48c78629205539f6040807f010a369c10588011b761aac18f8deb1bda0b74314802304c61fa486990bc9b5f01fc04280811b4e082c16280650d66213e27b832b01b1204e042807f1bb237346d783f707a6213c4094da5900220f425580ab003a011402782dd063e0b12688c833107220f47a184ab0162003c00180bb0102021403f808309de128c252802b003e101c20a840d0b2a36946d08e7d1cfe02ac0788e831a2211c403987230f32117c7b3c5f70cc53696040807f10020b74064832b0156367e6d48da51b3e18b431f87e89ecb20f47a184ab1047208c338808500fe020c17684b90cc6099c20c85f10c3d207e7a188230cca46bc40f4f438cda19a446ad1af11a920864748669104121a621288188dc309ac370484f84d6213a41cc8331e7620f441c91b1118520e64198f3b107a20e42ae886890fb044c1b748798366342a41ec085010620f4332866b10ef21e48f3887c907b20f443b866711aa234479dc0850106479a41ed2131e7619bc41e4f3ba35e208241ed1af10f120e6042807f0a0212da419cf3b107a199441c91af10653cee042808323ce20e2799c6ed1e4f0e6c3744f25a32a0a7278fc17921253c6607387129e2f40b40384efb89e23bde19586908e2746543894ef589ee08442ea4e9780a6055a74ac42524a539964c4895d084a25aa730c64f0c92194c6024e2581ea0bec1b14de588f2378a6b7c6790cee2daa6b4c5fd0c6d35661db82f11fb9355e5e48425173d3526320864f0c9a2dba5b3cb6916ce2d8a3f5c0310fd534de03280f11f8534be127831b0531346607891829a2b296c2128a429a17146c2cd4cf381c6137c8104ced8d9a443c479c6050059237e38586b490f70ffc25684949003097c7f347eb81ba48e403747e5808611f4306842c8fbb13bc3f247d38b5e1a3e384887a8d1b1a3406b868e8ec70bcc84e471b810204140f990368c33090c961824089f718b497744f98b6a079a01fc067007e019427c93231a1513e627c803f00ce11e4980403f89f213ec23a847908f600fc7b845e38b62150227dc03f264d0fb60e880a8807f00fc2378ced1cc213e42f180650c3213ec0bb93250e3615641f68d250a7611bc3f5806900ca34dc31588e50ca6237c68c8555267d0fb60bb846f0e360404032862507da1f4c74a8d251ade1384200855500ca4cc41ef84631ab21e7c0fc90b287db01943b183ed1a491f4e0bb846f0e3614ec3f586f68e371fac0328025003211542288e650fa64bec38d47d38dce15f43b1c5ed1a491c6e0348065264a1c6c3158d368e37223c09088008c33178c0ba84fb99da13ea283c5150a5d00fe67685e3004a006430c81750a0e1f8c90d846f0bc618640ba8ced0a0e1f8c47987d301da07b427c847708f21fac730806900ca12ac3b18cf31a7213042648d710fba352438d803f057234ba3eec17509b6355a38dc4f90802019423c847700d234e42f1817519da1f4c0808e6100b635241f582b90fba34bc127871b0ea245e41ea476380721d8a30cc4f908ee11e42378ced1cc2186468a93210fd603340628065004a006412183ed1ad21144229853b0dee19b40558cf29ad31fac03285b50dee13246794d158c3213e423b847908de1fac6768e6100ca3a5c6f28cf31ad2132411d8d149bcb398423784f908ee11e43f58ced00ca009400c845319e6031400c8d69015608ec3368d1499e31dcc14c461989f233b42f18e61007233c471285550a7611bc3f580250032008c74b933107da0fa437b861908a612ac33790f501c611dc23c806900ca34e46a48de51a5d1866071847708f201a403286191a7235c46a48d2f095e379274bc479264138962378e951c4a13e47308ced19e214ec23c87eb0dee4c841f6c3ed26613a560688025097e128a712c4f91cc233b42aa8cf09bcb093c1878de51e9d33c623787eb08f23994012808719e2006422884bd1c4a4c842f692609c4b11bc2be86e70ded33c62378e65004a006422880cd018a33c47e085b504864c82678c0250032114473284d099db158427c85e31cc233b46788e2508ee06742b393210a0e1b944654e25833a05cc080806900ca35bc69b8d2509c210040f6815b0eaa1e8c231862b1ae9355e0808e9499e338942378025003233c42ad845099e338946768e61033a05cc2f1810100ca12ac2608cf11d2e34940f68d569d2f178c01c8ced1cc206740b980e3264207b4283876299e333b427c806519e211dc6794e95861e20b26abc1c52226355a731c6c90aa520b60f6882c8f030b4c3c0926e9c4b33b49934dbb80fe02146dd4ced89f2178c730819d02e633b423c847b1db933b60808cec905b03ac81847df8ada09023dfc10102b513ee983882c89f313e403587df0bc613e427d87be9abf093c1878d5f1bcb429c3994d69819a031400c8241048602a42f584c92585357e173808c8faf07ec0ad44fb833a13ec03580690fae05dc08087d31abe0f7c99885e71ad2)))) (q (q (ReplayFast.packedGroup 6 0x4b145fe4f79a346198c5d989e90d863dc6095836a9ed7017c8214901824a04ac4804f698be2198a7b2c12b06dd3ca679485309e9f0a143114f43a346479c5e04f2d8846494a795c2850c393ca636086629e470a141844937843624da49dc21b12753bb619586b29c2f385470085d91c2d3bae095853690b300fc42c4ee98c9e4afa758c21f1d3b14142f04e7d843e071a6f6c22111ed37ae19586b09bd304240ab4de7843e2cb26f0c1ff048d376e1aa86b88fe71fcc2cb85a7093612740dc82d9106e1ffc01687fd89aa015c1a983088fe7169c24d849d010e1304051809d0fe6068c3fe87fe9b9b2afc8d18ac28fff0b5c0db80d88ffb20bc3fe91bb110d1fce17b87f30ffd222e55491a315591ffe166848f03720b6401688952346222c76386208fe70bdc31180870ffe1fca45cc53110771b141b547ff83460b3424782d7036e036441d91bb23461ffa41dd1bb100920de033806b0aa5209e19586928fe7165c0dc82f3059a123c45c87f30dd61acc6e6883723ce20ea3f9c3af0dee1ad43f981ff048e090c0ce83f28fe70ebc1fb87f305b200b23f9c7f3106e209c41d821f0cee320a45cc2f305ee0cac83386eb1171376656d91e715b122e645c8dcda3b200b26e4c0e922551cd618887349b8f0a1c8994dc5820e44726e0c4f124d91b7e32186de9b7f03a497b4dbb81de48926dbc06124cd36d6074924a8d1313a43444daf81f63e1a6cfc03b1e9d344619392f499df11ec7c54ce98cee4aca46ac1f725c1233e36992c69113190c92b487b81c6451243cc32324c5218e38486b8907b199c35c483981c64572419c0ed205d208e0759068904316a4444481f8b4a21e240cc4d910f51f7610587dc8ec703d43b1458d80721632409c5b5262d1fa632088ce8f9f16a48e047cb80be1f3a3e4c0dd0f9104fe09f92b88d6f02a40288d1088b3116403f808305da206222cc81904d6223205dc6690cce02c405d80cb015a02ac434801f094d02ee3348667016212942518869003e02ba058c8d11d0602aa03cc839106620f4255882100f2208c33688d480f31164040807f010a01e46d380831b86207c6f48669100236ec05883af1bb202ec37c8dec8177021403f868b09ea37ac3f4862b1bc102c622c8079103e02c403f84590106021403c8dc30cd2200433280811b4e20cc37680c905ba096c1d78db706be3732058c08500fe37a403f80851bce02c46f086690106370c41986ed017636dc12d82dd06560c7c35b40bb80d601fc04180851b8602046d386ed102637b435b90bd04121be46ec40b180fe020c0428dc30cd220046dd8665106602c400780bb016e02e422d88631b6e096c16e8295065601248c38cef233e1f2a431c45b1b76021403f886319de019440991870c7a1fa2409c6650cd2020403f80851b4e020c6e186ed0d560cac1d780d903fe204a431c0b1017602e4042807f08f2450c3894079906620e4410883d095639f403c8822902b1294251851b069b101c2a04079906620e473e8459107a12ac03f80830cca0d3406588d1094600ac00f8407081a0a546df8dc11b6a3714238807910290d364198839103e39f422c883d09561bd403f808310c6367c1a684f109da370403f80831b92371467480b1001e000c03f808308f201cc39187992452371a1a6c459010601fc04086f5106620f4255881f107239f44318d9f1b424cac41086ed094a06b406c834d010a020c6ed4d9f810201fc4008daf01ae13c427682dd0056098c25381b31b3d36be25284a30826476a431cdaf1066116403f8083107a12ac6e28863003e3a74251486388b201fc0418dc5106620e473e883d0956218c74ec4f109da370474e8ce999d236f415f86b29d3b02c400184791d3a01ca431c07f010637140408da10cca20cc37a84a50946165c0158029080e103414a8dbf1b8236d42388815091a01ec6e3814f0c1a36142a087da902b218c13588149d3b003c05d93189d07007400f8e7f85ba035c2514daf906620e473e8801104220f42558e7f01ae0cac251840d1b5d39fe400883d09560b7401584a309e213b46d7c085010618f47b387e89a7f18b43894459906620e440f8821107a12ac22c8f43104634fc37a86ed01e617bc07a88211e86021404186651b5e3cac7948eb10bb246bc45d4daf8192200416e825b1b5d39d636085889a7f20847a1883d095602ac0268045015a06f40588003016e0204042807f010639d47958e811a7e38440e88eb102f601bc3948767044a176425b4e75895602ac00e880105ba0c7c25580ab008a013c16248898366167222cc8331072207c410883d09561bd444480cb01e21294251802b003e101c209840d0b363d0c46880af03a615044118833107a12ac0578665052a1162444c821107a12ac37a8e7d20ae02b4055801d003e01140278d110946035c27682dd08b2208a434c1b3076d116641e86f50dda0204041866508b221a473a8eed1dd607442f78e9d0bb222ec212888890d312344348863083e2232434c26b10d139f67a1882180fe020c4104da59a2202ac05780cb10f21292688c01f009a47fc25348d18192032c16e802b0945207e41c883300fe020c40f882191d22084332921111a1207e419883900fe020c7b28d111b4a39f413382ed103d39f6040808501063a04105807f1b86199441e8f4309563ba473e80f52432) (q (ReplayFast.packedGroup 6 0x419a992c6c50b1114b68e8852ca04710fc4094f819f022fc2296c5b50a5a408c5e6889125ed408e296900d05b24c8499292f717d6145c991902325034a044c95023846a238409e8131204600b2991c2d9014a4c8a97bc5b505b20294990935f25ed4c962da8891264a2faa990c025264114b62da848f0a5a4d2c5e6935f176e16ec95385870d7a068c1d983bb0dfd4d7e36787050ded4d2e28b80a50b6a123c9a5535b96e215944c8534ba342068c94d81e4a64b16d42478891266e47ee8b08bfe8a5b16d45d68bdd17d6224458785b50a5a10648fd452d814a14dc29781130a5a2384133821306120ccc1ed52e18fe6142416c82cd264a4d2c9ad91d125c14d7616691a2a5c316d488a848f25c2468c5e152e1a5c2123c8d185b5222a123c8b092ef17e94d6e16c9325059a47442da9115091e4d368d18be0a6971fcc28492e1014a4034247934b269a16d49ad92ef176d4d6e2c392a703461b149acc1e526a7044c1b5534da5c24bbc9a65351834646829a6d1d10a2e16d488a848f254e2ffa9a5c5b5222a4d168e88beaa6830d5418452f7a5ee204a99bc23b0e1a4aea114c22901b14cd6154863ca4cf08c40aa500d85b20b5c7ea82cd091e40349929267266e4cd299fd1a10226068c0f253379ad2479c7b38ad2a66b2ae45568517264e204a998c1ab03c54c9e20c852ea64b16d436886f7014a47343849323902610e497b932181a212a298bc41509514bde2da8439089612a401680cb01aa06bc0f281e302620922806c2cd091e403444552ef8e121aba806c48f059a403428b80a50b6a46840d181e5022614d420c8812a5c313c42549023880e204a806cab923462ad273ad1a323ce2f7a6f5ce750cc527de20a89f69bb30c7c6f547fd84c6096c30e450985ae408c3f985090ffa0b342478dd925de4c048f386d725ee2f14970900d168d4c068f38bcca5df499c7ea82cd091e2f2c7b38d69178d37666ec90230fe614243fe91d125dd4bde323900ea5df0b5c9338fd5059a123c97791e717d64bdc6b48c0ca5ef19e436d91a103460ecc97ac3bb0df94bbe5f692631405376681185091bb14b8621f92ac9bb3123c16691d11bb14b261c192c7840e04340dd52bf8c6e2f22959c6c50a6149be09586630be21b04361836d0a6a099c20c8620a4c318dc56a49f7880e186a3fec50920461fcc24782cd0ffa49848f382cd1e860b344fb812b234641dc5ef526789e21a4a930d26f25664afc933812b24c14afe5f5926314014ace5f4921520ed49be5e58bcd258a2efa933d2c513e9498683b92c517b9492e8b08bea8ffb1ff456c8acb258a2b5a8c1d1a30cc627e47c3c6bb0dc527de8d189f69127068c73e4509a0461fcc7ea82cd091e492c06880cb01aa126427885090e0e1c1412388931ad23e1c9378d692306479c7b38bf8a307479c8b08f6717c93e1e7ea92571ad21c1424792671f0e460a92bc43f1e9d3e1e7ea8d690e0a1c1c377848f24ae135420c843f1f0e36cc8b08b0f13c62f8c5a9821f0cf2141476f525789823d3a449c7050e0e091c37782d91faa0b3444984d501463dbe8ae802c9b9b087c0e648938e0a1c1c24788931b9a3dbc5e58bb7175a276c58185bb043e3b8c76d869b1dc13dbe20c8f6f1f0f27b495f8bd49edf36cc8b089e30ac64aca766c5f30c82183a6d9d16117d1142692584f109ae035406587f30d9e408c24784ab0dee16b426184bd24ae3d3c166850911273d0c9308f868a13091c16f8f6f17962edc5d689db1606224c2dd821f1db63b8c7668db30a1219fc34f803d20420efc1ec4f6f859a373412385631ede2d745f889ed17aa108c95fc12b228b145c29a4f6fa28a3dbc8b092b3961e3ac45a9514593fe2ca46038b71228a2fa2931c51710d537366e692631115495e92580d50196495a937d1e71ece2f1a791c3511e45460e5e58bb7175a2d1c8c18bc4a4cf2b0c5569263a2c22ae2930d1e7234645845ef4f6f93c627d44e485bb0a0a108c7b752578d9e1bdc2d6835107560fe42b38242a4971fcc8ed84a8a4770f3c1c14b25965219e459252258d9e1b3290ac9ff02562f2a5b6c6770d022db2909c6770d022fe28edc6cf25b5460e33c8f8d8b7614147c65023a306408a8e0c3550d69461e01691858a4a1b328c1c4f106aa1aca8b0c517254d2a368d18a8ca2bb14940b78552a28b16ec10f84231d9923e6095812511f1408e1aa9022a22745145ff50238fe6408c17b84a9080e444a8a2c5bb17d5408e3f984a9004a408c18482d7013a03648a1c3cf076544ce2dd912b843e177288ec0ef2145408e3f984a9005206ec1038413204544563679214a2271354883c6ef0d7143d638485eea1db1c2c1ab86b88fe71f3c3f950eb86524b22448c6cf1121434e06982488fe7169c3f991bea167096c31047fda3461ff433050a786a20c22849cd6f16e1419e8d191e718153f0e02b84d491a7110426a486b825614c23fec67715991fce3f982d90372126c7e187090b4e127424787fd059a019403590672346479c469803f10d641a621f848ca0cf00fc2ae8866a08f1b0c1b547fd8ffe00b404e87fca0871b04297502f940604ac5e7502d8cf2404a815c1ff01b1237e1ab88de9f87165c2d3849b093a06e416c88370ffe00b404e85ef09aa03ec7e14fe7889613527e1c05706113e2e133836e9f0f468c8f38bf29f03) (ReplayFast.packedGroup 6 0x123c2c782cd1cfe4e04794888aa79f29245be93cf177d3d9e8d18f670cc22ef49ecc6730c794f5e2d493cb83661bdc364859aa72f13c406c538787860eca8c1c26b1d293ca6794858f27b239fc9c08801059a123c9c387cf23064e644fa5183891e0b349ec9182a70f4e1424793970f9e26c2794c58f27964f6473f9381059a4e1424793871e524f5a9ecc70327aa128c0158dd99bb20b729ebca6f17464f3c60453d58e062a32794c12b059a123c79453d38be21b329c3d38727914f462f88636a79f09ac9e6c08b05d94f2e2c78e7f27024e242479385059a20049e49397a346198433193970ce617c431f4e7f804e00a473f4837a71220dc9e4ca1315962a849e3c425278b022c25c53819d0627dc25187fd1f9120de9c493868b1f163c41b91151bb716441db48379bb620dc876d1d1179920de41b93811bb643b49dfd1d113bd43b641b8ddb0b1e43b49c2848f23a22c1c9de8bbb274a1b1c3688bc3204a19cc95fc681257d4ebe1aa83029bb74efc41b9381275e376a9e1c2a90c75376e6ed93b5a3a227c29d7d3af1bb71c246ed53afa75e4efc8768a7b27122c729d7c58f275e168c1d883bb0e124ed410985eea75f163c87693aea77f163c87685d7275f4efc9d753c184ce188a9dfc35526fd4ef610f83b70762068c1dd91a507b2021c1998304a76f39f409091f3123d4ebe2c788372702123c9db93af17e227b45c993b915854eee3628534a75f47445fa93af17294ede41b9381276e47446048ad9174628049dcc12b27394ede2c788372702123c8e893b713f24ebc4e953b7a76e2c8c9d78af8a76f087c9db812b1cfa07340d18087076a0c141dd93b2a76f2b3c55193af884a12e49d79252a76b1ae49d9c33307b14ebe1338087060d4e362a9837f0c79481e54e8a9f1ed31a048124f43882a181a795d3af240d163e2c78dda951b13c435748959ed218822c7c83705b22a34795858f059a1bbc9d093a71e862f3444a8bc5275e3ff45a34f43891e3d0c7b38bc89e571c0c6ed458f951a1b449d282d9106e4e0479593ab23a22e8c500812b271a1bdc2c788ed270a45742a993af02d615f29c6c8ed0dde4e849d7938d16e54ec61dd83d4a75f10d430d8623082a0a4401653ada75239f29d5d1d115b14ea60d191bea74f17f430e861b0522101c7e484a2a74b1c242d186f69e573cac54653a389e21ad2795c2cd091e198c2f88f2aa74314a40dc859a951b2a34839c3570e160f0c839539795963d9c5644a8d859a20dc9c2848f151a4e5c8d18b7d23a22f342b1855f168e2edc9c9c42127254e5e5df8f67177a198c33085f1272b19cc31b4a8d951a0b3441b9381091e4e5c9ca539f907614d29cbd1a32732158c2af844f0ace054c1228907272e4e762128536a72f274457a8b391726108c9cb5399a3464e64212853702564e6e8e88a00a7332e8c9c489d0a72b2a341668837270a4e04247938f0ac6157c227856702a609143ed93951e522c7c4fa8b6517e2107c9cbc21f1c054e5612289cd15e62cd45c7821f1c0638142398e0aa71f4e3c604938913e94e3e33186c10a6204ac8c153898256472a546c2cd106e4e042479389222a168c2b18a8d0ace4e3a9c9c4ff09694e3e445938f158626c453f8aa1043e4e4627f85e0a71f468c54e87db271b107c29b538b8ca2403a9c4c48f059a47449c153878cc2198c8d186730be217dc31b8ac8a70b103427684a2a7072b3c8d18ad8a70316a40d9859b076e1b24294841305b2473437b84a30e12032c06a8fc9013e07940f1813d04914dfe1428302a6fb06ec1db5379879e0ec2284c83726f2035425484130a123f549be820d0aa54df606a84a908263f541da82070aa54de62849379076d4dee36b86db18094de641b8fd522ba06ea9bbc9b522662af29bac3b707624dc610481ba90bf00fc42f536fa1724dc413e8302906f14241db8597106e4dba9b9c35506094dbe284849b076e06dc0dc849d26dd4dc685c802d01460c129b7d0b906060c14051827500594db6040807f23753dbe27891c092f7087c10c897a90c321847b785b126424d8c16c80a526d2204a9b5c13900594da6203853f005a4d9e0d781e49edf0b64430932126c63e642d88f6ea6cb086c2f0434d805a053c1a65361826a059249bc93713753dbe7ea855b26c23dba9b1c5b10892028c26a4f6f829e3dba9b0cfd522b93dbe2a084071edd4d665008b2b17d644cc5ff534b85ee1352991c55b029d1d3e3a781baa60304342a952f78c9a193c5b952e18c9e1852546ca8d1521471e2d88449238d4a6e1c98386a0cf15042b98109029d3e1e2d8843d1f0e04242a048618a3616c42cd849b093a0b3424781b303720ebc3ff851b00323e1c03480670b6221842238541029e065c1c3500d807e21ba420c03f1081218643391a3007e2182433c03f10cd3e1e2d8843d0a8215c40a747ff83720b642d887ff005a027473ac44909a91fce06b84a88a5b00a400f81548a1314243f992e11cea14b41668f43891e3e1c3314f238346078a73ac52d059a123c73a8f231e864bdc9808bce9e4716d42478891266e2f3c5d88ce9177539d629685b5059a123c7918e750da24c8c97b86f7201a17b494d500da3ce2fb273ac52d201a02942da82cd091e39d433186c31bd6068c9ac4f238a5a02941668f2320cd4a6e28b929b11c1419e2da8891091e))) (q (ReplayFast.packedGroup 6 0x10649e0836ca0d310642834533887e1354820906900d614ca933c6d10afa14844d5d27d256d14ce368843f09aa186c31186cb075b013c8804097812e046c2d3858f23a20eb438493cb091e26ac93389b1133e280413585750af227244838532a4cf1c2436b504381a609024d5c55f13f10eb68e880970236169c2c783ad2086499c9fa93cb1355499e2d39043091e499c2d390430936123c9db848f1016270c85dc70b239a1b24812859b0ce64f72821d043279644543858b22a08726ec96589f8875b474404b811b0b4e163c1d693ed0f9e26ae4d8899f140209ac3819043083220f426a8333010e0bba1d6d1d1012e046c2c7848f27f6499c24783ad279e09ac4d586d69bdb049447d49ab8b4e126c24787031016468c81282cd0ce60edc92981b708320ec41e686b3217613521d6c9b513561c0c81286730d621ba419983ad1bda0f6a9fdc7cf27f34f9c4fc53f386ba20f2933d35d10d10d3e04d81e324ce079204bc11b0b1e025c1a7938927e54fde1358f64a7e704ac2d393ed1aee4fca9fac70b0e062caa9f9d11514dd4fb688a8c08a7d74eb45ff53e998124f9e3818f26a38b20041c051a990024f9a449d2b306d90d3e2c7811b012e4fa4247834f23460b3436b812b0b4e0edc44981a304d646ec929808723890d3e09585a709364fac9f693f3270e0f0c88a81a3036e23640e3834f23514fce7938b22a7db169c09593eb091e4fb4095836f06d61b0c33182cd05ca0b848dd83d527e3068c9f7c3bb07714fb67938a68a7d71c24385870316464eb45fa53e98b1e046c9c48096a7cf0e4c1c053e382d63e7204bc09727c647447938ad8a7cb084c1ed53e38e064eaa9eec1b7069e1ac2965c6cf2399431e91086fc9e531a0456a481186be431a04bc097102129d624786d69023123c36b88111e4e2b3a408c6dd14e9025e3858703012e04a68e88a82812f1c0c38485a72742126c24e848f14ea468c81282cd076e0ec40d185970776025c563880f1429025e16683b1079a0eec9bc83190e121bac2558129101e20bc34080d915821b34302802d012e135446984191516194495e480f843e469417183d882530eec408880f141a03643418ffb234a39f406d85bf0252408253ad1d1159d222e2b18a908237222c434811b14ea276c9c2848f106e276479489d713ee128c27893809e53123c4ed883713b24e149f14a7582364e1453a8f2913ee128c278938110622f149ed8bcc9e53163c08d8a7514922df40458aad177e09ac177833323a22f3438186b894eb046c44593850b1e123c53a89f7094613c49c092cb106e2dec04591f1151a2c0438483b71e522ed2965c837148d29d608d858f091e47449f2848f106e4f9c9ee826b204a19cc965808b14e94b2e9c28b7b170218dc9ea92caa7bb2f0c5de86cf27aa4f729f3c48f148a4edc52653e595524edc55853e3a04a19cc99a53d7a04a0bbc4d3c67306661aca36cca870d6618f415a848c8237222c43493850b1e046c4d393d713a2267c9f089f513ee128c2789381106227ec50086d909e220c43718a00a7c309ac2129043a086184a9ebc88b10d2046c9c2848f27ae27dc25184f1270220c48e893df906e27f29edc6d90dc54f5e2c7888b10d2046c8e893d7091e4f6c50289f9106e1b3c9ea89f327bb128c209922aa7b74e1424789d3139a4f548128837094619cc4e784150c6d4f5e247899b279f26849dbc7030dad269e9c2848f132e26c44d389f7094613c49c08837135d269e24789b1134e26b4502c425234612e41728e948237222c2c7811b140a4edc4fb84a309e220c49c48ba3279e29ba9dbc58f1116046c502812b273a4edc9e7c08b23764eee0d183b6a76f35dc5cc539d8256284e51d939d14cd28169c2848f14264f244fb84a309e228129d4c83714d54e5641b8b9ea7034d3c31e82ad0d654a46133934e8237046c903c12b1171224e384870b0e060edc5318893144147ce04593a92375376e51b900f06de0dac30693ba905728d410f8a188237222c2c7811b13ee128c2789385105628166ed8a04905727dc25184f11056376e37786ae940b1b448e6848f076e1bdc0d185970e12281404584b90832186c31192cd04ce29d694886b2940b29d49db8a9a90571b448e68a050da24e1441548378bee1a0432e482b876e1bdc0d185970e12283473e812123e6243208dc88b1bb6046a36bd0250ce61aba08dc11b0b1e4e1424786d7204a19cc41584250972022c50a88318e061aba415caa3240e1c0c31e86e905661ac236bd115159d046e4458ddb023509be13791a28237222c9c2858f091e20dc415870b0dee0edc0d183b10776046c363826f0837481c9ca90248237020c54e8a0f10621b5c16782d101161bfc0e481cb097212dc37e81f101da04a408d841b09be40da415c48f270a20dc9c0882b04df1094812831909723a54045808904a209bc917482ba702123c9c288370106281c53a82cf204a19cc34186af10561a6438483b71536068c10f85dd0bc216fc8d2900f01c61944851538194fa2a74507808b27523d9e8d281c9157e084c87a4f298346469273fc6c90ded222e2c78e7f27023ca44458f670f9e276a7b3c2cd091e3d9c38593d72346275a7b3c2cd091e468c05889d715fe16a40d981e3042647841eb488b9e52163c73f9381059a222c9e78801059a4e142478f669117) (q (ReplayFast.packedGroup 6 0x40943398681266a2f9a54fc2cd076d11668d182cd08b1273609291ca90630d5422245b784ce021c166830684df025c13785b713ee12a427891f113ee12a427888311faa4e0406a80cb037a123c5468709048e27349c491fb17d5273655c8a7f15862b4410f85bb1da63b843138ee28dbb035c01582dc8b6f09bc04b85b7139a2aa436e812b091e26a454f93e8912709ac44949a9a7aa26a42524aa982564e2483b8bea953f35dc54eca5522c2297a50cc4a5094e035c06a802b00520b749be49cd891e2ae456593c922c22b0c4d4855d11bf2b649c58a908b6f06f404b93210a12129c0158029082a3cac04b81bd0a12129c01484a501aa13c446f826f037627342db870927460ccc8ed8b2b23c20f522dbc5b7222a4d624e6c48f012e09bc0de8509094a13c44e684a7005203549be82cd25de1b749cc8a0f97ba45845f849cd95722a845658517084a14d48d081c3097109be4e6826e93af068c1da49cd891e47c433987db0cc1269e16e83b08fb70b34473426f812e3f5424787db04de27dc25484f127aa2a349c087090a6720dc5fd916117cd09be3ed853304de04ac04b848f134e1c244d486d720ee2f824d4c5ad2229269e095848f134e1b5c7ea848f133a4f542548415106e26a433989ada08e19724d4c63717b645845f749a782561c0c4ce91a3059a0edc0d191a1038e2f6410f8b12933b2fd48b08be0933709ac943480f81e6029a3edd38904dd14ce04b84a5094e035c01580290a660b7406a81bd26f914ce04b84a7080e105401484a509e2035413781bd091e237c9be82cd0a661f6c9d1833305e218848ed91a3173a2c8c5f086610a2e3e8c37c83d48fb7123c384870324de468c0de8b9d17c249ec7bc4533837a1294253802901aa4df4166848f24de1b7416691a3037a4e3a20dc6c70c6d09be247841b0e161b5c137441b837a025c247826f083614248d190250ce614cc53c91610d5e1c2453d45338d5e1c2429982cd076e0ec40d183bb2342203c5594533941645845064459a776468220dc1bd091e129425380d50052468c166937c84df025c7ea848f04de27dc25484f1151a4e043848837156e4584560426f837a2ad428b9161157e15843ed8530812f09bc04b86670cca19a437a86ed0f9e106c22c8b7d13b629240458bbf04d60bb417782cd06660edc0d181c90396084c48390f5176e46948db8b0288b3025c3e7826f08b219944eb848f204a14cc34089d88a6719944eb848f0a6640924cbc2ef134e1972415c6730d6511668e8841b012e09bc33286ed091e20ac22c826b0db2199c7998b8088b31994334848f204a1164299c6730a6520ae7938bc28db3022c9eb441b812e19a433387cf04de282454b89a9011619945548aad0cce2a5c9c2848f204a19cc34084b91556106421086d884df025c33386650cd2123c3e7826f083627d44d8899f27c2274220dc6670cca19a437a841b279204ac6bb939c88372e6456591f314cd09be247841b04de281404b86650f9e20ac8e893f891fb1eec3d0426f883609bc04b87cf1056199433389cd04d60dbc09288fd23a2159c4e9482ba40e09ba20dc26f132e106c415848f1333109481291a30d0a3a5425c84b504da48bc071912e9057265c20d93b904dd15e6212939e8837265c04b86690cce1f3c137841b0cca4cac37a86f1133204ac9d0848f23460b341db81a3038e29f40958a191056376c10c8a3f0af224424cbc0970cd21f3c1378665240e266a20dc669091e106c4cb93b9106e26721cbc8e707860e5c8e249978cce19a47b48a3888371994334883714c909be4cb826f012e1f3c24789ad140a199c9c28665091e106c9668532935b1bc4334932b0cce1bd49d08a7d0cca2a744d6808b141d29f69c388e70b2e3a0c8ec922b0059283e3338665265619a437a8a7d1ece068c29983b7076613c446883cf246d265e54f826f8f9e025c334848f0cca199c4cb8a0f04de281a54fc0970cce1994247858f091e025c54f848f25452a7e33386650d02163e54f8a05159114ce333938526690b3e10991b482370d7c35c40978236169c88a8097059e1f3c9df42cf8236169c0de82cf0da247349e580970236169c167858f274214cc8eb81bd093a216485d87030da2169c35c906309aa112c016852104b9475e167858f24ce046a523c3db148e0bba85dc6230c3a112c8eb4ff986d21b0c331865d059a19cc1d886b307763fe2167c0970236169c16791150e12123c87691d10dae2f0a167c11b0b4e44541674a47838a0dba22cca451ed2291a167c48f0b1e046c04b82cf2176116458150bb8b4e126c24791d11786227485d8b068f870d741f944598e164fca167c2cf27d90ce63e19052859f12ac34c90ed27ea11648e88bc311362eec13591a3204a087c2ee928724a60b3c34185e10b7e1be423e90a306720f629fad1d114994fb65568aa9154e087c81286732767177437c93b30d654ede10f83da812f163c08d809727ba169c36891cd27964eda83fd07f0d714ede9db93eca103420435c53b7a76e046a9f6c58f0236025c933c5a7274214cc93353cb8e124f2c87a53dd8b4e4e8424d81b310d2166c3658fdd0766188419484c108960b740f1834f00464ad2299c5a7087e14cc31193cf83663f729e5d3c1237e15840db8240a78303ec35c53b78b4e4452933c5a724cd4b2e29885370d8a) (ReplayFast.packedGroup 6 0x1d3e28e851f0e9e0ee2532c54102261b8a4f9c6c11f45265e33384c126e51f6e2d88667088e27dc26a84a901ae032c06a858f014e006c9be473786da376c3094025804a025c36985a5239a199c332932b0cd24e8440f848f0e6e1f6c369848f106e29f44f94737804a025c36985a5239a199c99586690a36166c0d193a1091e29f436991cd106e199c33286690e6e1f6e3ed91a28e6f2e5c7b78a6488b301542294025812e146c2d2859b036e068c9d0881f08b247446d28025091e47cc4cb93df132e123c508873723b547ce9c28665091e27dc25184f127024e5450893a923b643ac9ef4da5812e146c2d2881f0b361f7c24d849d23a211649d08da5201a36aa6d2c4471d76207c24791f31b4a4f7a8f9c4471d76476e41b8b269b4b169433284470a3615046d281130b36068c2478e7d1d762842897c601216709e430e4f678396021c26a4dab8cca06dc3ff936e8dc7387c3714da5a1ea405c12549978cca4d3c13e93a68e6f199473e81130a82205422684071f921426300827d0c39116604b881f08b2146c2d293a10b3606dc8e8912f23b6265c3ef90b30e6e27c44e189a1139609ac284925308fa1784110855b12151cde2d2881f0a36166c0db90b30e6e2c745108aed04d6266c929847d0bc2086c2ad893e8e6f123c2d2881f0a36166c0db90b30956068c39b8a6304d6169428d90cc8e6f40948d18319234a39f408981270a821064760925301c609ac91787370121265e8ed85f5012e207c22c851b0b4a4e842cd81b723a244bc24780251b4a274c4f889c3134209ac4cb9253084212cc4e585710bc208844854da5812e146c2d2881f2742166c0db802523b611648e8912f091e3d9c57c8b1d1442022c13584b9083210846d2854115da15c4122893f029e086c6d54f67812e146c2d2881f2742166c0db802523b611648e8912f091e3d9c5318b9504d6022c25c8419084236942a08b610ae209144c1814f043236ae05d8daa9ecf146c2d2859b03463d9a8edc097103e116428d85a52742166c0db91d1225e068c4fc91db21ea084c2b6898b023e071a8edcb23103e27e428d85a50b36068c5fa8e7d23af047c795512f8346123c50a912f23ae42ce3338709216643d28ebc9b5159e2a0c5639383043e071c0e4811305ca15048dbc41924a544be4da8a83034600945518ac721d7022c8d250cda4a6376c1b750b38ada4f041204f878546181413247df8cce10f47c38541009a1352012c7df094600ac012801f0ada0d323efc0cb0fbe43d27b7c08b0972072c6edc4190226150222cd1d108b2126c33480970b4a1b4c9d2851b0b3606dc40f848f10c2376c59188551edd376e24790b31bb627e44058f6ea167123c4658f6f17e93ffe1e683b09edf42e441590249bb719a49de44598cd2025c2d286d3274a4e8440f848f23a2376c59185f50cc64094166868108b22c9a7b3c21f1cfa047c2ee8f2b204a1be41eb4f2b8ab6262a6edc6d30a36123c35b82cd08b228449de93de942320dc5fd44598b4a146c369922b0d9a128c30280cb08b23f2235bd3d30cc5116635b83070177169428d805700a6150204bca110cce025c6ed80bb08b243b2519c66513ed284605d8459012e129c20a841323a248945e644599422116404b86671bb5284604b899908b1163e7b782dc88b3025c05d84590b1e123c50891d1106e2f22508c6651faa17f49c0861b09e210e4254458f8cca27dc253445988b2025c2c78709017647445088fd5091e129425384f1082a4afc8124a118cce29d22c7c0bb012e163c22c49a9a3a22c1a2c7c5f51faa123c8e88bb1177620dc331902517920b343398587254e068c28a938d0769116605d84588a670ccc9f24459a3a22f0a137c5b51ffd02ee22c855f04de025c33384a50dea116487a866901ae129c01582dd003e00a406a80bb091e14cc9be8235268a05549a881e48a67163c04b826f0dea19a405d866708b2129487a80d7094e00ac16e801f0052035424789a926fa06f411a815503ca068c2998a05112604948d089548a67468429949a9812e09bc37a8669017619943338459094a43d406b84a700560b7400f802901aa123c9be823502aa07940d191a123a22f822c7c48f012e09bc3348667094e199437884132456163a4cecb9322c22e2222cc09704de267422c458f906e163c508499d8cce26668ed84a688b3025c2478f2b012e09bc33384a70de21162299c99914651166209922b0a6509be04b826f13523d9a137c09708b23d9c38186cf04de123c7708fa513393de6212842316713d9e04b826f08b23d9c9a285170e12474456c8a01257608d49404f6788b2025c7b34f6f8c0242ca7b4c48f22c13d9e2478f2a9e67483c1b44f2ba68a4584771d1d117fd3b864f689e3a2c2278a769c5171d071094297445988b2025c6edc7031faa1abc35c907f09e21a5c25484150dd20acc31d499d8e0626725eec4230a5d14264d0899b13f1116628484590e12025c5ee85ad21ea376c27892ee9bb74c84254919b003e03cc96e80a7076e43ac1d94bdd88b21c2404b899c8a131164384809717ba4704278919b014a14225f7c05708a92f763848f6f0949116604b84591faa27dc25484f1270214ce24791d10a652f6e34090cc95a3068c9c34aa985520e024ceca8d0949116604b848f1552474422c899c95533f5424791d1133a))))) (q (q (q (ReplayFast.packedGroup 6 0x46fc0d189db1cfa241e95b890696e30d3441880bb091e2edc5fe8a5f13da28b45c9808b096e14045ae91d11673158c5ff4a2d8cd604ac9654a19869a20c405d8a190cd628b47ea848f1276474459c8b71072e492a5b8cda5255a1a3259ccb711672492a5b8cbcd16734ab459c4a2d976e2f5493189ec933b17f430f48318f9e0d3405d848f1faa20c48e88b71094a13c449d8da5133a492c3e3841f22c228b26d2cd6912fd2dc641886d10cd616d437b848f16e21c1c9258bcc96e3123c38792ad12762ce64bf8a9d22c22f8c587867906761a9c2828a2d8ac62d4a4bfcbad1b562f1249dcdb3179520c65db8bd50a2e47445ff85670a6204944bf47ff9cfa24ec0e345718a063b0221ec501255502ee418881f0b4a146c2cd81a3069a123c51680bb0ae22ce420c843d0ffe2dc230ac9d10f8e27fa21ec419087a185259cc8310b4a146c2a08113017628b42ac8a6f1aee30223efc8e7078647122b8ca2d1ff102ee516834d1062207c2d2851b0b36123c05d85710832111c22187df0fff1f1c2ac8ba28ae320c440f85a50a36166c51680bb0346123c2a0811316721ffc0e3821b1b4a3dbc2b88a6e9b4b2e8c2b9895a967320c428d85a5103e166c516851b0b4a19ac2a0811303463d9c3ff4a6585ce0dba3ffc559140102ee0d185a50a36123c5ff87ff0cd6111c05d9066945b0d34418881f0b4a146c2cd81a3091e28b47c08a6508322ce45b887c71732369451d4b71974229b47b789fe967310f473a900e945b0d34418881f0b4a146c2cd81a3091e47343ff8b390832110c51687df974229b44ff87df16e12ce641885a50a362992516d00f0ca62ce45168f6f139147362d2851b088e2992418cb97239a10f420c834d23a220c430ac559182229bc604826b25ee18528e6c5b123a220c492a85190a824734089848f0ab229bc604826b23e60db292ad1d11ff120c6418844723b7101c253483190622e5a8e6c55917d536ae2dd930c906319ac28c8dab106212a27fcc55917fd39d673a864d0ca62d9273acc070ca22dc26d5c5b10a821b4c065849909aa013497180a70272074c9398fc89b4b09ac92a4737888e1126335861a869b025c369844926421cdc224834d26552e5e2538831882a233a3a7c5bb0dfd0d3604b8449069a199c9b188310e9e4afa418c34d014a199c04b844910610d36012809708920d345cb920f23a24d625cbc6670da63e941a6848f0a3247445f58bff1cea161c0d192728e9f4c843a782d91f31112604b8555089127ce10d81c688934f9c22448df8cce44522b8c573122d112604b8025089215c42d2851b0b361b4c8e686690346207c24791d1174628047b78a6e8ae300949d58025012e207c22485a50a36166c0d191d1174628045958bff1cfa047c4c985711d8213fc5b947ff972627b47b78a5e8fbf13fc95540bb8176188a224c025012e146c2d2881f0b361f7c433849b093a4e844f98b970892130401687ff1b4a237c5654da58832146c369937123a230245378b73181a09ac92c47ff8cce06dc85c87ff06092e5e04b881f0b4a4e8428d86670a821354026932293e7146c2d287df10ce199c2238dab1d76150426a804d014e032407a87db8d2e1aca356c6010c350d3699087030da6199c2d88fa527aa12a40158029003e104c2b9834c804b025c2ac80970da6009499086ad0e6f16ac38490f50ada369425284a701ae00ac014801f0826101c1a68541039e1bdc33482dd076d1ab601286ad094e105425284f123a23f542478737106e498239bc02523a21ab42538407082a104c25284f11faa025c24787370fb616cc2a0935113e60b3431b91a30cc617dc60249f38cd20d5494083048fb7009435684a5094e00a406a91d1091e4df416687db23464d345ce8bf5172e16ec4f947db804a1ab425284f10e6e0354253802926fa19a420384150826025c247862104ce0bc435a86ef0a82044c9608b968e6f009435691d1012e129c209802b1466129406b82dd082a13c47ea848f0e6e239c3ed4861856a18f23edc6d32456476c9d4826b1ff11cde31b93728d5b47440128737158e025c2d8866726423f54369848f25464d8c37b88610fb602942228813060e1ab49b48259106e18f456a52a3a3a21cdc5638025157a025c247883715aa4a8c9928515254d4c9636993711ce94a8e04b87dba41e4ddc54147378fb61cdc0528667012e0094418d3630b624c8441888128e6f1f6c04b91d1004a14642d886d3091e39d4951937126e617d48d182cd27520edc13581a30e6e4c9441b8be6a6e720dc60253718c0a1b32951c5b10cce111c3f9854109aa4a060e983b68fb7025c2d8866723a200943ed928110c21d3c9515281891e468c166874f091e468c16690250ce63f54940841924a609ac99a93a8a6df01344cbc0f5014d1f6e01280970cce1f6c430874f132e4a062d892808fb7025c90791d1004a1f6c5f08bf5164644cc4fc53518cd2186a995c4a7082a233c04b52ef90020ec296ec1a307654afe2d888612547265c940c54124df4dd4933c109076d39d62d88667264248bc0d792671f32028473a52678b62471c016840709aa074c2a0522f876e3f641d9520f8da6199c2d891cca3f713fc2ed51f38d8a4a9a418d36905b220c23a7c51f0e9e4dc41db4da58b62199c36991ee8fe727dc3f9858e972f4df453ec2cd0cc5) (ReplayFast.packedGroup 6 0x114292ac04b0589488e2488deaa42b14548f9c6d124f9477624884b4a39b145c93b51c58516188a859d0b30c35440e30085ff172d42ce73a8ef2937f10e44df50679de619ac30d861d08723f7c5cb49bfa5f642cc5cb46ad9fce19ac2da89bf0d5a47745cb4097812e3bcc3359102812f16d43358097103e06cc0d78fe71cea187430d8439087e09e47e48b970952019c2be84d10752419a7f3c5b50cd602847f34bcb97d649d45f3497f92fe2f2a05dc7dd017539d60d781ab036618042ff8fc91cea2e5a8d4c46b0c7d025e335809722c33bcc881cfdd0c393bce300922e90b705545cc4097933e1c3c04b844b087e10e420c881f036606ac0d791031de609e45cb803f10b24cb442d4ef38cd63bcc85d51038cd617540688f8d1f9144065ec85171775419e0e981d1034201947c040978cd624ec2da866b103e025c3ee84ca812f06bc2da866b0da2025c26980a10c36188c3658ec7220136ae3fe8daa9ff3008c13282db01b136ae6d58b969f1b09e485d4f8184f22e5a4dfd3210995207e4df881f1f013e2e4178b969433021c25d481f8b66146c40f81b30b3e13bc50c4f81937e113421d8519119e27fc9178b970356034473a4ee18bee19d432f49bf937e146c0d989ff245d26fe46785b30a3215040a481390c0217fc4df8fc9019a39d62ea8ec69b670194035848c9b57033c16e4da583463f726b4cab315363e6c5614b99953a0ecc10181e0972f00b45b8c1af245d27ee4fd8bd8964b18041324a9d83c207940798248948f0c7c16e4a1f97fa297c9278b189433111c509c4070945283e248889293ff1b4430086cc93f730045ca8b610922440a4fac49119d127b628184ff16a9278e2fb86812446404a4edc6bd0776197c2c289d7859a275a4e8c2a90bfa18e23f9c5150d8a1fca4e4c665222926fe2d986cb0c0217fc9b5854092773f7431149078922479c16683b107760eb2383c1131f151b7610883b281771f3c05d86dd069a24ec2478893069a2ebc7ea8707120e2eaa4cfc6d1130f19ac7d2493b97723f5448387071769241e24792a48dbb0d3436e48938b76161c95381a30d821af433186ff11230b349f746dd903e156436e85b30da21c3c37b866b172d1fce9a985408dbb239c3f984a50dba129a3f9c4470cd61fcc47347078bfa35a431d84f107b30cbc34943b98d860da21d6c6770cba1aec37e40bb87b20d341d680bb120e276c1dc8707143e1ffe1e191a911cd1c1e247916114aa267c09589c9034646fc2d38a1287730d3405d83ad07b2241c4ed848f07721c1c44887ff04d60e5c7b292c514011ffe4fa812b0ffe2e6429085a70b36068c0e3821b130e159c6048a6d0aca2d92448cc07242a224a383c34d01760eb41ec890713b6123c49d88910e0d0ee61a680bb075a0f6448389db091e278c13589ed13fe09ac1dc8f65137d20162b18ae8877309ac19d8f9505de0b34043880527620ee2402d1d10fd2068c2c885971cea272491285f10c26108c2128804939304ac73e48058b2e489420a86cf0372164440289c913a227ec9b8839b005a1ba437688d293ff123c7b28ee093db48544ff893b16524f1c5d085a72759278e60389f5163e283c0958e7d0ffe068c9358b9893b7297c4f693f717e1241e5e58a4913b62efc1358907072e4b145e649079606185619d8a46897b0eec554436d86da0bb4043928887b31f3c247834d01760eb41ec84bd0c2a1c1c54e8891941e108c8b0934516a622441cb8b0e9123458419d83db044215ec4ba4707869a0eb49968a551faa123c38384f10d261a34254832f082a18ea383ca0f04d61fa4309916127a22f8a30ac7cf127512f61a68bcb14922efc13587cf091e2eb42dd85830d821af430886fb0d36176a1ecc34d075a02ec5db8bf11f022ffc1ec84230ac62d721ecc7cf265a2f521d6c707075a106405d834d091e0f6425e8891091e3bac30a44bd94be27b49e28b9287b31c1c1d68419017619ac25e843f089628641a683d908321b4424789e32742106429785370a2a04ac4028ced120d278e29b812b13c50f665e58a4913b62d1c2828a6d179a36cc10f833b07b2177c37c86a694db194c8074a19976e3bac4f64707875a101c05d834d14da19ac9ee8a19080e12a42788fd50da219ac7d2843f091e24ec6d28b250e0e492c8b0900f0ca62d4a592c407095213c47ea843f091e35a45928b7115392c965878ae9164a3e325b8c4c108320cec5b881130a6d2dc69f284f8943302ec1d68407143229b63e784a694332edc20c848f0cd612f426093dd17aa145c99f85349357022c6e6483186764eda1d6c83101760d342478b71075a22444d591d1091e28646d5839714d936ae50089d10c2a107c2b189c894334e142478a19025636ac10f8e7d039a068c7fc928b14753fe619d91e107b136ae50f87ff15e929b653787ff174528664cf89bf13a20cec28186a70ce619e46b489fa935729b490a89ff1742022c0e684b7043613fc9ad4891979629245be89db0fff140c04584b6875b02ec4188a1916e2169c33591d11b561b441d68891140204ac29091bf0346071c10d89ab13250eb65b880bb106228642d393a10cd64ab448383ad237e068c95b87fe9edf19e47b3c33b0d4d0eb633585a70da2201429084d5075a188a73aca01165604ac9f54dab8cd6169c5e692ad1b5636ce4488b029b57)) (q (ReplayFast.packedGroup 6 0x1b32155c3290b120aac04b91d110b3232c5364329865216241558097103e21645364a0990ce4732194c589012e0aac1948a09007e29b63359161035e0a4c881861b0c3a10e413f4867834647823fec11306e90ca6335910123990aae2c480970526207c43382ab176e2e9c5bc8907177219944f18329176a06bc3fe42ab90ce162454c8a6d05562e4a54cd1d117b129b640f858910ce49dc0d19261139347445ca489395f21774110813f12bd219e40f8589012e219c4e488930b762df48fd8b4693932bec5bb813f10b5224e449927d115747445c04893941e2cba433c81f0b12025c93b81af05261b44449866523da272443388ab22061b32433c517052614bc20c861b10ce440a4e4c9c90b1229b48e88b8c94db162404b881f139228241499277035e13fc3fe8a6d16263ff45864a6d812e47244f1813f12e528268e88b569393207c95f9276912749dc0d18893239a2fac5a98a6d17d1224e93b81a311261ff62fe86d1228e1b342918b868d5b2cc45138ae116aa27b45ae45898176207c9588a990b6a3f9c4e486ad08722dec5048ac314f62a9c506882f15662b142c481a32342123c3fe4a09a5622a647f385b513921ab421c8b7b0176207c6d58a09155a2a1c5578d6f14ed36ae9588a991fce16d44e486ad08722dec20c80bb265a2ae45058abb151229e46b7c50516b92dee3358dab076e06bc5bd8b9187220dca5bdd31104fd2a665c880bb15322dec54d4a99903e2e4405d8a9916f62a5a54ccb9101764adc5bd8a989ad308842ee4b91a56202ec40f84ab13fe2dee149881f24ee06bc73a8b7b26222e1e228827f0c3d2dee29186d11cea1b32149c14705260dda529c3a50dd127fe4ff8a8b25122a9a4ffc9ff0956294c19c8aac94a743f45078a9093ff2a2453c84ff2392159c49149bf82aa42fa05dc36713fe4ac405d497f8a0613fc5a448c192c22a945d7833b148122f602881e490b72cfc4b0851589fe472205dc0bb036627fc2d4881f0f9e4c1c2c48ef3244a48bc8b08529003a1bb46b4885b217e063c37440bb918226fc4bf80bb13fe145440f88bd0346158c449c893170e4b044f689e317ca294c5aec6771ecd224e44985bb239a12445ed8b7a8a2b25fc05d89ff0cd645840d18fe7103e14545ae8e750c3641a49124b5d93c62eaa28ac5bb260e440c2c28515244926fe9f389fe92ff02ec4ff897f118327fc46085630bfa489440f91ed0dda1ba42a2863b10020de41d848c18bfa19ac7f388c092ff4f9c40f89bf117a068c4bf91cd17122fa45f18b0f14aa140c7b749bf8cd63f9c8b089bf087e39d430d49bf8cd645840d1881f12fe47345f48be3161e2d4c52a864906763e5c35285051add24ee19d86a4918b0074013885a8c6f0b9425c40bb8c6e02ec4ff881f117b3bcc7ee922f0c3e0074015856308a121ce5bc8bb9120e2e9a425c491106d18de33580bb22c11626335893b0896419a05dc9ff072e06cc0d781a313fe207c05d85890c6e4f9c4258a4f16122f5c5c1833b0cee1a9c28085631699212e28b8f9b10e6278c5c891f3117a1bb4374839d109522f62fe92ad0c3a47b421a846704b218ea425c5171f3614c409289568c6f2e9c5bc8f9b0922241c3608837177219745da86650ce617f431b8ebb269e158c234914c8b132edc5ea8b930ac60aae87e8b5c817727fc05d866b1fce16d488a85890556068c7c091a1091e22f44f187fd10962c5c88188c1937e4ab245ec81b2206141c30d47fd8b6a278c19d8f8d0bfa22f488142ab918a440c91289e30a462fe45cb82ab0ffa18e41d8833120e116262da866b222a06cc7f381a317aa297c4608b1917fa145c881833b0b12123c7c6c66b09a21874043826705dd02ee05d8f8c9f0306cc7f388a3220619ac30d861d08723e027c6c81f110e3f9c2da866b035e132c21c8f8d172d35a636e81e3255e032c1db80b121cd27fe04b877f836648bc29089fe8caf1484366458f89de128a194c3b707660ca42c7450788324cb219cca0f152d0cd6553851715862a6c6b48907034649cc5624097812e141c8e8877f171a2f6440f8bb114b22fac23788b7116618244f18be723e6145429784191d762fb428186770bc2176c35386a303e216f407583350672195a953c2a30c7549ae0d1924b876e2004508c39920011dfe3bf85170a62044c996841924964a9c5ca8491120e284475d8c00a4974cb45ff8ba3249616ec46e477f903e49aa38bc2510e2e1dfc16952c193c62c325c3c9e3170d4a9e95392bf83464732951c665269d4a2e3328622954b08841ed45078a0e025c552928b256e4a8c55e52b78a2e473499685310346106408992a79de63f749178621003a1bd485f52a395322a2420f8ffd0a5e485455b528b95362a2c944d0fd15652a9640f8a97150e2a94553927d8b7647ea880c1a322c1141e04b91d10a0d2f2e092895093f72e548808bd91f362ffa283c81f24d6141c9c387df03460e544fd91cd171a2d5c4bc841f2625141e40f926b13f6141c4008bcb24ef3bcc7ee922f003a00ac228861ea17f07840f280f301552f2e0d183af239a2e345898b5709fe472485f89788a0f0edc1d881a3077647345c68b571796107c28391f293f7207c5ca8b6122022f645ff841f1f3627ec0d192738cca4582935cbb117762f345078b80a4c3145c7cd458f8b1e0b7492cc01d0056) (q (ReplayFast.packedGroup 6 0x12d65c28563169e13fc2b38e74874f2c7c5798a0f16150ce640286ad074e12d440f8339141e4f9c4ad8801073640041c08b3913210ce619c93e717410ce62dd83391ad2159c48843398b76158c2ac833904d6266c92985670bb6177423e822112810ce619c8a1f1509207e40284b50b76207c507856323f62ba240fc5630ab2285c57744b5874e1ab44028f6f096a207c42d8563144e14548b0485b9ede1ab448b8f6f100a1ab41d384b5103e158c2ac856710b63a5413589fe903f4f9c5c544b594f22bc45878a1d04d6158c5708e9509690e9e40283a71126207c2ac85bb1416295450789690ac643f44a64a0b9ad2254c2b1851717ba2502502c4911409207e7b786ad103e245e9f38be8903f3dbc40286ad074e156448b88930ac6207c42d49db8226099c1bb4917922a2e2a449c6ad100a224c2ac891715ea2c0c2b190fd15d1245e48b84911da6158c9c98ade922f2bdc48ac70314a5224e7b7880515e22c3c2ac8afb103f10945c892528d5b025c4028f6f1126207c35685bb13b6245451d85030bbe088448b855b23da292248ac91504d63e54166895b8b760ec41db83bb03461bfc4a2c6bd0b0924562dd929515411ab604b8f6f100a224c40f8bad06761ab45c48ab90a0609ac7b386a90fd219cc3278be316a622be23393348d5b1a6433b8dab0ac61ab240fc8af0b761a644ed881f0bb522be5878a79170e193c8344893900a3dbc1d388930ab2251445789151476245c28182211f79245633b8ce91b5612442b18a22915f276c6b3822112b625a43fec517084a0e443fe85349127156483890b311263b4c57a48938cee33a46d584910ac62b72402cf6f012e16d446f880511262c845ef85bb1ad226242ad9101257e2f02449c567144a201404b8f6f112622bc48a8a670676282a48ac0971ede201444988af0cee2a044eb89150aae2912540c097115e19dc19d89d70ab22a944b24a25900a025c7b783a70ab2224c4578b5d144929562dd8d6894a319dc4ebc5bb243a275a512ca45177e0cec33b86a70a0a158c5a148af94a23e2c4b84893961616ec804856315c920162b38f6f0b6a237c40288af11262894540852b14a92a062dd85b511be15646d24a25927a2a042ac92831609224e2da88df0ab20e9c7b78805115e16ec5128da5239a068c4494da59ad225aa512c5b511be15647b78805115e16ec58283a51fe636941b948af94ae2fa44578abb04d628945e2c56712ed28962ac8a09175d22be45786cf074a0dcc1ba89e31b8e2f94460d16d25b6148c8878603082d20162da8a25118220145e28559149247340d1910111892f164ed88c0900b23042dd8a25100a0cec98689db1416156c5e291eda39a068c880c39d200220041db4bc5978a0e749f14a0b8b6a15645058a55a39a068c4624a0b954a25a24edc5bb0bea19dc38089db0df523065128f6f1182282c52a8677220245862b38912a2034404520ca412207049445c51018aae36ac51348c18ace2302865cf95059a0ec47c6c3bb249d2306402833b144a16d47b788c11f1a2a944ba4f8d8cee3ba4812906704d6158c54448c18b6a237c2ac88c0944b20147b783a70ab225142dd8f8d144a35a448b4a25900a15647b783a7128a3e348658a490cee36ac2b18a249f1b0e9c2da8d67042608848808f8d239944064b48ce90722419c1338372928b25145d6ca550cee36ac2b18a26928b2eb46b3822112ea3ba42b18944975b2eb433b8dab0ac62cfa865c5f50cee275e2dd8701239a197c1dd89d6941304941b748059ede41c42dd8a0920122012504c5591ede41c42dd90b30cee282438050b3960619dc6d5907d8ac62b7a838cb0f0cee36ac834c56315c1419e247833b05de021c929841909993e360d183b703c60b3404391bc9f170cec5524b5d96ba41da5c8c26717213e0620c86129ef319dc5d3436d84d60db270fce1f0dfd3dbe0d986cf1de714846b7d271245d28ae09e80a103c924565158d6f122939d68e489709b57141432786a29adf14148e44ba78bea197a5c3ca1d13362c2a5bec051172d2316462922e96f70074013815496ef01ac8654b5d822622fa59cc221236912d627f8421096a494c247826b14362874594c5b3036649fa50bca171ef24cb250bca1715ba287e211932c942f43f42488a05142d23b621292bc91273f745c8488183c2078c42cc04d02a9207e594850315e91dfe3688656812f1dfc04b45898442244a298c38d06e5025e8e880968557145c298811301770e341ba4097855602ec04b8b38866b287c1dd8b770761025e155889301760aac5ae809711da162405d8b5d17d616ec5d19295182102ee05d8335103e2acc5368bd8903f0aac449833505562d7404b8b8d14b222d440f858917d9207e33b85031ece40445894335855602ec44083351fce207c42c8096903f19ac21f861b0c0217fc5bd8f8a866b22041558335012e2e544658589120e300219ac81f017629b419a4b7790020e441c0488191022d74808809691030aac4408893887e3f9c33590b291030aac40f8b5d012e22045c0889d092233a42c48bce91032d7404b85bb0556145c4498b770b123e8c440489396ba025c2dd8ce90922224a5bbc5171f462e925aec5630555162614991030cca49cc98f85890c392d1e27784a494db0e948dc4589835e41f2155c589012e404415543298a46) (ReplayFast.packedGroup 6 0x25c1b686d311b21ab45128be1141e2e744f185191456301205dc4950b66231405d86c513ae297a362c95b092a289446280bb0b661b4c28c8907149e206c52486c51ade068c7cd8a350aae471c5148ffd13b62972524c5191492155c5144a498ca24af46ed836a920f125428c89071189256e46280bb066a298c4ad849491e7180c4794a458c0a4a9a51dc07b058d28ae8e38a27a4564dc40164a258da6146c0d98d6e918b47444624a17886e1502462c0bb066a2b1c05d833506da052c1bb85b311961ab44624a0586d2068c80140bba3a202ea4fdc3930f871c2c3e1434f8d5a06cc29087cf0b520ecc917859f0ba617441e6801d004600ac251834f01b1276e9159371172d275e28c87f292b71464483c5b30fe502ee3ff80ba8fe709ac4c840bb86da14642ad89070b661b4c19a80bb1ade068c0d585bb13ae256c2c2880123b20ebc362838905ba019c06487f306d60924887811316fa079a4ebc5bb150635a4497499186de0da408986c31f021502483c36d0b661b4c19a80bb0a3235bc0d98abd14b22fac13590cc817712540a580ba918b0a1c13b86d510e63e64887854090e709dc143802c8f830aa430184650c751e967ee81cf06e912568e8836c878f0cc4196863c87470aa4508436d86da0cd404b8bf5178630244f18c05074627ec5f043a38d5a23640d985a907660edc917801d00561f3c29086dd0ba2167c6b7923709461b541a7436d87460cd41b68a63120e2b1c1358bff0bea21cc4f1925317f6108c4738b61059a200432f846727b10e8e19a836d14c6241c563826b17fe21cc0de8b1d078e2f641d192871d2a16d44f192530832108c21487c1059a0edc0d18a16878f0cd41b68a63120e2b1c1358bff10e6264474a8b9486db21cc1b68495066a0f1c3d28a58878f06cc1db8fdd245e20040d983b704c600ac1d983c70b521f3c29085d10b3e3fe47f484a2892b0db44398907066a18fc24a8beb0f4b2b448e64495866a06f447382cd0f4a276c24a47a5a70e068c8e68abc892b09ac9298429083a108c2fa91a30cbe484417486770d060384047872f0e721d5c3d287b3092a14342dd91cd0bbe43e41b7463f83664e1a1b6c873120e0cd4462836d142a29bc52c8a0f13ae28fc33986810b6a47349418a6b034624641d983b71fba48bc51586ad079e2004131834f0c7e11ac7fc436d866a21cc48388c506da2b645f59283239a49ac4c9436d866a21cc48388c513c6276c1b68b8d173e27ee4eb91cd12b619cc0d188010c72098c917436d866a21cc48388c513b6278c0de836d0346473455e8b1304d6266c929842308522d5c3e082cd07620eec7f8856512f11f0613592111f2a0ba432c80e1011e1cc43e0436d866a241c46286ad076e3f74917880106d9276e5078e9504d62af21b6c5f5076e0b3432f867307660eec131801d13c616d41a783cf1ff2276c2dd86ff0d7e0db48d48f2893b746a45f348c5920e16a40d9924b1189264648386ad03660ecc1db922f003a098c4008fdd0b520d3c1e792d31ff1241e36a8873066a276c50289071fa63f740d18a25180226444fd4a259fba068c19a890717b22ffc4658ee923422d842478491073e09dc1438b9506ea2e5c2da81d308661332502c33513b62ffc5318873163a28145ec83a30b6a14c41338fdd24a6068c20c8a17a342123c8338c010cce132a505c66709a9276e4ed8873027e0cd45028a0b16562fac52a899294170cd44f18a17239a068c5054a178daa22d45f3838d06e60dd44608dc694173f742984a058daa06cc77949ff8b7625e2439c7ff10e5276e1e1838b114526463858396920f06cc7ee8fd290e70cd45dd8b07120e2ec42dd88731ad225b44ad816b100225a61d78388920f0cd40d98873979a0edc91789e3059a20041318bc920ea2e9a42dd0790a15207e2128e9513b614da402c2cd174d1ff694386a505c22e9a3c0c30d0f01176e077869f0626406a25aca7509950e8e5ff8bd914c628145ca43978cce3e9219cc42508462cea19ac3970672025c19a8bf107462e3c7b78bd1120e4f9c5f943a38672025c19a8b150b6a237c19c8097066a2fcc52d8f8d0736228a19ac397067212d47b783351726176c7698bd4866b0ce425a8b1914be0cd456185b511be2ff413590ca866b0e8c25a8339066a2e4c7b78bd50ffa176e2ac8bb6866b12d419c85b511be0cd225ac5db096a3dbc19c80970ab220145278a351a2a4cb45214805900a207c5028a9b04d6494c21185631665207e5599183170520165bc8aa704d6158c92984211681176e25a8f6f067215641c8837306ea099c08992530dd21c0c2b185db20ee21ca25ac3970b6a237c19c84b514c2207c2ac8a42896b201419c85b511be12d4562885b0ab22ee242dc26b11be494c211856316bd12d640285b50672156446f84b510b609ac5538ee9122f158c54544b58ac612d2451d2ef0701224e8339024900b16d446f8f6f067215641d1880514c2290c40fcee90ac628a2402c5590b6a237c40f880516ba2ee2402c5b517224a1c327880510b7419c954481f8d9e228c1c8837306ea371c291922b13c62f4a402c56315c51ab60138b708bb72e0c2108b4c896b2c6c53d8ae30c9e266a19cd2b106710e8e1d19292874f014c89a4339812e3dbc4028339074e12d42dd85db141e4a549f38c068bb716ec6b4856712b1)))) (q (q (ReplayFast.packedGroup 6 0x490a865c57f09de490a859d091067d427e20084e108bd422e0188070a103022c48c5075803600a4229501d81060c34170901ca0e3070401d808ea0d31e5c39c49eb8cda186a4dec9eb120a08844de506781ee08041244fd1808e3f42832c04702a940ce07b8248a01318a4978877b0f1e1952801d19f08be28fe0078015203128f620a859f0b36187c203858e947319948f842c1a5da0b0233ec669060516f633e85bd0df528de073930f00e528c602b90d905290e461c88a23a3a228fa503c4d90a19245623393c29223015c14a439187361ba41c88a070dda1c0c51e85631446193c3248a3714724ab420c85590ace28c49898910826700b40998374902f048429b4391a00628fc1c8837306ea014c48a8a3d102e29b451b864f0c82288c51c87c1055221cc6e28384a0070e348049003147140261c6881705520e148dc8a370ca2288c3e0837302de21ca234c60308d218ea801c643237228da7fec14b06e91056365859b0b3e10542c74ff98b5244527f4c4ef09411ede2e281a70eb21eda7c6c2a905850e2e1c583749f1703bc26e901c9bb717d46ed86109f03015c56e4f758c5a18a47a84f19861e3c627b7c0ef21853ce60e981ba9e6f017484f4f2d81de0d0428687b30f153ca625687e49de707ec3df4ed389c2100422e4e7587ce1bda685c1fb02c527368c887ca91971694685488781ce01ca42fc267058d13ee274824f09f5088e072822320ca01c2417c443263d1f8e72d87e30aae217a3f1c887105e4c1c465885f0aca27343f14e5b871a4bf272cc17702ea349a70ed23500e5376e5d38267059a0c0a6e3c419091936fe26d8dbe9b770c4c6dd4ad38b722b4a507c0a5141d207e2d4881e9b4b19b47a74d9f8cd647aa69bc2111a6d357e0708d9e95eb168c57a41b18b5206c2284c66d0a11351e06e8d5e9a2b018489844cf80be4d52266c4cf0dea133227dc62d211613ea683c47f006e01c20aec1791b7e11e43a8815d002600148c44ce9810240ca603c0491fe9299653283da97e701547f0815097e30a149a74bdd808e01f25e9c61b225e10d25dfc05508a12eb616b83b497430c9492f4b97a1021aba5c9c0d301aa1a4a5c8c2890a61033e33280cf164202941429340971f05bc1c24b8989c616049974b87a3a240325c2c665089647125a1c0691421033e332912f0da22c841428355269e188c30e83090bfe01445a18a3522d2033c010818696fb03c4055443b8bfe10ec30d473581c21cd24edc5a913b52de6311861d0bfe11425b8c66516bb11348e24b538476462a5a7c6650da228d25a1c70b0d71276e4ed859f2302082c06c4b218cca1b4458fca35012d061e2d98f99030e00b258cc10b03c92c0e06490d295f701540aa4af7805a06bc1d94af58b8e46fa579c44709a92bc621d851d0a812bbe332861c95d3294c3594907835e04dc0f241b18362241a570ca530d6121ee01e887a95bb101c0164ad9894e17fc203862095a7138c7ba4ab988261282559c3bb07052a960b88384953b0cc434b4a8589e611b2540cd471e6e11d479c40cf9f9200b406787da94f74ba43594a678b52299a53ac5250221299e29481b114ce163c2cf4a678b52276c2cd84a303623f220d6c1ad0b35061e09c81af022207840c38b9894c300d46da4a5f84fe04dc1ba4a5d806601c2087c385021e1b3252dc61d0bfe18041bb8a55826e00b2529c0c901961a5a524c0611c39287e50f8a9c946b16bc8f74a2b9dea433c2ea4a29814a4a32512c10b0d9908c606580d5049108a61188228943f08140f04a0f8b6a45fa4edc5a90b31275e08481e28d531404354495b8132078a483c5290b3523660b88552918b14144f68b30916b16bc96147a58f4a0dca24ccfc1233612647e3489d9cb6341c23c8e589127190c3268ad28ffb0b343fe481f8366167a012c0250aaa025a3fec48f0cc51f86535826b15a91b16164925b05851ab63228c0e8c6f025c25ac70d04760f0c3f04397873e473a012d1d100490db64398372869f0aac04b4335884a0db2012c097004a206c155834f072e2fac28b8334872f009440d834f012e157404b82ab072e3b4c50f8b3c872f29645c68e9504d6207c55e434f804a206c04b8a4d17022f341558bb1092217d42ae8b4b0842198c31b92528557171c3e7402590361ffc012409b94e209ac56d4025812e0d3c012809b17d64cb4211855d16e5026e1a780250136025c333870926920aac2d7851709690aae52c8abd04d60e5c7968b568137009404b809b14e23ba42ae8a2e81370d3c012809b012e16bc15586ad0a2e14bc21186c50aba2dd2362c6770d891ab6012834f157a2fb413586ad072e2d5a356c42325c10e5e2ae8096855715745968ee915d9026e15586d50d5a025c2d788b5071a0dd41b98fdd10e6074c96d910f099900961a78bcd113a293404b85610aba2d2c3fe8bcf0e12199c1cb934915620094135809b25da266c322907f0d5e2f24449868b11460f3c06c48938d720ae4648848318391ff632786770ff9206e2af8096835706ac36e44b58cce14bc20c84b48d8b224c297860d0ff900963338fc1004a13bc8cd44958c9e1ff21b6c42316790cd65e68e83174502ee32086750ff9025e04b80bb066a0db48e88bf486db025c05d836d066a4744604436da3a20db21a7c1b30a420d3c91783b70daa47621b6c0bb066a) (q (ReplayFast.packedGroup 6 0x36241be8d971af644241a1939d1af9412e101820d041235fc8258d7aa7fb4e646c553fb890603a49fcc4dd1e6d4fce2d58540a7df1d4468553ed8a9a363a9f5c45f19c942ae9f48d8686874fa41a1504ba15635f21a1d3eb1b3233940728d8b03d203540698d8706220f4c825878906861a6434953eb99ca03946c593e91b0e1a744118787247e1c9c8468d80a7d30acc6c453e58d3a0d0a14fc06b01b20cb41918d831b0e0a7c2418d92a6a70c7426b84f309da36546c98d91090603a43dd85bf0a21448e0748f369e4b11ec3158f24a01313641ff84969ff70ad49d48d8691fb004422fc2b71b1100466cb80f71b0623f40cd8fb90022363c2448ffb245a496c6c2801f005e36049a98255201100468918d951f72363447e8d831b2e03dc315847307fa139c22f87a120a2409c3d78d731b0a0cac0088d7b21b613c46c98d912776361c07793558d42281a008cd831b2e18ac7dc8d8d08e60ff48918d9509ce117c3d090270f3e1d4414e80111a15402697486251ae61dcc38f8d8904e20afc9aa48fd9f7236649f28d8d1b2e360c47e900908fa364a47ec19b1b2e03dc92d84891b2623f46c753e59b2e1a749e050099b024d4c80453e388de120423684051b1941661ff8f289ff713d407b8065256a0cac6c580d921b60c6c0ff8d7b1afa41643a990271df23fea9f0cd990df24f729ebc1f900be4c2c82987190eea4f5a985c00b001a4c2a88ec69f22394f7e27484eb1b1e4f762a48d94a7b335ec1bf8d8a9f5713747d54ffb9ff636029ebc0110535431603290c483df07bc18887c4a7ab020c18b9052a463443c91853d39b120df46bd512380ca03dc7dc82051b1a15246c78d9307fa136c2388d9711fa13dc06c830b06560cbc6c291231b054f4623b8d96a797117c9e4c62b1b2d4f1e01a93c381d201ca32ac65508bd23f67dc8d8d07fa3664344869b1b0e0aec47e53c19b0e4eee15f8d88a75b03bc3508510a7531a246cb53a788f211c46728fb91b194e8e1be8d88a45313a423048fd8c4e36349a984732452195647e8654a49713bc925539d83fe35fa9ccc3791b114dd60cf8d888f1f16547ea429f8d3a18a4187829f0ef619663c791d10cb13f6634e86291fb2020c040929d9b0a0ebc6be4fd9861e018480c901b049a095416f8fd91b091ef631487bd26e93fee15e8d888aa335ec2a88d949b770dec6c447bd8006003494e47bb810a136439d4689a73236ec313847706261a7c07784db00c64e7422f87a120a21eec3de87af0caa19643448511235e3fec829539d8d3e0c4c077862708ee136c031800f08c21e8482887bb0f5e414c32c85111ff70efc2df8ffaa733189c23b84db0f0e414423053959b0e0c4c07784791a7e360c530ca61247f0abc6c44a619b2e189c5308d80a1074164841923ea55f199c957513186e60dd402981509bf744c46fd53938a8a1b32541cb07138604ac54141ad8b5206b29c7c5b509954e369c68e210962364a9c6c4b3095a36429c5c3fd24514e0e6718cd70c5a32829c0c54d02ee318a9bbc05708ad4b8602886d10da64b820abc05502ad4b8620392e0940f12b45035375863a1cea9b9d3730c5218ac66c53739946189c64d5079a0f21432944c05125114dc6203845493b340c426789af80261172482c90513b204944d74f6d88f23db29b5c2a905914da62da81e2a6c708640e3536186aa0a527d2c66f1f494d6e2578f669bc711ec6f15359856e18ea9aac2e11b0d4d4e6c0860d1b194d460e08224a69b14fc22a50bb8cd642ea9a4d21709a14d16334911499fb16c42238cfd1b3d4cfe995933585b20ec2995c02d03720eca992c6d30366078c73a83b2a6470c1c07a80a8a643180413e8d9ea533193c94c436586ca04641b548939866224c66e531d9306140c4af507ba0f61f22988d311156149ce36786d30daa2b6c9398bce959311e423f8ac8a5e31bac37886b8959b190c4c64ac9a5e2335a449c47919ad191e4498ac90c8e2b32988c42515454c3e0de9198a5f703a40738cb28c7342d431c52f78202057a12bc24f04ae0da2860d0c11da54bc6668805725114bbe13487e8a5c71e643c84faf89b63ebc76952e18982115a8ccc0e31da612bc8cc52cb8de61b4436984072486115c2ca88bca58b07e43df4d0781d2341a960c25b1f014ade2578dc8a54f012c88b52898da21b4c88b4fc581aa1bac3788fc4a4ff1b4436786d3178d49f63238988a4ef24bc135898a93bf277c09289b4978f2f0c5e78641179124563638914977b1b443698bc70c8e19345de4bc78da21b4c5e08643178d49ce0928994a4e3263c0928ad4a4d703d40f3525f81320c22929c3331bb545be369916ea497104c2c984a8a46b476416e521d85b20eda89dc01d227547ee3368308a3e30a14336861ca3df03dc1214ba189ee2e8236ec20b0db947b62908ab8a39f01748e751eb81ce03ac0778d24a39f017c0318d089a0707cc0f58d02a38f146c0dc9360a3531b4c2d286f696fb01145be51358cee197a5f8c66d17e144c68d49131226946fe335862282170424085859aa37316cc2a051a9838a44d220bc49d082d466e18790038c56400a69fc4e91a7d462e01b83ff09624c748c4c0dd00e5460e0f780ed0e8945862dd89450df544d66d681bf1b4544c60e18e6ea2030cc434950d98b561b4c96150cf804e053a866c4ef0b2a) (ReplayFast.packedGroup 6 0x4e646c140b5805202d46c7845f1afa1cec26b84e709c236546c8859509511cee6c98793147e360c05a8d8f166235ec39d87551afe07b453a4755816a363c51f8d83274e00843ad8d990eaa36545d08d8711fa33949e48f188eb7364c05a8d8f147e360c3168793166235ec39d875b03da35fc47e8d14947f2cc46bd873b01fe1e4c5308d99147e1c640fc93fc94c3364c78b8ce5016a29846c74f17816a3fec6c74d0b8bae142a3aac755166235ec0fd845f1afa1cec07f87930e32020c0b147558eaa2cc41c14755816a363c07f8b311af6342c3aa87a31e2e360c0fd873b05663ca46c3845d2212003c38c4f29856e365c23d8ce49e2f1e4c78b4a3f88be35f40148085147e364278bcb311af607ec05a8d8f0e7629d69e4875a947f13c40dc84a88eb7467c51f846288bf068c5988a748643117c6c14163875e361205acb311af61cec07f80b509ae13cc2768d951b22364c0fd80850d2e1c6205acd9327ba1a5c01480b508da18942928b311af61cec07f8c3703f6137438c930b0c66360a05ac1630ea21ca42448ce5016a360c1908d87090a3c5c6c6432180223ca419090b527be1d6a05ac48919ca058c3a887290ea6409c237873b110e3dac6c380b51e513dae237873b1ed601ca443c8871ed7001c14c4163966235ec0b181fb27b9058e5988d7b01fe058a794cb311af6017c39d80ff1e520c8c18f8d8b1b0a07e404190fb0f26414a794cb311af61cec07f80210022036486280db01f6364c6728d7f02f207b40ad90310ea2000c394840f00e13c7e9f48d828eb7366431a875a9e2f463c6cb4dbb8a96365268ad3a71a7e3392598cb3119d336ec6c54b31821a478246ac4a90946169c2cd47bd89ba364a3c9c6971b2518ce31986cc8e771cec9f48d8706224ff23bbc1631f963b4a3adc35f0d211cee1858021004e00446c1831d061e0c546cc8d871b0a1cec06c82dd217245f239dcd83063a36642788d9109ea363c20084f71b2a364c18a8d850636362c06080ff075e35f446a875b20a24f449e545c583fa0dec6c544cf83e23eaa1a1c629063a0a6c3bd87b326a50bc628584ab04123e9a107c3252189083618788fd1afe03ac27a81ed00c21224106862508da485c2a483fb080a36446ca8d8d24d249443c887e51b2d083618780eb03da093c14d8777204e1e4c2a48d9509ba4b7c2ec80851b223f54104c57f0b89030e267845c80230bc439d8ce5002211bc6c980c7018605cc03e804b1b1a11f46cb40c39b261cec67288fd1afe176426e86970686360c03081e9041235ec10682071b1635f418d808101861d9c68a82268413364c26e873b19ca23f46bf801108de1a5c1078d8f0686360c3de82091b160c6c5988625242e36440428f6a8f7b1cec67283431b061ef418793c08f7b35f46c984dd0d2e33a239dc0111b26103e2418d968023364c00884dd05e3365410781698a92363a008c73b19ca4dd439d8ce5041e363c2448d93002235fc78b8d8b042236542ec869702d21ef41a18d8303d2031c92d807d1b02012c1278d8d20320c746cc8d97081e0bc278bcd930d2e05a45984d1587a64f02598c3431b06364c34b87bd03d20c6c83047bd9b261a5c1a18d83010202e46be8207041235ec9eb8d8a8e7700446bf8d930d2e1cec0408003001635f410382091af6362c0bc8f1722f11cee0088d7f1b261a5c0b483431b0607a478f873b1b2a0c6c18785d91b164e7403a87290ece0f5411340119b261a5c0b483431b0607a400881ff040633946be8d8b01020c6c39d469781d203b485541698c4a083c6c7869719ca12240b4440f841e363c20683431b060c6c6c5820904223702178cd930686360c03081e901a636449c683ff0a161ebc3d587950f8a3ca418a830f1b0236146c3825b05e20b720b4c8fd1afe083c6c78d930686360c06a80c708da485c00f8405081e3644266807d010a49440b981691af634546c58209042235f42d08d950b022cc234bc6250686360c0f480d501a6365c3de86971b31083e1a18d831fae35ec1068d8b0636364c1008d7f01da4484672847909b61c4c3168d991b263f5c6bd82011afe03b41038d7d010207a41a18d8300c208346c5831b041e36548908ce508f23eac34c90d6a2430d0c6c180611b263f5c6bd82011afe03b426d82071afa02040f4820d1b160c6c8299051018e44840c4807d009636349ddc471229d44866c984db1fae35ec1038d7d010207a41a18d8300c208046bf80ed041a362c18d905320a211bc2458d97224236327ebcd931fae35fc07684db0686360c03081e927ca362c1048d7d01024fe49dd905320a24f4423053bb8686360c1878d871b263f5c6bf84db01da05749dd53f986864f246c153e59b263f5c6bf84db01da0d0c6c1831b27924f5a7ebcd9309b60d0c6c1801103fe080c6728d7d1b1603a47eb53bba77633929cec203041a35fc0bc8d7a8f7b0c743de4f1f8686360c0f4820f042208146bd8d8b1e3e35fa1a1c1e9068635fc47e81ff040a080c6728d7d1b2a362c0408d8905660abc6cb8d871b02039c18880351b2648fe24193f886874fac1a181e902f203946bd8d89041a081c10782af0566362c6be8d951b2e36046c38311010200d42a68d8f08f6139c79b510981d6039c855cd7f11fa3392825c31327c90d0e91f8d812156117c672803501ce01bc391903f2096))) (q (ReplayFast.packedGroup 6 0xc863368620854f10642478a0e853f00b47cc843723710a66337809684bf1bbc37684ca84b319bc514420d89ba07f43e24169866248ca0b1c1091e710586023916281831bbc0f340b781da457a05acb67111235245ba400d80a22b72005c4c120ad00160068f1f1b12002c0608d7b041a339405a8d7f02f2001406d80b71b024234391903f017a058205bc00b061e0ae46c340b5800a03ec006cd8700160c446c5830f08bd002e0058d93001a34546c7400d89b6364a005c00d1b064e64005400d801a36041279125001a36041068ce5006a03046bd800501b601bc03981791afe103c926400d818235ec00280c5041a339405a80b702f235fc926800d0e4613946c681630ef6409c3d18169010602146c292c11b2105a61068ce5000a03046bd81791afe493406d92df1b2a15246c7847922720a6a0b1c005018235ec1068ce5016e05e46bf924d001a1c8c2728d8d00ae0a641068ce509ca363400280c5016a0934003802d053610146c7400d8016083467280c11af6001406d805d207600343e281f3203e4a72006c00d053102de00580c11af602dc12c81f31afa05a4391903b203e058a0b4c005018235ec0f68d7f249a07ec6ca80db041a339403a93a702d1096612c8d87018235ec1068a4919c902de0608d7b000a036c1068ce5016e1de212cc0c11af6001406d820d19ca03ec9a18d7e801703046bd8d8b03f2001406d80c5041a339405a829f1b0609640418085001636146c8825f054e36347c08d81064249346bf817922810c860058003018235ec1908723207e4b52190c20d19ca001406d840f00e50a9e12c800b000603046bd81f9000a036c1068ce5054e361c07d8d931afe11fc0bc874a854f09640428d910106361400580c11af607e4002820d19ca0a9c9268d7f02f2056c3a9878d07810a9e00280db041a339423f82a70e561cb43c487b31b2e1a84286834109560b7c46842a7841a13946724259818235ec0fc800501b60834672805d0f8a1c8c6c9825909ca363212cc0c11af607e41068ce5000a036c06280b5186e09646c08035081e3cda12cc25924610a7e0608297071103060608f1f000a030407d8d7f1b2615342a58d8f1b2a136c0f8829f063633a2060d3ed054e1c8c6c393a31b060c3c9e4854b01823652153cd872746360c6dd830f041a339400284e7053e07c46bf924d274e0a6c443800922d61dea14fc00501b629d2060c4e70f32001406d820d19ca0174230846308f2003c926877d0f8900463128460800b0a9c6c78005002213cc1a18d94802303046c58005054e363c035820d19ca00441908d7b03f636548a9829f1b31030600282a7065a363a002c5511b0a0a9c6c7806b0022001491b80d91b160cac9f04005818200146c1830f22120834672805d064e0a9c6c784ed1b2202146c984f51b321a7c80d82df01ae15446c28c370a8a48d22a8c327018200146c191092051139601b847f27850cb60fc81fd0aa10a7e14f8d96864f0c9c3de8d94864f0a9c0b44321a7da0a9e6c980c1000a360c187820d19ca442423c84db27921c4a002c0c1066608346728005065e36646c982a7272a363a153c321000a03046c983271b0a0c2c884820d19ca365c24185c5054e360490b84e4864300141978d990182364c34f84df064e3614041832d1b160c2c0349109041a339423785c51b0209649d48d8f1b2e4f741068ce500ba02d40fe923f0f8a00bc3d583208b8b00d41708251215201ca272c259018208346728005064e36141978d990616035c03480b51b22196c272918f1b1a015c01684051b1e11ec31382a716d500160028d9286870d0c6c4400580d20304199820d19ca00446cb848301b21d546c786891b3213dc2788d951b221d6c9e987771da600143d1872d05350d0e2e281fb1af503060608d86853711e49e140c19b2e3c7c06080110c5218ac6cc8d8f064a2dda060c20d19ca0d0c034806b0f26360c6c7847b1b120ae46c0824f006a01cc391879920760a6c060846086871a5c6cc80110e861eec6c1863d068642f406c8d850f260c8c0418d731b161dd42a493df1b6e36523ddc2a90e873c7c34b8d99041a3394008831d068642f46c287931ae640ec39187bb1b1e13a43a147bb841a33949f1820d19ca01cc01b8d8d080a12142364343863a083467284d70f261d0c6c784f309da364c6ca8d910d36120c3dd834303ee07f412a8d7d02c6362a3a1c47b0e251a5e1068ce500220c946c980d90d2e135c27a84f11b1e364485287a1204e465c01a8d81055a360c1068f2519c90c860168405081a36346c8847d140d08369e08d930642365c1068d7b14c24fb418784db08ee18ac9d687af20a21dd48a4420d861e44246cb88fd1afe07b41068d8f09b611dc801420d91fa35fc0f6830f00c2365c3509109166234543a187891046362c6c48fd9057a36641068d809a2b13749ee4b31810a364447e8d7f03da0c3c24492170c4a4c2a107c4f1041d298647e8d7f0bb236ea51fc4db08e2447a3bec1f11afd1d566c386a1221213d42768d991b221d5412c825f1b021df46c2475589da36442798d9509ea366488480b50eb64fac24187548eb707ec0fe93d88eab0174042831309ae447479b9251005e10147e4473b8a8e1b32272c01100d21cac3c4872300ba036485a832f065a361c6cc8d8b221213941df904a88bf) (q (ReplayFast.packedGroup 6 0x3b1c2dc933a9efb123c8bb4f6da60e4032389c0a50e253796059807092b747443f6485583e20892420c8410ac6474442a4237846e256a45ec055117935d65b0864f180135ae6b58d75268e3df26b5cde51eda35aa1d0c3a102891a8e85286a2a23f1bc437586aea23b346482085ad21dd372e88e8dd301de372a88ec0e101c63cba6d3cbe10b762fd24ecc08b0009030e22a84510cd64d3a007c9d9001e030a55cc07f010a369a2c9c59309de2ae26e1c08300fe02146e1510b9f321502884c425097543ee1949186a1af1e6c3b6842ea1ab1b3476fc5290a4e00b274bc6cb1dbd39ce26f869f0a2139b607d83e306c538f62dc9294862b3a5c0ab862085ab131c858425584aa0c5416a4e2783d607cc71b4d0f9a1e07ac0f98e309a1f39b47134d019a06343c0f68d009c5f39cc71e81eb1c5d39ce0f981ed1ce52b3634d8989159a2652862c0731cc200cc0024bfda4262ff285ac4f1094542ae077847d26a942a6040910aa073020481c50a5895a197284ec6d322a9426e1a68dba9eeb3d847ba8f1092131714484812b1259425e26f911ca11b29ac538864114d1422e7e5903ca10b020c1869052a0e31ae426880f520d9406633690190a1210d2836c4d1213a132a40ac689102941a61dd8360864f1414193505582d60e641c150499abe412482a506787fa2772388c5f120cd09c6388876b04e1400e0719002a0cf1064190504386aa4832814c69d07a9406680c861aa04f05bc0885019a1fe0a44311500984ea0a0c0165003895e13648104ffba3a224ba4efcffb13be048408f8ab09ff725b4485812b125d3b7e08888f288bf117c4ca483b823e20ec9684eb79c16396471d4eb39d6e3acc34e8ede9d6f1a8434d8eb69feb14846f082470ba6166a18bc31b062e3c027ecc1eb0bb524f64c0893d043e24226f3cc011bce280a7ebc28525153f469c28552828714142808b82826b04d40a1802c959707ac5654fab83da42127b6c4771ed93dbe06f90709ed7137c7b74a67804e299a39ac1f50e693ce6270932e9e5312b48044f2589064f1a78fc66f24ad221e38588869e33136c9dd4161832a058250bc5b1142d3c5e0c08fd0977b2ef493f467d81ba422a1abc3570cf9398601891889b8b0614833482789e2209a6ddc5a523851e4e0eb87928f77073c3dd4c0780ca301a4edc52113b528ae27b8a2a8bb7137c2ed471b80be1c6a533c01b14cd367e00d8dc49b171b543664d8981e642c21f6c0f307d92b5e0298ff49597037c9a84ac3a5da156c9044aad87ca1bda550c5951f8d2a4619591b2811b0384913808c89d30c742744a7f88e64e2a46ed3291e99222e0a4813911e5160e28b932d11ba160a40bd3ab1116205c3818ad71b162b0c2828a7e902f362c561881715422a4427f888a9523362c5618a7f9b3e362453f49b18cd245ba40bcd8b0d9e205c495cfa5012d205e40b8ad71362367c53f8d8b158636ec76048178ace205c56586670dd2362c6cf8245125629fc56189b1043e158c2ac8a91155a054c0908e0b0a6e120420c8cf5057a188a40bc9b10ace24ac2b18a910ab22ab421188169b7714144454d9fa5624eaa6ccc6d1251d365e1c192c70765365627b86929b2717f46cf4d918cf21a8a6c7c66f0ded363636893149b17157c9d54af583462bd26c4c5670bc2088449541598da605626c3c7090b5a17ba6c2c4192555360e336835126fd0cc638583309b0304ac0e34d7f9afe303c3408c109aff19dc33c8c0c8c5b3b1472b81791aa913a6274862d212d06b62e981ac9afb022c1774aab8a7e2aaa6bdc055269935ce07d82489a2b41448a74ce980aa14fc7f0815499cb06cc9174c379d4e39140bc8d3297a70f0c8f44b7f89b614325bbc03d085641a404743b987721842390c0630e412a7628d899086730ce45a4842116fd150e5bb81e3036606bc0f38ef50a8600642aa8a9d1cb6055254ecb430a851aae27b8a9c8a8713dc54e915316ee078c0f381af17a61bc435585430d991aae479917d008e1aac07e415d89b60572601c1ed04492f4e5bb81e303663bd48a984f703ce06bc8808a350daa1b4c2b0906506be03f25bbc5a90b5e3bd24dbc11f024a26da5b5c6890c0e3fbc00e814e96cf1c0c8e04b31887e46fa557c4ef21352aae02a852d08a929d6064904294c3009c015925921761152524c0552295259e1b89244920b24144b38121025624a24b3c967023e2aaa503c0f3015927b623a88d093bb0a6c26d93189367078c02681e091fb014c02781e491a3464c76948c585424002444d0d5153a0ec21d2c3a51151221e33491a890c704240dd47bd9dae12c46d847bb821207fc0dd479381e602a602680a88d5b23144f68b8a8c9713c497240b5816a398435686510c96300a356ce611816182473086ac8e434e2c27487208f1b00f406f81c12482069a3bec669255d1dee33387091f3d056638481588d2f051c34b47798cd20a0c9a0477787864e1c086906c8eb72f4c89790ff086a47120b3c16724751d5637784d48ea73f4c029838a8e970e3c800474386aa19a44314281850214c2389c66f06111a5e14683768d1300a400f814e8b8b17140908125136517164ee811f155d0cbe034832f272d1546277925c88bf280c08f8ada881f1bb41f943c19ca638540bb8d4e868707fc8f7433186ae0fca196c1ff04850c9e33a86490d45) (ReplayFast.packedGroup 6 0x28aa827c2190a3d40ae2478dba859f0b3c982501989ee0c9406c500d87864b249c35009827600b21fac3c307e9401e16c8af69f8b0aa42344fb38272001a1c7c3c307262aa20a0d2b9071e05041b94f998e260964409805726e1148e2918a269f0308fc8034b2f821205421d5c3ab165d3db66bc8f45a5da37c276fc5b91c3d3b1e33493ae9d5f02949b44ead813e00b2160c3510582429a11ec70d04793aae33b8412902b20542c74ea9a58e0e22752c51b0b4a1fca751c9b1012d147e53281cc851b1464513427b8a820ddc28f851d051a09ec0164353868e0d4c06c4ea181923eca74dc0cb01aa09026e7ce9b1d4212bc2568dce9d433d142598dd09d37374c7aa84b11e8d3a5e1868f00853f16cc05281e5035e1a5c1bb827b053d14ce47085330e25396e1638e37058538ee16382c3009638de07c807c9bdb4bb417e82c496831fb46f6435b86b62d02718c0f50159001e003910a909f001c4274e2d800e40aa6ffc00721a937ce0038ede9b8f001c74b4db3800e43ea56bc00715ad36c60039008826b001c09a4d51800e4062445c0071115204600388108aa3001c2a84a61800e2982479c00711e5289e0038a26801b001c0064d1b800e48c267bc0071f0105a60038168853f001c14f4ced800e4cfa5d0c00726552e1e00390fe96cf001c8c34b43800e3f125a0c007219104ce00381329633001c5d0475b800e1d6a57bc00715ed08a6003822893b7001c4ed4a5b800e296a0c3c007030d2b760038adc94bf001c52f4873800e21ca52ac007217525fe0038cec886b001c21a495b800e4ad2472c0072179223e003923690f3001c43c4865800e42e2420c007233908b6003822c906b001c8a94141800e050213fc00704fd036600380d8805b001c016480b800e3e623fcc7d300491fb6095812112391f9e2128940877309ac1dc47d986a21c4a39fc66f014a0c1a209d2530d490fa63348b66875725fc5a0436d8be2183a1acc4251d990cd65a5833516d10d2610f8946828f001c1b640cd859a0baa062c2d90b6a02940628409082645fa062c00715ee00b41d78b1880d3001c43491df05b23b7a033c6670495019607391408047001c0a38a548043001c052871306920d642da88e103ca40ac12c84ef00330ddc1a64007800e00641d592fc803300643f680071686008c01087e702a9008e00380cd0e7e0d440628019004602ac5a980968047019c03280230ff2001c066873f0b6a13e426483ea80cf2d0c0328cf712b50196003873f00d2019c1f487d88047006436a873f000e0d4401186d1052a01a4032880b07ba0b1a405c00700d2019c94d47f99b662e1a3f6c557170d033600380cd0fcf0e7c97e40cd803200845a1814f000e47443f6900d072603340628cf70aba090a3f1c3fd085513ee1fe84fa8fb30f8c1c347d5851e0dca39fc06900ca1cfc164476b8cce427239fc393000d1c7e386905a81a3347c6a885d91a9d01ae3a88dbe80b716948ff403f8e123662003c0071686202c76393db0fcd001e432855d1b8e21043f18221019a2d0c06282491a362194763806b00ca155c0038d231a4e18ac4478537024a396c41a40079b8e21043f18221019a2d0c062824911ca1f640de803f01a201ac0bb805b000e1dac38f87990eae1c94730873f1c123b447658db11da6074c76b8e7125ca07cc0828df28e7f21942ab8b4325fa00fc03580212786002401a86df1c0a259c75046df89b6117202dc8e502ee21942ab88410fc608840668b43018a092468d880b007e01ac032805b004200641b3815507ae0f6c8e58e051c1207e418d91eb0faa136c39f400791ca05dc432855710821f8c11080cd168603141248d1b25fa00fc0108dff0dbe0054003824f13ba38244b38ea28dbf346c3f180cd168603141248841044221942ab88e502ee37fc97e80210dbe38c44b38e0909b61fe47164e319d46136c716862b1d4938b601f904e8dbf346c3f180cd168603141248841044221942ab88e502ee37fc405803504e61b7c6da91c89bff202c7638b4325fa01ac0108e0512ce3b54750824f006a09cc32193389b8f219403580651b8d346e4728b43007e210406680c500d601a40328e370fc609241108eab1a3605dc6ff8ead1c5a3aa401b90669c5b03345a180c5049201a40328d1b00d63aac40592fd007e008429f8afb1d5e259c1b38e9b006a3c946da89dd0e4a190c00a871f04e537ce2bf81a691cb21044328e3111ca3b1c4328b43019a031403380210032155c2ae8e5b111e09240aa8835024a37ca472d3db101521be04280811c59202e432855716863b1c43288e5260e1fb442080cd018a01ac0348065101638c471b824910de05dc6918d1b0c56396271bc55d10c923962b188e4901721942b1880b10ca2d0c42087ed1c630884718480b90ca202c718c55d0fc5202e0668b43018a175c12492fd00d2008400c8e31101637fa718cb43019a03142eb824925fa01ac01080191c62202c7024e31819a2d0c06285d704924bf401080190c56382c405c38d02a91fe63158e0a8fb321942ae87e310821f6410f806900ce42541eb47d990ca155c2b18b430ff2202c72d87d9239521be035806900ce38c471b862b1c752196763803f10ca4c1c01f93db10dd3b1e8528f6d214a2d0c4208563228e15743f68ec70fc616e46b450a580d601a431e8673228e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123415683808ce33f4c144839f0ce242ec1c282a922621b5485e46718aae04ca246c7bb07e110de2128bce835b06b46b289da87df1bbc1f781e287f3039401b88d087933b0c0bc8e5482670e7c0998fd307160aec0c683c307e10e5e2388f7286b3065403e4133873e04cc1ac91e307920f2c6a580d90b9a4cda1acc133073e3ff409f92b10af908fe07389ec847b2e6c5e04133a0220e7c0998359047e0e1411e86d505521554864423f8e1a0fcc1fc823f047a0dfc362435982660e7c2aa85611fa642ec1568384827729a43278a7082670e7c949838b026604ec38583970ed63eda09dc48d0ea60e2c7e98133073e1b545c88277027642f4898874b055a452c6d98f4304be3edc1fc413b891a2e447e982770ea60e2c099839f0b62233c7a18607086e132c26686ed0cde19c48354133a5620e7c1ac86d522da1d4c1c58fd304ee1234975813b02650e863468e5086b31d4c6fc86d51722123459a83a122d233bc05a900f06b12cd65c88df9091a02d42be838b02762e446fc82811cb23f4c857827704ce0e7c36a8b351a362cda246c48d1fa504ce36a857d272610440994e5997e633ba728cb6d1ec137e6958835d0e160e7c1fc8df903220e2a6fcc70b073e0fe46948fcd0afa233c91b87da97e714fc5f94d0d9d6e05ec0bc8df892bb25746864defa72618ea291d1850a4600b26efc47f08f23cd26b0c02908a933e67678cf91ac137765ba8b3d0a062d826eace591a191eee3dd83b2863b0c747d44981929e2504281894692bb399c23f8e5c92af25744c0850112ad359624f80d89a133594699489d913a37746844d6d932a193c4c54d09a09a34225b6cb6d2125257627f850512b92cee59d86290c563d4a59dcf090c4e3c4a59bcf5b1e9212cc6ea4b3596762cdc3f48b349ad73d8c7284d659e1211e47864d6380aa11526aec2f7076d351606e80e51b5934c69188ebe9a5b00a400f81509a530324069824286b32dd45a58b6f16d20d6459e465b9a5a34c432d8d289a8700cc01880049a7b350c2388d449a77265c69d84731a7933be6778d6a9a7734ec6b1865b1ab934f66b28d6d0cb634f26eec47f08ea397a6b8cd7108fe120c6ef4d719bde12046ee49979ae2350432d8d788ce319c44cb84cc9a971c347c048dd91ba352c7488d4ea46f180c302814d06e948d63378618a46713fc5d24d4ba63611c46a5523188fe3ae27f2c501083e4aaa67ec50526c914be211852f0d82183a578c5a91b19013e5c388ce800f33f422385b10cd62bc426a804f000e4c8405380cb09523f926adc6691ab5489e38984451026096412d8057080e2bda6adc3550552356c18451ff8b5206cc20a51f799fa111c9908291000d47be199937ea3d3219492f80d8a04735440674717a35e40948d183190e2d402607480709e9f2fc47a74fc7888e016a7c5c02b06aa36c43349008968310649ab4b15a046033a53ac8c7234e202252dc219126d26de0d9888092673f1c1a648f991f226dc49949ef829204e45c3496b90262b7412c490986223e2a2e2c9090b8a25aa149c66d05251fb63f68b411349270653a884085270a4c52d497b888e46fa49bc9c1044227ba481c90312f624dc58a429f82960a7a739c0ef1ce52b262378ac882bb03940ae51558b5247da736c3231cd92d0e0658b4294cf00a45334ab98bfe455250bc0811571147628e8a1683b306440ec853d02a5425e2d893249c3b017470e4d478062351a69fc313212d1ede0fb87b693bb11e44ee49ed806e27b2530c01d14c107be07581ee816f07c405b4ac989062b2252fc31d1a7d27a627792ca9377297c1b947fd8e7e1ff450749039376240c11089e89f2f14047cb4aaf9e923d442388f5a82b319a40ac49a78146015426a495380aa115a439c4230842254a3cbc521144d12361c682a9070a1b540b788c110e511967ea8aaf0aa5051e0b7814686974d6424642a386960f744d342658546099220bc60308ca10cc293841684cb0b64132442f8226016a00bc0170f2e10ba8e5c48f23cd47162218da4a387110c94551c1861e40828cfc1af0059467604f8778836f06dc36e859c836b0ec41d982d7036a03628cbc34d0b3946262428552a30f06e4917517f8b962042890c02306ed256e029802c822306bc57b81e5076e078408880990bda0f9c973895a9ddb111c7764f4f8cd20d547a7828522420c2284ec669088e3d3a51cc673147140ae2dc902a9bc719bc84e47378bfa1cda6c2c4ff1b090a36369828c9ab74bb41624cef9bc633bc94b8d5aa2f3054c002516b8e1220f25cdc41f17351a2e345846b0c79458e15882bd070914e636886170a71457e0658362a2ab10e4224515385960de416242a5858e0b2c1528fb094ab19ac52a514986f60b2a776c5b30cd647d48df81391dd9451e6f98598a2830e4c1a8871ea2730a2c13c802ca24b4d3c897828b0059419e290881e9ddb10ec368861b0d96419a18fc2dd063e3bb2890d0b101ea2ba24bec9bd0432087c4be45398a721b32885c58f069943fe2268b8694ab188c21c8a54a1f7032c06a8246a1ab09e46d950c9a26242f67f79184859f0b3c8f250bb82de44c24fdc3c313f542e628c8552835b14840d650a5a5b21232804c2d906050f3e1e683cf01b105360a69008a12b394c0bc8d4e8a9f1b2c2a7863aa0cf2b5c2a0505b80ae4952515c5cf0ba6) (ReplayFast.packedGroup 6 0x10d6311930108690e7e837838282db19941cf816d0c390e7e33289f70d96163c1cf88d482db34f433289f709e244e440882b902da0e0a69ec66513ee1abc25186ef09de166c29491388a631994384920d0d5e41fc27892cd263e187492180570a62168c2ca8d3d21e914c68bf853104f237ca8b4cd4300dd3be6031808509c2414a5acc30f1df11d563768754963719042164b1786e62bea52dcb5904422b920f3c1e703c6042483249bd82e626f44be821b162d24de49b821b14b62c6a8afd2e90d5d452e12d80bb05291ff695e92870832099c3fe4d318cea34c27cfc70d05271b447cf427f944a4914149827ea28f1364256908696ff11c45bf50d381de406c85182df09562df24d7d03f0f32139c4d787d6850f44fc1434bc184622f048698694a04f079c81381e49ac3006c6b04f9f8cd63e7a71cce091a4a05dc71c513b80ba018c6a649d7a5da41940c689d6a2631bbc06081e503fe40ca896c351050a1c4a890d277123143fe2d585eea193009c00d8294a17f3c242738f0ea177171433c8904a15f3acc76e8ee50d3e3ad2592c2d91649424e98e8994a0f7110c460861aa0eb028c505506b8a1200b41488a549bcf2fb46f39204a0bf14dc32f8bcca09b0b3432f502783fe35ca59bcdb1060127661668ee087972cdc40940ad9232257c0a989df015a2764485410f8bfa2744154863b09ea043c1e5835a821f0aa42fe86d113a2043c31d84f51f1a44e4202861b2202103a808d0ff1181403e37486ed255a4d3c2fe86cf05524be40878ffd880a44e27e9c61b0c3a015c6d94fc795ba1342540c5a903660edc54090e49f8728040958bcc9f672f2409589fc9f530b347bc4f93949a04ac4d04f699ed209627c0c26b14113d8e33b9298854f4af4153865c9ea7027407e43cb879605c41c34f359342047c48c4bcb97962a5275bc2a9017639749229065058d3aa60b883829d231a2428e4e67a5b6129a72fca631232086c4d04e5d820e3e7272ccadb0c822b524edc9db180248cc5ba4dffa3b22cd26fbcf8b005937b62d884ca9bbf0d8c7d8926a9bbb4b8c3f14dd589ee1aca6b5c525204d11a615484691cb62e3c6d84d3d81f638b269dc5b501423f0a59bc0a50b6a238459b81e291a716d405088d29a5b06bc1db4b9184ea0a0c7d98db096f309bc03e4b3782122bea26acafb09a92cbe89d907500192a3613582e89503123c9ae4717891e1c5a51dc2a90c0d25961dd874e92b30aa451d487392b2259420f89488fcf21cc3f342938d9e0ca2132c60504c90a3e1478292902b13bc40a42ff85fe37b2536c0bb22591c862398720899f03b4267497d87a225f23c6c1eb0f1927be2e385ee826f04dc1bb46a38cee1a8a4d5c21b0399262656e914691831b2c4f791b8917f113402743dd87ba0ec2454c6d10ded22261658b790096188a088c5b3101600b429f81108f4b03e4184462fa0f6455a316c88910ca1aca2f9cea9076514d62ff8601224114c62d1859a89a7443c1ba43a5970e37fa1cfc6ef0829095680f905f04a90e364bc849112bd0dd612e9172850f23f485f42818cd247a2003cfc7000d09de5fa89f9043e2c8a0a3cd2907ed02ee05d86d5071a0aa41c288c1028d02ee05d855f04ee0e9404b42778176159c2988277050202ec53686d5050e42f40a842818ab202ea13bc8bf017505165408ddf1a7902ee8e88281071a2e4405d87a5004a228c6bf937b25e902ee298828704ee1b546d9838d06ea2e44140814523a20e7c85e8ddd1146181c7a18d1b0b4e4b4c31783bb04be222437b86671afe02ec2698565016a3d82269cd2d048a26242ab8dd5016a3b9219ad2db09a5046e08d82c4851300740534145871a0514454881b028a0e341b9828911523ff48e880970f4a15745464145871a47441b983751152099c144828702263f740a28b2f0aca159c19a85370a6905161c686d506e60a1c13b8db30512181c8b688a911463f6c85e8d1b1fba068c7a185f30c5e0dd408991d1073e05142d28dbb0aae152c122855923020e144d58889056218b47288d6b1a763962546c44f066a2cda2f9c38d06ea22a41b982771bb914d629a8bc2866b2a3419a4437886e2e9229ac6130d8217cc29a8bc89b3737dc98449ab935624fa673c00519ce05dc6cd49ab9232257c48589ab130502ee5968b2301762c9a6b6ca6f257a29a24c0d13b221e181a4abc5dd17291f6e4ab8980853700d414d47a591460f341b982771ada1e9404b87092576173440887da8c5f195c7a191768c2318444814297852e17cc3174dd5844208644f849399272375411089f09cb32cac5008e7d17fd39465b9868116dd37e693782631bbb48bc6b688629bab24fc49c89c29adb034c16e937894432dcc59e849116ad02ee59580bb144135964c98677132934364ca924f127d1d4e3a9890a99ff34346ea8cfe9a970aec35c47e792861f9c4a44339809601f208dc04b023601f211ec339047934c6320841297830324065869497370c941b14b37816a35fc3468f72966b4c8c1814a8d951a2f0c20f842317392a3621084231701276e7c98ddc93132654816898e91ab166c2d086f5151a235249cc21b04322c723ddc64113291d4e4c1821f127d19466b686530ca226221a4c34912611d2e06b915e8ce334c468f448d92fa24e21cfc39f0aca04ca1cfc38b1fa60e7c33883c323ca)) (q (ReplayFast.packedGroup 6 0x12bc543471d88de3c340658c9914d63c44241847d1a663c1c07c80f101ee10142a48f031b723a9c236854d0a8a3c3c35085d903e2391402f871d062645d4789471d9e1a137403f80db0e3a3c5425584af0afe2a1e7d38f0a94d73c3478489fd88ee3c424e2cf07137b1204788498f8a9630da4c3c09105c60ebc780497d8a9639124bdc58d1c1d14d629a8aee927b316437b42a78bea0a9a49bc6411275241e1dd8434821f0e4c08748e387860fca45ec55104b10e963468f6086430aa4969854d0c7a4404554429183660edc533841505b20e9414888bd0641238613a8f868ae31fb44a189c5023e2a1a149c28512f63c7c14985711e4e15f23f0c937127912364de848c8ae319b414291bf0da21bdc2638307059a169c1498571208647442b380bb050a25ec5f891bf083247c42f8833f011235fc47087e120bd15c61a8857091c3379c60047e19dc23f0c40b45718dee131c184433f867e3abc4708109050a295219fc33f0ae202942da906b02624d9a2b8c4390bfe27aa220c02b0052007c4b5433f867e1b442f68986867f096455c906b225a08c4254912d0da214a40d88205102635cc36686170e25022619f8b27007e27f40448bc908822fec10f80bb0ae22b52388d069076511065af84410e86022401f8fb313fa2f247b88c0d1afe1afc8638b748ae30d844338d80811315c422080891bc60cfc22385551fae1c3a2b8cc050aaa0cfc593803f13fa2fec10f8441011219bc25582df11c60d841dd83bd077e0f6c1d981a3181a4ef473e91a50bea0b3401c80e10cbe1a0c8104089867e110416f8b27007e27f44718b9f0aaa2fec10f85710cd21c44602836107760ef41df83b303464ef460691a5059a02248d18ba720061be42ef471188820a142b8833f164e15545fd8b9f23862dbc27f91c91a3515c66078571173d164616691ca8ae300fc4fe833f164e15c42aa8bfa888300fc4fe8441179202ec56a8fb325663dc2220c33f164e29ac220833b181e0ccc05d8ad5007e27f4388859122d6156c4be851e8b2329ac05d8ad5067e2c9c220833b181e16446028b710cca44bc388843b007e27f45cf80af0116001409a81cd0432263a388c03f1a7a27f22c8c0bb15aa00fc4fe87e11a7a0dba220c33f164e00fc4fe83db043e08645fd856d131d00fe01f833f164e2c546078a6b0676164460280bb15aa2a3491083d4807f2c542c88c05067e2c9c05d8ad50e2200fc60685f508324af43838613016a0eec13384410866401c39f403f981a00fc5fd8b15181e2e7c2818711083202ec4838ad48e2302ec56a8b15181e00fc5fd8813173e1c442818c0d120f12ec3e380870922350c5f38bc922aa044c9cf47118b2230145cf8d570842155c5b7427b8b66052c13d4591807e2fec58a8c0f16aa2e7c2818591012e241c166866d181a1b4419f871117ce1c3c97f471189224774388866296ab2c5401f833f0e1e267a2c8c03f0b21241e19f8907164e4ec41d84907807e025c33691ee826f06bc4838d5d026d2c5601f8097181a2fec58a8b9f1be62f247518c05019e35445338b549d4700fc6068b15173e37cc5e480971d2a3a8c16691a3091e12448338be69d47099c7634df3981a2c545cf803f012e19a47988c051a86468c1668c0d173e350c6f9886917cd37ce01f8bfb208e4fc42c34d43891e12445948be6962b350c377803f012e2c546028df317920a7c56a8355233a111438980c504ce26426f9c03f012e2d7c19f8b270e0e440c1dd9055131d350e01f80970cd230347518bc91a863d2c04b4d43807e2fec49592ff173e2d5693d8be6807f00fc5af49b385b2009201fc03f07760ec416683b3034626cc5f3836716aa161437c90551be62dd46064b558a2e350a4d9c3bb23c900fe19f8b270b5e2d545f381b3007e303c9278a6b07ae084c98289b3022621f676f8068807f2d545f385af067e2c9c3a1803f14d6301413583d7042621f49824b5586ce2d545cf907f180a41ec60787430fc20da436186131aae10842b48b6ea0f72d5483d8b9ea0ff16bc01f8c0f20f73034837c49107592d5619f8b2716aa303c9278a6b0e0f0f5c1ea821306662384383871296ab1d0c3848b54a08f2e7c2dd8c0d1f461af43a74f4b86aa4bc2469c66f11a625aa7a0c21b24093cc683d80ce9cb310646d249ab823e26aa6f9d2711a8715545e44d3d823e346e2ad898e96eb411c32f4b5f81762b5219fc8e70ffe0b6416f89fb0eee4e1c1e183d107260e046bf868d198a3d048d683510dda0fc4798831116be429c6eb8d1b056203847b08f4b1aaa0cfc848918e96bf084c0d1808703a207244fe4b55933e009460244a189e24b34250931f0056007c9b04b498176205a59cc5951fd12bae0ca8a938a7e2bea4fbce59159d253e00e90ce872f3e141cb8f8e8a8734dc2a1477f8d361432032c10100c916461428096894f129c8e88b74894f129c2b3894e894f129c2af8b5f25622bac59c855f16be05cc9588aeb04420d9c1cd8559169204949028b5523ca054c298c2451c01129e05d8a92886b0e6c554427da4420ba200cc66513ee129c00c86b3259a1dfa0b6c29104fa00b200cc01902da164429887dd0cca27dc21a45979a8601c221ad3a1227100660b6866515de188c00c844d170e04341cf40198cca2bbc4fb93850c02188c0b685970a621f7421a8bbf0031) (q (ReplayFast.packedGroup 6 0x42dc73681e91e0a4f5442f82e881b700546998f031b721ed425987330f5e1f246af8f6b05be0b8c7738f1315223c0200acdb901b601240238ee71c1e3c44306801501f209c200acf110c1a12cc01e81df1d4e05cc05b86c504e609443b787950fca005421842518966038c0ef8ea702e61ccc3d7887b0a1606f40e185d7068639e207cc4b3007a0ff407c842c81b705cc05b807d1b7212cc0718f1104a23c4c06d87af20a229fc138c4891e1109460ef8ea71e2205cc05b807d04a236e415d8ee704e239e403684b316320cac3ca87e520b20fec6e08f0a86571ccc43d81c302f909ce26f84dd1e262c64787427183be3a9c05b81ff04e2135c26f835310220d6c5cd8f1284e3077c75381ff1e221834259803d01c605cc138868710f6175c39990b70ede1e540e787e50862383c00ac015024a09ca138c1df1d4e07fc05d8173016e06f412185d70ad2142c6f487af1c1e1e54090843084a33c4405d8db9096600f407181df1d4e05cc05b8f0305861a841288e7903fe09c428687ad0e6221ec04881bd05be0b8c12182411e0215a4386914b1bd248342e28e0e84e3136c26c84dd1e123c2c3c78f0e84a31a8425980e303be3a9c0b980b704a242ac7b585130a1a3c2c78985d709ae13740b48f0f1e0a1544694832b037a1cd47804251896600f407187af0f5a1e54398887b012206f40e182df05c6383c7808153229614ac304843083bf05cc05b877f1a66077c72281751c1e058440c80471e123c1c78683fd08e2136c05d80ed1e22055473c810504e236e40e084b30d0e21ec3dc878d04a2176439c91651e061ecc855427183be39140b981751c1e1dfc6998047016e20647838f0d02c23c241fe8471017603b40aa8e79020a020426d81ed00be005c12881a50fda4442128c1df1c8a05cc0ba8e0f0efe34cc05b88191e0e3c340b08f0907fa3c4415d8ee70fca03e607c8790802f3c4405b84ab01560b7c3f682bb24ca005c7738f01084a109c12882708fdb3c4478182c30d42434c17b8e96802f0aec9328ee71e02010c3068251002d06967888f030d4214343d6875903490556084814f02aa06f40e9852b1b721ee62598b7683bf3c440b981df0efe34cc78680ed040e02dc2a688190a963c247838f0f217e11cc78c85d920a21ebc9d688330a163c0c34d84ad1e26083c78541df8efe34cc0b987b9016e20647838e791c1e077c2448f0d1e123c643cd875921f1077e70780b71032084c92d92ed0176077c7888ee70a963c1c30680410a9a3c2485f83fd08e6453c3f690d69033122c0258e5b05761b123dcc10702e61dfc6998047016e02ec832855700f91dfe109806d186e15343bf479d8176054a3bfc06d0426263c85f8f0902f6383c61b810701ca05cc05d8a931e0e4a8401b9193229d1c7605d81548d0f12cc42d887a8cff152478442098a920824784463189b23c2a243d0511e310bc62858fad1e3102de3ce80b6853739e48668f0a8413152c0ae8e4481f31e6478c40db89be1dfa05bc0b71e1a3c3c2ec8ea701ee03ec16440b79e1e02dc784829b1b72036c75380f701f22ae478540f981ee34cc0188f0d09ba1c746e48f0d019612ac2598a131e0d036e03f80631e1a137438e80db03e208242679053090e34cc07c8f030d423c42104c2f11e1a137438e82091a6603e47818311061a3c147808aef0f5e1eb482887310c623b4c78546319e1a036c06486311abe3b9c8d982df075e20640494631895612cc85a84071e0d08260f88f0d09ba1c7406d80cb090e1ebc3dc850b095612bc2598f0b1e0e0824921448780da084c38e8f0d19324144393867d02e630dc0bd8e0f020e151c78c86df1e0e0fec29f8ad7162d0bc678982f11e0603ec75380630e3a3c34243867f10661ebc343871d20a248a2243cea71e2601fc786871d099e1a6c78842f180fe018c78684dd0e3a036c0658c9906261a7c73984cf0f5e1eb43d58ea70e4e1cc43e2820d215203dc08581fb1e0a39e46998ab91c8a00c4785810d130e12ac2598f0723da097467b429b81ea03c4164410b9a660a6c77340b79e1a3c3c26e80b7090e3c2c206810b1b7203c407a8d331e060c4c5778f130f5e42d439384c115a9042e7878f0d09ba042c39987390e4e1ecc5778f0301f603e43188d3282173c3c05b84871e1610341788d3301f203dc7818ea706260c347898f01216a12ac7ea8d5f0b1a169c7738e0f0216096c4ad42f19e1a13744bd8f0301f60bc24bdc71d15de1ebc3dac7271cc10bc62438f0b017a3c3426e871d01b618c4391872d0f6a1ecc1784819838239e2318c06d0e3a18c2243cf0d09ba1c7454387af0f5a1c9c3d38731090e3c0c07a80fb01f236e46998631962a19f2243c71d1e1a32641888313061a3c147898f01164e36e42578d5f1dce096c3188f0700ae398469980f7090e25ec7534631903216041d78e78890f032c2028487005a11b43188a24964f3c0478680f11a663c447928ee705ee3f6a56ac4e51e0d2a1e38e8f0d01b6142c2578db901ea2b5478140b79e1a3c3c26e871d150e36e407880f501e63c0c56a8d331d4e3c3438e80db016e2c562a68c36816f01743d787ab0e4e02dc001807095df1c7456a8f0c950f3c3478784dd0e3a036c03f854d1c8a017c0fd8a8695ab4eb47884ab99a6600c478684dd0e3a4ada543c7c51e2a1eac2bf850b0956) (ReplayFast.packedGroup 6 0x440ee8241026609442b3813084a30d2447d424183ba04c400a822f8ace054a0eec0b7044634cc09880091e0e00440de8f0d03ba20e46dc4223832a2f720eec0a9037a084c05b804d03a6077473c822f010207ac253835901da0044699805d006e341c11187230e520f443b3822509fa1f1418583371e063894163422f8efa44520fad0891e2104c60048f07002a00442be8fb7032a060c7538d331c8a039401b8131002a15f40ca8d3300122712098c0710e4640fc7d5400982623c2405b81a91a6600240c881831d4e39140ae8f0c8013005405b81a900122efc205844f171e004464c8bf315f615f413f853503bf1f6c78641a9832a2062004cd331e1a04c4784801108f20024753820902ba3c3c72285d90306251a004c01102623c246df875101d211e426d8b8f00aa00540c8800902a21e8c0eb872d0cfa36e2004c4ab171e04c47848055002a004405b8ed308ba3c2c1fd8009241212fc56e8d6300e236e4300872503be1cc473c808f207a06f47da8e448263015400a8c99222e07d473c8131045e03fc0838e45035217f48c241a983e610140089217150a3c2c787903d0b021d343ac81a8845f02ec0ab4131802a015488b8c99045e04c430b8a24826302dc0988bdd058d08be00a8055222e10140168ffd14c107d600a8055222e04245c3840508a219ac0fa85b503a644949a441f580aa445c20284510cd602ec18a41df8212073c6f081330629052e78c803d0966377200ac5570029042e1fe879b20a21db43d787e51dce0aec78180ef0d422dfa05ec0bd24fa262a05ec6430f75005678680bd095615642ad8014817b156c786853f1e0e02a42958011016e251c5ee8d33006e341c3918725207e1db43f1842b1e12004c2a4854d1e1e16fc0ad8e44815302dc238847f1e12058469940158a7e3c1c0898011016e12cc6dc92ed015234cc0a5847f123a1b8c4a840119e1a00440fa81df1d4e05cc05b83310bd6090a008c1f504a23c2426d801503be3a9c0b980b7193200442eb833104820a1c1178d0901660f8c0b980b703ea077c75380110662090411780b3017a1c341e88c99002a0a1c1288f0905be186489f82fd1e0642cc085433183be3a9c1018201070d08be00885d703ea094478484db002a077c7538173016e326411782871a663424074833107c7281c40784ab00a2142c7838d150f5d0cc664c80b702e6077c753801503ea004411782871a6603a438683d104a23c2426d8063227e186477382f905fa0f8a143cd19246a4102008c1f504a23c24031801503be3a9c0b980b7048609140f481ff040a080c1e88e791e1e3c1404080112082456416f89091e0500461288f0903be3a9c05b817303ea090c1008e4503fe39e404082031e0a07a47e682451a52136c03180151a66342407481771c1e1e4c80b917109560cc47818d3f06223c4c829869520a200420fac2511e12136c031801503be3a9c0b980b703ae07440ed8e0f1cf207d46998d0902ee00cc7228201050e092426484271e0e0ff401989dc899307dc2a58f0e884f0f4469980e9010232642138e7522ce3c1478183112245109e02880b7221a1324773905724320be41f1cf03203a3c02143c01503be3a9c0fa8d3301d2074473c81db04a23c2426d8063016e32642f385ed1e1e1bdc0fb82871e0e014488684c9243202ac0858f0305f21c9c8428f00850f00540ef8ea703a239e40eb8e0f03ea34cc2f38f0f03ee175c0bb8e45040200cc1288d090206020478483fd01d2136c0398f371b923874396830b095a46543d988411e161444278867b1e2507d600a81df1d4e075c70781d11cf2040c0ed81bd04a23c2426d8173016e3264976804508de20647838f1103ea175c2f385ed1e1e1bdc78c87b720a216043d78f0b275a131490c8f0283eb05cc1288f09016e00540ef8ea703ae383c0fa84271c8a206478381d11cf2040c0ed8a1f1e1e3c649f7879e83eb05cc00a92ed08de077c75381d104a206941f183b2834b3c4475383d11e12136c0318f0301de1a840d28f131676412c32c878a834b3c0c0e88e790102076c0eb86a1034a0f9c78281f50622434a0d2c2c31e0603bc7078e79020606f464c83f3050e34dc2558f0f03ee0692213c1df1d4e005402280b70e823712107cb19041e3c3c2c08f0a881b3c2476984611e16192c59d4251802a05cc128848925d9094600a81df1d4e05cc05b8c991a6609442138e0f0f26075c80b866f21d2144c20684c309da18640ff926c8a27405c02681d70f2643bc29e87d120c64542213c4271a6510c643c82c884a300540ef8ea704a2383c213c177071715347224251880a05cc0eb9017090a14fc6b187d502a500561c28251002a3c1c6dc81df1d4e05cc5c784271c1e00e41c581bd1e2247441c088791b5e157c2a68f09086211dc5229199007e3c2c2788b3a88633c4405b8f0908ee46647858add009634cc6da8b3b064a13c486d438b9c1e077c753820102e602dc85b82410abe15541c58409a3a2277a0bfcd3300620154204840b080e10146c58f0b1e123424987817e884f00547838173065702ec138c1071525094600a8f0703be3a9c7dc82c881f3038c83c808e802b005406dc47d1e2100566dc801501b60ccc699805d096600f407181df1d4e05cc13984e51b921c9439687270bae1cc43d9887b0f9214340de82df0d32)))) (q (q (ReplayFast.packedGroup 6 0x383c00884ef09363c3c06981f10bb2089428581bd037e1eac73c89af258e3912085cf0d00263a9c0068f070012383c08585490a963c2472284db08e2453c0b4cfcb0f95042e0098ea71e1a03b40068f0700223c3c0f885d901a608940de8d191a66341c00b872281a7005c3b0401380263c32067c57f095102fe0698f0d1a6603a402e80b708623c140fc82c904e623949ea8f00802700347838011002e1c8c6838d330336004a00bc00d1e0e1e6481f8f191e1215240678f0e8027004c6dc800d1e0e00247078011008a4bb423784891e123c4403183fd1e32136c08584ab07da39e404081030482005c2648e448027003478380091c1e004c0cd80bf1e123c3409780e309663c6426d8471037a070c8288e790f5e342c1a140bf84fe153472285491e1e13b40068f070012383c09781c31cf23c3425981688027021c0068f07002234cc06e80130a923c3c06787510e5207d2009cd33001a3c1c0048e0f00223c2495085970e461e6481f914f017e42fc3df897c801b00340098db882d31374128415da18201c2098c2e706261a74046412f9e1a038c0048e0f007200440988d33025e3c2c88c9246825f004c0974131825e3c340048e0f016e3ee440c8ea70312391409880e300720572097cf0d1e0e004441c8d3302d204bc784416990f6121c399415d895e1f2c8c8808e82ab136c0aa412f81c600247078039002212242a4854d1e1e391406781010e9a1cc43a4887b011e04bc78384ab0a56012c89e4155896611c407c413180263c2a067c0091c1e00442a681a8801b13049c280b70982014485884070022486c0069209165e156c06781de801b3c2402884c1016e42c482b84070012383c008846f0916155c6998f0d1e22115c01980e909b61424038806b001a1c8c3d780ff0f3205742068e450a9606c2009c407002202dc03f815508de12142458f091a6644ec7868f1101d219f426d806b0e461ebc3cc845d08c2004c59d815d09e239142a58f0f02623a9c0b490da82ab082478680b703ee34cc0aa855b103107de071832b1e12136c0048e0f0072101c0088dbf00e21d7439187250e5a1e6439887b308ba004c0ae8e450a963c3c0988ea7040e39e40fb81c30ebe023c2bf84ab23b504c60048e0f038a17640984207880e3c2419580e300220024707803900e21cb43d984db0e461e6422e801302ba3914103854b1e1e018c03f80b7065a13c406c816982d20c2c1068f04865b3c2426d80110012383c01c80e300e21c8c3cc846106472cec788415d802236fc3a884db0012383c05b815d207a4b143eb8ea71cf23c147878551167220d419184ab1e26430c7814155a41236e419584071e12136c05b804b00fa114425580091c1e00447dc81891d4e39142c681ed02aa1cba195c4070012383c05b846f1a12012c5618fb91032156c2288db91d4e0624255858d139a391218ad0450f9508262a48f0f04124e1427684ab09823c346dc80e309ba0e2c128c07f0012383c00880b7020207ec81887bf06161d3471687310b1a3a9a104c40709da49b20eec7cb1c8906a67798e4482ff12ac257845100a236e20b0cd072132451a0a8c0bb029d02a60a9815100a60dca004c009015215842aa879c815300242eb8011016e06f40bf8db9009a075c0e98ea71cf202040f581a91e0e3c3407682250eca1c9c6838d3302c202a40ee8f091c8a018c1fe84db020a08220d4c0b704a206a4699425182fe36e40eb8ea703a639e40f580090bae00440de8f0d01da08943b2872704a2423a14dc4ab098218c428542519e1a120c788417f801206f42eb82511e0e0a6c699817f1d4e0c5473c81091e1a04c42378d09080a35ec4dd8561152504c606e80110cfa04c43948f0f0ece215218ac17f010e00242d78f2282ff0a6c699803104a23c1c02a81bd001200440e78e79062a3914786817f06560604255921a865715346844315820a07cc00891051e1a34cc01880dd0e5e491c0478f0b0956101c90d429b84a23c1c05b81a884a3094413fc0e31e1909460de80090bae02dc128816104463c34784846f09b61a1a128c1bd002234cc41c8f0c83bb088c2b48014830319f406e915a82b718348c541558f3240fc22e801302b504c60768011006219f439287290e621d9c0479247159612ac14d4015820e011c0c0871c801300242b2801480d734cc008911a802b3c34004846f002a004405b806b1d4e03b40ee8f07026234cc0b080471e1202ec1fe906502aa041c73c8e450483422c78c420981da004460186870ed236e43d980170a1504c6098801103ba3c1c68387290ece3a9c07681bd107236e40e98e7903d608942ec82091e1d077675381dd065639120eec009090a3c24245815d1a6504c600a879c80d73c34004846f002a004405b81311e0e015424584851a663c240ee90e902a23ed478780ff1c8a01ac3eb41dd9e1a34cc0748f09002206f40eb81cf1b7239e4018867d0e461c943ab8731011e491c2558f0b080e4b644dd8a9304e203fc72281f3135e069c8658f0e826300242378015016e04c469981611e123c4405d83fd09b6054c0de81d71b7200f4259887b01f2042c3998a3f0f2a2c6a098c011016e0772004c011016e002478382231a6604c475381911e1a077668387230f3240fc78c8f090a9a391481e8e79039e0cb2098c0b7044634cc0048f07137a) (q (ReplayFast.packedGroup 6 0x2bf403183bb27ce10d45dc83b1176a27645db406ba562005a031c0bb154e005c031839b07aa1bf419986bf0db60da45da82671f19018e00b8013148619cc1f490291771004e00b801125622bf2008c01700c62ee416f809713aa004c008896280c74f9c00bd1d11775004e5dc833b05be0e741ea83bb1145004610c8d66801f3dcc6f884b11f11003606483250c7100267868013071600440068d331e22120c0048e0f006603a40388723207e1c9c009800f1d4e02dc3df903d03f639e478784f3017e38b2006cf0d0026003c753800d002212240cd8fb925da3c1c6e784cd01b62502009cf09001a3c2c0048e0f00223c345358ed30f461cb40098d3300664022009c063037a04bc6dc800f1d4e29ac00981d103b61dc405b8740802700247078063001e3a9c0de812f1b72074473c810303b63c3400b82011e120034785801119323b4c3cd8759002602cc07480ef034e34cc78181850ee24bb46e2820f22ce0d744308f132432158c788866b1599004e0068f0b1e123b4c3d1872d00c6003c75381bd025e36e40ed81d11e1a005c0048e0f002202dc52e8d330ee2371400984ab01560d440d24013801e3a9c00b800d1e163c247698063037a04bc6dc90510f5e1e6c3d381d11cf23c3410084e11712143478780131e21018e00b8f09001e3a9c0068f0b0012383c0088f0d00c63eec6998d09006603a40ae40639e1a003c753801704023c240068f0b016e32642eb8063030a01ac6dc80e3095e27f47d7406b9a320a1c263911c80c73c340068f0b1e1213846998d09001e3a9c0068f0b0012383c008803301d205840388f070e5a1ecc28584ab095e36246dc401780d6005c0048e0f1c8a04040068f0b1e1210042708063001e3a9c04280d31da6042c3a687a70e623ce424b857f02223c3c2c08e79025a06f40e88db90072023c07080950e2a3c0c16f824d05a2291c780412d801e3a9c0ff846f0376006c91641119e120034785840109c2391406984630c4a003c75380b7040a044442786ab07610446784800d1e1610042708e4501a60c8c231410b801a3c2c7848e4501a6100427084630012383c0808011016e1f5c9628f0f1e0a20d419140d38012383c008879f0ea24bda035ce451e12003478580091c1e004469980331a1201ac76940179c8a005c786406b8f3e1e8c3a8872d1bca1efa00bc4ab001a3c2c0078ea7016e12bc2568db91e0e01446c4905707da06f473c801701d23ee4699401783e6002470781011e12003c753800d1e16005c3a690450eb23be40d3830b0b023c3c102884109ee3c4c18983191e060bcc780401783e6002470780110f7d003e0048e0f002202dc00b81f11e1a003c07685d91b72034c783810b095642c40de82250eca41140358169035101ae00b81f11e1a176400880ed001e36e40698f07016e042c25590b1037a08943b2904500a202ac0358213001a3c2c0048e0f080a05fc22985b31b1a07840ee810d022205b4592410b801e36e4035810b00be017472281c31a65042e00b8f0d0bb203b40068f0b09c607c404280091c1e004408590530e7a40d482e81bd037e39e40968169038904b60698f071e1a03b40068f0b002e138c0f880850012383c0088405025a07169818e44825b02dc0078db901a63c1c02880a705be0434963802d19da0ebc12682d31e01042e0858e45025a15340b4c06b001e36e478481691a12070e0c492ec82d30034785840120a21b7c786412d801e36e40698f0700a2005c78685d901da07c42dc800d1e1600247078011016e1d943d78225044e3efc0de81bf066e029c16a8e791e060bcc17d810d258e262497985988217003c6dc80d31e0e005c78685d901da07c4008810b1e0604b48228765044a089c0de8763062e0f52096c0090f96383a085c0091c1e005c78685d901da003478584e30216143c18a87ae821700247078101002e3c342ec80ed03e2004419b82270eca41143eb40d380d6003c6dc80171e1a17640068f0b09c607c40048e0f00220ffc25681611a66036c05d8041083203b428587af0f621e543b3842b044a04ac0de911d151501ae00b8f0d0bb20034785801101a63c240358f0702c2122469940d388de034c0358f0681a700347858401002e3c342ec80ed09c612b428587af20a21b7a035c46f001e36e400b8f0d0bb203b40f88011016e122c03587650f5e08940de829b2161005e78785491e12005c4fe8f0c808b208c0f78782802f3c3c2a48f09001a3c2c0048e0f0a963b4c0b48e44802702dc350869b1e064064789400d80263a9c0068db9001f002470781c5025d00360098ea7001e3c3c0f8810b1e1a004c753800f1e1e176426e80d301da131426184ab001a3c1c00880b71932089c1e880170e461eac683850b0a1e34cc2378699008a4bb43a0856721ed003e33f80131d4e042c78684ab0012383c0068f070022003c73c8081020607ac0df812d03ea077c0e180b7061603641088f05062e0c4478182f305120b720fac0090026003c08584c303c104b623884db07fa018c07680410f8a414c85190370e8e1e44828812d085a4bbc51f400f83be070c786800d1e0e11c426d80131d4e03b400880b704160364185854b1c8a07b400741df82163c340068f0708e2136c0098ea701da12ac78785d905e1070e0858f0d001a3c1c23884db00263a9c07684ab0012) (ReplayFast.packedGroup 6 0x2cf401f8bf10112212c5ab85a9052100fe59e803f0c02233c92c403f96e633949178b570346212c7cd9215007d07be20c91d103dd07d63688fd283df07bc51789cb167a2dcc9e2848f14423bac5a58dbb0a3616e48f98bdb011107be5f881ee8343077436881f50342187a0fac1570bfa07be8e88b7303bf278c04441a595da0cec51741a1851643520abc55902ae0b7c79386ed03be187431193e70736403c5b6868d0abe0d9c0d08fe1067e08bc0ab8f270dda077c311855f27ce0e6c8078b6d0d1a187416f81a11fc20cfc1b381ee834310645c38a55005e014402a804b1bae35547ae81a51dd60eaa0abcf270dda077c30e862327ce0e6c8078b6d0d1a44bc958855f06ce025c451922f079a15640fa8b8702ae29540258e1b11120b1c2b88fb106fe06820fac0970d1a2db41b3810903df386c2b3857083bf4f9c1cd900f16da099c14288a307760da435f86fc83bb07749f381de83bb077457291d125622da20efd1d116d1077625381dd07620b345b291d11dc2077c5b441dd8776129c1eb902d16c607741d1894883bb0f440ee8a5a83bf10d45b141dda3a2157c5b441c5902e0774562867703be2afc0f78a9b25322a2c0e2864d0ac62b1a0f7c1f503ba2b140f98ac103de2fc455f864d158e193c48b41f583ba2b1440b86770d4a0774562867703de19bc0f98ac106662fc46ed8abe83e7278c40b41efa3a22b1c2b1881703ba2b140ef8abf0cee283424a8a8a83bf474456381df03d70e6c80741dfa3a22b1c0ee8ac5102e2b0433a839b0ac61a3454586491ec107768e893e7158d074e3328f30838b4a64545855711da004a0e1c6ef1bbd06fe135861481e70d449c383c30726103c1f983f1214e1c340e880f303fe2f4c12141bb965a30047608a02835316c48fb41a7902614cc20c8113240106168e8806302fe061404441a581ba48e4862419b923228540928a4c830b049405e417fa3a22f1a0b6c1d1138105a647c89a282c34744044412d823e147a088c11f13e101c6051893280d73fec2ac8161123e05b44968ffb00e201ac48e8111121a4ac47cb891a80e33fec0b6892d02d201c409641699ff605b44968161123e05fc2af892502d24a520bfc90d1ff624840b0891f02da24b447b8fe5025905860b6892d02fe249c035891d0c9e06140b08924830b05b44968dab030719dc40b417f9ff604b43358ffb02fe16d419f935f012d05fe0b6892d1ff623dc2af89251d624ac448d416da7ce3fea0b4c5b90b761f3c4914161a3a224bc2ba856b123a14bc490412d8ac62472088c11100e319243278070822314046c8892917e2249c21092bd102d0386311861b0bfe44e2061c66501861b449d240c38abe04b42ae80c30cca1c248e881691442038475d861b19de17fc8af40e181864744384811101c24aec0b481610ac202ec2f785ab13be10640bf816d15463bac5c0417f902e3bac5e6416d892214dc5d84169818602ec38486650d5e1ae40bf85610222038495d91d10bde16ac4ef81530ce61574096816d152a05a45b9417f8cca2b648ed84a082db388c710848319f505a64ef89ac82c328044f3849113a505761c68992825f02ec54a412d8aba038406181110cca1c246a5861d251617fc02590ff08a10386384920d0b9a173c40840c3969e030c95186650e1204bc070812d170a029a097c0c302221c246c38665254616b426884ef172d030e0888d870cca1c2409780c3093104be332870920c61ae2029c053029d04b638482928223199438485eb1151036e4af90811215030e2d189ee814702ec05180c301b6097a051c5a70cce04b4051805109a1028e2d380c3025a028c384809702221bac3338d3520da03d4359879714a504b605d80da8223009c8c3410b96763dd206dc0c30dd6028c1a68521093a2a846b740c38146030c9e7811101b6030c05185a70cce49e4085802b15420edc12d8dd881b7028c2d380da8223028c2d3866724f20d3406d410b8b4e3662081c18304e103f62a5917a81b7199c83840c381b6028c33380c310d2169c83840e181ea2b8206dc0c30b4e199c93c834d0b2a0eda061c6670b4e036c06185950dee1b541a640c38146036c2d38667093a03846ec82631002126c35c8b97253e098c00e85a70ba6239407a88cf0186282a070ce7f11a9036e33385a70dee199c69a86c9103e028c2d38667214241b2051c0db0146169c08181b701c202747ff80d881c3028c2d3918081b7028c2d38103036e027416b918101b1028e05185a70b2a126c06d83550dba0ecc1db888f013a038206dc0db0146492c24e849b0b2a169c333802700362e8436e83b7111e219404e8309141620f4085816f22c603f2085c70b0e1209140b286eb0e1609148e386570c2e159452440db8146127424d85950b72169c05291f91d5e044c109820510ca1c4c2228fdf11fa0b5c016822d141604e420c85370bba004a051c0db0b4e4e842cc85270206028c6fb41038cce34d2070c667060a0c2450582d919ed036e05d834c81a706cc54f8f78817f19dc15340b793be45e2059d2ed03cd02ae16b83c507690256026810903a6053a038c92717e224a2035c5631ff500ae015801f0529018e32389f6802f027c182401380c6005c0098a4327ce2ee40358f2717e21bb45d98eab176d01ae00b93e717720e6c0318bb50cf20e92031c01700d6))) (q (ReplayFast.packedGroup 6 0x146436988cf000602e48058a3a81fb350469c899704a9039e23f8efd1dba3c6c18e8f8e817303f41c488cf070a000c2aa81870ab21464369853d0dee0f8438780b9004e4764183928102a102e66ad86068007233c07e82a30a7e1b4c01483fb0c06104496d853d0dee056c1c2838907c205441c483cd0aaa156485c870f0d321aac10891cf05be06f414084d704620d5418183af02c6420c0a280e7010a02e40018273146e345a0a2c1451d0e39dc2748e8481cf47ac073901b061e0c4c73d40e79a1e34040f680e71cd5058e8e7886f113a06ec8f581631c5e343c11784e91c5508be6818a5f1c4d06ee7278e4b1c9a38fc27d8e4282c747ac80d830f0626391a0adc6d301fa14f437b82a3119e10448e790b925b614fc2aa855905be02ec34481bd0dba03cc0dd8b2902c602640eb815b076e0ecc427808121064b5c1bc8e571c6639247ec8e5283770c8c183415ba1ca0ecc2ea837904623a346898e8b1d1239bc07289ec829b146436988cf144e222c03740fd8a7e233c0dd855502e205bc0c385590da603f41b98f17029e2dac0268309216e053437785b10b4a0fd48e88e6703223ae468f8e9f1d8636b475e867102b505360268307061215540b885590da61bdc2a5814d10c640341d9870f06fe1a2c432414d91960ebc55440fd919e061c28c86d306fa0dec2f983b10b4a03f48ec854d25b63d0c0a68071104e18f20ddc5550ab209ec2d9814922de0c641838309064608bc1aa81ba845f08bc1d7838086470c2468890a70e1d0c661518095076e0ecc1799148850f3d445578f491aa63d5c1fc8ec283770e4c38741878cda0a140c3816f117e188a0c3c66d050a0c648fa8da5089a22fc6b58187075e06bc59a4187850e233c30091c50ab60a1418c8da5072622fc6b5844d23a247d42aa85ff0ab20e7c1c491fb07da061c7a781912162276c0658edd07b23acc0dd4319a38a15543368285050e15649998622850f47143368b5d0cda0a14027816f07060a1c2d885b30a7a2cd41d78d6a850f19b4142804f0aaa05bc2ad82a30ab21b4c6c68319050e06d218cc28505950c5e037814e862b181c1ba801d1bfd0c2e05a8aae85f7474416a89db05ef06442f042f183ba2c8c5fa8b9d0a2a3caa16acbff172a30045b08f6317e90b4e05a83a085a31b946bf42a7a3a235fa117c2f303c60fbc1178d7285474bb43d2807c81cf039c1878fcf16b10a1e556839e836b0d5438740a781760a8c2ab806f0a4a05bc8c480a709ee158c2ae85650eee22bc27b8245005206541438b43189242ec64140a780360b440da80a70546155c86e855d00de35ac292816f2312082c2ea87dd1a6a1bc45368377054d06d60b7806f1ad614948c4820b05a206d406c42d18eee15742b282450546155c86e816f091601bc6b585252312082c16883531ea50b46151816f00de35ac29291890052009c05d891115420a9e3bb85570aca122c03791d1054d06d61e681b48547122c03782a30052159405d852502de10fc8e891890b1e110c3bb82a7890a15742b182450322277c7028e091c0e33d46fe8401006a27720cad1d1032324e43a9406f80de14fc3ce415f8726397209ac65100b101be0138029026a15946b082a300de05cc0b780ff073239040c8819502be3a7c69587511de21ca484784831ddd0a8e00d8027053501be1cc816f0706099c0138029026a05cc08480ff0aca06440ca8fe10956454c0378d051a3e344c0af874d0e623dbc1518cea80df12ac084816f01fe00d41538d4500de1c8c392903f0e62057c7198e291ede3672153c26702de0e0c8a9810905474dbc17983b685371b4430b8db2852b47444ed429393be0dba148d335012d0a2e62886f685133cd450a4287804e006c7f78b6684ff190432284a684e7345c74c84791d2509c605d820084cb0a8c3ef42638366078c1db82f71fb905fe05e80bb00c604940bf8557016902f605e898d130a097e3268088815304240e780a884b738d469081771c0509469a2834d0b522d1a126d21317ed052e5ce8be11096302206fc52b0aaa052c06f8f73007a3e3c1cb84b308fe35e415f854d0a920af479e8e691f220adc77f805f03f6137478e82e72381052e7b98f8f029612cc7c28b330bb215247c84037816a2db43468f851f1e3dcc26d914f07fa1e6c828876d0f5e09342eb857d0a5610ac0a580371ed90936843850b1af2038c7a242438176079a0b6c16d03a23a6a0ffce91088e01c46f64059929a02ec03580590c1200fa02cc1ff256202ec03581ff00b2099c1cd82430d7a1b6c4a5855f1e4e0aa42ac82c712863adc976886b226223ea121c1dd0486129c33b86fd24422e9a121d3e703fd01660ff805927ce129a02cc1ff12620e6c12181dd0fd2252c793843505521c141dd894706c2156423488fb1d6e0a0c04f91311c760162121c1dd017601ac0ff890f048624c49f384a7037e206c47d4243a56207fe8e8895080a70dc4029416d83fe05b2038c0712215052e238814a830300c40c0424181c6491a117c2031d51089e1cc8958844b0e64462420f872a2f4a104c0271f15081e13a82648403474456d41f7867e3e620aac03d02a90686092857882af0b9c6e6403f83ba055c0d081f7083200fc22391d113963bac5a541f782ae00fc225844708720cfc0f7827914c107be8cf922e807f1b440f791d116e6) (q (ReplayFast.packedGroup 6 0x17242e580d905ae3ffa0a6c023116e008c0a8414b8046053445b814b104a054604080852342000c44f414d804647941dd814b104a042c42b80bb107e23341678ff102261fbc09e887c82970b7c04b40238216157c01140c5824a004a011c023012d01e69f388c68047052c0118079029a16d414c808100fe020c0a88da11d5e07944d380c5010201fc9128da3262e063c118415180f21b3c495814b00fe020c0a883af0dce36f20a8d335035e052c03c85b50532204c4b58d3b00aa1c4c2b39026829b0a64946407980f2052c03f80850736374203cc9990047052c040807f010616a40d99155142e078c6d082d905ae008c53381510462000c0d98a170102020c03f8da105b20b5c01180bb22aa06cc50b85a903c60204041807f1b420b6416b8a6702a201e4296858f02990546114813d093e3f22011c5a90366078c8aa8299067e126c24e82290046000c0a6820501b209bc2b18d62829b16a40d981e322aa06c4922830910f20eca0a5c14b014a0204042814d0e0619a44d88ff902c6054443a858710e105460af815082c71c0c33480a501020214041828f04a23a0417986b882bf0204042815f114a4684009415f810a01fc8ea92031109054604088bb114e4734446414d829a16a40a5809f014a054403484150b2648920a8c59f0a52149c01b414b8366052c381814d810a020c0a6815082b7000c009414d814a05348ea91b11161054646191e7118d0536042808310ed052e0ea86cf028e1bda085c10b0abe23bc08591af11b6030c79d88f48217052c08592b123aa22da0a5c10b119a22942ac91d30025042e958810a828f02ec03c410b821618fc406410b8216051605d883e8217020403f8145104a46ec44f81cb021610ba0a2d36d113e0214041888711ea479c477410b8832021403f80832422236c9e28447110503f605d8a7681e3315c627869f18b5039e1e2814681bf00fc54a40c793a62be410f8b94817308dc05581ac813b063403e80f103c5016e6cd8e3880a7264c0ae91e7132900de90e802c8007155c01b8003030e146436984d300a616cc2ac81870006016c05d8b91057a099c28c86d322da33bc0ee91d113222a5202dc053006e000c0c385590a321b4c467825d06ea134c7a184112372283c02d8793031a373c67791d11679016e0298003030e14642d986d30ab6097401b84d3119e3d0c50783750822156402d828723a20224131814b0c8a2cf45ab884b16e5016e92d80c7019618b418582d280a700dc2ad8003030e156428c86d3013a233c12e837509a63d0c2088555048a014c05d8b6b1d22150402d86f50dde02e415d925b25da458c15880c901964b1c35c8dcf0d2237ec08589ce8173091414380b506aa02e2029c09d0ab61b4c28c8187000600dc2ac84d30aaa233c1ba841104ba3d0c2f890bd00a6150415e824504ce0ae405c86111db2349c7678ed5047e3ad205cc6f5220e02d204ec0370266156c00181870a321b4c46784d316d614642a086ef001d00de0018283006e0a3404e814d0cde16c4001934b24cd027646786d30a3200dc6f1828d055205bc1c4866f0b622e3c1f085590aaa15046e381b902de19bc232870f09a2027434583ce806f1464369922b0006061c22980b90a822b5c2aa82a90ab6156409c815f006d02e628c86d3245616cc37785550552000c12e855b0ab2003c016803782de0e241dd91d101bd003e1c9835111c5000e2ad85570a32000c00780370172150437a82a907260b0205cc037001e0aa41c98e3a806f003c0c385590006155428c86d3006e1bd43378669119e48ac2a085f108a6106402882a920b6409c8e880e70322276c2f08d7505e100de0078519000600dc2ac91b926ae47442aa819100b60aa42f983bb017100de29d800f0006146436980fd06060c24028897f055200da07ec6d30dee15542ac81b481cf474430782f081bf064405cc3d7163a2bb49c88af8806f05bc4b48d6a801f000c2aa81870ab21464369800f0b6219bc28e88cf1bc6181c8ec8261060606d41f583e50701003e00181870ab202e4007803703b902e60c386d31302233a01bc05b23a22dcc5108e512049003e00181870a321b4c46789812372150400786f522da0c52007c8cf0006061c28c86d32372150467786f50546007c18a4003830e156428c86d3000619a446780b9001e402c06f80b50c0e3d0c8878037155e0adc6774037816a00dc5b6868d1f123dcc2568f8e81bf0aa4007c0030cde19a400780b90c7a45f45ee8b93119e4b3437a82c505ea0d1c3498d9523024574445937c801f061c00188cf0ab219bc33480bb16d6052405a86d3217a1a340078e5b05fe0b149168aeb05a2037a007c1870006233c2ac866f0cd202e405d8b6b02921bd417e800f082a073c34680b51cb60afc5558cef16da037a007c68d016a1b4c7338e5b057e2aac677803716da003a05cc0bb0da614640c38003119e039c17f80b881cf45b480586330c0d02e628c8559030e000c3378669119e1554369916d08b2153405c938505be0e141c481450c0a47644a7846d25d202d41808dc3037a035426b82bf07ba35cc07e80df16da25746b880e719f21faa06fcee501be37c20a2c3c3005a04e417d40b98da645b400e81490c0e474431989db05aa0e241e182f68007000c02685550ab21b4c29e86f70ef203cc3874003830e) (ReplayFast.packedGroup 6 0x8ec0a5815f14ce06a428d81b3147906a605d89b682bf25e42aa896d028a006449f895f13264cdc2dc923c829715540af8113131605144af896d084a052c8a2897882bf264c00c893f047616bc0a2895f03c2068c0d4800312da052c93089788297006449f85c7266d05160858019127e05143ec81a9003224fc0a2870d133d05160858019127e03cc00c893f1f3e08a405d806b22420dba085c019127e052c085811302be05140528b52828b02ec00c893f0e1a052c0af8fa10216044c4c981451316099c4ef91b70bc507562478187883243ba0afc1451316264c133895f1d2a15544b6414b84ce02ec035836f017605144c5802503fd05160a280190ffe24fa0a2c10b0da2006449f80bb0cda22d486c89de8217099c029c0bb06de01aa00cc0bb00d600644c98053132a061c0ea814502be260c08585b50e0e0eec4ff8bdb01120a441d9814b035e099c4698d5a82bf061c0a28053132a19a400c80bb0e12057c4af80a504b212641a6415f932607544c58053132a061c334801912f2124436b414583aa262c0c380bb00d6242c0a2895f2772057a0a2c053132a0514384801912f208a483b876b12d908a605d81ff8aaa277a0a2c187000605120c8c1ff06dd05161e880bb00d60754485814503220f6c188810b0956260c029896d13be3d940ffd0491b9907560c38053132a030c0ea895f213a3c7c2be41d5803225e402989950186260c0c38669132612440ea8f3112da27fc8b241d5830e014c4ca84ab1e9d061e02989951326006405d83d11232061c4af815d03aa242c06d93c5096e10640ff80c300fe260c0c882451d9237340578b7113bd07fe48c80bb1316448436c41d580a6265404b80c3035300944c5418780a62654333818713161b4458f80bb00d6014c4ca81871316199c4858a2d03fe25b20c3c993123202ec03585f504d6009448593f706de184c4b681131681014e05d806b00a6262c0d48187123206fc012890a8353014c4c58699132600640ae8d652049061e0c380bb132619bc029898b0d3206a44ef8557026a3aaa0d4c053131602ec03589930cde34c40448207030e044c2fa86990ffa1c1c299813507760a0c3e08af6830f014c4c58019017601ac4c9866f06de0dac13386bf1a62022415481870be60ecc2da80a50a6606bc00184d4830f0eec4014053817601ac0298187132606a41b586bf0d8606ee89a81b5a442200a0d4c33f022606a44ef418780a6264c00c815d254a0532029c91906761a641e8805312be061c13e8d0c830f19ac4c98267269e2cc404480590cea192449d40539232264c34c801912f212ac24892a50112061c133899d083212e41728052830f1a641e88d0d24423e520afc00312d9052e00c8979017601ac1e8898313fe0dbc0898a051731006605d806b003226540a5898b02be242c0df89191326061c33781b512da277c7b2939f0c1a3aaa0dac187003202ec035814b131626540af890b037e24641e88de3035b1554387418fa04a40ac37d41878296262c4c980191aca02ec035810b02c73df4812415f8296262c00c89931aca17d48268868829700641e8814b02be1c3c578809682bf0aac0a5c14b132605464f1814d97e202220a5c019132a246419d83d50776052c06d921f05d5052e00c8995123202ec035890b02961554516896c82970f440c88d66803302ec1e880a312be051c061898302962464590890b01b606440a290eb039a0eec0d189df0b4a146c00c859e8297028c0a3814b14ce408a0a5c0a31e9d051e051895f017601ac4c581471232052c48593b912da0564085414b814602ec03585a90366299c085919702b217241db888105ae08b20a3c0a3131602ec035826b12be264c0858e950b462a744b64145927e06441eb410b9306257c4c58993028a25b49dc84250216242c9cf89952126044c3e3910902ba021c8aa41459316264c4af83670bea000c89086130842155c4a8410b93160d9c74a8267224219a41aa8303059a02164158ba681072a8c4da808b142902060848a9280ff28cc0384079850a03ca011d1d1004501a604c83ce804702ec01180810ab201a2011c079010a008c08591a7103901e603f8083237a01a40858079234e008a085c55f00d1008e011810b0fea02143f8806927ce47f440440818046042c040807f0fea20a48dd8846810b051c0a2808502b6474c452408580d205140408085010605348f3814b018622c42b591a1113105360408085115a468400188968297020404291af114e46842b5888c828f05140118081010a051c2c387fa828f469c0a2810b010202142c38848828b01a4011814b029a05140a88f3b1186168c0a3935e82a346c48d387f6828b0534034802302a2201c47493450b4605120a8c52100d21b3c04280830d6d05360a580690216021403f8845029a214c9a285a3109a158c42184ff096d053608580692362157c426414b80d2042c04280830b4e237c0a5885123ce214a0a5c5a700d2237c337935f0296008c53a414b8b4e01a4011866f26be3cec4038145a34e230a034c10b10ae008c406808100fe07248d38219119a1fbc2b6889f23760512011c02300d220940a5810b10ae01fc04191bd11ea030c46d9211028901a60a58023010201fc041814d036623bc0348da11872285c3e988f5104e19dc6d44069829a052c04f809900d2))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce05d81f283ef440c0a641a5a7ce034a0acc55f01a504be95880d281bf047c1b740d3a3a204bc0ac84a701be034c18a81dd16e6288495440d383ee272c18a81dd02b2129c0698b7281bf0d9c178815901be2bb425381f7139607741148a2f034a09ac6b3836f05de084c089808709f108a60ee8159094e07dc4e580df15da1c1c1dd82fa83ef056425381f70cee2dca0fbcb7302b2037c576831503ba07dc253886d174e409416683b1077608a438086fd07ae0cf427186bf042a1e04134836885f70ec47d48b7283ef037c5768159094e06fc18540df83ee04cc06f41f782662a540ac84a703ee28bc17d83b883ef2dcc0fb8133152a056425382998cee239c001820f059a277c5ba41f782b2129c25a81f703ba2dcc04b8299017e0bee1c78d48853312d404b8b7316c205642538b3d13ea0a645ab41f796e612d404b833f03ee12d404b8159094e0bec434859110410a6617d87ce83ef12d45b08b3d02b2129c4fa8b5682b327ec14c80c303ba02ec54a8159145e09ac2aa8b4b06de15845e541598532030c0ee82ff16ae05645a5851705fa0d540fb8e8316790bf617f8b57053205645a5851701762a5443589ca85332bb417f8b5710da2d8417e89cb043e16ec5b9871106c2177c0d183bf22c2161c1ed849105310bf604b866905fe2d5c5b085bb05fa123c5148a2085fb0bfc5ab916505f90bfe09782ff069e0c1c18ac60906170d9c06f430793960bfc51781dd27ee3a945a542ff825e2dcc14281dd15020a140ee80a3167a272c9dc82fd80062d2a17dc5b920e6129c98682f7871e0222128c1fb04a10a0e2e28e00822304440e2410182020a0a17ad10f0669055e0ab836e850b0a1436e8bf106aa375431642858da214243368fd30bfa17fc7eb8355050a0c240288df722ba121453d4247a5b601c20e1cea121f638b48a1824681fb26a4015c02b05ee2c0417a8b0517e23c9c1cd8aff0e0a004c2b18adf0c9e14147ad402b85ee2c0417a8b0514360bec57f80fd01763c9c1cd82a914ee09ac1b783b90226193c21a838515be0f34015857b038623e207ec2fb15fe0bd45828a1b160e1b8407e42fb93520bdc0f58b0085ef0bd4582867923a22c1c17a8625160a0e6c1d2864920f90bd69f389a885e719ac57942f18c12037a022c27319e1008e011804485db008c86942d780463f8a16ac02320690b4e0118720841b008c10642d180463c52161c02322450b0601184ce8547008c9fd4299804634fa149c02323050a3e0119036851b008c79b42878046176a141c02310590a060118db684f7008c851427380461c52137c0230e89098e01187c484bb008c829425580464182128c0230e3108fe011901a845f15348be863c805707ac36782a905864dac0158d9f0a9e301a114c3d515d907fe3fc809683ab1ba4376934e835328742c48a4e82c7058c10d82191611058e49a821f12dd057e2ac8bae82bb2f649db8b12829b159c02c414b80062ec20a3c557176105160a284eb09ba3dfa0a2cf7b09be3e0a09ac13505ca0b9c6524135990e0b8c644410b92ce0dc41d340f5a3a2001a056c73b0a9a32ba00fc0c3004a2f0c5ce8be121fa0772003c0db130600644ca80072126257c4c98d650d4e007c24787c72356479c812865d08320b8c4c585f113d6246200fc019132a036c4c1800712be007c0568e3d1b7502b606d898300322654003895f132627d44bc4019800e257c06d8983132600644c585f5015a25e40ae89ff0cc63e8c16686bd0b0e4fc43a740ad828e006600f81d30006242c48c800712be007c06d8983132600642f885f7105e022402c8d851d75006600389930cca006449f870b003e46a40ae8a390cb9001e00f8019127e483c00f85b1132602ec0358d65000e262c056899b257a40940ea8918815b001c056801e800f265406d8007067e025a003c99301b6260c00f80bb00d6001c089855700b20dbc19382671b260222056c5570269014e20c9144803f02ec00f890b12da481c035401f803e036c04b401f80a6007c247825880a7007c247906702b9007e00f8053132a0064839893e80a7014c166801f1326468c770814d1315014e00c893f003e25b406d805304ce0d5c056898b06a243cc180895f2126021c88440ad803224fc6c1801e80a7007c02980191b0624fa029c019127e007c4c58351132625b405d806b1d2a257c1b7844513bd007e06d80bb00d6246400f80ad05ca014a056c993017625b407a80ad2242198c36085f701124c9c4ce401f803e03d613380ad817601ac06d8053812e0a4a00fc0db012e246405d89df02a602dc07a8053015a02bc71880cb003e128c70682e11c25014e05d89df0216130402991bf224103d605d80b7123203d408584c509820bb44c980bb112a4482085c0bb02a6277c06d8e0d22422cc42be40f58176054c4ef80ad015e0324065801d003e0b742518e1081b702ec08581450296057c0ae81631232036c2aa89df02a602b405b80c9019602bc07a84a5003a384c70682dd05c238420b1c10b003203cc49f415f8176057c4ca80c302c61d0c890416382be2654061898b017605144af89931d2a25b42e3909a82bf168c4c98019127e1c3433b815f1b1a058c4c5415f95ea052c0a280db1232257c48580bb00d646ec0e5896d0226146c9f98569083210f402c414b828a042c00c893f0b5e) (ReplayFast.packedGroup 6 0x18c04a840880c7003461f80630e4a1cc439386f30da21b4c0de81e50fd620e40c08241195a12ac658840713d24ddc65a813509ba0a041d78caa80eb00346278cb3184600d464b92fb00ea00346598c2325f6018c391903f001a32a40c5819d18c21f2c63b4095801a0e646544075801a313c03286cf0da61b54204800d189e018c391903f0e4e01d4630903d0f9631bc0e88c7680eb003403a8ca880cb018c39287310e4601740068ca900ca313c0bb8c6106f632ac18d820d0a9632d203ac00d0d8e0dec056854b1956136c1408cb480cb05cc00686d10da61b542968153037a019461f803110f6023c65684ab12a501960b986d30daa054c006885903ae041c63b817918c1018e00686d10da61b542728cad00c63ddc730807300ea322461f803302e6313c654810b0a5a054c052895280c700342728cad0da21b4c2378479195e10149448d63189e45a42a6817718c100d6154800d0da21b3c36a80351966337403191d104be095c032826b18160cec1c98b2280cb00340fe92fb05521b44367803519ba02d4237825f04ae3ddc3958789055e32cc36986f10daa09a41849153073206146648c5721e2054c0eb8c7e806b00340fe82a90de61bac37886d501d2097c01a82df0726454c1cc837d0766047465b8c93199631ac17381f9188e02540b6893d19fe019208ec00d0da21b3c36986d523a2061405e811d18c2313c0bc8153039e31da08ec6d10d9e1b4c36a86a118162cb404d8c8d18960f4c0a981cf18e5034e0068cb719260b84653403584be03a400681fd05521b4436786d504e6454c1cc837d006a018c0698bbc806b003497d805d196e324c6658c6b006a0c440fc828719c63bec08e8cdb08de1364146427381d200340fe92fb05521bc41818269196e324c653827308de224c08e921719c6492466d4273801a0aa437880e9060609a465b8ca7061a07f46498035146e1a7c3468ce284d31b4436791d12119097e074800d059503a615482af0d9e474407441fd83fa0abc61241fd855230cc8e886cf0da200346118c2f0d42302c47886d500c603bc37882cb183a07f404d826b06124b84616915306fa13646138c17062207e411f425d83f2097212bcc91055e3302114c64104bd08463068c7283fb30743068c2883ef003409a8c3f18760b8461e41f3801a32b46578c8909f6325a0eec00d058906969b9938282e31b1c94f415998aa18ac626414d8da21b3c23380bc825f4744640817b000d03ee240847d185d035601f86f30da21b4c3788cdd186611c4668844f1ac229840258fc680b31e8c137400d801a05c406a80590de61bac36786d305522454508838910f208442f7857c801b016436380fb01ae003207dc0590d8e04bc07d82a901b211ac31d412f80b21b3c36982a9122a28442be86f30dd617bc02c82a90d8e42b2074c68d1afe331202cd1d100b203a4367868d1afe338a074c6cf0da2016405a8565177a1b5436886cf00c6034e0bf88b880b303a402c881116860694731405981a6016436782bf0a9a330c65e80090c560582074c0d300b20afc55240d380b21b3c06991d1011200640978267058e03a46508c33006a053406a817118d60e240bc88791901053661986c91022135c5a18ce1034a154c1bd8ccb063607f444982c319b903a606980590d9e47440448019025e053460f803501d2056440881a589ea447a0acc0d502e20e2462f887902f231d2074c6c919364dcc23d8c9f01d2234464e84f1102228ac46c414d81a6016436791d1011200640978267058e18ac314814d02e20dec4088b4302b200d42a68cc719aa0c6c0fe82a319a5056661584f51869053636791d1011218a4315805906be0e240a68cd9106a398a0a6c6eb0de21abc37586f109ea2e5a097c355025e053415c8c1d190a18ac3148c8f192a13d4408817118ba0e240bc820318e5053637986d10dd61b4c37886d5058e309400490c90c56491465e9381051504be64982b91985047666e8c33007e224c894847f19a1034e5088059856a0acc02c8565007e30946618483198101661598355056a1b3c61282ad191600d4661835f05424744044805902e2153465e862708f633141978cc1197e03a446840598d9e474400c86f30dd61b4c37886d518c605dc0bc828b18f2054c0e7922e807f056401f855901a500fe05d803f025e07740a6805910ba07145a68013034a034c1cd82a90012095c9969077053a10a420e811d04e61dca02cc03f01a607cc59f85bb2562016407e41f383ee00fc05d8a8903e602ec06992b114e507ce2dd80599ad207cc02c414d81a605340d2803f16a22d6c069920504424ac4573412f817606940978a8f168a07de0f9910300b107ce2b380d2825f07ac069403f81a60e6c069812f03d604bc30480bb034a00fc547412f8176069406981f3037a04bc0fb8b5b151e2d14573812b043e0f5c1dd8521244a41545b5853083ef07cc09781f7045208be9038012845304bc11441f78176034c0e28a73120e0d820f9c0d3256207cc0fb8ae3138e004c45c8113059d07de06981f3034a08a40fb8b4484530aa40698521244a3c9c377838527ce02ec80083210a9608bc75b91ff1fea15c470b41f381a64f9c05d81a5151e26941548521070a489419091fe834b06940f9862516da1b6c37e83bb0c4a2db406986db073600fc1c0827f052d)) (q (ReplayFast.packedGroup 6 0x337c6368cc51906336407784db03da0adc8cd8ca280970004006804b19520adc15e81f280971b3c36880bd02fe0c4c34e805901d6012c633862705a6085c5fc4059800231fc63e8c7909b60ff431382bd04221952025c05f0d3a0c4c00086f30da61b5407581ed05a6334c62a84df05da090c0a94045806200346718c6b196e337466b8cd119020c4c26f805f01de3c640f68058808300c420d800d0de21bac35880010de61b4436786d30daa00fc05a8ce318d632dc66e8cd70626137c2388cd11ac23ee45758c81127a05d4080403d8a92008e01e80310d8e01047319015004600fc018800d0dd61bc435a86f30da21b3c36980b5242e338c65b8cdd19a2132c34f823c808300c4006800108de122c2448ccd19ae32bc66c8c6719aa334c0a2869d0626017c0fd80ef04f612cc1768c42807b116c7314031800200c415e803d0002003437586f10d72122c2448031033e012c8e886f30da21b1c36786d30daa0d2c0bf8cb7192601040cd80d31df60b9c2658b7d188d010601e8001001a1bac37886b900961b443678031033e1b1c2458489069605fc65b82b719420c3c66b8cd107fa01048e88cdd19261b4c36a89df08de0c0c4098efb008a12b466d404b8062012c03a86d500021b4c8328109007a005415b800d0912122c0318cd1196e324c66e8ca118d631c466b804301de0c3c12783fd09b61c6a031c0310096000401e848900ea1b543698153002a398c039806280eb000401882b7007a474437986c70dd61b3c378893d0912122c1a581590111012e0cf8000807b00c41cc804b007e47440188001001a1bcc36886eb0d9e1b4c37886d5057a4bb4059830913be00f405b8c4b189e0b9c15b8075127a046c09d404ba3a200c4000800d0d9e1b4c37886d501ee066415e818d00fa4bb400e804b061201d40cd8feb03ed01d6378800d06121bcc36886eb0d9e24f46258c4f18a6001430682e714d101ce0008fb900020664109806d001a1b4436386eb0d9e1bc424486b9069601960bf817d0179018e01880010a86438202ec0131202071201ec0010da61b540c981528063000400686d10da632a4018846f1986122424592f1198232f465d80ef0d42136c03d8f190f4241443c487af16fe144425584b31cca31045be82df06820d141888ff0806b01ec0004031998600fc0188cbd08ee3302018c03f004632ec23e8cc08047000436886d3254d0006000800d25e100060118399007a000403a803f00c600d4018805d0d9e0194350812e80cb1b4436386cf19ba4a7c0bf405d8062008c01e800100ea00fc03180350da21b4c36a806500ba31fc62b8cdd0a5a054c922810b020e0f2c63490a502f2053202ec6f30dd61b4c37886d50d42320449e8ca1248a041c3e68c6a8063008c000807500c600d436986d500ba327c0398c5702a600c40de81d71922351c622407380e6017436886cf02fe3372039c03500ea05c401f4031801a4bec36886d30daa054c08581bd03ae0b7c0188c4480bb01d401f80350d8e4a7c031803d0d3e1a84011800d00024bec03a80350de61bac36986f10daa3284671805d0e4639840398c47006602b449e405d861e01740488ce109ba08341318ccb03f60dec6354091a07613dc80f8ef7194d01868e88b2c807b003401a803d058900c601892391cc100f601182670d9e1b5410091d1073249cc1b74023801a00d41644001984a00040498197182900060498c15012200046148063006a307c1878061185e03bc03a86d30daa14b40a981bd007a30c40118c3509be025425584ad096630b46098fe9167221640eb857f183203fc0838d032071008e0748075185e00d460f806100c60c3c0008c290122024c60a86d30daa054c01e8c31037a309401f86c718560d2c26d8155226e304c61381d70046306a074c075185e00d460f806100c60c3c0008c290122024c60a86d30daa054c01e8549186102566128093182a02440318035183e0c3c61780ef00ea1b443698f2d0a1a0b7c3d7810b0eea2d6460e403d837a13741608c1b03ae304c259803d01f1024e04880fb012902460318091185d011612780610da61b540498a9700d6045c02240938d9e03d4092811505ad00066178063000202463508c328003018c032805701d2304c08e8035183e0c3c61780ef0da21b4c1a087850e62024c13a8001095612bc86e8cf71859000600686f101d201d4617806301de01946098057023a00d460f830f06821e14398878b0f66024c1828f2d01223dac26c8001186a30b43128efa81271b3c36a82010da21b4c5188a4b14e212ac9c48092823b1b4416f82e322963082074cc3301d230bc9708c2d09b201940318035183e0c3c07780750da21b4c3508f2d068212ac3c3937720a21014615862b213d03a603286d10daa0b7c86480e901f700d40068399059103a661780630da61b549228c1518661a8404ad1d124e501d601a800d058a11bc36886d300ea02546148c2f17de101461584771865025603a8c2f08fa30ca03ac075012a333c07d8cdc815b075c0a9409580ea11bc04a8cd308f6337204ac6d10da600d4006905b222d01d65648065806a0772031c00d1966308c0318483196d018e0068cb318464bec01a8c97007e01940318ca9032e1b3c00686d10d8e32dc94f80bc80c700346598c23006a325c97d80650d9e1b4c36a8c4f00ea) (q (ReplayFast.packedGroup 6 0x660328019004201147c0806327ce01c2018c649007d00460228031002101c600c8baf175619e449b4011803209ac0328a090022018e2ac80208033019401880710032000c022806300260494989836f0c1a109413381a71705018e01093e700ca088403880030042158c01f8e9d00c501c601883d10352293c0108563007e3a749f38a5680cb019400c8025008901964ba802100320b7c03289550b6a4d144bb833f12e202fc3208973120e1c1a032c913095625d400189550042019410983d70776278c21a897280cb258400c8367004201144f18e9512e60e6c79382a90ac6099c16380578dde02ca022c0210abe008402b804527ce2f7a022c05700424f9c022803f0af615bc4bb8063a2062eba022c01900ae011401093e714ae0cfc0318b8b0a2a2f12031cbd7149e0a145e84057808a006402b8063067e01c4039803f02860192039c0210af615bc4b780131cb24c4a038c019067e1a64025803f0d5a019634c802117e20e6c3468f5b1eba192433b8be280c70084031803f0af615bc520891280c7293c1e8850500b206a42f08a4e80b3159c01040578042159c010855912e2440c5d4404b8ac60082022c03105be025c00c40318abe00868e8803117c2012c133804500422fb4334835506060b343598673174e2faa010c04b00622f8402b805900622f840108b8d0c161a8c5f540578096015c0188be101762af401f8267008a18341148227000e4c4c0a5405780ae00c45f08bed0c9e00845c6842100b34af45f5405780422e340188be10842099c022866906aa0c2404384bb09fe1ae43848bd880972fac0188be1008a00845c68e950295011605d8abd00422e340188be114b209ac1b486c30c2610842128147007d00c6018815117d500c60188bed14b200640228637249e2c4a022c0190c6e0eec0188bed17d619dc52c8021171a2c4c19d83b1059a19849ad82ea8063000400c8665163d008600c803117da01145f0804b004a011402c881300c6015c02a802080c7000440980a50cce16d422a829f048e134202cc4410049012e012881304b210cc05d8070808b0004333833f163d00c600c803117c20cfc3358fe7008a10e489781ee808b00640188be11fce0cfc02285ff0c0207ba022c03108922f82018c031004a0062018c03104520064052866f008a0c1439f833306a20ae458984bd07a901161668f7917d501061159330806300640128019017e2faa00cc0310ac20062018c03123a200642af80da806b108c01f4031a3a200c405d8abd006a2c4c4f3811f259e219c9b1403d90ce071a018c55f003100ae075823e803300649f3802a803300d40188a990056010433291d113ce02ec55e8035050a29640ae8157022604ac08f912f1762006421d803d16e22e34405802d21d6068c0b24041a3a202ec55e89e7006a00ac34c8be102ba0d841888041176204ac9dc8190808302ec8e889e7006a2f845f5836102ba0c4455e802b008a29640208156808b02ec4f3836107762af42fa821f11660b7c1d882cd0cbe468c1df86f90e22177c0d18e7d234a049c8014041823e156c00c403d80fe19942238dec80634744589402ba3a200ac018803d1b2d00c601589e1006a26e48e889e707760f5c110856711fd00ae020803523a200ac022804b1626287401883bb161e00d433b86fd0d7e3dc400180fc809747440258bd90062010402583bb17aa228433b83d7075a0f5410e8215066e1c0427182d0809701148e88041006a087c1b083bb077e0ef41d983b103460b3401888b317d619dc32f81c702ba1aec2fc85fb024e046419e85bd051d011601a80bb14f207148e88abd06c20eec018c3b3258e0e6c1c1402b806a02ec01581c5106229e2015c03500562c4c4188bd8805700d4018802b106208ba015c035240e00aa018c57302c6359c58489350ade00c2020d1d101762fb455d89e50082295c0228bdf27ee057a022c041006a2c445eb89e5043e02ec8e88bed00020e6c79385670dda44bc7e98559048a37e41414041a3a22fb40208563007d010601a8b1117ae279410f91d117da0e6c02091b5155101068e88bed07360b7c01a8b1117ae279410f8be517d21a343408ec5048a3a8487d81c302e6059c4208f5d00ee375c27f862f1aa900f61cd89e6806b4ac48e8803517d602ec55e89fb05322fb201ac03513f62fb201aca590d3202ec55e803517c22fac08781de806b09ac3f482f6806333f401f4023918217fc300844d03dd005605f8024801b19243298088800300c400686eb0de21ac401180350002005415e803c802b00c400084890836062437986d10dd61b3c36986f1198605fc00a828a807b0004244848b08de00c4020803d19c5010601880010912106c2458189001a1b4436786d302fe0adc00a81a501e2312c8688c52807b000466b8cd119260adc27d8ca0806b008c018800100da1b44367818925da153420d80b519ae330c15e80d4804700f4020855d007a00c420d80010046003437886eb0d62010401a848b008a084c07b82050492012c6718c6b196e337466b8cd11986017c18980ef09b63c641ef905104ba332a025c6cf000201b43688064808b11bc018841b001a1bc437586b100021bcc36886cf0da61b54022817f00b2012c6678c53195a319463d8ccd0d3e136c0a9831300be07b417681e680b300c4000800d1972) (ReplayFast.packedGroup 6 0x36c9cd811d800e04b408b803d01da3b8c10f80bb102e040408f855b01e903b62aa803c81b700f40e980db0039038e2b080f4807b43b401e80bb102e05e445c403d807a038c008809723ca0eec0c98b48807b038c00891e50776001c09680bb102e1c1c01e40e3a1da038c07a91031691038e87680ed01c6025c876857f01da057c003812d1fe6068c77187112735038e2bf815f1dc6145c003812d01c64e6c2c280ff90ce0d82071c57f02be04fc40b8ff303464784003812d0e0e038c0a840ed969206340c983bb01fe007407686db02c247cc154854f071103b6003812d21da063408b81930776175c08e80c30246359c076939b01260642076c3bd077e0eec28b81bd0766068c7f991a10b161be407640ff81fe045a0c9c007025a045c92781230186007407fc26b004a03fa0c6c00721da04b405d88170bae0634059812303261c1c816815102c22fc42b0801d034203d20c9c1bd000e04b440b82df023a0eec1df83bd0766068c0d78ff32342170437c80ed07b60cf413787a903260ffc794918d092e442420f801d1aa200fa0c9d3130323415407a40ed87a61a9c14980ed0f520b547949312831b43b4931939a803b474400e4111a3a20442041d1d10105062e8e88288830b47444ab40c7a3a2031a0c1d1d1033506068e88e5e8137474404d417fa3a23e4a0bcd1d11f8505de8e8902e82e34744988416da3a235b20b3d1d1086d05968e8845e82c74744541415fa3a2444a0aed1d1119105668e888f082af474458e4155a3a22a8a0a8d1d1174505368e88af8829747445d24147a3a221fa0a2d1d113a5050e8e88a02827747444d04133a3a22ac2096d1d11655048e8e88c10823b4744475411ba3a229c208cd1d114c5045e8e88a6e822b4744600410fa3a2270a085d1d1142903ce8e889b481bf474444d4007a3a2083c00380bb102e037c00887ff00064a0c5e640df8ffe03cc06f855b0215037e8e8863f140202ec40b826701be001a085c63f04ce2d2407fd1d1179a3d9450040e3a3a22ffc00891130b0502e65d680d880eb060c10040638362004201ed1ff00e9007e2cc8010803b007405d80b8803b0074591801f000e02ec567803d13f2018c08e8bf480c7004400e8b2301c6018c5ce9387000630240d192611785038e00e87ff164500f600e813b012e02ec567801f0232001a00fc10f003b03fc01e8011003e2f0c28b801d10d627e200fc01f14d200744fc83d101c62fd413b91d70201038e00f801d13f229a4049856d1315024e10c812c803f00f4008801d021627e200ec1170b5e007c001811b178600740528eaf012608d43aa800708324c4a00fc117003e302c534924f022e007c6058a69181219dc01e801111ae0eec1df83bd11460ecc1d8839903460b34003833b1ece2dd46f582eb05d2197c07184d9024604542018253051d04660089283028904065328dcc817302e40808bf5007a2c8c4fc8acf0232001c08ec11f15a227ca08cc03d021f083c59141018aaa2f0c01e8b23017227e42b080070aba04cc41d8ace807b02e44fc810f007a086408e403d81fe043c05c89f9020200f41eb410181720402087c10f077602ec56781191786440c82a898a82332fd405d8acf01720f444fc800314d2046460580a3173a022c4d58f2a821f02e45fa836113f102e605c8b230556045a05cc0b90286025a05cc0b90cde02940a18bf50366425c757810f0466262a05cc5a90a4206cc8ef881f0172163a0a2c0031785050e1e8813b9646450431b8b22822f050c04b83d717ea08844c5813f159e084c08b8143028a04ec757414598122e7437f8e1f0d7a044c7d193050021050e5fa81170286156c6b4898a82870eec1d981a323ca00445fa81171fe62f0a09dcbf5034604bc09ac1b3002104be2dd89450e9d04762b0898a823704bc155801100062f0c33780a5034646842478fc0803f16bc04880b7055615742aa801e803b2e742d7811d0236302c3348555076e48bc05d8801003a009c50889be82370aac00883b30776046a08ec2ab002204bc8f0811c825f2e741558c09025e15545e1412f83464984008411d80e6302c5ce811ba0de302208cc8311645045e2eb85b90f9e369a087c5d7012a043c00881b31d5e0f9c8f2410f97863d047b489f88217000c9318bc2820327e408f812b131615b45e140ff81762b3a07dd1d1179d03e68e680fc81e3018c14888d280c719bc2d680628003000417a40ef8002091a074c0011bdd036e00081fe81ab000451340d380024e9205fc00125b502f60008522816f000434740b5800222d2059c0010fa502b60008db2812b000449540938002363a048c0010ef502260008fa480ff000458f407b8002461203bc001065101d6000865680e7000451a4071800235ba032c0012455018e00092c280b300048ec404b80021bda022c0010d9900862d380108033237401f401180424ac4025803f002200841cd8ff71622157c584850500322c343248f5a80330044010801903d62c2a00cc011004200649f38b108033004401080190abe2c2200cc04b007e1414327802107363d6a008c02127ce02ec022801900222ad455d8021073607ac55b868d0cea3d840258030808b00445a440198176004401093e71576060c008802127ce2aec7938705038a012c6d5803e80230164008801900ca0884010890707ad)))) (q (q (ReplayFast.packedGroup 6 0x4020814b24c203ea000c5af0cde029439f80011b61010603183bb006e04d48378015228200dc03183af077606bc059811700820ccc7e282071d5a2cda031c00307620b3409f801d002a02cc01b813500c6001c0d18f9b0bea198c5d3848f04b207ea031c0070a2e3de407d404182c20a9c8094037800600542d7813f003a00dc33780a51d5e02ec0f2823504964a3457d848f1a5a0b348d18006806f005409f8037016600741db8007059a17d432f928503f500de00a85af03ce00542d7803703c60ecc11c8040806f00542d7809f013200dc0cc8063032e02e2031c0150b5e027c01b819900d100de031801102f200da020c199079d005600a8089012a03bc020870e8113005409a80db002a057c09a80ab002a057c09a870f00960ecc00a815f026a022416c82f903c6079410180bf026e067c873817902e2036205fc0bf0b1e128c03180d9846204f47e44089826a0eda00ac01501b604fc00e80070bea036404480150296124453e83b681b3005404a80ef01b21c3a044c015000e19dc09f801d100a0eda00ac1a3002a02244e4815b000d0226044801506a2066c08a813f003a11147d48006811300540cd870f011203c44e44015802a03c60d1818e802b000c0cd81af034604fc00e8193012a1c3c00383c301e23da407d81a50029064e2dd81928337068c077818f139216ec00181939fe622aa0c7c0070922161c0add26102b502ae055823701a6063c00840d9814a025475783ef07ce489a020c5b5014a010409a8eaf015608dc45e80d9033604da0c8d1030321063e0c7819301b107de0fb8f54826f04d40af81a081df02242da8703001a0a4407781370d2e25aa077c0ef04b1003e3ff870d001d0146028887283c3157c0f08555017607fe2b0840883c31c342d7823b0bde044c11d85af03c2082c1c9871f0b9a0d6a0fec155023e05120fdc677029506fe0fd81bf007e349a0fdcd23036e3b520fccdd31e5e0b9c777409b8bea184c95e81a5013505d672981751d7d07de7ac85811d1d07be48181a50fc10016002836f010507b6135861283bf06fc7ad406b805a042c0358201249e00b4085806b04020cec0f6808324420baa035c02d03da020c079806b0392219c1eb406b83be030c00e81ed02aa03cc109821900d615dc2b680c7026643d4996813083db077c0f6820103de03cc10c856100d507be0168d67021507b604881df81e6071410f81df03da07bc138920500420d340f9c0d3003d07be0e280f3005a20c408541ed81e60714016810b21d605520efc1a303bd079e069801083bf071438880f283bb12dc0e7c557014500fe23b803e838711d401f41bf88f200fa0dcc47f007d06de241803e836711ec01f41b188e600fa0d4c481007d069e282803e834b193c01f40118b3600420d0c59d0021067e2cf8010833b1684008419b893600420ccc5c90021065e2e5801083271744008418f8ba600420c6c5c70021061e0dc801082f3149c00841718a5200420afc5a9002105462d280108263168c00840d38a420042053c4e704a101d602a8316807700ec09840738b620bca028c6090fcd00b60168073040100b609f801d0d32034c0038075005a058411486db1d9a05e40c78170805b034c0a8813f0d320074003807502be00fc06984170b4e19bc812848f174e0b3412c8d350996014447080a7005905e6337841282bf1a6403a813f003a001c812848f01a6193c7749299257a04cc0aa84190b4a43ba069c007027e034c0e28011003a19dc812849102aa19bc755864f0aba00fa069c0d300210546001869900ea055409f801d026605c400381510dea04fc00e8ba7204a3a54166848f04ce45dc0db9181038a0d4c2818a19060105460aa8133000e04fc00e81710d3201d494c803f0aba07142818ba71d2a16dc25d413f97e204be00389e302c104b6281815481a7001c0018a51026501ce0039073050a04a400e85f500e603cc09682cd01a600449428155012244cc0e240d3a0e601cc142801d000e04b41668ba70ce603cc094866901a6071410f93b2825b00341d84073801a4794008866900e6000c09981c5257e0eca07fc0ff1cf904860898121257203d2091c7f30039047610780f481db02ec0aa40c7884200fa05ecba70039005e0aa826b14450036001800d0cd2005c9d740a389fe00fa00bc74320e6099c051800d0776001c14280c7002e05841db81a303660044076926113921a048b04017a0e60eec3a180a304ce001c14280c7001a21a4006907307761d0c0518267000e0a140638d2d0cd2004406d81a3017a005c19980ed24c2045e1ea814c81db04bc00940db801a0eda063c01d007a3a5404240bd91e6082405e40a38176028c3a18007050a00742fa80c704ce0d5441e86b30dde3bd4309834d030d031e006835521e500361aa800c810b004c07e8361277d00f606383d7029900361668007050a021400e4007800e000c01e4007800e04b408b80db024604749cd800d003a06fc5a4400d823a4e6c08b8007025a036c091803d001a20c42b48ee2801b04749cd80ed02a2045c003812d01b6048c19d803f0a0235f495586a904ce10644ce800c823b045c003812d01b6048c19d83d5023a009400e411d87760ecc0d7803d2022233a076c11d273600f42ab803f022e001c09680db02460cec0768ee30a0a482c776801c81b7) (q (ReplayFast.packedGroup 6 0x3ec07f836f273e0454136841902ce107433785ad0e2e132a005c00f0c6e003c04b800b0dea007c00a8017004a002c003866b005203b428b8f9b0346009a014c025001619941384027892241bc44891e6802f005400280bb026500560078025001619943358007002a001400b80fb01fa22ac19d8062802f003c04b801701c5007e069818d026a004200bc125000e0094989836f0832099c4f1899d02c1003e0078367000a005c0148408802f001400787ff00d2007c0078027006e030c00b4037828601842b0904f01e9009e013802982d60e641c183bb14220aa4020402781ea009c0ab80932769009e0028027117203f2013c19501ea040488193be803f1ffc00f8699001e0d9c00380271aee0074014867313a20a9a014c36b0d7e06d45ba4027800a10240b1816b07322acc9274023915604ac0a2401f800a003c0bf8068801f02ec002800f003e0f0c38580f306ba1f0c1d483f70812084c96e81c6801f008c00f80f3001e071410d811c801f003c00f4023803e03cc01181e115a2071a011c00501e6071401180d30bba16e401380f5081227cc9b281a3006e00840084027838a08042f08565034d008e90281c4803f0014094806b0b7204cc079810b003e0804418833b249e359c0e283bb031a3fcc0d181c1019a0ed200fc0f3003e008c10f85610389008e1eb83bb20a9007e002806b0b7204cc07980f5081208646b481cd038a021c041806700a6063200bcd77003900162ac800500061ffa002c017000600142aa855b003e01340a48557004e01cc0114027832a2dc403b401f800a005c22685190a821bd400f80490c45008e5b88294803f005c002844d0a32156c2aa91b9032a09148fa855701ea02ec0118ecb1a4a016c0e1854d1da1001600b8519003e00148dc88bf035e35aa011c195048a03d40118cf5036e382a011c1fd01460442002c005009e005a002c003002e007c8fa80af0ab615540ca82450aae02ec013802902de02b42fe80050a7214ec01e80231c6e01f406480cb15d20a543488e09215e0592011c00701ea339c67f805b052a06fc0db831f25d233d432d8d1d05ca062a002c55b002e02ec013801f015a17f40b091f50006001c0b780af0aaa065412285190a821bd431180f504ce458c002825b19ce07f42588836803f005c28c91f30006007c09c8023015e156c0378555032a091400b810902de00a408985570176146429e803d033e012c2a492e900b20a549458d590d65016676d8ed70b0239c2025c195048a05bc8ae85b900960a5476587bd0309012e07a928b04ce458c1b781bf025247240e2403d8a3220547e84023803e04e403780170cd637b439b848f000e20dc0b0401f8ab6005c05d814f000614640118044802f02ec2ac801f0b6216cc2d580030a32007400b804b007a089403d81a300e1012e00b851900b2239a00bc01f0b62000c2d9801d0b56005c0d1803d0096156c03dc0f5032a07240e3811f0105012e377820f11ce099407382dc807b16cc00185b101e600f409d4017803e16c42d9801d02a216ac03f801701e600f60a2826b0095005e00f85ab0b6605442d8800300fe007401e801704d6022c0e2807b039e12ea03fc0030232042c03f836b0d7e25941d9407f8006156c0c5403d803e16c400185b3003a16ac01e810b1446012e03d8f32807b0ecc9c383b707760b349e6803c803f15642aa80250a3201140258113003e155c2ad8b6b004a0e3c00380f5000600740ca809b02fa06e403bc5e10132046200fc557004a146403b855b003e03d203bc003004a146402285f1003a012c03b81190276156c07a807501124d94307807f01460e42044c0030232156c07a8025027600740638a2300ff26ac0438a0a809714642aa85590ab61504025801d01ea106403f8089008a17c40f6801f838a03cc80285b90b760d3400f40898ab2009203fc559002a156400185550a32150420c85570ab603d40c5818100fe05b40db817c80ff000c2aa81190ab606042f0407b8aae031a025c5190a8210642ab801d009606941b6804480ef1464091404b8006007428c811b0096155408a8003023616cc0a885b10286052c04581dd0922001a025c0bb012900de04481c48017002c000803700160ecc1dd802500f601dc892804182c249d4003400b8346027c020800b009646842478507271d012e0d180bb000201fc04b80b5000e002c04f80410a2e00547cd814d02aa012c0a5409f8002027c05a8096813f45bc01281d3035902660ab8d67022902563f98200811304b41004025803a000401240158002005405d810b0ac215540c1806991724fd2031c3d507760ecc1d881a3026a0b34911404b8676493c1dd83b1059a2a3400e804b02c23b84003404ba5223e52020c00127ea02ec099804b01f6005405a80fd0676010400e826b04fa000492793f4808301040b085fd269e09e40fa404180024fd402580fb0db619e402080b501fa1bf449b83bb003a0ecc0d7875b006224ea025c00100fd0106009800b0b7637d2005c1350002002c01bc6cb00e1002e00a800b031a04da005c015006e057c0258001001600440d585e903c60edc0588fed111e0eca005c015006e057c0008179076e3f7491784a305b626cc7f6822d003a078c0058620806f057c0cc81e6802b025c000c007006e018c00a83af035e04d40d180b30006) (ReplayFast.packedGroup 5 0x2401383c10176006475f855f000a00540eb8173046214b4054802303b2353c7ad80030dd206a42a4854508da1bb47a38011001a033c94640278012353c011854d0005006601180bb0012353c0bd90951c2a040c00c40238ac6000200ac017017600246a78173048a054c75f817b1c29002600080bb001200540ba8e1502e600142b1815300ae1ba200ac017000202ec0048ebf02e6008c70a80050abe158c00a92ed043608840b4802581821ba2011c107000a4192004c0010abe00040b980090ac64bb2004c00102e603dc004802f0ac601f2004c0171ba63714729805f02e640cc1018f3f040a3d6411880f7160638b474781e9048a06f4011800905620ad47ad8eef1e5e372c0fc90e300760c4439a808d0e5e3d74790869904c62f0431a882715a5008e00b8dc51ca605cc81982031e7e0c6c11880f7160638b47478105040a3d640f480231dde0aec92d8dcb0912029c7a64023a1be34ba010c035273d007e00080170abe14c200ec39b0001002e00b85c5001500662a68018802f4ac40004015818a0712007c0071a9a000e00380031ea1002e05d82450fc2054c7004003836e3d32000c003000241cc00540038006002a000c0010015000e001800e801b45349a7844e800f001c0d9803f1a9d001e0ef8d5280070e3c958907311ce0a9c00382cd00f202f2000c0bb0006034c09f801d000e00040078003002a00b4002800d002e4ed400983b313c64ee4775818702c2272420c80d5004241d200bc001005a003400b8191277d005e000801d000e00b42fa800d004644ac10f8ec10b72007c00b402381fa058c45c401f869a36040d1819c802f087c01682df01be0ecc07f83db07ae0ec40d1812706220efc16681c92006198a00ac131016d000e001801f001e00341d882cd000204fc00e8007002a068c0488ba70d0a12ac16f8023004a4efc06f8013002e02148d2821f077e00e46798fbc804b007c007800d07620b3409f801d000e00540d18091174e1a142fa866309261a6416f8ff3239a170c37c815d07aa00ac1eb402381f2055a00fc00f001a0ec41668015034604fc00e800700020b7c911814d174e1a0c34280bb005a000c0a38145004622ac8a281c703960dbc0218215043a408200bd3bf01fa39f4009401581b6003e002800f000e0054097813f003a000431285f50cee44d40dd9025059a1afc1db83b103460eec380808509c6005c1eb83d5066e07c40ca80eb055209541cc8008802f043c0ab8f711f8a00b40a0812113e603d200ac00f000e02ec09f801d0bea00b400081bb0d7e07fc1b5400f827e001c00e800105be050c0ac8061017600b41b2800502ee))) (q (ReplayFast.packedGroup 4 0xb403680270046001405d807516f62aac02a83cb05360094165402b80da008c007401981a200d46aa4017803202ec48280171c01007e015801e801702ec0028027001500d6126867917f9005e00b848c80030754000402f802e44c2016cff7000100ae00b89028053005c11840278ace0002012c01706c5006600b8244802b1ba40004011802e1d2a001c0010ac6000a006c63d078e1a4a001c0010ace000a004c55f0001000e00b80010022000c2af82448007000c0008f47002200140048f5b0352353c976922d0036001c02887550dd1001e00080e10dda1ba2001c011000a001c70a8fb91a9e00cc7dc8d4f037a00240018549080a00546e9920903b6074400640158002005c06e91570fd61c9416f8731011e12ac8a693e705490046000855f1d7e004400b80010176001c70a80051eb61ba438185c503de00c40f589048023000400380111d7e353c07280071c2a00cc00480030a9a4cf47294011a5da0092003c00500023d6c00380090176054c00886e90dda151400a8f47255a06a40288d4f0eaa02845bc4015a3e62aaa008c0011eb6001c05d8549242e004406582230dd2353c37781a903e63d1c04081f6802311b4002852c800f3d3405d8f5b000e06c40238f470a7e2a4c6748153021216d404e400d83ee0682004c0170002) (q (ReplayFast.packedGroup 3 0xe12000c0070002000c0c48f9c8007001401192ed002a3adc01740018046001c0138003000200b405d80050016054c0d381c500260174010801e800317f400082b101d1001e0118007001e009c01192ed000a02ec00a86ef002e275c0174017805a009c01180050176054c00b800b0062386485d83a4800f00ac2a68027004610441c2826108da032c00c807d0672006c00386068033008c208846d004e00a49748549005a009400c402b8a8a0112012c023000606dc0dc8f490046000c0db802b0a92153400280272252449c06b80cb00520f2401687db004a02ec7af8f611d86395470c90bb0bb200cc0de85e4804b) (ReplayFast.packedGroup 1 0x3a00240038f9d000e0aa40018001058e4dac016838100ca3564086854d1b62004400640038a8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37688 : (runProg 6 (evenMask 217) (s37688,get4 s37688 0) p37688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u191 := (R Z3882 u208 208)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R Z5052 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5850,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z7072 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4546,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),Z5349,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z6342 u116 116),Z1834,Z1834⟩,⟨(R u63 Z2836 63),Z7337,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4744,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1123 u94 94),Z5612,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z6748,Z2042,Z2042⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7568 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z574,Z4886,Z574,Z574⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5715,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,⟨Z3524,(R Z7830 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4239 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,Z5245,Z777,Z777⟩,⟨Z1724,Z5982,Z1724,Z1724⟩,⟨Z2611,(R Z7158 u104 104),Z2611,Z2611⟩⟩,⟨⟨Z291,Z4621,Z291,Z291⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5369 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1919 u69 69),(R Z6442 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2897,Z7404,Z2897,Z2897⟩⟩,⟨⟨Z453,Z4789,Z453,Z453⟩,⟨(R u71 Z1161 71),Z5640,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6785,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3328,(R (R Z7647 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4935,Z593,Z593⟩,⟨Z1432,(R Z5747 u117 117),Z1432,Z1432⟩,⟨(R Z2347 u125 125),Z6920,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z805,Z5269,Z805,Z805⟩,⟨Z1751,(R Z6062 u28 28),Z1751,Z1751⟩,⟨Z2667,(R Z7205 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),(R Z4658 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1017 84),Z5398,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,(R (R Z6550 u28 28) u104 104),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7450 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,Z4838,Z480,Z480⟩,⟨(R Z1205 u20 20),Z5665,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2187,(R Z6827 u116 116),Z2187,Z2187⟩,⟨Z3386,(R Z7740 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z654,Z4988,Z654,Z654⟩,⟨(R (R Z1574 u27 27) u29 29),Z5776,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u63 Z2415 63),Z6975,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4490,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z5295,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z6190,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7275,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),Z4699,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,Z5590,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z6702 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7486 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4860,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1228,Z5691,Z1228,Z1228⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6861 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3469,(R (R Z7768 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z701 u94 94),Z5029,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1639,Z5826,Z1639,Z1639⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7016,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4111,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z5198,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5858 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z7077 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z265,Z4563,Z265,Z265⟩,⟨(R u84 Z905 84),Z5355,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1853 108),Z6358,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2848,(R Z7354 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),Z4748,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u94 94),Z5625,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z6757,Z2050,Z2050⟩,⟨(R u126 Z3304 126),(R Z7590 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4891,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5728 u117 117),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6891 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3550,(R Z7842 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,Z5251,Z785,Z785⟩,⟨Z1732,Z5998,Z1732,Z1732⟩,⟨Z2620,(R Z7178 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z295 u69 69),Z4631,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5376,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6494 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7415,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z458,Z4794,Z458,Z458⟩,⟨(R u71 Z1169 71),(R Z5647 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7673 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z625 u29 29),Z4942,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1437 84),Z5762,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2384 126),Z6931,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z809,(R Z5273 u117 117),Z809,Z809⟩,⟨Z1756,Z6110,Z1756,Z1756⟩,⟨Z2672,(R Z7238 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z321 71),Z4665,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5403,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1969,(R Z6582 u104 104),Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7462,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,Z4843,Z484,Z484⟩,⟨Z1212,Z5669,Z1212,Z1212⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6837 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3413,(R (R Z7746 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4998 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1584 91),Z5781,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z6981,Z2429,Z2429⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4499 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z5301,Z873,Z873⟩,⟨(R u107 Z1805 107),(R Z6214 u104 104),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2813 126),(R Z7292 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4711 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5594 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6719,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u123 123),Z7506,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4864 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5696,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2279 108),Z6866,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3475,(R Z7798 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z705,Z5036,Z705,Z705⟩,⟨Z1649,(R Z5832 u117 117),Z1649,Z1649⟩,⟨Z2490,Z7024,Z2490,Z2490⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4190,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z5203,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5869 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7112,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z270,Z4571,Z270,Z270⟩,⟨Z909,(R Z5359 u117 117),Z909,Z909⟩,⟨Z1879,(R Z6382 u104 104),Z1879,Z1879⟩,⟨(R Z2874 u117 117),Z7370,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z436 u89 89),Z4773,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1137 7),Z5629,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z6767,Z2055,Z2055⟩,⟨Z3317,(R (R Z7595 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z585 108),(R Z4898 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u91 Z1424 91),Z5733,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,⟨Z3632,(R Z7852 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4289,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,Z5258,Z795,Z795⟩,⟨Z1738,Z6018,Z1738,Z1738⟩,⟨Z2651,Z7189,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z302 7),Z4639,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z999 84),Z5380,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z6510,Z1931,Z1931⟩,⟨(R Z2926 u116 116),Z7428,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z467,Z4826,Z467,Z467⟩,⟨(R u71 Z1175 71),Z5655,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6805,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z632,(R Z4948 u117 117),Z632,Z632⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5766,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z6941 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4455 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z5286,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z6130 u28 28),Z1760,Z1760⟩,⟨Z2680,(R Z7249 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z329 71),(R Z4679 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1030,(R Z5408 u117 117),Z1030,Z1030⟩,⟨(R Z1974 u104 104),(R Z6622 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7469 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z488,Z4847,Z488,Z488⟩,⟨(R u84 Z1219 84),Z5682,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2233 107),(R Z6845 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3427,(R (R Z7752 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z680,(R Z5008 u117 117),Z680,Z680⟩,⟨Z1606,Z5817,Z1606,Z1606⟩,⟨(R u107 Z2438 107),(R Z6995 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4523,Z163,Z163⟩,⟨(R Z887 u20 20),Z5310,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z6286 u116 116),Z1819,Z1819⟩,⟨(R Z2821 u117 117),(R Z7302 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4721,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,Z5600,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z6726 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4877,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1328,(R Z5702 u117 117),Z1328,Z1328⟩,⟨(R u108 Z2283 108),(R Z6872 u116 116),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3498,(R (R Z7810 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),Z5040,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),(R Z5839 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2507,(R Z7036 u116 116),Z2507,Z2507⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,Z5236,Z770,Z770⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨Z2605,(R (R Z7135 u28 28) u116 116),Z2605,Z2605⟩⟩,⟨⟨Z287,Z4579,Z287,Z287⟩,⟨(R (R Z938 u20 20) u27 27),Z5365,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1898,(R Z6410 u28 28),Z1898,Z1898⟩,⟨Z2878,(R Z7383 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z446,Z4782,Z446,Z446⟩,⟨(R u7 Z1145 7),(R Z5634 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6777 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R Z7616 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z589,Z4926,Z589,Z589⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5739 u117 117),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R Z2342 u125 125),Z6900,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4299 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z799,Z5263,Z799,Z799⟩,⟨Z1744,Z6038,Z1744,Z1744⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7197 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),Z4650,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1007 84),(R Z5393 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6530,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7445 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z473,Z4833,Z473,Z473⟩,⟨Z1196,(R Z5659 u117 117),Z1196,Z1196⟩,⟨(R u108 Z2164 108),(R Z6816 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3380,(R Z7713 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z644 93),Z4983,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5771,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2401,(R Z6961 u28 28),Z2401,Z2401⟩,Z3753⟩⟩,⟨⟨⟨Z87,Z4474,Z87,Z87⟩,⟨(R u65 Z840 65),Z5290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R Z6162 u116 116),Z1764,Z1764⟩,⟨(R Z2691 u20 20),Z7265,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4686,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u93 Z1054 93),(R Z5413 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),Z6650,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7477 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z492,Z4853,Z492,Z492⟩,⟨Z1224,Z5687,Z1224,Z1224⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6851 u104 104),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3443,(R (R Z7760 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z691,Z5016,Z691,Z691⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5821,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2463,Z7003,Z2463,Z2463⟩,Z3974⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4539 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z894 84),Z5344,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R Z6310 u28 28),Z1825,Z1825⟩,⟨(R u63 Z2830 63),(R Z7322 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4738,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,Z5606,Z1112,Z1112⟩,⟨Z2035,Z6741,Z2035,Z2035⟩,⟨(R u63 Z3231 63),Z7549,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z551,Z4881,Z551,Z551⟩,⟨(R u91 Z1372 91),Z5710,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2287 108),(R Z6883 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3505,(R Z7821 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z5045,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1658 u94 94),Z5844,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2524 57),(R Z7051 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4103,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z5054,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),Z5854,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z7074,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4547,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),Z5350,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,Z6346,Z1837,Z1837⟩,⟨(R u63 Z2839 63),(R Z7338 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4745,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1124 u94 94),(R Z5613 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6749,Z2044,Z2044⟩,⟨(R u126 Z3301 126),(R Z7578 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4887,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z5725,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6888,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7831,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4243,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,Z5247,Z779,Z779⟩,⟨Z1726,Z5986,Z1726,Z1726⟩,⟨(R Z2612 u116 116),(R Z7161 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z292,Z4622,Z292,Z292⟩,⟨(R u84 Z947 84),Z5371,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6446,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7406 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z454,Z4791,Z454,Z454⟩,⟨(R u71 Z1163 71),Z5641,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6786,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3351,Z7661,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨Z1433,(R Z5748 u117 117),Z1433,Z1433⟩,⟨(R u126 Z2377 126),(R Z6922 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4423,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z806,Z5270,Z806,Z806⟩,⟨Z1752,Z6074,Z1752,Z1752⟩,⟨Z2668,Z7216,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),(R Z4659 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5399 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1959,(R (R Z6562 u28 28) u116 116),Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z481,Z4839,Z481,Z481⟩,⟨(R Z1207 u20 20),Z5666,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6831,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3388,(R Z7741 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5777,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u63 Z2417 63),Z6976,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z5296,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z6194 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7276 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z338 7),Z4701,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,Z5591,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z6710 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7487,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4861,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1232,Z5693,Z1232,Z1232⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6862,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3470,Z7769,Z3470,Z3470⟩⟩,⟨⟨(R Z702 u94 94),(R Z5032 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1640,(R Z5828 u117 117),Z1640,Z1640⟩,⟨(R u108 Z2481 108),(R Z7017 u104 104),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4114,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z5200,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,(R Z7080 u116 116),Z2570,Z2570⟩⟩,⟨⟨Z267,Z4566,Z267,Z267⟩,⟨(R u84 Z906 84),Z5356,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1859 108),(R Z6362 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2857,(R Z7355 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),Z4749,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,Z5626,Z1129,Z1129⟩,⟨Z2052,(R Z6759 u104 104),Z2052,Z2052⟩,⟨(R u126 Z3305 126),(R Z7591 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4892,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u91 Z1421 91),Z5729,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6892,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3551,(R (R Z7846 u104 104) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4269,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,Z5252,Z787,Z787⟩,⟨Z1734,Z6002,Z1734,Z1734⟩,⟨Z2623,Z7181,Z2623,Z2623⟩⟩,⟨⟨(R Z296 u69 69),(R Z4634 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z958 91),Z5377,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z6498,Z1924,Z1924⟩,⟨Z2908,Z7416,Z2908,Z2908⟩⟩,⟨⟨Z459,(R Z4795 u117 117),Z459,Z459⟩,⟨(R u71 Z1171 71),(R Z5648 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6796 u28 28),Z2136,Z2136⟩,⟨Z3357,Z7675,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z628 93),Z4945,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1438 84),Z5763,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),Z6932,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z810,Z5274,Z810,Z810⟩,⟨Z1757,Z6114,Z1757,Z1757⟩,⟨Z2674,Z7240,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5404 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1971 u104 104),(R Z6594 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7463 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z4844,Z485,Z485⟩,⟨(R u84 Z1213 84),Z5670,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5000,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1585 91),(R Z5783 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2431,(R Z6982 u28 28),Z2431,Z2431⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4502,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z5305,Z882,Z882⟩,⟨(R u107 Z1808 107),(R Z6226 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2815 126),Z7293,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4713 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5595,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z6721 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z7507 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4865,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5698 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),(R Z6867 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3488,Z7800,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),Z5037,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R Z5833 u117 117),Z1650,Z1650⟩,⟨(R u108 Z2493 108),(R Z7025 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4203,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z5204 u117 117),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7122,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z271,(R Z4573 u117 117),Z271,Z271⟩,⟨Z910,Z5360,Z910,Z910⟩,⟨Z1885,(R Z6394 u116 116),Z1885,Z1885⟩,⟨(R (R Z2875 u117 117) u127 127),Z7377,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4776,Z440,Z440⟩,⟨(R u7 Z1139 7),Z5630,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2056,(R Z6769 u28 28),Z2056,Z2056⟩,⟨Z3318,(R Z7596 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z586,(R Z4899 u117 117),Z586,Z586⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5734 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2332,(R Z6896 u104 104),Z2332,Z2332⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,Z5260,Z796,Z796⟩,⟨Z1739,(R Z6022 u116 116),Z1739,Z1739⟩,⟨Z2655,(R Z7192 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4641,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),Z5390,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,(R Z6514 u104 104),Z1937,Z1937⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7439 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z469,Z4828,Z469,Z469⟩,⟨Z1182,Z5656,Z1182,Z1182⟩,⟨(R (R (R Z2160 u44 44) u58 58) u170 170),(R Z6808 u28 28),(R (R (R Z2160 u44 44) u58 58) u170 170),(R (R (R Z2160 u44 44) u58 58) u170 170)⟩,⟨Z3375,Z7698,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z635 93),Z4949,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5768,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z6943,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4459,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z821 1),Z5287,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨Z2683,(R (R Z7252 u28 28) u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z330 71),Z4682,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1044 u29 29),Z5409,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1975,(R Z6634 u104 104),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7471,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z489,Z4849,Z489,Z489⟩,⟨(R u84 Z1220 84),(R Z5683 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z6846 u28 28) u116 116),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3428,(R Z7753 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨Z1614,Z5818,Z1614,Z1614⟩,⟨(R u107 Z2440 107),(R (R Z6996 u28 28) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3895⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4526,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z888 u20 20),Z5340,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1821,Z6294,Z1821,Z1821⟩,⟨Z2825,Z7306,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z5602,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z6729 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),Z7539,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4878,Z546,Z546⟩,⟨(R (R Z1336 u89 89) u94 94),(R Z5703 u117 117),(R (R Z1336 u89 89) u94 94),(R (R Z1336 u89 89) u94 94)⟩,⟨(R u108 Z2284 108),(R Z6875 u104 104),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3500,(R Z7817 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z5042,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u94 94),Z5840,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2509 57),Z7038,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z5237,Z771,Z771⟩,⟨Z1717,Z5970,Z1717,Z1717⟩,⟨(R Z2607 u116 116),(R Z7136 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z288,Z4581,Z288,Z288⟩,⟨(R Z940 u20 20),Z5366,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z6422,Z1899,Z1899⟩,⟨Z2884,Z7398,Z2884,Z2884⟩⟩,⟨⟨Z447,Z4786,Z447,Z447⟩,⟨(R u7 Z1146 7),Z5635,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R (R Z7625 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u108 Z590 108),Z4931,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5740,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2344 u125 125),Z6902,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4302,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z800,(R Z5264 u117 117),Z800,Z800⟩,⟨Z1746,Z6046,Z1746,Z1746⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7200 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),Z4651,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),Z5394,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),(R Z7446 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,(R Z4834 u117 117),Z476,Z476⟩,⟨Z1197,Z5660,Z1197,Z1197⟩,⟨(R u108 Z2173 108),Z6821,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3382,(R Z7716 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z647 u69 69),Z4985,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨(R u63 Z2404 63),Z6965,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3754⟩⟩,⟨⟨⟨Z88,Z4482,Z88,Z88⟩,⟨(R u65 Z843 65),Z5292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨Z2735,(R Z7267 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R u93 Z1060 93),Z5415,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1984 7),(R Z6666 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7480 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4855 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1225 84),Z5688,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6856,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3445,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z693,(R Z5017 u117 117),Z693,Z693⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5823,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7010,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3986⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4542,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z895,Z5345,Z895,Z895⟩,⟨Z1828,Z6318,Z1828,Z1828⟩,⟨Z2832,Z7331,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z368 71),Z4739,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5609,Z1114,Z1114⟩,⟨Z2036,Z6742,Z2036,Z2036⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7550 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨(R u91 Z1373 91),Z5712,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 Z2288 108),Z6884,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3506,(R Z7824 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z5047 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5845,Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R Z7058 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4106 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),Z5195,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7075,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4559,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),Z5352,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1846 108),Z6350,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2840 63),Z7346,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u94 94),Z5614,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,(R Z6754 u28 28),Z2047,Z2047⟩,⟨(R u126 Z3302 126),(R Z7588 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z577,Z4889,Z577,Z577⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z5726,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6889,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z7832 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,Z5248,Z780,Z780⟩,⟨Z1729,(R Z5990 u28 28),Z1729,Z1729⟩,⟨Z2613,(R (R Z7165 u104 104) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z293,Z4623,Z293,Z293⟩,⟨(R u91 (R u84 Z948 84) 91),Z5374,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6450,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7409 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z456,Z4792,Z456,Z456⟩,⟨(R u71 Z1165 71),(R Z5643 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6788 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3352,(R Z7668 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z620 u29 29),Z4940,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1435 84),Z5750,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2380 126),Z6925,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,Z5271,Z807,Z807⟩,⟨Z1754,(R Z6082 u104 104),Z1754,Z1754⟩,⟨Z2669,(R Z7217 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),Z4662,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5400,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1960,(R Z6566 u28 28),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z7452 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z482,Z4841,Z482,Z482⟩,⟨(R Z1208 u20 20),Z5667,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6832,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,Z4992,Z663,Z663⟩,⟨(R u93 Z1581 93),(R Z5779 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2423 u43 43),(R Z6977 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z859 u89 89),Z5298,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1794,Z6202,Z1794,Z1794⟩,⟨(R u126 Z2809 126),(R Z7284 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,Z5592,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7488 u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u91 Z522 91),Z4862,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u57 Z1245 57),(R Z5694 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6863,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3471,(R Z7777 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),Z5033,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1641,Z5829,Z1641,Z1641⟩,⟨(R u108 Z2486 108),(R Z7020 u116 116),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4115,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z5201,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5864 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7089,Z2576,Z2576⟩⟩,⟨⟨Z268,Z4567,Z268,Z268⟩,⟨Z907,Z5357,Z907,Z907⟩,⟨(R (R Z1867 u104 104) u116 116),Z6366,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7356 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),Z5627,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,(R Z6762 u116 116),Z2053,Z2053⟩,⟨(R u126 Z3306 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z583,Z4895,Z583,Z583⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5730,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2323,Z6893,Z2323,Z2323⟩,⟨Z3611,(R Z7847 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4274,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,(R Z5254 u117 117),Z788,Z788⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨Z2632,Z7182,Z2632,Z2632⟩⟩,⟨⟨(R Z297 u69 69),(R Z4635 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z997 84),(R Z5378 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,Z6502,Z1925,Z1925⟩,⟨Z2913,(R Z7418 u104 104),Z2913,Z2913⟩⟩,⟨⟨Z461,Z4796,Z461,Z461⟩,⟨(R u71 Z1172 71),Z5650,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z6800,Z2145,Z2145⟩,⟨Z3359,(R Z7676 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z629,Z4946,Z629,Z629⟩,⟨(R u84 Z1440 84),(R Z5764 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2388 126),(R Z6936 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4443,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,Z5275,Z811,Z811⟩,⟨Z1758,Z6118,Z1758,Z1758⟩,⟨Z2677,Z7241,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z4667,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z6602,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),Z7465,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨Z486,(R Z4845 u117 117),Z486,Z486⟩,⟨(R u84 Z1215 84),Z5680,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3424,(R (R Z7749 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5006,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5784 u117 117),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u107 Z2432 107),Z6986,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4505,Z141,Z141⟩,⟨Z884,(R Z5307 u117 117),Z884,Z884⟩,⟨Z1814,Z6230,Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z7294,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4714 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5596,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z6724,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),Z7509,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4866,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5699,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2281 108),Z6868,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3489,(R Z7801 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z5038 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,Z5835,Z1651,Z1651⟩,⟨(R u108 Z2499 108),Z7026,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z761,Z5206,Z761,Z761⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7132 u28 28) u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z272,(R Z4574 u117 117),Z272,Z272⟩,⟨Z915,Z5361,Z915,Z915⟩,⟨Z1893,Z6398,Z1893,Z1893⟩,⟨(R Z2876 u127 127),(R Z7378 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z443,Z4778,Z443,Z443⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6772,Z2083,Z2083⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z587 108),Z4901,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u91 Z1426 91),Z5736,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z797,Z5261,Z797,Z797⟩,⟨Z1741,Z6026,Z1741,Z1741⟩,⟨Z2658,Z7194,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z4642,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),Z5391,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6522,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u104 104),(R Z7442 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z470,Z4830,Z470,Z470⟩,⟨Z1186,Z5657,Z1186,Z1186⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3376,Z7705,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z637 93),Z4950,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5769,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z6947,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R Z5288 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z6142,Z1762,Z1762⟩,⟨(R Z2689 u20 20),(R (R Z7255 u28 28) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4683,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1046,Z5410,Z1046,Z1046⟩,⟨(R Z1976 u104 104),Z6642,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7472 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z490,Z4851,Z490,Z490⟩,⟨(R u84 Z1221 84),Z5684,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6847 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3430,(R (R Z7754 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z687,Z5014,Z687,Z687⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5819 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2451 u127 127),(R (R Z6999 u28 28) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3935⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4527,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z891 84),Z5341,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z6298,Z1822,Z1822⟩,⟨Z2826,Z7308,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4723,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1106,(R Z5604 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z6733,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),(R Z7541 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z547,(R Z4879 u117 117),Z547,Z547⟩,⟨(R (R Z1337 u89 89) u94 94),Z5705,(R (R Z1337 u89 89) u94 94),(R (R Z1337 u89 89) u94 94)⟩,⟨(R u108 Z2285 108),(R (R Z6876 u104 104) u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3501,(R Z7818 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z5043 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u94 94),Z5841,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2512 57),(R Z7043 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,Z5239,Z772,Z772⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨(R Z2608 u116 116),(R Z7153 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z289,Z4582,Z289,Z289⟩,⟨(R (R Z941 u20 20) u27 27),Z5367,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1902,Z6426,Z1902,Z1902⟩,⟨Z2885,Z7399,Z2885,Z2885⟩⟩,⟨⟨Z450,Z4787,Z450,Z450⟩,⟨(R u7 Z1148 7),Z5636,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7632 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z591 108),Z4932,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u91 Z1430 91),Z5741,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2345 u125 125),(R Z6907 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4303,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z803,Z5265,Z803,Z803⟩,⟨Z1749,Z6054,Z1749,Z1749⟩,⟨(R (R Z2664 u116 116) u123 123),Z7201,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z4654,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1010 84),Z5395,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1955,(R Z6542 u28 28),Z1955,Z1955⟩,⟨(R u57 Z2940 57),(R Z7447 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z477,Z4835,Z477,Z477⟩,⟨Z1202,Z5661,Z1202,Z1202⟩,⟨(R u108 Z2175 108),Z6822,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3384,(R Z7732 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z652,Z4986,Z652,Z652⟩,⟨(R u63 Z1562 63),Z5774,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2409 63),(R Z6972 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4485,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z5293,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z6178,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7270 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4695 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5587,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R (R Z7481 u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),Z4856,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1226 84),(R Z5689 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6857,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3446,(R (R Z7762 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z696,Z5018,Z696,Z696⟩,⟨Z1637,(R Z5824 u117 117),Z1637,Z1637⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7011 u104 104),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3998⟩⟩,⟨⟨⟨Z189,Z4543,Z189,Z189⟩,⟨Z897,Z5346,Z897,Z897⟩,⟨Z1830,Z6322,Z1830,Z1830⟩,⟨(R u63 Z2833 63),Z7335,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z386 u104 104),Z4740,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1118,Z5610,Z1118,Z1118⟩,⟨Z2038,(R Z6743 u104 104),Z2038,Z2038⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7559 u104 104) u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4884,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1375 91),(R Z5713 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 Z2294 108),Z6885,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3519,(R (R Z7825 u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z5049,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5847 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z7068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4107 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z5197,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5857 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z7076,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z247,Z4562,Z247,Z247⟩,⟨(R u84 Z904 84),Z5353,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,Z6354,Z1848,Z1848⟩,⟨(R u63 Z2843 63),Z7352,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4747 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u94 94),Z5615,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2048,Z6756,Z2048,Z2048⟩,⟨(R u126 Z3303 126),(R Z7589 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4890 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5727,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6890,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R Z7834 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z5250,Z783,Z783⟩,⟨Z1730,Z5994,Z1730,Z1730⟩,⟨Z2619,Z7175,Z2619,Z2619⟩⟩,⟨⟨(R Z294 u69 69),Z4627,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z950 84),Z5375,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6486 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7413 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z457,Z4793,Z457,Z457⟩,⟨(R u71 Z1167 71),Z5645,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z6791 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7671 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4941,Z621,Z621⟩,⟨Z1436,Z5761,Z1436,Z1436⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4431,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,Z5272,Z808,Z808⟩,⟨Z1755,(R Z6094 u116 116),Z1755,Z1755⟩,⟨Z2671,Z7226,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z320 71),Z4663,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5401,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1968,Z6574,Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7461,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,Z4842,Z483,Z483⟩,⟨(R u84 Z1209 84),(R Z5668 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6834 u104 104),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3412,(R (R Z7743 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4995,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1582 93),Z5780,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2428 107),(R Z6980 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4498 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z5299 u117 117),Z864,Z864⟩,⟨(R u107 Z1799 107),Z6206,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2812 126),(R (R Z7285 u104 104) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4703,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z5593,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3116 108),(R Z7491 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u91 Z525 91),Z4863,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1288,Z5695,Z1288,Z1288⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6864 u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3472,(R Z7780 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z704 u94 94),Z5034,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1642,Z5830,Z1642,Z1642⟩,⟨(R u108 Z2487 108),(R Z7022 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4189,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z5202,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7097 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z269,Z4570,Z269,Z269⟩,⟨Z908,Z5358,Z908,Z908⟩,⟨Z1871,Z6374,Z1871,Z1871⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7357 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),(R Z5628 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,Z6764,Z2054,Z2054⟩,⟨(R Z3315 u127 127),(R Z7594 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z584,Z4896,Z584,Z584⟩,⟨(R u91 Z1423 91),Z5732,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2326,Z6894,Z2326,Z2326⟩,⟨Z3613,(R (R Z7848 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z4286,Z35,Z35⟩,⟨Z794,Z5256,Z794,Z794⟩,⟨Z1736,(R Z6010 u104 104),Z1736,Z1736⟩,⟨(R Z2635 u179 179),Z7187,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R Z298 u69 69),Z4638,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z998 84),Z5379,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z6506,Z1928,Z1928⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7421 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z462,Z4797,Z462,Z462⟩,⟨(R u71 Z1174 71),Z5653,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6804 u116 116),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3372,(R (R Z7692 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z631 93),Z4947,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1487 93),Z5765,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2390 126),Z6940,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4447,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z6126,Z1759,Z1759⟩,⟨Z2678,Z7247,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z328 71),Z4675,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1027,Z5406,Z1027,Z1027⟩,⟨(R Z1973 u104 104),(R Z6610 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7466 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z487,Z4846,Z487,Z487⟩,⟨Z1217,Z5681,Z1217,Z1217⟩,⟨(R u107 Z2230 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5786,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u107 Z2434 107),(R Z6993 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4506,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z885 u20 20),(R Z5308 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,Z6250,Z1818,Z1818⟩,⟨(R u126 Z2818 126),(R Z7297 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4715 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5598,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),Z6725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3202 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4876,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5700,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2282 108),(R Z6869 u104 104),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3491,(R Z7809 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),Z5039,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,Z5838,Z1652,Z1652⟩,⟨(R Z2504 u104 104),(R (R Z7029 u104 104) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z765,Z5235,Z765,Z765⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨Z2596,(R Z7134 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z286,(R Z4575 u117 117),Z286,Z286⟩,⟨Z917,Z5363,Z917,Z917⟩,⟨Z1894,Z6406,Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7381 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z444,(R Z4780 u117 117),Z444,Z444⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z7613 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u108 Z588 108),Z4921,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u91 Z1427 91),Z5738,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,(R Z6899 u116 116),Z2339,Z2339⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4298 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z798,Z5262,Z798,Z798⟩,⟨Z1743,Z6030,Z1743,Z1743⟩,⟨(R (R Z2660 u116 116) u123 123),Z7195,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z308 7),Z4643,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1004 84),Z5392,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6526 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7443,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z472,Z4832,Z472,Z472⟩,⟨Z1191,Z5658,Z1191,Z1191⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6813 u104 104),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7707 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z641 93),Z4981,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5770 u117 117),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2396,Z6953,Z2396,Z2396⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z825 1),Z5289,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,(R Z6150 u104 104),Z1763,Z1763⟩,⟨(R Z2690 u20 20),(R Z7256 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z332 71),Z4685,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1051 93),(R Z5412 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R Z6646 u116 116),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7474 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z491,Z4852,Z491,Z491⟩,⟨Z1223,Z5685,Z1223,Z1223⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6849,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3441,(R (R Z7757 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z689,Z5015,Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5820,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,(R Z7000 u28 28),Z2454,Z2454⟩,Z3947⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4531,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z892 84),Z5342,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1824,Z6306,Z1824,Z1824⟩,⟨(R u63 Z2827 63),Z7321,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4735,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,Z5605,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7547 u104 104),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z548,Z4880,Z548,Z548⟩,⟨(R (R Z1339 u89 89) u94 94),Z5709,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R u108 Z2286 108),(R Z6881 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3503,Z7820,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z5044,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u94 94),(R Z5843 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2518 57),(R Z7048 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R Z5243 u117 117),Z774,Z774⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R Z2610 u116 116),(R Z7156 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z290,Z4583,Z290,Z290⟩,⟨(R (R Z942 u20 20) u27 27),Z5368,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1908,(R Z6430 u104 104),Z1908,Z1908⟩,⟨Z2888,(R Z7401 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z452,Z4788,Z452,Z452⟩,⟨(R u71 Z1158 71),(R Z5639 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z6783 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3327,Z7636,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z592 108),(R Z4933 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1431 84),Z5745,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2346 u125 125),Z6919,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4307,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z804,Z5266,Z804,Z804⟩,⟨Z1750,Z6058,Z1750,Z1750⟩,⟨(R Z2665 u123 123),Z7204,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z4655,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1013 84),Z5397,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1956,(R Z6546 u28 28),Z1956,Z1956⟩,⟨(R u57 Z2941 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z478,Z4836,Z478,Z478⟩,⟨(R Z1203 u20 20),Z5664,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2177 108),Z6823,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3385,(R (R Z7736 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z4987 u117 117),Z653,Z653⟩,⟨(R u63 Z1563 63),(R Z5775 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2411 63),Z6974,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6182,Z1788,Z1788⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7273 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),Z4698,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,Z5588,Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z6686 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7482 u104 104),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4857,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u84 Z1227 84),Z5690,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6858 u104 104),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3447,(R (R Z7766 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z699 u94 94),Z5019,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,Z5825,Z1638,Z1638⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7014 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4545,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z899,(R Z5348 u117 117),Z899,Z899⟩,⟨Z1831,(R Z6330 u104 104),Z1831,Z1831⟩,⟨(R u63 Z2834 63),Z7336,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z387,Z4743,Z387,Z387⟩,⟨Z1121,Z5611,Z1121,Z1121⟩,⟨Z2041,(R Z6746 u116 116),Z2041,Z2041⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7566 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z573,(R Z4885 u117 117),Z573,Z573⟩,⟨(R u91 Z1384 91),Z5714,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2295,Z6886,Z2295,Z2295⟩,⟨Z3521,(R Z7826 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),(R Z5051 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5848 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7069,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37688 ok37688)
