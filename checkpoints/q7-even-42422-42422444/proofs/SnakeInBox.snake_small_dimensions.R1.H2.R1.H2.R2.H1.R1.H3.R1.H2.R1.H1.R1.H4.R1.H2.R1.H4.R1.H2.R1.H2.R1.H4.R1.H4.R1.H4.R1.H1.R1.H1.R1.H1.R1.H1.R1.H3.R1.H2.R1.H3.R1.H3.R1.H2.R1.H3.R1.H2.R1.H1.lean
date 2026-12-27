import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s36910 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929035) (lf 114361557975072) (lf 90117)) (node (lf 15235113123) (lf 85769021210652) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 139646433149000) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 7674611221371986198536) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 837764092583575563) (lf 882806693846089776) (lf 221195)) (node (lf 1062952877763674252) (lf 139646433034280) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206735) (lf 666607519896076296) (lf 15101206735) (lf 15101206735)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 1026915280154820652) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 134703328296992) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 7010456383720266088468) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 1144040757645852683) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117023) (lf 1026922976333332538) (lf 140200686117023) (lf 140200686117023)) (node (lf 16577781959) (lf 134705074339934) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 7305676347593705472022) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204359) (lf 954848888546885643) (lf 130856380121120) (lf 1204359)) (node (lf 56628540153895) (lf 1144000075715657756) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 116555346788436) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 7674701293364533772296) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 1035922479140667403) (lf 972891880533131312) (lf 702640716170477700)) (node (lf 16040468655) (lf 123152416636968) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 1103503963624030216) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260685) (lf 7305658327697637818380) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 126450682888203) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 864791188845625398) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 1103503965637296166) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522871) (lf 7305658332095684329492) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 85769020833820) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 9371954898024021098554) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176132714901618730) (lf 5682263782215928414216) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457383) (lf 972885281718435862) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106501) (lf 1144000075715018763) (lf 1071957877524906022) (lf 106501)) (node (lf 3288670247) (lf 100060390408232) (lf 3288670247) (lf 3288670247)) (node (lf 182524299526212) (lf 9372062998708729348180) (lf 182524299526212) (lf 182524299526212)) (node (lf 1121531563521802424) (lf 972891877848776712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 1026920779659116598) (lf 999907981276201030) (lf 1187975)) (node (lf 106114751783085) (lf 8486322023603420708908) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470487) (lf 1103473178103300116) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277079) (lf 855785093665898508) (lf 3277079) (lf 3277079))) (node (node (lf 47832447049751) (lf 1117009263874179083) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844221082) (lf 8412670160794827784246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709823844560) (lf 107764488560708) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457347) (lf 7453367392674450538516) (lf 3457347) (lf 3457347))) (node (node (lf 2080595991) (lf 8264961085922410414108) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 8486457142587358347328) (lf 5033746499) (lf 5033746499)) (node (lf 140203773452495) (lf 828744803935240200) (lf 140203773452495) (lf 140203773452495)) (node (lf 3473779) (lf 828753601236353050) (lf 3473779) (lf 3473779)))) (node (node (node (lf 581639) (lf 9060401192) (lf 828759099868315690) (lf 581639)) (node (lf 1417261) (lf 1144016568389681192) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150621011627589025888) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902398014) (lf 7453151215494289850380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731789) (lf 1026922978950807610) (lf 7453376426261984362564) (lf 2214731789)) (node (lf 12282388627) (lf 1116987273641525292) (lf 12282388627) (lf 12282388627)) (node (lf 14832787659) (lf 1103489670912180246) (lf 14832787659) (lf 14832787659)) (node (lf 3244321) (lf 7674737324360576057356) (lf 3244321) (lf 3244321))) (node (node (lf 14563844233) (lf 123152416636939) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211743) (lf 9371972910223507357750) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099008066820260036) (lf 936856482887630916) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440973) (lf 972862191973908502) (lf 3440973) (lf 3440973))) (node (node (lf 35736342732817) (lf 864776897476165660) (lf 35736342732817) (lf 35736342732817)) (node (lf 46734143692867) (lf 9371972915721065496640) (lf 46734143692867) (lf 46734143692867)) (node (lf 974899) (lf 891787497707929608) (lf 974899) (lf 974899)) (node (lf 3441021) (lf 855775192826560544) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 85770966990876) (lf 118760006991904) (lf 155659)) (node (lf 827427) (lf 8486511165991677591580) (lf 827427) (lf 827427)) (node (lf 56630687883331) (lf 1035953265466703944) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007269) (lf 7453277314084833198088) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 94567328710700) (lf 118759605272624) (lf 1269899)) (node (lf 3288719399) (lf 1035944469373550632) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 134699301470216) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 747674506507845644) (lf 3514795) (lf 3514795))) (node (node (lf 5570207763) (lf 1116998269764829248) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 9150620983040286703660) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 16443441184) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 972862191839690772) (lf 3260721) (lf 3260721))) (node (node (lf 12550627475) (lf 139647305891946) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 954865381355978810) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 5682227753418909384712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 972874286601994262) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 85771235803164) (lf 7305703377987562766374) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 864785690750451752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477220814650114056) (lf 1008922871877861460) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17114783975) (lf 7453367386077380771848) (lf 17114783975) (lf 17114783975))) (node (node (lf 139275) (lf 1144008871808172043) (lf 882809992917844030) (lf 139275)) (node (lf 12819226791) (lf 125351439925288) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1103464381473275916) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 828755799320117260) (lf 3244303) (lf 3244303))) (node (node (lf 5704491029) (lf 136348770959432) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 8412580088802280210486) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818464) (lf 1103490771766001706) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473723) (lf 7674611227969055965204) (lf 3473723) (lf 3473723))) (node (node (lf 121506572181645) (lf 774704902646890524) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 9150620990736868098106) (lf 106115691421873) (lf 106115691421873)) (node (lf 1957999) (lf 828743704423596040) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 7674755344256643710998) (lf 3457387) (lf 3457387)))) (node (node (node (lf 565253) (lf 100064618266664) (lf 7305793449980110340134) (lf 565253)) (node (lf 1400875) (lf 1026920777309929512) (lf 1400875) (lf 1400875)) (node (lf 182524299477004) (lf 1035953265466703958) (lf 182524299477004) (lf 182524299477004)) (node (lf 3113082) (lf 1071975467697684488) (lf 3113082) (lf 3113082))) (node (node (lf 1302667) (lf 100064887128118) (lf 999913478834339920) (lf 1302667)) (node (lf 12953460909) (lf 8412553061706957799468) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 1103489670777962516) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 936849886958714892) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 123151745466379) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 9371900852629469298742) (lf 12953559227) (lf 12953559227)) (node (lf 6778806339) (lf 134704134553680) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 7674737328758622568468) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1026926274868330560) (lf 13356277955) (lf 13356277955)) (node (lf 16040960177) (lf 972859992011096072) (lf 16040960177) (lf 16040960177)) (node (lf 3375481) (lf 7010528444612839030810) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 125351036780555) (lf 909828291207708714) (lf 1630343)) (node (lf 3288702989) (lf 1008911876090232872) (lf 3288702989) (lf 3288702989)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 140204310257855) (lf 8781316788803793485836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3288473609) (lf 102261695397899) (lf 972891881875308612) (lf 3288473609)) (node (lf 20669939732) (lf 8486457131592242069548) (lf 20669939732) (lf 20669939732)) (node (lf 14967005339) (lf 1103503964563554326) (lf 14967005339) (lf 14967005339)) (node (lf 3309861) (lf 8781559983183671934988) (lf 3309861) (lf 3309861))) (node (node (lf 118757323341960) (lf 1035953267681312868) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576148527) (lf 1116992771199942710) (lf 34638576148527) (lf 34638576148527)) (node (lf 56631493189671) (lf 1103496271203270726) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 101165136347158) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652048) (lf 1026906483658915868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 1116998268758081600) (lf 55531042054213) (lf 55531042054213)) (node (lf 811091) (lf 828753600028393480) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 118758396182560) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 774704900767711243) (lf 999906875724562464) (lf 548883)) (node (lf 368645) (lf 8486529180390187106332) (lf 368645) (lf 368645)) (node (lf 98531217821735768226848774) (lf 1117019159478976584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 882806691161735176) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946263557) (lf 94567060389932) (lf 972881984928333872) (lf 1946263557)) (node (lf 4228243499) (lf 123151745466408) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 134702523547656) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 882782497342226444) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 116557292929096) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9372062976718496792620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364418639) (lf 1103478676869480486) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 855765297221861396) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 819740897712603164) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751548590) (lf 9150539925943575281722) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2040037) (lf 6493884492663606050824) (lf 2040037) (lf 2040037)) (node (lf 3539297) (lf 891813891356016662) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 8781442903887011250214) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1008900880973791272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174300739) (lf 1026937270387376212) (lf 58829174300739) (lf 58829174300739)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 253963) (lf 864791188308672523) (lf 891820490707484740) (lf 253963)) (node (lf 1450033) (lf 1117019159478976552) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 134702523580428) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 972870987395973132) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 116554004594699) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559979) (lf 954863182198407222) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025212121) (lf 134702523875376) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 855785094202769428) (lf 3309887) (lf 3309887))) (node (node (lf 990895282651873420) (lf 8486276978811053899804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 9372062984415078187066) (lf 106115624304824) (lf 106115624304824)) (node (lf 69826438291535) (lf 7674512142180183867400) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244399) (lf 765696601867157530) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 102263909990440) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 96218878664867) (lf 1144014369366392872) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 1117019159478976598) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 666609712812425228) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 1144014369366392843) (lf 1071978769453793374) (lf 1433735)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 134704671129620) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375389) (lf 7305766414088694906892) (lf 3375389) (lf 3375389))) (node (node (lf 819742003734659206) (lf 136348502523990) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 1144014369366655030) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 134706147819630) (lf 15369789635) (lf 15369789635)) (node (lf 3424585) (lf 7674755343157132083220) (lf 3424585) (lf 3424585))) (node (node (lf 12819095707) (lf 8412553052910864777244) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1144019866924793920) (lf 13624729795) (lf 13624729795)) (node (lf 1941713) (lf 6493947543058389352456) (lf 1941713) (lf 1941713)) (node (lf 3473785) (lf 972874286870429722) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205138888510980100) (lf 9329000488) (lf 8191210146121038413866) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 1116998268757737512) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 9372063007504822370404) (lf 16040714439) (lf 16040714439)) (node (lf 140204243140798) (lf 7453160222693544607756) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5436219409) (lf 1144016568389681163) (lf 972891882009526342) (lf 5436219409)) (node (lf 65424633159703) (lf 1026915279752052780) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060556353690) (lf 1103492969715548186) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260711) (lf 8781650055176219508748) (lf 3260711) (lf 3260711))) (node (node (lf 118759605043336) (lf 1117018059967332363) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115691405495) (lf 7822284280641524072506) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400238163494748198) (lf 1103512763877933126) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 936831191234117654) (lf 3342673) (lf 3342673))) (node (node (lf 352291) (lf 954848888681562140) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 1026937269984591944) (lf 125358554259650) (lf 125358554259650)) (node (lf 2023669) (lf 7453232278088559411208) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 882802288551657504) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 85770967253020) (lf 999907975236206624) (lf 1138821)) (node (lf 30239321546787) (lf 1035913683316555804) (lf 30239321546787) (lf 30239321546787)) (node (lf 126457193447558) (lf 1144050653250650184) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800663) (lf 118759604944904) (lf 8523800663) (lf 8523800663))) (node (node (lf 95117487743109) (lf 1026915279751708679) (lf 972885283463266352) (lf 95117487743109)) (node (lf 7449600047) (lf 136347495612456) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 1103492968507588616) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 6272640659568023879692) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 123151745351691) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 1103490771497566246) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 118757188173844) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305635340) (lf 85767678656540) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9371806279240076607646) (lf 1144016568389910586) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13355992209000575549514) (lf 7453115184498247565320) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3506533) (lf 8191210135125922136086) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 85771235967004) (lf 909828290939273254) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436432453) (lf 9150621005030519259220) (lf 5436432453) (lf 5436432453)) (node (lf 3080313) (lf 8191246156226359771144) (lf 3080313) (lf 3080313))) (node (node (lf 647199) (lf 100064618528822) (lf 999906881764573252) (lf 647199)) (node (lf 91880723694654925561987088) (lf 1144050653250650152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 1103496267310956556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293461) (lf 7231916387398939181068) (lf 3293461) (lf 3293461))) (node (node (lf 117108525670533) (lf 1035944469373550603) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 1116992771199664182) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714764496) (lf 1103503966308384816) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440961) (lf 999900282278887444) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 6863008536317934354460) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1116998268757803072) (lf 1597507) (lf 1597507)) (node (lf 13503584176538181550126) (lf 5682272789415183171592) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 891797393312579610) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 9060286504) (lf 972891879862042662) (lf 1105927)) (node (lf 783720904639398026) (lf 1008908577555300392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1144050653250650198) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 828743704692031500) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 954865381221548043) (lf 7674737351848366751806) (lf 1695919)) (node (lf 3959873587) (lf 954857684640268332) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 1103475377260806166) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845))) (node (node (lf 12416376969) (lf 139646433148939) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244535) (lf 9371954895824997842998) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1103512763341062206) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 6272586621870053474326) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 864776895194464284) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9371954901322555981888) (lf 15235375299) (lf 15235375299)) (node (lf 130857723101360) (lf 747672307484590088) (lf 130857723101360) (lf 130857723101360)) (node (lf 3219847) (lf 972885281986871322) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9731907717) (lf 139647037456424) (lf 8781541985277836836906) (lf 9731907717)) (node (lf 846773498580123788) (lf 123151745351720) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412361) (lf 1144050653250650218) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 105562176667712) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 1008900881645305900) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843421) (lf 134701985955872) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 972859992816402452) (lf 3195179) (lf 3195179))) (node (node (lf 10404224882845128286218) (lf 126450951569419) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 106115691372719) (lf 8486367067296275890234) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007335) (lf 134704671621200) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 7305658333195195957270) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 125351037157448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651)) (node (lf 9060024331) (lf 104465953177632) (lf 9060024331) (lf 9060024331)))))) (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 14497021984) (lf 155653)) (node (lf 1017911383730471075) (lf 1116978477548617756) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 47834058006599) (lf 1026943867054456904) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 828759097586614280) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 837764098019508268) (lf 891813893100847152) (lf 352267)) (node (lf 1062952877965025420) (lf 116554004594728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15101206673) (lf 1103464381204840456) (lf 15101206673) (lf 15101206673)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 1035933474257109003) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 134703462531104) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 7231817312605183361044) (lf 3178801) (lf 3178801))) (node (node (lf 10537361555) (lf 136347495776267) (lf 10537361555) (lf 10537361555)) (node (lf 105015911309471) (lf 102261695512634) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 1103512765488545886) (lf 16577781927) (lf 16577781927)) (node (lf 3490135) (lf 7231916392896497319958) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335431) (lf 954848892238331932) (lf 6494019617145101828134) (lf 1335431)) (node (lf 30239724199971) (lf 9372062967922403770396) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 1117009263874195540) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114800375) (lf 972881982243979272) (lf 17114800375) (lf 17114800375))) (node (node (lf 774698310208405636) (lf 1116987273641295883) (lf 8191291214212866113584) (lf 774698310208405636)) (node (lf 11745452199) (lf 1117015860944044072) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1103512759717183496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 7674593209172499939340) (lf 3293453) (lf 3293453))) (node (node (lf 1946329107) (lf 9060565064) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261814) (lf 7822284278442500816950) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1103512761730449446) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7674593213570546450452) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 1116978477548240924) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1026922976736215098) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941733) (lf 666607513789169672) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 7674737329858134196246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 94567060045864) (lf 7231979452087373643814) (lf 4630618117)) (node (lf 2751782921) (lf 954863182198259752) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061718728716) (lf 1026943867054456918) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1040507) (lf 8191291192222633558024) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 1026920777309929483) (lf 1071965575314260038) (lf 1302673)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1103475377126588436) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 882806691430170636) (lf 3293463) (lf 3293463))) (node (node (lf 10256632915856606773254) (lf 1144030862645379156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844155546) (lf 8486457137089800208438) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7674728321559367811092) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 8412535038512355262492) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 954868681233039424) (lf 5570617411) (lf 5570617411)) (node (lf 140203773452463) (lf 7231799291609604079624) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506547) (lf 972868789312208922) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122439) (lf 123154362794024) (lf 7305703380186586021930) (lf 1122439)) (node (lf 3288703019) (lf 105557948629032) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 1117015860944126048) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544365527102) (lf 7674512144379207122956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473613) (lf 1035930177937129530) (lf 972886384317087812) (lf 3288473613)) (node (lf 12550824099) (lf 954857684774584364) (lf 12550824099) (lf 12550824099)) (node (lf 14832787611) (lf 1103490770423824406) (lf 14832787611) (lf 14832787611)) (node (lf 3277089) (lf 972886380558991372) (lf 3277089) (lf 3277089))) (node (node (lf 14564139157) (lf 1117015861950873696) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956087) (lf 1035927976967716918) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 134704671522884) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 8191048005539336503318) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778560579) (lf 1035933474525855808) (lf 6778560579) (lf 6778560579)) (node (lf 1007715) (lf 909801896485847048) (lf 1007715) (lf 1007715)) (node (lf 3473789) (lf 882796790993436704) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 85764591550475) (lf 891820483057057824) (lf 286731)) (node (lf 368681) (lf 1008892085552283676) (lf 368681) (lf 368681)) (node (lf 56630687948871) (lf 125351439925320) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007253) (lf 7674638242969750470664) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 954857688062918700) (lf 1071957878195994672) (lf 1400971)) (node (lf 4228259887) (lf 116555346772008) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 1103473177297993736) (lf 5704933443) (lf 5704933443)) (node (lf 3547567) (lf 765688905285763084) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 1116998268757737483) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 9371981911925203976236) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 134705073340448) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 747678904554356756) (lf 3309873) (lf 3309873))) (node (node (lf 6862900449933387776138) (lf 1144050653854679160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551833775) (lf 8412670162993851039802) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892581) (lf 630578716770140168) (lf 1892581) (lf 1892581)) (node (lf 3440993) (lf 8191147084731138834454) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 1008892087498440732) (lf 7453277330577507614758) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 94562832187432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142154248) (lf 9150593983432754987092) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17114783927) (lf 7674728314962298044424) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 837769595309211702) (lf 891817192172601406) (lf 253969)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 134699569905676) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 7010528436916257636364) (lf 3260687) (lf 3260687))) (node (node (lf 5704425477) (lf 139647037456456) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 8486367065097252634678) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457250336) (lf 1103496269324222506) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506491) (lf 7231916391796985692180) (lf 3506491) (lf 3506491))) (node (node (lf 846763051944411276) (lf 7822194192156302082076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 9371981919621785370682) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438324327) (lf 7010429355525432049672) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506539) (lf 972891878788300822) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 100059182333963) (lf 7674728331454972461094) (lf 9463472261)) (node (lf 58827831877675) (lf 1035927976698888232) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 125351439925334) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 8781650052977196253192) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 1071971072872398928) (lf 1433739)) (node (lf 11879686289) (lf 837764095804915756) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 1103490770289606676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244315) (lf 999900281742016524) (lf 3244315) (lf 3244315))) (node (node (lf 10671546515) (lf 126452897726550) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 1026920777310191670) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 114361558327376) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 972886381095862292) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 9371765730346996776988) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1035933474257289280) (lf 13624713411) (lf 13624713411)) (node (lf 1958097) (lf 8191029983444245594120) (lf 1958097) (lf 1958097)) (node (lf 3408249) (lf 7453250302382673575962) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 126452897726504) (lf 936849888971980842) (lf 1122313)) (node (lf 1351106279510458380) (lf 1026926274868150312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 9371981942711529554020) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 675616912067182604) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957257) (lf 102263910383674) (lf 8781587035567761784900) (lf 5435957257)) (node (lf 1499191) (lf 954857686116761644) (lf 1499191) (lf 1499191)) (node (lf 14966939803) (lf 1103512760656707606) (lf 14966939803) (lf 14966939803)) (node (lf 3162407) (lf 972891878117212172) (lf 3162407) (lf 3162407))) (node (node (lf 118759605059732) (lf 1035953265466703883) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823216705591) (lf 1144014369366818870) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 134704671539270) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 855766396733489174) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516225552) (lf 1035913683047874588) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778691653) (lf 1144019866924957760) (lf 6778691653) (lf 6778691653)) (node (lf 811059) (lf 7010510420318724866056) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 999890383049900064) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 819740903148535836) (lf 1071964470836232224) (lf 548899)) (node (lf 827437) (lf 1026906484061798428) (lf 827437) (lf 827437)) (node (lf 98531217821735768159698950) (lf 1144040757645852744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 891813890416492552) (lf 8121147479) (lf 8121147479))) (node (node (lf 3020136461) (lf 94563771711499) (lf 7305793455477668479024) (lf 3020136461)) (node (lf 7449468971) (lf 125351037157416) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 1103486371437723656) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 891789696731185164) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 9060401224) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 837769591081353270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382309134366) (lf 134702523793446) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3473717) (lf 882786895388737556) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751548574) (lf 9371900854828492554298) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16644882660) (lf 828739306377019400) (lf 16644882660) (lf 16644882660)) (node (lf 3391845) (lf 936849887629803542) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047514123) (lf 855785095410728998) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1026915279751708712) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175328513094792527882) (lf 9150611997831264501844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924214) (lf 7453376393276635529224) (lf 25233924214) (lf 25233924214))) (node (node (lf 385035) (lf 100064618414134) (lf 909834889216999492) (lf 385035)) (node (lf 35737416622121) (lf 1144040757645852712) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 1103489670241091596) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 8191120057635816423436) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 116557561380948) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559963) (lf 1026920777310076982) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212113) (lf 1103489672657010736) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 882806691967041556) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 774704904928591900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304816) (lf 954868679756546112) (lf 106115624304816) (lf 106115624304816)) (node (lf 69826438291503) (lf 972858892499451912) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 101165404782618) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 105562176487464) (lf 972886382303821862) (lf 13221601413)) (node (lf 102816082665643) (lf 864793387331960872) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 1144040757645852758) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 6124985642184786214924) (lf 1941693) (lf 1941693))) (node (node (lf 1695879) (lf 864793387331960843) (lf 7305793463174249873470) (lf 1695879)) (node (lf 450611) (lf 8412580083304722071596) (lf 450611) (lf 450611)) (node (lf 15101272277) (lf 1103512760522489876) (lf 15101272277) (lf 15101272277)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773))) (node (node (lf 10134659209) (lf 136347495612427) (lf 10134659209) (lf 10134659209)) (node (lf 12684992669) (lf 8412724203990356328502) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1103490773108179006) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 972891878654083092) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 837755299711893532) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8486511185782886891584) (lf 14161600707) (lf 14161600707)) (node (lf 1941681) (lf 7231817306008113594376) (lf 1941681) (lf 1941681)) (node (lf 3506553) (lf 855785094605422618) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 8781505956480817807402) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 1144019866924613672) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 140203706269886) (lf 7674521151578461880332) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 9731940489) (lf 105562176553024) (lf 999917877820375110) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 94565114232876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060556288154) (lf 134704671178778) (lf 122060556288154) (lf 122060556288154)) (node (lf 3309863) (lf 7231799298206673846292) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 864793388808405050) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400242012120989734) (lf 1103496271471706186) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375445) (lf 118757322391574) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 116561454579844) (lf 1035944469373550664) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007267) (lf 7674593206973476683784) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 891809487940616224) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 85766739034123) (lf 118760812396576) (lf 1204357)) (node (lf 56627600613411) (lf 9150620974244193681436) (lf 56627600613411) (lf 56627600613411)) (node (lf 126457663250566) (lf 1008922871206690900) (lf 126457663250566) (lf 126457663250566)) (node (lf 8523800631) (lf 999900281473581064) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293082253) (lf 1026915279751708683) (lf 8191237171017337569328) (lf 95118293082253)) (node (lf 11879702699) (lf 139646433148968) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 1103496267042521096) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 125353386082376) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 8412553067204515938358) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862815) (lf 1103492970520854566) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408183) (lf 6494001592850987663380) (lf 3408183) (lf 3408183))) (node (node (lf 1279038238836817932) (lf 1008892084880736284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 8412724206189379584058) (lf 1581121) (lf 1581121)) (node (lf 13355992209000575549482) (lf 7674476113383164837896) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3359079) (lf 7305793441184017317910) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73733) (lf 1116978478555529244) (lf 936849888703545382) (lf 73733)) (node (lf 1035927981061849222) (lf 1144008871808172072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432397) (lf 9371981933915436531796) (lf 5436432397) (lf 5436432397)) (node (lf 16712130777) (lf 8781541966586139164680) (lf 16712130777) (lf 16712130777))) (node (node (lf 647215) (lf 100061329932299) (lf 1071964475802632260) (lf 647215)) (node (lf 11215841098488869093392) (lf 819749695013699628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 134704671064076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 7305703363693911605260) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 116555346771979) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 1144014369366540342) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958095064) (lf 1103512762401538096) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506497) (lf 1071957876316946452) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 7084369465202851627036) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1144019866924679232) (lf 4765294659) (lf 4765294659)) (node (lf 17114718439) (lf 675614713043927048) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 936833390257373210) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 4832165899) (lf 8191291208715307974694) (lf 73735)) (node (lf 837765199746654346) (lf 1026922976333217832) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 102263641784378) (lf 972886383914434622) (lf 7600842271574581133446)) (node (lf 3691405347) (lf 94563771940908) (lf 3691405347) (lf 3691405347)) (node (lf 14967087315) (lf 1103478675795738646) (lf 14967087315) (lf 14967087315)) (node (lf 3490079) (lf 7674728317161321299980) (lf 3490079) (lf 3490079))) (node (node (lf 14563860617) (lf 1026943869403299936) (lf 14563860617) (lf 14563860617)) (node (lf 35738356244527) (lf 8486529194683838267446) (lf 35738356244527) (lf 35738356244527)) (node (lf 195719848542276) (lf 1103490773510832196) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293515) (lf 7010456384819777716246) (lf 3293515) (lf 3293515))) (node (node (lf 35736342749213) (lf 864776896133988380) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 8486529200181396406336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007735) (lf 792708304429383688) (lf 1007735) (lf 1007735)) (node (lf 3375485) (lf 7674737332057157451802) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79174032212100) (lf 139646432772107) (lf 999917875941326890) (lf 79174032212100)) (node (lf 1062952877965025450) (lf 125351037042728) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 6510223433) (lf 16443179131) (lf 6510223433) (lf 6510223433)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907))) (node (node (lf 14026940553) (lf 105558888153099) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 16443179040) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331))) (node (node (lf 10404224882845061103626) (lf 1117019160485757030) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372703) (lf 864793390150582330) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577847527) (lf 118761215451216) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 7674593214670058078230) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 9371900838335818137628) (lf 12013854883) (lf 12013854883)) (node (lf 125358554259588) (lf 126450683002952) (lf 125358554259588) (lf 125358554259588)) (node (lf 2023635) (lf 828755799051681800) (lf 2023635) (lf 2023635)) (node (lf 100064618266635) (lf 107764488110112) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 882809985133166624) (lf 286725)) (node (lf 335907) (lf 1144000075715493916) (lf 335907) (lf 335907)) (node (lf 56630151028807) (lf 123152416637000) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108019663920054450) (lf 7231916385199915925512) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 614411) (lf 864785690750451723) (lf 909828291610361904) (lf 614411)) (node (lf 1433647) (lf 1008922871206674472) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 675614719150833672) (lf 123159329751184) (lf 123159329751184)) (node (lf 3350935) (lf 7674539165976971395084) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 105562176831552) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 9371972904725949218860) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 134703730999328) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7305604288900155785236) (lf 3211569) (lf 3211569))) (node (node (lf 12550643867) (lf 139646433312775) (lf 12550643867) (lf 12550643867)) (node (lf 140200551866551) (lf 1116994970222919738) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 5460866824533992112136) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 85770967367708) (lf 828755801064947750) (lf 1597575)) (node (lf 56628540137507) (lf 819749693805658152) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 8412724220483030745172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130791) (lf 8191210127429340741640) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907479523466) (lf 1116987274916986924) (lf 999917876343980080) (lf 774704907479523466)) (node (lf 12819226795) (lf 1144037459110920232) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1103463281961631756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 972868788372684812) (lf 3162383) (lf 3162383))) (node (node (lf 5704425491) (lf 9329000520) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 864791189785149494) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1103478677137915946) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 972868788909555732) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230797) (lf 1144000075715117084) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 9150611983537613340730) (lf 175926222913568) (lf 175926222913568)) (node (lf 1941677) (lf 6124985639985762959368) (lf 1941677) (lf 1941677)) (node (lf 3391851) (lf 972886381230080022) (lf 3391851) (lf 3391851)))) (node (node (node (lf 172037) (lf 94560953106443) (lf 972881984257245222) (lf 172037)) (node (lf 26940786663433) (lf 100061329932328) (lf 26940786663433) (lf 26940786663433)) (node (lf 182524299526156) (lf 1117015860944044118) (lf 182524299526156) (lf 182524299526156)) (node (lf 1007723) (lf 8781587002582412951560) (lf 1007723) (lf 1007723))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 936859785516154954) (lf 1433745)) (node (lf 12953460911) (lf 9150404810258172526636) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 134702523645972) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 891813890684928012) (lf 3326231) (lf 3326231))) (node (node (lf 10256777031044682629126) (lf 1144030862041055243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 846779546229620890) (lf 954863183674900534) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 108864000188486) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 972885281584218132) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 8486322014807327686684) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 9150539929242110165056) (lf 6644359235) (lf 6644359235)) (node (lf 1144045712428351662) (lf 7305586267904576503816) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539315) (lf 6494019610548032061466) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1237127) (lf 125351036780551) (lf 7453277332776530870314) (lf 1237127)) (node (lf 26941055131661) (lf 954868679756480552) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1144037459111002208) (lf 14966989007) (lf 14966989007)) (node (lf 140204310388959) (lf 972858892767887372) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5435957261) (lf 1035930175722176523) (lf 8781541999571487998020) (lf 5435957261)) (node (lf 12550824083) (lf 8265096202707324796972) (lf 12550824083) (lf 12550824083)) (node (lf 14832722075) (lf 1103496267982045206) (lf 14832722075) (lf 14832722075)) (node (lf 3293473) (lf 8191246158425383026700) (lf 3293473) (lf 3293473))) (node (node (lf 14564139145) (lf 1117015860944044043) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956079) (lf 9150620988537844842550) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808365639) (lf 1103503967650562116) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490125) (lf 747680004065984534) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293649) (lf 9371810766343270563868) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704851525) (lf 9150620994035402981440) (lf 5704851525) (lf 5704851525)) (node (lf 1007699) (lf 936823494652723208) (lf 1007699) (lf 1007699)) (node (lf 3506557) (lf 891803990382395424) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 85771235426332) (lf 936856480001851424) (lf 548875)) (node (lf 6778363945) (lf 9150593952646429409308) (lf 6778363945) (lf 6778363945)) (node (lf 98530627489893313900199942) (lf 1117018059967332424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023543) (lf 972874285662470152) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 954857684640038923) (lf 7231979457584931782704) (lf 1663115)) (node (lf 7449485359) (lf 1117009263874179112) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 1103475376321282056) (lf 5704933395) (lf 5704933395)) (node (lf 3383707) (lf 101164465258508) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 1144019867529101376) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1116987273641803820) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 134706147213344) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 765693303332274196) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 1144050653250650123) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 8486457139288823463994) (lf 140200551833759) (lf 140200551833759)) (node (lf 16711999717) (lf 6124949611188743929864) (lf 16711999717) (lf 16711999717)) (node (lf 3490145) (lf 855785094336987158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 1008892084880637963) (lf 7674638259462424887334) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 954857684640038952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477224663142137864) (lf 9371954912317672259668) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577781943) (lf 972885280778911752) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 837769590141796363) (lf 909831590682116158) (lf 385041)) (node (lf 16040583343) (lf 1144039658134208552) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 76974068596748) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 7305676342096147333132) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 139646433034251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957843482) (lf 864791191127326774) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457250336) (lf 134704671309866) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 7305703368091958116372) (lf 3522875) (lf 3522875))) (node (node (lf 990878240020267148) (lf 774704903586414620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115557171377) (lf 1116994970223198266) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076833839) (lf 7231790284410349322248) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539307) (lf 999917874599149590) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 102263641554984) (lf 972885282792177702) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 100062672109608) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 1117018059967332438) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 5534689831825006821388) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 122060287705182) (lf 1695883)) (node (lf 12953460881) (lf 9150422824656682041388) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672278) (lf 1103492969312894996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277083) (lf 1071957875780075532) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 126450683002891) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 100062672371766) (lf 12685107357) (lf 12685107357)) (node (lf 7181459523) (lf 16443441336) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 8191246162823429537812) (lf 3342663) (lf 3342663))) (node (node (lf 86441664369572614550798358) (lf 7084387479601361141788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14161584323) (lf 105560230510656) (lf 14161584323) (lf 14161584323)) (node (lf 1958065) (lf 693629111553441800) (lf 1958065) (lf 1958065)) (node (lf 3424633) (lf 7674611231267590848538) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926016521) (lf 126453166161960) (lf 999900283755282474) (lf 40134926016521)) (node (lf 103915728511147) (lf 1035933474257109032) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 1117018059967381604) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271902) (lf 7231799293808627335180) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3288604689) (lf 1116994971229945914) (lf 999917877686157380) (lf 3288604689)) (node (lf 30239992635415) (lf 9150539918246993887276) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161633435) (lf 1103473178505953306) (lf 14161633435) (lf 14161633435)) (node (lf 3211559) (lf 8191291194421656813580) (lf 3211559) (lf 3211559))) (node (node (lf 972878684649324680) (lf 125351439925259) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 9372062982216054931510) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219142) (lf 118760544362566) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260753) (lf 882787994900365334) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 85769021095964) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 9372062987713613070400) (lf 125908377182403) (lf 125908377182403)) (node (lf 679987) (lf 7231871349203642138632) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 891806189405683744) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490422283) (lf 936857579513495584) (lf 77978150488493595035746308)) (node (lf 827397) (lf 9150611967044938924060) (lf 827397) (lf 827397)) (node (lf 113263053914246) (lf 136347495776328) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 94567328825388) (lf 7453367408067613327408) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 126450683002920) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1103489669972656136) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 936825693675978764) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 9328836680) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 7822257256844736544822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 101166210834470) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 891794094777696276) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 85766739132444) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588751483038) (lf 1026922976333447226) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61030076801067) (lf 7231754255613330292744) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424613) (lf 118759605059606) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 85770967531548) (lf 882806693175001126) (lf 1089541)) (node (lf 127005875298467) (lf 1035922479140667432) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 9371972926716181774420) (lf 13893198019) (lf 13893198019)) (node (lf 25233924214) (lf 7674737322161552801800) (lf 25233924214) (lf 25233924214))) (node (node (lf 385031) (lf 954863185621057590) (lf 936856486981271620) (lf 385031)) (node (lf 35737416605737) (lf 136347495776296) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 1103490769752735756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227925) (lf 828759097855049740) (lf 3227925) (lf 3227925))) (node (node (lf 14295474325) (lf 1026937272333533268) (lf 14295474325) (lf 14295474325)) (node (lf 103916399583387) (lf 1035927976699035702) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179345) (lf 1103490772168654896) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 891813891221798932) (lf 3375425) (lf 3375425))) (node (node (lf 990895282651824268) (lf 9150359765465805717532) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115624272048) (lf 1026926274868215872) (lf 106115624272048) (lf 106115624272048)) (node (lf 13503516619794991923246) (lf 8191020976244990836744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 855768595756744730) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 105557411561483) (lf 8191246172719034187814) (lf 13221666949)) (node (lf 102815948431523) (lf 954865381221548072) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 136347495776342) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 6272559594774731063308) (lf 1810621) (lf 1810621))) (node (node (lf 1433759) (lf 102263641669690) (lf 972885284402790462) (lf 1433759)) (node (lf 483379) (lf 864785693569187884) (lf 483379) (lf 483379)) (node (lf 16711885013) (lf 134700240994326) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 7674701295563557027852) (lf 3440925) (lf 3440925))) (node (node (lf 12416376981) (lf 136348770959446) (lf 12416376981) (lf 12416376981)) (node (lf 864795044787617948) (lf 1008906379203444790) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007331) (lf 1103496270666399806) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 999917874464931860) (lf 3490121) (lf 3490121))) (node (node (lf 12819095703) (lf 9150422815860589019164) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008911876761583680) (lf 15235342531) (lf 15235342531)) (node (lf 15906513073) (lf 7305604282303086018568) (lf 15906513073) (lf 15906513073)) (node (lf 3539321) (lf 909828290133966874) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205152082650513412) (lf 136347495235595) (lf 972885283060613162) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 116553870278696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1144040757645885542) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 972859992279531532) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 105557948629003) (lf 999917878491463760) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 1116987273641639980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120960373571738) (lf 134701314785312) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326247) (lf 7305586274501646270484) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 1144039658738401380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 8265006138411358617658) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911075) (lf 1103503968053215306) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 999881586956828694) (lf 3391829) (lf 3391829))) (node (node (lf 3422871587) (lf 8486457122796149047324) (lf 3422871587) (lf 3422871587)) (node (lf 125357547602052) (lf 116555346772040) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007251) (lf 972868788104249352) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 936845484885409824) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 85771235688476) (lf 118761215098912) (lf 1335429)) (node (lf 30239724216359) (lf 9371981903129110954012) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 1026937269984608340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798679) (lf 1071957875511640072) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293049477) (lf 1035922479140667399) (lf 7674737344151785357360) (lf 95118293049477)) (node (lf 11879702695) (lf 1026943867054456872) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 134704671031304) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7010510422517748121612) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 125353654517832) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 8486340043499488362550) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587343) (lf 1103496269055787046) (lf 17114587343) (lf 17114587343)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305586188) (lf 1026906483658653724) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 1008908578226700346) (lf 35738356162593) (lf 35738356162593)) (node (lf 13355992209000575352874) (lf 972854494452875272) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3408231) (lf 7453367393773962166294) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 1116978477548142603) (lf 118759605190694) (lf 4630585349)) (node (lf 1035927981531652230) (lf 837769590141796392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5033730061) (lf 1117009263874359380) (lf 5033730061) (lf 5033730061)) (node (lf 16712130745) (lf 7674755336560062316552) (lf 16712130745) (lf 16712130745))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 936857586492899398) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 1103512759985618956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211543) (lf 7674638245168773726220) (lf 3211543) (lf 3211543))) (node (node (lf 47830836371475) (lf 116557561544788) (lf 47830836371475) (lf 47830836371475)) (node (lf 102816351084699) (lf 954863182332723254) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095056) (lf 134702926594110) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 7305766418486741418004) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 819740898920677404) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 954868679890862144) (lf 5033730115) (lf 5033730115)) (node (lf 17114718415) (lf 6124994647185017716744) (lf 17114718415) (lf 17114718415)) (node (lf 3391859) (lf 118757590827034) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 116557292929064) (lf 999917875672891430) (lf 188423)) (node (lf 837764100167843978) (lf 102261695397928) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731143) (lf 1026943867457142880) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529118) (lf 7231790286609372577804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187857) (lf 102260353220619) (lf 972891881472655422) (lf 1187857)) (node (lf 12550856883) (lf 1026915279751938092) (lf 12550856883) (lf 12550856883)) (node (lf 14967087307) (lf 134702523662358) (lf 14967087307) (lf 14967087307)) (node (lf 3178785) (lf 972885281047347212) (lf 3178785) (lf 3178785))) (node (node (lf 14564139159) (lf 1035951068658057312) (lf 14564139159) (lf 14564139159)) (node (lf 69823350956091) (lf 1026920777712959542) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789637) (lf 1103492972534120516) (lf 15369789637) (lf 15369789637)) (node (lf 3342667) (lf 7305604289999667413014) (lf 3342667) (lf 3342667))) (node (node (lf 53328528793629) (lf 8412580074508629049372) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 1026926275271098432) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 101164196823048) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 792724797103849504) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 819749693805658123) (lf 1071975469979385898) (lf 1138699)) (node (lf 1062946280693907596) (lf 7114129448) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223377) (lf 1103458883646619656) (lf 6510223377) (lf 6510223377)) (node (lf 3260675) (lf 828747003226963980) (lf 3260675) (lf 3260675))) (node (node (lf 14027202705) (lf 1008911876090232843) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 9371954890327439704108) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 12349038624) (lf 1810589) (lf 1810589)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 1117019159478976523) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117047) (lf 9150449853951027707962) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911047) (lf 1103503968455868496) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 972868789043773462) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 1026906483659030556) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 7114244168) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 7231889363602151653384) (lf 2023603) (lf 2023603)) (node (lf 105562176487435) (lf 108863999754272) (lf 105562176487435) (lf 105562176487435)))))) (node (node (node (node (node (lf 548869) (lf 126452897726475) (lf 891817184522125344) (lf 548869)) (node (lf 368675) (lf 8412724189696705167388) (lf 368675) (lf 368675)) (node (lf 56630687899719) (lf 1117015860944044104) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040053) (lf 7305703361494888349704) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 94567060275244) (lf 936849889374634032) (lf 1155211)) (node (lf 3288719403) (lf 1026937269984591912) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1103466580228128776) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 972862191302819852) (lf 3449251) (lf 3449251))) (node (node (lf 3422724115) (lf 105560230330379) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841239) (lf 1035922479409578028) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001999) (lf 134704133701664) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244337) (lf 7674539170375017906196) (lf 3244337) (lf 3244337))) (node (node (lf 12550660251) (lf 139646433312779) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866543) (lf 1144016568389795898) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 5534653800828964536328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 7674638250666331865110) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204363) (lf 85767678558219) (lf 828759099599880230) (lf 1204363)) (node (lf 56628540203047) (lf 837764092583575592) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477224663142154308) (lf 8486511196778003169364) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907278172292) (lf 1144008872412823596) (lf 1071975470382039088) (lf 774704907278172292)) (node (lf 16040452267) (lf 1035953265466703912) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 666609718919331852) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211535) (lf 8191102043237306908684) (lf 3211535) (lf 3211535))) (node (node (lf 1946329093) (lf 136348502523976) (lf 1946329093) (lf 1946329093)) (node (lf 34638576050203) (lf 8265006136212335362102) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 134702523826218) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440955) (lf 8191102047635353419796) (lf 3440955) (lf 3440955))) (node (node (lf 103914386137229) (lf 6715389547731715719196) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 9371972912422530613306) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676909) (lf 6493920521460625080328) (lf 15906676909) (lf 15906676909)) (node (lf 3441003) (lf 8191246163922941165590) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 8191210143922015158310) (lf 4630683653)) (node (lf 3288670217) (lf 1008906378532012072) (lf 3288670217) (lf 3288670217)) (node (lf 182523896823820) (lf 1144037459110920278) (lf 182523896823820) (lf 182523896823820)) (node (lf 1007675) (lf 999917873659625480) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 1035927976698888203) (lf 118761215950928) (lf 1695889)) (node (lf 106114751766673) (lf 9371765739143089799212) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907479) (lf 1103486372243030036) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162395) (lf 909828289194442764) (lf 3162395) (lf 3162395))) (node (node (lf 10256777044239291965446) (lf 123154362794070) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855786745484361882) (lf 9150539923744552026166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 134703731900490) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 8191237155624174780436) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 819740901202378780) (lf 4228112407) (lf 4228112407)) (node (lf 97322144410151951708749891) (lf 9371900858127027437632) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1958125) (lf 7674521149379438624776) (lf 1958125) (lf 1958125)) (node (lf 3252619) (lf 828755800259641370) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 125353386082344) (lf 972874287944171562) (lf 1368199)) (node (lf 3020251149) (lf 105558888153128) (lf 3020251149) (lf 3020251149)) (node (lf 16040730831) (lf 9372063005305799114848) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388927) (lf 8191020978444014092300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 972888583340376132) (lf 2214731785)) (node (lf 837769598262853778) (lf 8412670155297269645356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967005387) (lf 134704671146006) (lf 14967005387) (lf 14967005387)) (node (lf 3195173) (lf 8781541968785162420236) (lf 3195173) (lf 3195173))) (node (node (lf 101165137297544) (lf 1144037459110920203) (lf 101165137297544) (lf 101165137297544)) (node (lf 69823350956063) (lf 9371981917422762115126) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808365607) (lf 1103512763743715396) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539277) (lf 792716001010778134) (lf 3539277) (lf 3539277))) (node (node (lf 10625612834976808796176) (lf 954848888547246108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778593349) (lf 9371981922920320254016) (lf 6778593349) (lf 6778593349)) (node (lf 1007667) (lf 118756382867464) (lf 1007667) (lf 1007667)) (node (lf 3539325) (lf 936839987327189024) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 774704906874748956) (lf 118760409694240) (lf 286739)) (node (lf 827433) (lf 9371954881531346681884) (lf 827433) (lf 827433)) (node (lf 98531217785703672605851654) (lf 1144039658134208584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523817079) (lf 855785093397463048) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 954857688331354156) (lf 7305766433879904206896) (lf 1155085)) (node (lf 3154468903) (lf 1144030862041055272) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1103478674856214536) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 855760899175350284) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1144019866924613643) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1144008871808679980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 1103475378334548006) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391797) (lf 101165002129428) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 774704900767809564) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084410014100092207262) (lf 954865382698156090) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2040039) (lf 6272523563778688778248) (lf 2040039) (lf 2040039)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 1026906483658555403) (lf 972874287675736102) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 94563771711528) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8486529211176512684116) (lf 1663051) (lf 1663051)) (node (lf 1144050661371723958) (lf 8191237149027105013768) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647185) (lf 837769595577647158) (lf 118760007991358) (lf 647185)) (node (lf 8781505959783715651750) (lf 126450951569448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 1103473177566429196) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 10537312403) (lf 116557292945492) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 9150449851752004452406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556703776) (lf 1103512761998884906) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244351) (lf 972874286467776532) (lf 3244351) (lf 3244351))) (node (node (lf 990895282651873428) (lf 8412490002516081475612) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 1144016568390074426) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826438324271) (lf 7305577260705321746440) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162479) (lf 747682203089240090) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 102258474024971) (lf 8191237165519779430438) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1116992771199516712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1144039658134208598) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 5682263784414951669772) (lf 2007229) (lf 2007229))) (node (node (lf 1302663) (lf 1144014369970962486) (lf 130856380727406) (lf 1302663)) (node (lf 864788446912544912) (lf 9371783753541599313964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419007622332438) (lf 1103496267847827476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293467) (lf 7231979437793722482700) (lf 3293467) (lf 3293467))) (node (node (lf 12282224791) (lf 9060565078) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 1116992771199778870) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 8781541973183208931348) (lf 3408201) (lf 3408201))) (node (node (lf 10671579287) (lf 837755298369716252) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1116998268757917760) (lf 15235326147) (lf 15235326147)) (node (lf 16040730801) (lf 6272586614173472079880) (lf 16040730801) (lf 16040730801)) (node (lf 3449251) (lf 8191120065332397817882) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740061023700435124228) (lf 7113867275) (lf 972881984525680682) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 105560230330408) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1144039658134257764) (lf 14966972615) (lf 14966972615)) (node (lf 140204243271870) (lf 7305586270103599759372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5436088337) (lf 1116994970222805003) (lf 1071975471724216388) (lf 5436088337)) (node (lf 34638307581975) (lf 9371900847131911159852) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556353738) (lf 134702523695130) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227943) (lf 8781587004781436207116) (lf 3227943) (lf 3227943))) (node (node (lf 118759605059720) (lf 1117018060974129252) (lf 118759605059720) (lf 118759605059720)) (node (lf 96114251527134608856825886) (lf 864793387868880954) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13208400242012121219110) (lf 1103503967784779846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293521) (lf 891795194289324054) (lf 3293521) (lf 3293521))) (node (node (lf 319523) (lf 1116978477548503068) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 116554004594760) (lf 125908377182341) (lf 125908377182341)) (node (lf 13651140118577370775602) (lf 7305658325498614562824) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3441023) (lf 101166881308704) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 864776894657298443) (lf 118760543928352) (lf 1106053)) (node (lf 10773348923201055637508) (lf 9371972895929856196636) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1035941177349128326) (lf 139646433312840) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523800679) (lf 936849886690279432) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321394720901) (lf 1008900883591462956) (lf 7674728336952530599984) (lf 86321394720901)) (node (lf 7449468967) (lf 7114244136) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1103490769484300296) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 118756651302924) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 123154362794056) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 837769592020877366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 1103489671985922086) (lf 17114603743) (lf 17114603743)) (node (lf 3522869) (lf 936830091722489876) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635348) (lf 954848888546983964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371810785588483047582) (lf 1116994970223034426) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 999900282413105174) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 85769020735499) (lf 891813892429758502) (lf 872488965)) (node (lf 819750800901554310) (lf 94565113888808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 1035944469642133588) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924214) (lf 972886380290555912) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 954863182198259723) (lf 118760410644548) (lf 385055)) (node (lf 35737416572945) (lf 139646433312808) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406036) (lf 891789700288266252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277077) (lf 7010555458514021908492) (lf 3277077) (lf 3277077))) (node (node (lf 14295408773) (lf 1035944471588290644) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 100062672257078) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709890961617) (lf 134704671359024) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408193) (lf 936849887495585812) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 106115490054320) (lf 105560230395968) (lf 106115490054320) (lf 106115490054320)) (node (lf 13503584176538449985582) (lf 8781316786604770230280) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342703) (lf 882790193923620890) (lf 3342703) (lf 3342703)))) (node (node (node (lf 882786900221427845) (lf 4832165895) (lf 8781541983078813581350) (lf 882786900221427845)) (node (lf 6862972516324592599178) (lf 102260353220648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 139646433312854) (lf 6375989323) (lf 6375989323)) (node (lf 134156258083004) (lf 6493920523659648335884) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1695903) (lf 954865384644313146) (lf 8781532989073698357310) (lf 1695903)) (node (lf 417811) (lf 9150449846254446313516) (lf 417811) (lf 417811)) (node (lf 16711950553) (lf 1103473178237517846) (lf 16711950553) (lf 16711950553)) (node (lf 3490077) (lf 8781505939988143390732) (lf 3490077) (lf 3490077))) (node (node (lf 14563860629) (lf 139647037456470) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 134704671473726) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 693636808134836246) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 9371783744745506291740) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 1712305) (lf 7674539163777948139528) (lf 1712305) (lf 1712305)) (node (lf 3187075) (lf 7453340374375221149722) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083120300038) (lf 136348770959400) (lf 7674737340853250474026) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 5771952168) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 9372063008604333998182) (lf 5436465225) (lf 5436465225)) (node (lf 3187075) (lf 8781325796003048243212) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 954868679756480523) (lf 1071975472529522768) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8412724198492798189612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122059885199514) (lf 134701583253536) (lf 122059885199514) (lf 122059885199514)) (node (lf 3162411) (lf 7674521155976508391444) (lf 3162411) (lf 3162411))) (node (node (lf 10404098780955983101962) (lf 1144039658134208523) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117051) (lf 8412580091001303466042) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007367) (lf 1103512764146368586) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597))) (node (node (lf 6644097059) (lf 954848890023739420) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 1117009263874179144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 8191102041038283653128) (lf 2007219) (lf 2007219)) (node (lf 85770966892555) (lf 118759067353120) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 1597573) (lf 954848891969896476) (lf 122060286967840) (lf 1597573)) (node (lf 56628003282983) (lf 1116978477548781596) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 1035944469373567060) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798647) (lf 7231979435594699227144) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 1035922481355735084) (lf 972886382974910512) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1035951066443415592) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 118756383612936) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 126452897726536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 9150422830154240180278) (lf 16711622839) (lf 16711622839)) (node (lf 17114587295) (lf 134704671277094) (lf 17114587295) (lf 17114587295)) (node (lf 3473719) (lf 7231871355800711905300) (lf 3473719) (lf 3473719))) (node (node (lf 86322065875085) (lf 1035913683047612444) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 9150593969139103825978) (lf 175926223028272) (lf 175926223028272)) (node (lf 13355992207350703931434) (lf 5534689829625983565832) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3424615) (lf 7674728322658879438870) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 1144000076319801372) (lf 999900283486847014) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 864791188308672552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 1144030862041235540) (lf 5436383245) (lf 5436383245)) (node (lf 16711884985) (lf 972888579313844232) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187979) (lf 1008906378532012043) (lf 118760544862278) (lf 1187979)) (node (lf 11215908654132681310224) (lf 8412535047308448284716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641470535) (lf 134700106776596) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 972874285930905612) (lf 3227927) (lf 3227927))) (node (node (lf 47832446984211) (lf 1117009264881107028) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844221098) (lf 8265096208204882935862) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709958062288) (lf 134703329247300) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 8412670166292385923136) (lf 5570601027) (lf 5570601027)) (node (lf 17114718383) (lf 6493929528659879837704) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 6272640667264605274138) (lf 3424627) (lf 3424627)))) (node (node (node (lf 319495) (lf 116553870016523) (lf 1071975469710950438) (lf 319495)) (node (lf 837765199679471754) (lf 1116994970222805032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529086) (lf 7305577262904345001996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140957193) (lf 1026922976333217803) (lf 999917877283504190) (lf 1140957193)) (node (lf 12282388643) (lf 94565114118188) (lf 12282388643) (lf 12282388643)) (node (lf 14967087259) (lf 1103486372377247766) (lf 14967087259) (lf 14967087259)) (node (lf 3211553) (lf 7453376395475658784780) (lf 3211553) (lf 3211553))) (node (node (lf 12416360585) (lf 1035951066443415563) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211759) (lf 9150611981338590085174) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676933) (lf 1103496271069052996) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 7674539171474529533974) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293663) (lf 8486367050803601473564) (lf 53330676293663) (lf 53330676293663)) (node (lf 4899512387) (lf 9150611986836148224064) (lf 4899512387) (lf 4899512387)) (node (lf 974931) (lf 882780298318970888) (lf 974931) (lf 974931)) (node (lf 3416479) (lf 101166210138144) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 819749699509993516) (lf 855785096081817648) (lf 106507)) (node (lf 8707709976289488486540) (lf 136347495497768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 1103463281693196296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3285391) (lf 7010456379322219577356) (lf 3285391) (lf 3285391))) (node (node (lf 936845489248239752) (lf 1026926274868150283) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 8486529189186280128556) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 134702925594656) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 828747003763834900) (lf 3326251) (lf 3326251))) (node (node (lf 10671595675) (lf 1117019160754192486) (lf 10671595675) (lf 10671595675)) (node (lf 140200686117039) (lf 954865381221662778) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040911015) (lf 1103512764549021776) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 8191102048734865047574) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 1035913683047989276) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 136347495612488) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 7305676339897124077576) (lf 1859795) (lf 1859795)) (node (lf 9060286475) (lf 111063023042592) (lf 9060286475) (lf 9060286475)))))))
set_option maxRecDepth 524288 in
private def p36910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499614580ed073a0ae2931c241057547e60e1920723f2079a35fc6fb0f8e1afc903c1c300be0bbc90340a3810e0984051441d80d21072930d1b70e5d1cc63c287308ebb1ccc3ae46c78fae1b1a8cad1950461497e0818142a4bb043c019524980ce492292dc03107f149660a6811ea213022c8845257854e1712355c4650bb102f635580bca4ab056418c52538046007403d525181fa118c06d524f81fa273623280da937326e41b189cc8d6f1ecc35b524d84c20aea925c39d03cd49262bf8238a48f1d0c347468380b60214341922ea48b1b243a2522b80ce48aa921c56d0f7a1e72912c3c1244946ce8d980bca48303f48da523f8e8a1d663ec8758a36b022c14d80da8d4b016c05e86a50fae1a3c039800524411d1e16580da8d5302f48da8144800f02f435286a90fae1f1c347874700e2001c206523d80ce0a7406d522980b648a24ecc39d13b148ee17786f2a4730bbc8e952378ad616e2356c0bd0d5a48d63c287b50b7148ce34986faa45f113402d83c1245d48c602d922f8846103a916c0bd0d521a4c039522b8b0a106a914c00700e11abe35780bca44f016c0a252258b2e10ca88ac5252229488e35280bca443465411547bd8fbe1ef42f74a3d86ba28f290fc52308fd48761e484b107e5486e02d8243007601ba90cc2c90765485e3498706a42b148c242521381ce091414486f2a37f0e7415f51a18a4a11fa379c05b237e1e143798229001e00148d051bf80b61a5c36191bea36746cc117521184c20b3a8d3c015017a469c33c46fd8f0a1bf23a6c7330e991a9e35380bca22b02f423f91150d49483e07a82cea41b47540f3520b80b6037c04a807124131a4c34f52078216050a126c327049948160e8829f0729480e041824ca4030ad41d251ff86ba0e7a8fec7ed0e4b1f7c39251fb80b6039c0dd81e7028647e68db86e0a3ef07441548394882b01a423183c9082947d637e87850d4547ce3e687388d031bf400a87850d0147c614e8236a3df18d48f6c6490f961f7c3ee51eba2f20ba28f4c5a90b11479e19083b0a3cb44f429451e38c1e18d28b2c24122751c8e8b287228f9b1f3c3e651e18d5a02f28efc31b07611dd63ef8774a3bb0b5417446618c32142433051db83a20e628ecc2d906d60caa375c0f30dd51bde3eb86f6a3af07cc2b582308ddf1f1c37751d58dc21a4e3e38692a39f017c12291cea3a7017405e91b5029147463f58722a2f345e431a51bd810e028a37cc6f9237a0aea8e7c03900dd1a763ec869ca323464415d510b8bde192488587baa39b1a3433051cb8d1a45ea8e2c7d90df146ce8d986eea363017c8e246eb810e012c04f4685809601340d946838e9a02f434286ae8cef1bac37986770d061a3c3a591b0a3931aa405e51b1a36201ca8e3c7c70e8d47160f9822aa3870f042628412a383042c33f51bf80de000c0a151bd8fb21c128ddc08d08c2036a8dcd1b5017919fe33f80bca36f1f1c35f51b58d7e46ce3e386a88cff19fc355470b8d061c2a8d8c007081d1aee3eb86baa35f017401d80e7231f01bc05e918f0d1d1b363d986cc8d831d0c36e467f8cfe1b040a140a1810e02828ced19d0dd546b60e08142a3571f5c37551a986360eda364c7d90d911d0e3eb8742a34f1f6435351a58dba07a28d1c0c3059d1bc636087b30de146860a1806f233f1aec8cec7d70d1d466e36f86b38fb21aca8c9c08b2325466634186f2a32f1fb43d2c7df0f49465637980bd0d061ab28c9c2a504b5464605e8703231f1f5c352518d80d20f2420c5105809e444a3f4c65f0d1b1fa434687db8fb619221c9c60f22090e461c980d50721462e06b83948e4316ec337468b8d161c828c4c1fb03fa18128c3c58f15fd4616311918389aa460630383210c8145d68ba87e8a2ff1844319517d824205a28bdc60f22b145368a68722a2f31f2c387c7df0e1d18de3e586368d0f1a1c3e68632a2ef1f343438739073d45d634687c90c6d45ce158839ea2e3187420384caa2df181c18f8640a2bb07641ca80d90a4114ae324852b22ba1f728b6c6270c0e0c7432046898f1a1a2439d83a0a2d714a4244878b22d31ddc25051678c3619828b2c68d0e6a0e828b1c3a105ea458639a87198fd61c628afc77522bb1f7c3c4515b83c60e828acc6430cc11c4638883a10d0e1ce28abc2e9224319248908710a2ab11ec293515385a6088417947bf8f7e17ba8a8c6d50eef1f3c3bb514f8c4619ba8a6c7eb0f91452e26587730eff1fac3bf514986820d0c17182588aaf155c30251478f9e1c42162c2cd058a036a2e3c5c70cad155e016802f0aad45161a88656a2870a9412b51418546096289fc527227b1f343e7878aa277186c1b182f2a273122424f5137803600bc1f951359dba09a484c513386ee0d02898c2bb0dd61f5c381512f86960d12896c34f0cad44ae0348414a2531d24893c7b30d81449606680d30065448e324879522431f3c3f0511f80d211a420a511d88e6036a88dcaf506962e5a88cc6070c46190288bc06300f544563eb8768882f01a41e48416a227018c07d807aa223018c2318416a21f118c20a510d8c920e7c3ee87df0e6d442e3f587daa2130a9c12d510783f2095a3c9c7df0f25441631a865f0f92440e3f587e8a203185431b4497892a125c01950ff8c8e0b641ac8328a1fb07e4151823ea1f711ec87cc407084d) (ReplayFast.packedGroup 6 0x17ac4b5866f065e182498788e50cae4c14481531782c606ba98ac6490bb618ca989d30310654c463ed82d523a20cba987c08101060d5c196837711c94c3616485d8a6170b5419752fba5f61e8c4bc86450fb54be6042808325f14c2634386d4a5ff4bfc311897d0c1a18cc3e587a525f54c1e3348340a607020403f9300a5ff188c4be862b118e17c4040807f01064bfc48191010f961b4c39290ff11ca4c1432b84fd26054c16040807f069a4c0e419930183c6066297fc62312fa18ac30685f10bfa231c4a692ff11ca0d248998657030a13ec4198939091218cc3e587750252128297fc08101060b6419786870e4d4bf6232848301b54bee04280830b4625ac4bc92f98a8e167a8edc2a50676476a97bc05f0e96471c8cc92f5a392002c11552f3810a11643c752f180a60282923c40f248e01ca977c05d098a1f748948148a5db00fc02e80e125d61f3c35d869aa5d7065404a52e985160e741b652e785160e748f0873106d94b9628081b4a5c700f4210840f25c3491c0385099a13e3ba621090989dbf3ba42b58edea5bf073c08a818aa53b025494e81e8a5bb03e496dc04f222d4b660e382ef02851be612286f8a5af062c08e84eea5ab014c8de45c98b92195a969c4650a414b4613a8656a59f140c32b52cd8c5619b21eac3d507a61812965d19d0455481e17792070de208a2964c3cd07e54b1e13b91bca58b16f433652c383de486c8ce8228a583191c88652bf88a21e3a95ec06503aa036a95dc3ad0cad4ae634c877108fd4ade2e98656a56b01448de51a58d764692959c29323914ac606c8484a55f005c05052ad83b20e3a955c05101414aa61a985a505014a9e1ba80daa54b0a7c0ec924ea547076488e52a18776103294fc10d02a14a7634e86dea5370c2c1838604a53311bc20e46db878e1b6a88ec2ad22394a5e237841aa52b47540f4529387924a46237912aa51f0b54194528d8f821d8c223528b85d60e3a90ec05524394a262be841ca50f05148938014a50b118c24252838ba2195a940c66b0b8949fe8e887daa4fb0f24895527b85d60c8a93cc03107e949de3038656a4eb012c0799116a4e713140a452718f1e469292fd25f071d47d68fa8094a4df0c941c7526d8cfa1c3292fc2ad0cd94946231841ca463012c050427d8e7a192213cc27d0ca609e2913c66b055a0e5a912c7830e81488e07b80a08d3f042c0dc869f0d361a848db86c70dc6050c0ba81e705d60c941cd838ea443025434f869300dd484e07b91bca4170f241fb51d98c920f3e39e83a0879b0f3c1e68604a3af098404f51cd80de472e8cf91aca387063405046f981d20a1c13181f10df2093a8dfc68d0cb946ce3e2878d0a4d46be3b287c4861f0c3c2fe8316a343017c910516780be46ca3f5c64323991a0e22a86828cef018433b47e7837646ba126c08304991f9622891a08fc70a2c8df47e1810a48923efc06123ad1f7622b91c28fb3190c8e547d780fe482a1c9c64307251f3e0dd925e80f701a403d47c780d249423e1c1bb244d1efe0dd92128f73113c91847b78c8e47623dac64322cd01ce02d807280df016c037407580b601d2038c05b00e101de02d80768b4319142d0459d8c8a16722cfc6450b3d166e322859a8b3319142cc4175810205d2114c05f0451093e041824e82ef02040bb417b810205ea207c061081d025603f8094881b0184206441380c2104a208c061082105e60408178845b017c116423180be08c2115c05f045508be02f822e829301740a4414580ba05120a3c05d028d050e02e814288670214219465d8c861972194c64706510cbe323832e865b191c196432b8c8e0caa32fc6430cbd198e32186628f671f3c3df479f8f9e1e7a3a8c7cf0ea11c763e7871c8f2b1f3c3ca47af8fbe1f0a3afc7df0ebd1b4e3ef86d28cf71f1c33d46b58f8e1ad23c7c7d7244519d63eb86748eaf1f5c3d7473f8fae1d5a39ec73f0e791cb639f872c8e2f1cfc38b46d98e7e1b620e6c78f03991e363c7878c8f071e3c3c1477b8f1e1dea3b2c78f0ec91d563c787548daf1e3c36b43c78f720f1a3d4c7b90f511e863dc87a08ec71ee43b147538f721d4a3cbc7b90f2d19f63f5867c8f471fac3d1479b8fd61e6a399c7330f6d1e1e39987868ee31ccc3b847858f0a1ed2374c7850dd11b8e3d986e28cf31f6433c46e78fb21b9a324c7e70c911f163f286488f871f7432447c18fc619223ddc7e10c9117be3e285ee8e831f0c2f746db8f8217ba33ec7bb0bdd0f1e3a083c6839b1b6c0e640158cfa005233dc67b002919e633c80148ceb19d400a520d81ce016c906526b864e070c148836ca4d30a941bb825ea35b042c02e91aca4cf06e4933522b88c648aa8f8c06723e119863218660a283022c8a051438116450a887c069221d029e04380a6846f019c11b4437811a10da11fc067047d08ee033823a8473019c11c423d80ce08f212fc08b04bd095e045825684b3022c12c425b8116096a883c08b220d0976045825c896f182c25b415180ca054204fc087013d029604380a48ac318242b044bd8c1612f225cc60b097112d630584b48977182c25d46418c0e19020c5c089031510660348418883701a420d511f87a2447a87ec06721f90f6e2a883daa41b48340375267810204140c781748e031ee438051cf81d2473a0d6c34f04f506ae0d686550355)) (q (ReplayFast.packedGroup 6 0x194c1d952b58ca619440d892b5035d4ff62a2855b08824fee3b28798a7f3024c9efc7c10ec61122965c363074140c6269934a927b014c05348e7a176387421090c291c337a481a8421206d22be81290390b2e4102441d3cf1019214626a8640903b4b2c039480d901a207444188af019600a411b8851127a0884473858b041a238249ec883010e022c81282671d3524ce21c9034922b165c81848958efe1332447c61f0a96442a390c6290e4120a61348ea8903b4f7c9f4881d1052207440680870056006444a8933122a024c1f283f31d8522264448e73087239b2444c43b087a3e7a40ed3df1039208e1e091a6903b4fa4323881d111e12243e2877b093e0f94444481d901a4fa4323808701162074411893d0126092c754481da69e12249b2849f02520f9440e53f7a72614a29fad34f26c94fce26b8640a7bb184c8f753d18e821dec24f4eff8b520d5c3374efd9e1e3bfc0c88e5890ff13e477e480d86424f7440693d1279e21fc9f8c6150c8e47ba9f7c12923d54f66043808b05014f464068883279f0d3c043808b05924f62464c2d305d1203640688c89d170d449e748eb8c8a23aa464c20b10a120369f788c9041620349e88e8aa6c34d8432448c986424f74125864727322322786c243048237e275bc26704c63ada77ec08d0112145c2794e8b81163bf4745819103263c32745cefd010e022c72a818f1d154f469f493d0a64b1f143dd877b26494fbe0438089035604849f6d1dd0e2e4fae3238648a7d3023404484fb27c14f7e27e93dea7cf12849f2c2e927c71c5c3be53e1892613d29efc351010e02240d853dda7ba082c43b53dd914a0d3c043808b10ee083c14085a712e515d62ba8604a7b714143da53d98b4a09fa9ebc7a90e514f563e087970ab53bf6043808b011239ec7d881951df94f263d4859a9207240c2cd53c18c8e1eba747c647278139fe7478e7e9e2318549ea4e8fa7923c440c98e8e9cff39fc7da53d585ea4f4e319868b0fa94f46013801902754f3e04380890a0206c2742c195031e3a129e6d1690f754f2e9a7849e9e0319541db4e7f9e02065473f53c9831e064472d4e9783263a5a9e3c2a303f208e29e2d19f02854f0e54383e714e94f0612587db23a20ca29dfc1ff040218129dec60504020d129ddc7890a514ee6041828723c14ede9098353014148fe22a83c1082648fc21953b580be07bc33a53b382161aa29d8c08508ae1e3a9d7c0e301da362a9d6c0f504de46f29d5c1d10676062a9d4c6170cbd4e9e85b8425218d4e9679b84251e654e8e238841aa7430a6c12c539fa722036c0448344a73b0fac1f2891aa73710ec21c8e5ca73347b488052e1a5c210320bac1c1021605d29cbc29f071d4e5614f82cea41309948e7920901294e4e3c687c48b6f165c2db539181160a9406d538f855208da9c6c1030216393a9c5c5a523794e2633c86908d5301743545233a466480a9c3c265270b07cc901538383e2099c90153818c5a18129bfc28703e2098c127537d81b2031c9bdd25304714de60e7811502a14d8e2349362a37306ec8dc8146a6ef074419d82a5071d450e19d9142a6eb166c1ab8249067d4dce07a91bca6e3451c39c536f86e20b7419f5369a6d20eda9b6c56509954dae1ab83b0a6bf13fc9af5369a54a15029b3c22120654d9624484a0a67b122499e53438f1a1fca99ec66109421ddc3f7498189ae25f6280853a927313fc32b48c789fe12d2450c10f031520ce463897d0dae020403f88a11066066c0908981269624e24bec6d700fe2284419808103364cf44be84d5025224e24c0c8a1268620ca463c8c71302190c3e252fb854a0e5a4b5c515086d228645084fd25f5228699e897d06a62284109896aa5f74cf44be860725f6195a9b1c3d108394d8636c819aa6bf150429d83b7254a0ec29aec5a70cad4d4e3039352a6b7124c25a53598b46195a9abc60726ab0d4c9a9c5a50cad0fee32187c087e30fc400f83faa6a3190c9a7c77b0f8925ae2c8896aa2cb0b4c1b19165073d4d3609484a6a69713ec24984b6a6931dd43c9855b0bd2127a9a3c49309754d161ae832ca67b4cf43e688c71302190c3dd5343810201fc4bc53418ebe1e2299fc7db0f46167299ec8c723c6260299dc2d306c60bd299cc7c10f52167a99bd32909414c2e040808326154cd627e932ca6671b5c3e253318eea1424997c7890a4d4cb60c284f0a6570b4417453298ef64c9e3e98632a64b1f3425085df0c654c8e2a985510065257e24984ee8e8f0b0c3a348e58696195a463c8e512be145c46385fb0cda16f427c880700fa1264991843709e54c8e2fd866d0b7a16fc33881d112994c7e2df85bd129b036c490c4830a79231e4638939010a01fc98f847512420f9422187610eee44e44a653218b7e036a98fc8e512be4c7627c85170a79231e472895f0a2e13e4463853ca63347cc1d048c791ca257c28b88c70cda16f42df867109f2201c03e848301b6074427848c78c4625f431588c711ca257c28b84f926364c643b087cd22014c6e2698538a633021403f847508894c4e222930f88ea14f2982c135096d4bfe36b89798252066a481c7a90f8123964bc864525fe021404188e524fe19243ed86d90f4616742d4866f261e240c27e931291cb25e432292fb25fe020404280830c921f6c36c872d0f4616742cf92f90b52) (q (ReplayFast.packedGroup 6 0x3902a57c0d30182526c24294aea9631d543e949099076078c48454af88f6018c720806308f6529e0b18e16a9431014115549ba942529c0b1949aa94f11ec89f94a6a95b1d6437654ab8f7e0bb417454a9852a48eaa53c47b05b6019c43994a58486091c82c85d7205d528e24290f0a94311eca2280671e460b6c121949f90e644fe89f8638a93b009400b860b0c120fdc664549b88f6034c060949b090a3cdaa4dc06500c605bc16d84d9096201a423d9445293342f4a4bc421216952561229080a927069c04f544f80d2019c81b85d7289d524625884d8a55f04b424e84d89f7303049574e839d063ee40c98e929d0706540c78e82a91f1aec0a153598c124d62a46c60f0cb9522e13a82cea9130bbc14a91b8a90f0b6c26c5485804a005c2af5479869a0e52a32c0d3004a10da971c1c12765362e06880cf1b15373603380631bea01946e4862b0cca18a4334947528ca388a6c5c3a7072d219e4338da31b0a06446d0486790ce362c0c98dcc90cf06540c78d888abf157c1fa4317852e0a2470e85cd1c050b6e18b88670c7e0b6c26a806900c6009400b92e328f2384a971c063004a005c211841f25c5520631f806900c6009400b84d5128e163c2c8895d07ee101c3a0d46b1c250b6e43394851166244c31084d51222122431f94810ffe0c5c034806700ca018c02c8025002e21642c78591123e246c1fb82210a8a40dc6f48f771a2a40d420480eb027e1d0401e82db271201c2a42c06510ce18fc31d8067062a0b4426a89111226520438a806500c651fc1745483a2be129a923c013000a491aa40c06500c61dec9b2947f8242059aa2dc34d28b551f61a782c9076d51ee4888129103151e621184250b220fdc858547780ca018c0b352e3a5c638426d6c0691b5a108c2128f3e9b5b01a40318daf083e36b2a36d46d10b951ae2118425216151a601280170abe0fdaa32c2ef1189219e18b806900c651a4a32831f10ce2184424947728d638daa3bc0eb10c2218c3fc806900ce019402c885908f2108c7d2858f028221ac829921b0d1e089c3c7486780d2019ca3988670846090c829486780ce018c6fa85910b1e219aa39c59128df083c48d5469862e01a403380631c8e4174879842304862162971c59107ed416e1dd92e29c4b01a403380631bde25a612390289183019c0318df3048e40b2433c20f118208844b44317a8d20c7c712831720b6219aa09c24104863832852c80903c6405a433c06700c616444338df520b2175c2e5803b282640bc82f824701d20a34a38806e90cf16442c7806310ce090c8528e4090cf01a4424886b044e51bc2e594750bae219ca39909ea8eb01a40318e490ad638daa39c0e92826486ca38d217057551be067806900ca3eac87882ef0ad6437491390f6a14b019c0318df50bae4292a36c937044222d2a31c0d3019e518a87ac24110d542961208e0c9c4b0c5c033905d21ea411c852831700d243cc712946b8b1e2164203886aa14b09142eb90a4a0b70c84a3448bd917a25741108862a08f018c7234e25a8d20344067905b208e51ac190831f072e389445c546ba8d2416c82390a384862182823c95701a2033c0338321063e23e41cb88b906c6411a82dc0670c4619b485185cb20b5428e430862328d619b412285cd0c4619b42e590a2a8d7188c33680630b96390aa34c31728ca4332a33c94b11720884430546581a6033c32094638c461482868c2310de20522712c06500c6372c1778e24862f18fc18b80d3019e019c290903f062e518c06780d30a4218fc03490c90b9643042b590d0a8c718fc18b80d3019e13542908025002e163c2c8891f126e25a41fb83e9217151861b187b528bf0e7ca2ec73d0fe9516e27e8185035d239e9da88e70f1d516617491470f15515e28183f2a8ab0ddca29c3490765514627e8656a8974f8c8ee544780ce01941c282dd06310c5e31184d50c7e0c5ca2348e786be0bca433c861080e216218bd44b0c46163c2c88867004a005c1fb8063289a0c5c48f893712d20fa41218e10862f009400b83f70442239c18b544d80d2018c1218e1291cf15ac473431780ce0194a2683171165239e034806700ca018c47384070cd60c5c45c4867804a005c1fb806910c2216442e886b10ce101c1f490b0a89f01a40318e13048a420aa26c06700ca244c4888917123e246c30e8489044215144598385062a235416886470f7a4cbaa25c06900ce018c0128017206e40ec6f485d70b22409c1fb90350842091c42c54498c3a48948b854478cda172c864544581a6510e0608484a8831a543a4842324521032974c1bd25d150fe14491a08cef19dc11551638382070c8b1543d8bfe180c101543b84be0964a1cc2dd286f0d2c1a0543589fa06d2a19c1ef28630a5c115542fa24a1072a16c47108394a0606380c5250150ae315866ea8530a3407191c8a84f020c0408e010676375aa12c05d03924782a11c3d90c09508614782308deb07e412c4119823205422dac5b50de9507e12786ff0b6b1ccc2da5319a63218e2a0ec1a11141506e302941988da0f6421b54178f821ea42cc536f86924dbaa0ac06500c605a2a09c2130416219aa08c067047200a406d540f8f961e4c2ad540d8692195aa05c5bb281318a433654078a8e156a9f3c5df0bc24f9aa02c5010a79500e315837d0ce150061f3855aa7ff) (ReplayFast.packedGroup 6 0x14146e485d71dd214e442984c90809214e033806510a63d1e2118fab294a13144304853875a034406080691902090c167885310c60d4c8524ee980d243d485f8423218d372603492b7294e52e42eb8d9d084610848744d9d9ad2362e2128d5a899301940318de71c823724251c525098a251a202c06900c638da198c4a309923d1c6ce90990846108420283310bae1502202d49121da14cc874433189923d1c2a084c91e8e367484c947508420344067806700ca14ec202900f216e3e848268ee901ce06ec3df8245051248ec17590d51b160e9c1c7866b06660cc48778fd920ea11742b58081108707cc8d0440589463d1c6ce909928ea019c03284051ee63e247be824505123d84a498e7504d2210a7b0c06500ce3df40f780e7019e01641a5941d1ec202040dc921b0d1e46aca50878e880b128c7a38d9d2936019c0128017080a40bc7fb80e7037600ec12181ef24361a3c34886950dee1b9c37181e903d60e6c7e18261042e15641fa4fc3831a019c817949306aa3afc19281911fa20cd4833828f270510162518f471b3a526c03380e9080a3fa40dd803b048e01bc34a86e303d207ac1cd839d208a52ac1a5833329263f0c0c88ea4a95703440678067283a0e3c7e182eb239910167a38d9d213209141448025002e0fd42e5858b10d61fe4202856b0fce4082a3ac42129564a0ca3a54aba94e358aa3ac4210846009400b8d7921d2157e2af8656a133128c2648f471b3a426403490f1084a51d487151b1851e46c284ccd9d1e8e01a426494bd202e039c0339053293652ac871803d298601bc12285d72131530e03280691f4a405c0dd80e700ce414c06880cf0d2a1b8c0f5839b0bae427c3df839d05d6436c28b8396a9573d1c03280691f4a367480b806720a611d41ee84270e9e1c3c2eb94ab213d530612192c2a97b01a48794d9d9e8e1324251806900c6367471b80631c82107c7169475a922150287ac0631c3136762648f471b3a411a71fc34b03153676069853300c6009464e8db71b3a43d47168437087a38fa87ac06300ce37d4012801707ea175c2e5858b1c1a51d487a4db78182005c6db54938182005ca4954bb8dde08aaa5cc063193950fe120943ea9670344031802304c2095c13482631b1d45e68bc88c8a95f1d4c21654a7804a005c305860907ed5246012801709660fca7a3c4c90946018c7a394910a6a058c70d5491894613247a39491294e058c269841f00c6391c70854a789463d1c03194a6926b4e741f38934a9233d1ca5d84a2a88f18aca234f478992128c7a38421084a0f7403494af0a6a5242a57c06902c652627a3c4c9094601a47a3853502c6134c723946b2169528e073806700ca3e7c82581bb1b9952568058423201952460b190c09e8f134c7a3509b8bae426a7a3ce4702c642e2723c025002e0fca6e6d29524351326a4d8f470992528c4ae44c989920b6c25194912936128c7a384c91b9a019c0318e471bd2384420f8e170bae380c994c24110c5391e26481630945373601280171b9a12c42c583f69b9b1084211806900ce218c0b19499206a175ca4a44c99e8e526c2648423297113267a3949b05b6258c06980cf00ca018c7238dc92652528c4ae89470a4213246e6863300d2019c3e58793295e16ec2c454a3880e251a994c0d30182018c716841f29653d1ea5e84a329463d1ca4d82db12c601a4033806502c651aca4c90371f223ff44a385d70c26420c31993290f7d52fe1a98896a97b128ca5194bb80d2018c0b18e12a94701a40318e371e8e034c060806921c61094a514f47a9363d1c25154b980ce529443154698bc20ba2994c7cb232b1c3c4644f5585de43627a3c025002e0fcc2588c8100d2018c6da8e36990301a403390528947526c034806700c6128c7908daf1b6a128c0348c811e923ca60348f4b100636b2640c06300d2128c7a680651b5632026dbd3b725053206a4d84a300c601a46d780671e42175c7948f2c8947128ca4d8c81288a36da794c24510c536de21180671e4636d612188629903128c210949d0846526c060806700ca009400b8c811b6a3bdc7918f431ea614c478b80e70376134ca3483f70cae156401d81ef0486486c34886950dce1b8c10b81e903d609840c6839b013e0d54731819104ce3c1c19a8f289b6b01940318dab8a6a05a2640cf551e8e200e012801703ef134c1f941f583ee07d433e43c38ad60a5c8e491c7082600441e283c323a60bc417687fb8c6619f43e444a380c6368c03180671b4a36d40328d9f18fe36a40348059004a005c0dd8169190214c429a84d709a636c46d6844f083e03bc1fb94690aba195c0f788031b6e15ac14b84a30b1218a43168d8b1b560bbc3fd91949007018c03281690a6a36c46d684d3004a005c1fb80ef083e113c26b8d9f1006101c2c584a2900716a403180671b4a01946cf805910062544a448dab072619ac4ab44a392f624dc4a584c309924ca42514c8180ca018c6cf81bb1902019c6d28db518fe526c06980cf00d2016416d8805128e14844b184d9080e130c2648403092613ec4ae84bb0c5251146d880ef0c661f2c3c994af0c0a1624168866b0f7a36ac0fb829505de4652a57c3dd0a8615742ad895aa937034c06080630a4611eca4d94af090a36c2a5bc749238e449c8e48009028952be29194aea96b088443954b3890a)))) (q (q (ReplayFast.packedGroup 6 0x654415834d06a6095c44b82671f0111e623c81bb00ca01a40df8fa7062e018c0908dab288911e606980c108f2121210cd1b702061f3c10c867a9bc349ec9764dd5852e0a3c83c4dc581a20304a45495b8486389223cc21f08f21b844ad869300d2019c6e08d191b6e414a6e0c0e7243536de29b8db692b70c5c23a812100ca018c6e092e512b605a426984d7103e209441d86130c661f443a983e5084d370610f831701ce00e4370869300de1b7c34e86530c9e19546e092eb04c2513c6e1921b1c49370e06880c125760b3a6e0c06900ce3a848e78d978bae3aea23cc523043e0c5c07380d1019e0304034802103d207ac0c68195073611e4741818b12b60d2c1998ed1073a0b3c75d495b80d20c5c23c84f9032a256c77185351dd1256e0348cb50cad11e60c68fb8843f01a4031831700ca325c6e28103043e38dc6f081bb028a46dc370847912b638d429b8dc101c2365a6e0c5370a46018c03480651b8a06ec64b81e9032a365e6db8d9692b7148c031806900ca37140dd8103028a46dc37080c1002e03bc4ad447980c601a40328dc5062e087c6f081bb020605148db86e1288a38d4077847b03d206340ca8d9700c601a40328dc50376040c0a286c30e16030400b809f04c211e46e08dfe88f303bc031806900ca37140dd8103028a46dc37086bd238a019c6f780cf0042020c14781f30d52480c23c832503d2062c0c78dd49b83030400b809f04c2019c03480631bde09bc7038241051203b415d4db3810607cc33c4da38cb20e5a10fc06300d2087c71b4ccb8d6a1b2a263c025002e13fc1f9421f862e131c66584d300c601a46f0806300d238d407780651b8a06ec08180671bde009400b83f31c4e24d42c5805908ee0f94400893710ba087c110867e9997131c0318069192e0c5c09080d3004a005ca0a853709a60fcc6db8e271b2e10dc21e8e3292b707a40c681950142365a263c0d30182121426348bd8bfe12ea263c06300d2384c71b863f00c601a471a831700ca37146f08ccb0a4a114426380ef0376040c0338def12c6128c402805907ce256c2c5895d117a218c175821f0cfd332e03480631c6e0c5c09082db08f613644b1849309f6184c25d83dd094718cca588428862f034c0608317090a332c251806900c6368c7098e11083e385a6d1c4a31996368a6d7c06900c636b66ef8de5083e37826d1cfa11b59224620f8df2880b366c20f8d948663381420f8e0a862f332c20283170662018c0b18da286630c5c66580631bb90c5e6d98ccb09461014198806900c606fc4488c911c26384422d841f0776385c29b8daf062e36dc6c9431780c6016403f80e1062e1aba6d7c06300d2384c0328dc1098a116c3a684130ad6172c70e48919996101403480631122058c6d74891880a0cc428284a31996370c77488909b8714dc0b18dac9b6301940318dc3083e371a448cccb080a3bcc1988db31122195a6d6c0631b5a36c2779c06302c631fa774c6510ba214f26d0c06500c6320c6e1841f1b8e367e29b928291230194031889102c6367a448c4c50a0a195429e845b037e030400b93b70caa14f444885d700c6058c6d3489181da0a2477480cf00c60084448835306963cb40c58d851b4201fc9d94ee980c652cc1a68f2d04d236126d9cccb080a019c0318de902c63692665c40500d2019c6d98ccb206e058c7904ccb9dd200f46d98405066201a47798f2b1e7e148c7a481bf19963cd477a8f2d8042005c269813a9deb039c0c6944d1ded332e07385370a4601a4032816319963bd432b8f611e7a175c79682451dee06347a74f3d99964aec1d38f2d1e463cf27a7c0690182005c04f8e5f00ca3bd47a780e70bae0d5479682451dee48ec0c88f3d06663c127b0c06900ca3bd47a78ccb01ce0344067912d0696175c79682450f7e48ec175838f1e793d260348f1502c63ff279fc0d328863cae77484251b66101403490bd02c63d22791c2ef0f7d3bde94a806e9de73ba42128db31de63e8403485d11e913bce7748425094601a42e894989dd336cc251840500d242c40b18f3e9b670cc420284a30842108c6d981631dd136ce0328ef3098a36ca774c4230842128c198806900ce0194a4c8f8f206a3d842eb90809b67116c033806500b252747a18ef31e3e51140e485370bae36dc7958e5d00fe3df2251c405004a005c1f984b11b660cc406980c100ca018c26984851dd2367c6d184a31b613ba6033806508463bdc7748f229e8f019403181bf039236ea794c0d101824aec96882ce9b670cc40348f471b663d2479485251e293ca603480631b5e3d3c22880651dea019c7908f151e52201412187e69e9f019c0348f2105120a5c79685cd1e9d36ce6d98fa182c610127a3c4051e8b200ca224db3804a005c1f98405096251da429c025002e132625783f2880b214c0128021002e101428084ff07e604ec2644c818c2618ca202d4450809132603480631b663d2c2108f44880b0cc428280690a7e13242028c8121e2405c2928db48993141429f806700ca3d1c2644ee9898a428a429c3310a0a214c7748fa1080a14e42644fa19f4201a4640850500ca43c484f8fa508a209141448539202e149440287e69f43019c032842320b23eac7b090a09efb03a412282890f1e1aa4347800300dd3d86262824510c13ba6a2283311b93141429d48538662) (ReplayFast.packedGroup 6 0xd4468392b71fe91bee21186fb0562091446046fb89a603a401c806f0d1e46ac35d810300ce391c21184212096403414487c303de101c11546f9832a063c74346e9862e0484a0a46b9a90a034c0608017090a4edc263865688630304012801707ea46f4218855904c21ae437482168db7072426281448d6b1a4435984318182009400b80a107e6063421842f184d20252176c1c90285087e1f490e282eb087c18b806900ce05d47fe8fe505da3fcc178854d04ee090c0608017014201a468180d31e521404242886308f640522a6c0c1002e46f223cc5d31e510bc603480651ede040c0338fe50072016401280171d2601fc06f82f1243607bc34886790d660f7c096900b093a0fca178c0691d26037c0328f6f00ce3f940c68e8305e2401c0e38295048648ea178c021019e062c19280d1018201a41d593ab1fda484403380691fca07cc14780df24061b6c37d42ed862e01a403281751ede040c0338fe5043e033c01091cf05121a3c37b86bb25b2401c176818d05e23a4c74193ab03163fb4192938685e30c5c10f817500d20bb40c680671fca473c34b870b0512091407480c1002e493404f42ed80d201947b7810300ce3f948e786910d6600e4096849d1c8e0f948054175862e087c01c806900ce019423c82ed02ea0bc405b81bb037a3e447bc8fa31f0a109423d91cf048a3e6c7d2868f0d2218fc8d586b31c8e1274096800f020e08a478884d312c50bc610f831700d2019c032854d20a23e8c84e91cf048a0a2487887f905e1153610f831701ce00e423d81e90dc21a4c4ad806e8863127409641759de610c423d821f084a05d41768897062e039c01c806900b2009400b87f7020606ec2a683ab03d21b8435a91b7025a1f3c24e82eb07e60c8c87184d72901153644b8175043e10c421286f9062e1fdc08182ed01ce00e42a6849d025a1adc34a921a8a9b0c5c10f82ed0862109423c889702ea1be43fb81030a9a0e6c0dd80e700d203440608059004a005c16785a50b9a0fcc6ce90d321ca195c14a82ef08a6140433f847b10091be60348067004a005c68c86f920911fde0348065004a005c6718f9b0df3515c95b454d807206ec121920c886305d4176889708f2087c18b806900ce019485e90511f46040c218839b07563d548fd443181a2030416785a500d235a4a28417585da225c23c821f062e039c090806900ce019403187f702ce05a4218854d20a23e8c7ed86f902ea0c9440f839b075647e486c481f80ca01a47d1806720a203440678059103e1a3c17886bb052a38d43e7481f80d2019c6e090508df3039c36586db8d26486a2a6c7f7043e0c5c073803900b21094795852309a6135c6da881f104a20ec0df84510912184c0f486330dc21b743e48693236e1e3c3bf806f099e1f3c10e854c88631fdc10f831701ce016421884250a9a1b6c79585231b6a06fc22892708a9b01a40338d190a9a412236dc02100d20a5436d93ab0b9a375236dc0691aa6434c2a6c853256d10c601087f700d2019c8288431052a0a3c86c93ab20ed10c603280691f46019c82880e724360bc60dd810301ce00e402c868f0d221a5435d878f0d661b8c3e1812d03d212742918507290d0bb623c821f062e039c06780c100d2019c0328021002e06340ca818f05da41447d18ee11fb606ec04f818b04c20c94178826f20ee486c0f7828f24650bc601080cf03160c9403280691f46019c828909d1c4e473c122923b0d1e436437b93ab270a41da176c317032a063403480c100ca005c17680a11cdd0bb60c68317032a01a40608067002e0bb40508ea085db06ec18b8103031a008410f84251bfe065444b80e7007201a402c8fb9196e3b6465a8ee310a64adc75d8e27239e09143df923b0d1e1a4417882ed1da21aec9d587c31d5a020c37c8db30f1e123c218854d0db5389e034802105120a54147908f2756418a6ffc18d00d2030400b8ef4912f11e410f831700d2030400b8655112e15047138dff031a063c71f84251c663bd60508e829c7f01a47708dab1fb537fe23c8655112e14f428285410a46087c18b80e7007201a40328db51c7e3e8c6ff81bb1ded38fe10f8317112e11e432a85410a7a14146da8e270a46039c01c806900ca10947198dff00de1a5437181e9037606e47ae4dff86a20d4c06880c11bfd38ce0348025002e36ac0fb8ed89c4f11e432a88970a7a14142a0821f062e04840128017011e06546da81ab09d638cc21281f700d210ec8704db589a6135c40f88251076122430984cb0f064c9a44bc479043e0c5c01c8db51dea023c0ca88971c4e11ec71f4ef588f23bcc6da8317024201a477a81ab1d063b84795c47b10553bd66da86550c9e194c10f83171c7e11ec431895b2576371271fc0e700720344067806900ce01948288fa31fb606ec0c78243241a20248e6839b069a0bac177838f21b136d610f80691b5638fc770847b00ce01a46da8ea09de70c5c774c12128ed38fe18b81951b56225c10f8039019e01a40108e2708f638cc0c5834b066a203c13390769c67019c034905101a20304011834d06a60d4412b90771c660b3c84e4e35a5164362719c19501ce00e49044e278376039c06880c1253a20ac77b826106a237fe167895a912f0c5c03480651f4639bc23d88969b57033c0608021002e068c71f809e912f034403480650046)) (q (ReplayFast.packedGroup 6 0x1940338dbd00b2175c6df82890d4e1a7417846fb8ca652146d046e582ea07dc401855f80ca36c421084231f3d10c6257855e844745d432e421983de50fa0fbc6e90432009400b81f704450f0e8bb863884470c5c0ba8ef30dd20f0c10c94650446009400b847b128e101c4ae858b07e9088e012801707ea040c033806300b2009400b843100fe00fc7a28e3d1be6379422a83c10376065407083f3093a134c26a812d0df61ac435d867504461f3a23cd3930a5d10c67a280631bca366c2188e0b10a6529c23c443180c638f422a808500ce37cc08182890ffa13144018853294e030400b82db09b212a427a91bd1b564d7210cd46504310cc629b8656843305d437483c3066210c410c83170206019c03180590dca378c6f88e291c1206ec1dd804701da0a2440346e582ea1ba41e1833104320c5c22a86e50862040c06980c100ce018c242853509a61fdc6f68e051c5e0a242628ddf0ffb06ec07686a88fef194c32a893509de17fc2b046e58dd20f0c19880d30182121429b84d32506018c304893519291ae6305860709b110c621880d30182018c24284d31b6e20041f28c9488631014040808500fe018c63e8d891b3213949414405810201fc04180d1019e018c0108023075a36246c7833504ae0d4c0c543ad8182005c9db4331878605d403186e5066201fc04084051b56375c20f8dd2866305d41e1843100c6086419882891b5e03b40dd8317020601641d686b900c6016471583bb008e1ff2372c175078610c4031821906620a247798daf01da06ec18b810300b21ae471583bb008e1b943fb8807875a1ff60f786788fef018c011808301021ff47008dd706360ecc93491da8dcb10c414480ed01a2018c011839d1c421b94041942704be3802372c0631c56011c1dd81bb0862040c02c83ad0d6636cc70087f707ca04b21d6c6bd075a1a9a35cc175078610c4031821906620a246d780ed03760c5c08180c1002e107c23d86b907360e7470f880703d206340ca80a108091ae614480ed0376018c02c802303d61b8437286b9236e1c2c041808125b20af46fe8dd31c3e09848a148078376040c03180590dc21ae48db808301021f3c6fe8dd3100b0bac9bb47f780c600840c6818f2756375a37dc1030f1e1ac495746b98dc21b748db878f075b100c0a2421987861ba47798175062e175c6d7863f0432174c031864f0caa0eb46e28dc30fee101210cc17500c60f0c18b8ef30bae173435c845d086215ac6d781bb0206005c10c8e2b01de1bec041807f1bfa4eb46ca46fb852e0344067806300b219fc35782eb05de1ccc70f84c98b720eac6d1421982ea018c1e183171de61ba42eb85cd0d721174218856b0c7e36bc081841f0776326c95b84c90b161bec10c84c50db61ec68948412843305d420f83c30dd2018c72185310432527c43146fb80c6005c041807f1c024eb46cd4219862e05d402c821907ce25ba35cce45083e38c2264c17507860c5c77986e90bae10c431f8daf0376018c081805908ba15ac14b880710d625ec10c8e2b01de11ec354895d098a14c47174219852e15ac22e81030776011c10c87b10b7207bc00a91270db64b643ec443180ce018c4488dec878710c41e1817508421ba403384c91e8a3f8a264c3c30bae0f0c3748f45086205d421083170dd23bcc0818ff10c7e473c12282890d1e1aec3ab88730db64b643ec9011200a21e4335901308ba48da218c3c302ea108418b86e901a6030402c8431100a12140738103004a005c291853509a613241f981bb02061ae48db86e103d206542eb8eb88993148c0dd80e70182005c35a84c90d731b6c84d46b5a94e1ae2218c1bb01ce0f0c0ba8421062e1ba40818067288a14d426984310d6a1b6c69086b9209d1ad629180e70182005c264d1b70dc2470c0f444318dd214d429181bb062e040c0ba80671c8e3a7c8278195234a1b6a1e1c1750846108418b80390dd23bcc40f86fb078610c407384c910921ad4037847911811ad6211842100ce1ad4825484981ce1084211881f00b2201490d86b508f2425a35ac03902061ad2402c1bb01ce040c8e7824505121a3c34986bb23561f0c203840325e9132608184c901ce108c06980cf00ce3a8c121921b0d1e1aec8d586db0f864b6477684071daa1484a19866b1ddd132631f80e70842108c40f803902060654264880500de1a4435992ae900b201446044c981ce00e408180590991201695b85d3075a370c3fbc2611bc1132603f84c8886310842118039020601a40338059292a3f9c2188e9500fe037c264c1ef0992486c1ff93888863019c7f38039048607bc21844c983de090c03f80df24361a3c35d91ab276a051420080b704550f0e18b81751de61ba437d842100d2009400b83c3099252521e1c6e910a61ba4779863f0786140c26c43c38dd23bcc0ba8421084618fc6b08067209606ec07383170182016400b80a11db601fc0ca882b107618e43e9878d0a4e116c2628f7d0786425c2e690ea8df713e426985230842108c40f86fb0fee2014723900d256e371476d81952945202642e81291011201601c80c100ce009400b8ff5212e40b407381bb07ee1564121921b03de3bdc348818d032a1b9c75e91d7042d1fde40f806706361fdc40282432059207ea538d5e900b0eb495b47f7873600e4424885d10c205040948809241a) (q (ReplayFast.packedGroup 6 0x23ca831c0a312453f6e32287bb1d721ddc2a18fdaa09f0a940e88394a05b17748f7501389121eca808c35722b1403630d83630cbd402e1ee9406a00f19142a586110ff540161ae91e3229a4a3a7fac77b0f313fce31485889fe30b4c93688c89fdb0d5c1b1943b16d1391e31987cb0e1e1dd47234fe3a7c61282795c3571e5618ca7edc4a507ba15827ecd3091d3d3f4699594369f870d5c1c28b690e231c444644fb99d723ee43dd4fbd86e250ea7dcc5e922d13e8e30786870f4d3e863d787bb0f96451ca3486349f3f04a450c4f9b83c606727ccc77b09493e2e9a784a49f0f18fc6ee438387060c4a7c1d3a51b513e0655b820f18dd3dee2a58eb89ddb2f545e689e109123bb27bac49f0996107c2934f718c464b127b7cf5d25893db6464937107493d9e30283370ce13d9633885fd286d3bce77983a49ec72f0c71f8bbe9e5b12247964f61a74e38627afc6711ebb17c432b4f5588da1762460c8c102dd3d3e16382829e9309f41d14f47a27a14ba7a2c4070ad93cfe2a585ab0b413cf61ae8ba49e7704a49b24f3987d244e279ac0d100653cb60948ef69e5747cc8ad4f2989e217d44724ef78c264cda77acc2913ee2f0c61e8c2122b6184c779c6870e713bbe0948ed49ddb04a4250877d0e7a1c5c8ad88c916593b8e3be87171191214e50f885318a93b867988f3b0cb63ce276dc4a7093e04a42448a009db3451c1744ed58f763af68a388c89d7701748dc4eb98c8a4ce2751c31b061d206605188189d43028c4884e9f83c6065a74bd11702cd3a4e0fc82a304bd3a1e06a818a9ce7188c3384e6f821e04ea736c5d9054e162c2e24e6ba3fa197a71fc6451c7d391e2508e458bda0ba2721c647262138fe2a393389c7b04a49b04e358c8638ce30791ee9c6347b431c419983c60662717c645267d38ae1918d4c9c53078c23c4e2781c24a72710c1d702a10bc607682f09c3f03aca204e0980fe50a2700c3e727f937fe07882be9bfb07249774df1852a481a341c0eb0d05212604388489bcb07140bd4de381ee4e2a6f0c03f25d50936148824c8fcb03bc3f247e381da1f8a3f0c4550fc11f7e14987de8fbb01843ee47d7806e1f5a6d7c4fd1b5d32de27d8cb692bb07ec4ae4ddf81d24eba6ebc3630f6937560ec92269ba703dc9db4dcb81ee4b1a3e7c05d0f9d01ee07c807a9b8f0d2489944018af21002475c64711d53716151910684e709cc6e04dc38b4a37046e180c71b4602926e1c5a51b8210dc6d1801f014d37066cd8db7237936ee21b8493079612ea6dcc43700620f5c996825c9b6f007400f8db584b2036421b4db38ca219b433985fb067613c26d8c56b0ced36be0c284f29b1316946c44da38ca619446d0c1851b3f13c430183449b13168c6c4820f0416226a6cdc0c5018e09646ccc031086d365623982a701b5362643482131089361e2498d53826a12ea0ccc6490db2066268cc5fd067d32de0c2881e931f1f043b1844492df0b74188496986fa50aa4b1c29d0479001e0038001001a4b824aec2fb0475256e3018314928f467c03848c1a53e05c244bc0f70149224613192648cef491c33b487383e6508237cc6f91d2e3ef2435c4ff096d218e30e86130c3231da42ecbf1025227a2429c12926791b9601b86e49093018c079911c905703cc918481f892613c2403c605079a155401942238c1e088a401c399072e0d241a248018afa50b2374c1f922811b9606f92208d6b090c4b4469d872a4b341c7455f8abe082c10789ae8abf263c109899c8a9b14049aa443183aa0e5a202c351076110062fc85f30bfe46241d6c29d0471027e029809e874f020408581c1234d0c5e3088545281e18d20fbc2d3221505d62b5943081471ba4032806303ee05d41d383ad014636ec06980c1004a005c2108405090a157c21883f281470eb41d381f702ea0c5c2008421080a039c211803900ca034c0608067004a005c242855f1ef60fcc1fa84af0ab24adc7c3824303de486c348869d0dce0bc410b80a31ce5100603181f700ca320c1d683a702ea51142af8dc710a611ec95b8dbf00c6019403393291b790eb677983a700ca018c0fb8175062e034c06083ad1b7610042428dc68803018c0fb80651de60c5c23d84011b7e1ad46c38dab0a9a36e41a9818f10551ad623d8317032a09a4a5f8f2a88031954327865300ca018c7948dc31b0e0d4c0ca882a875b1954327865300ca019c01c8423288a3dec1218f7101ce486c34786910d3a0eb47c38f291b8639cc13092ea875b46ac03280671ef607bc144822b08020bc47398dab1ebe020408293b485e3065417843a783ee3bcc0ba83170dca0eb421086b50ca60e9a35acd9f080b0194a538ce0874f14d406880cf00ce019420280b701561ad40dc81bd037e3d8c7cc8f7f0bae0ccc1d3838f1f160bac12292c28d6b02ac05b806501a2033c0338f651eea175c0e281cb1ece3d5c7b5824506660e9c1c782eb2585101621080390a6a01940338059080a3db47b28f750d6a175c22d8e6b1ece01fc06f87f7848a0a248c746fb8d1e01ba202c421080a03040328017276e200c736440581ce193c01c85370a4606540f4929d0dc20984349806f1b86091c210806510063e0a1d6c6e500ca018c0fb817519061bec19883ad080a361c032806303ee1b940ba85351b963d1c22d8dbb062e00fc070819500c6) (ReplayFast.packedGroup 6 0x39b48b289c69cdb287c30786330f92440c1a582dd067e0d5c3308a00984f0d2c8168c2717d22fac0949232984f078c7368c790c8604a47b38b6905ba0e8c3244595869609f4794902d184e3e044f289e30c1e18cc3e491031fb626ec19182d30b2a276a899c0c501b20b0c21b827f2253007c0504595a206183c32284890a1219f4a46859520d940b6164827a9fb70d2c16e833f06ae19844ed4f818c8a3e0451189a30c921f6c39e868b22063f6c8b289c89fdb09041cf4fdb86960b7419f83570cc2280a7c0c64523de183c3098a04984f191413e8c27225204a43e2877b26ca2f3a7b3c3630e2139b61a58e6c87471b6439e81e3069644bc19f817306ae4c041d1808f056209fa7b2c27d1e5210bc7b38f6518ba31947c08a0a9fa317b42524f65869619147768f6518bd3ef6322834b0c9204a438b82e905a20a04897808f02e638f27b3c27d1e520d2c7b38fbd18da31e47c08a1e9f7b45047368bdd17d63e0609491749ecf09f4794834b085e19147768f671eca28527b3c6450696309c7b28bde984f19141a581e30c9204a439e86d91d3e06740b9808f068609fc1ab8c269ecb1f141f587650ccd3bb63228e309cdb3e04700c2b104f5309e15883a290a71dec2534667888e13860478280888716ac851427d84923ca41a5842f1c0218248fc8853281644cc7af88e509c213947b2835708863bd43338c2704fa3dec4fa4c279ef62f0213ec27d22b5199e7bd8c2684fb191413e44439eca39b42218a1f18c604a47e144439cda3d941ab940b069610bc3338a1913c2184431987cb0faa1d7c39e839f0562110a333d0f51eca0d5c736866705623bb40948f81073e2d548ca87369cdb502c124842f1cda3f6c9104f1f874216a4779c3570ce539b61248f1e8ccf43d4304825306963d5421b8025005e0f647b385fd286e136419183890cce4e7c0a885d901f605ba429ce010c1247e412a82531e520d2c2c8885311ca162c2728fd1187e30f44fb8c29186e183c7368bc305923ef45a282d30c6a491c5454e6d987e183c0f18e6d05623bca736ce6d187d3f462c58591049210bc78f8f7b18713c7e322842f205a3ae2429ce010c1247e412a82531e5247ec7e88a1f025223942c584e518e6214c5f482c91f7a3d545b490fd086e00bc00f83cb156a305409d822107ca3c7a429cc6318f23fb44294fd19c0247ec30491f904aa094c794834b11ca162c2728fd114422864307923705923ef44e382d323c62684923c3b30f9208841ab871905e548de510860f13c218cc3e587d50ebe1cf491b82b1073e0d5c1b1943b138d48de21784429fa33f4416492309fa304a491882b11fa22fac919c60f1c8d3f460948f8118ca183c31a87cb0faa1c3c39e8fd106ae0e7a7c0c12927ce3e02918cf55086e3d1e1ec83cb0ac1110e50589ed07ca11ec7cf84429cdb3d5473684751e8e478a8fdce011e52162c21782491fb647ec91052279eaa10da8fdc249085e3f6c2c591faa4433dec50d51fb8c8a3dec7198a1c9fb704a475c85e91fb547e627c88e49f03078c7794f5588c23d527b1c49b031213c2700c249069610bc8fc8f811ec649dc27c858f1c7e30a461b8e0117e93d8e7c091f906963d8c7af91fb241330fc903ce35187947ee124842f1c7d3e068fc834b1ec63d7c1648249085e38fc7c04e0188f638027c0c3eb1f02473a8fccf6305923ca48fc8c31142604a48fd8b5d11921c54901c77b26ca312a8fcc34b1ec609248fc51fb869647ca8fcc645059210bc3e28e2f0eca16a498684751f3e11128f9c37106360eba7afc3771ebe19c427291ed8bfa371a8ebc461086d473e3e28765088e3e7e04782829ec70924794834b085e3d8c87a91331f3d44f61f583169f3f44f471f8f9f2387083c5454f9f9c7e0fac7cf8a1f16d204a446491b98e2a1c5c3bd86490bca12927cfd40b1f3d469618b8be29f3f38fc72283171f3d44f6a0591a5227a30c28d2d1a51ef630ba8d2c6451ef628447778b5aa267181c3118e7324ee19b419b84e1283543d61c290e58c5619c27dcc6451f713d8e1248f29069610bc8728f63226638fc4fb8c3f1842186432191ef187a49dc27c90f5185144ce61a8c31183a3dec3218619185e163c8f78c328a7313e429c50e584aa094c794834b085e44cc93b84f909ca09248728e3f234a280451084890c86441a8d2ce3f02520fac253877b0f8a3e063218f80a1cb46945ee8c4b18de3174509848903c6142487293baa34b19148d28bc913ba04a49fa51a58492469450390e113fa285c28487ed0c3245646eb83572876270a8d2c64502523ee28b5c50922d544ce1248f29085e44cc8cfce3f229a04a47228c7922eb190c1f59169a69e129a722d3e70c661f2c3878e4521c9453650f914194022884309864323dd44ce794913d0c8a44cc0948a1527ba27f2899c64522664fd4626513d98da312c7968a12a267191499251298c8a4476094932488f311ec23c510b87d644e2883c3eb279543d60f190ef8a124fda876c3d7086d43ae86e90db083e4352872c7750942127c09490e107d6284a870c6450f5d3ca627e81851e510f3e1e787f49a33346433850d98646059a852c2ad0bb1428e3228547282d426e8a89364a133182c4724fc3943e2fa40f18fc2a11f04c492c5079811a12d425b83cb24b941de051892aa0eb028c49348f38146))))) (q (q (q (ReplayFast.packedGroup 6 0x4a47af8093088e0f944648b329ebf232455f459986923d7a272c54b0f82188c3d4866d0b5216620d9c1b3166a09f42728fc313f6190c4fb89ab085e1f043d48fbd13ea084c2c589f29f8713947e18c3f22661644903513384fa13947e18aeb012630fc2178c310c861f143b2844707ce2fd27e1c4e5085e19147e1858b0b2244cc3d787c10f961ea47de91e3187144ce2c88645188230ec308859123de31027e1c4e504fa44cc7e1842f0c8a1f043d48fbd22ca084c61991738b1e30ba8b2caed0b1e2ba2899d02d1f872bbc1098c3489cb06cc59a827d09ca3f0c51089b30c86084c50985911c66287a7e1c1b3166a139421786451f86162c2c8913314462b0450d51338c8a1ebc3e58e3522fe28727e1c27d0366139459a855e9b430fac3e28e3f0eca099c2234b3589fa0d346d044e584fa10bc2728b350b2217ac5868c790126190c2c887c50eca111c1f28c14966b09f42728129085e1d9c049821318de190c3e28765088e0f946054ac787ae508a3b3cb01161e0fac32187c50ef612942448af289cb06cc13e84e51e8e1d9c21b4ac18f821ea47de47678b1604a4322842f0ece19243e287c10e2e1d943d488c90126111c1f28e6d26de2cec7de8b348ecf04a4322842f0ece19243e087170f5223247de8e6d26de162c560476782521914324871711922b1c9b78e6c89cb06cc13e84e48ec304a422387610ece1ddc36c84a512f2121c0b984f089cb04a432286490e2e3f0c899865509ca4cac1a25133a26619140498e3d02e6367c278834907ae45367368436a26719143e087a9085e39145828b031f7a461a7e1c6450f8a1d9432487170db204a421788c91f86195427c84e506860d141ab82dd2266084c5b08b530fb2024c222852503393f0e7e181290c8a1f143bd80931c7a05cc278848709413f0e8168fc2a267391455f502d8c1e3f6e32291ee9f8739145824e6d81b2031c7364fbd8a9616ac2cc4fb98126111a722c3eb1b6b151c32293d4967f37047224667869a061427885f50cad06ce13e8b3f0cce06cc6da8fb9187e27dc32184fd069a49dc61093dd18793ee6124842f1c7e37044f984fd1c8b0d340c281b09b6b06cc13e8b3f0cce38bc124842f1b6938be5758213186136d63228e3f15ce024c3e28765088e082c9e141b384fa2cfc3338249085e06cc6da8e451c5e3ae47228f991c7e3dec2c78a109f3328547b2c213136938be0d98e451b6a09f459f86670dd2447c7178eb99366084c5094e4589fa0614a0685f509e138be124842f1c5e13f43228e3f1c66285a717d40d0bea17c42f984f1030a38fc7bd8e2f23d228426dac1b304fa2cfc3338db71b82063409d8e45025210bc6da83eb1d723b6e1098b0e9d734d442534db5960231bc32180930c921f147338ca50db21d94a06819d088a13e42928c5c836709f459f86671b821ba4124911f085e3b6c6da8fb91d72287c63c8c6d09fa0d340c281b30c860fac27881210f8a121c7cc4eb99c7e3ae47178a150a86152c2d484fd030a3d946344fb99b6a09f476d8b3f0cce3704124842f1f723bb48cf8a129f7313f41a68f81830a06cc0908c269ecb16242fd84f09e53084c56b4db584fa36d476d8b3f0cce391477a4edb9b363b6c21b803107ae096414d82a70bb2121427c9277066a13c277acb0d042631b276dc0d91cdb0b3c7aa4e45825209242178fb89b6b09f459f8667031a04a47224b3f805a00bc6da494d81264a32333cdb71e8e10dc89282010b2b0fcc2b044e1814622ca13ec34b011a3ca413e84e124ee13941a1834505ba16543338f71086e00943a3827a8ccf44cc81683968b2b030c06b8437003e028414044e189c20d2c794827d22661654a058d191ebe0d5c1c486671dea191459f89f9178a30ac4a68648967f2cfc3228bc11c0318448f74b3f8c8a0d2c73649db83c647622cac4e124123ca427086450b2a27ec71989f88b2b1914270834b04fa40b42ca8bc50c92253461591f90c1230cc1078a8c8b2b19142ca87af0f96478c5e345958c8a0d2c217859509f247e42fb833f06ae1f148868765056209fc0479312929b1cf41a581e31c020e922cac6450696165416e86490e7a09ec158839f074a078c6168363167d165632286490f5e0e8c3e591e3185913861a58f2904fa44cc2708d1921ea3d7c1ab83890cce16544ed8129143e27844e39101129a1f524edcc271f86318a2cac34b1e5213847af90f5281619142ca8edb13c6277c4dd854b0c220b4c31987cb0f7a12244ed4edb869609f42708d1906ae1914736c649129b1cf44a64e478a8e283e1f5855a929b38041cf4667811a13e47b78437004a25322cac27d1f79138613e8f290b2a138450786672299283e794834b04fa40b45f58bd50c8647e43048bdd07d61f143bd8eda8ccf0d2c217866723f217dc304833f06ae04a46138c6d18f20fac3218649239e1cf48b946678bd6318a270c5951e5209f421784e10c8a0d2c50791f90c121f143b28e31142a0fac3334a0f8c8a28347198a0e8bd704a461344e18c8a0d2c13e85eb09f2367c0b984e11c79309e9f38e468bd719142ca834b04fa40b42178f650252309c63386490f821c5c3d482e90bd616642c585ab18c1309e094923302521914324871705d217b477b8c468b2b0d2c794827d205a16546138a1f144227844d0860f0c661f243ea87190e7a) (ReplayFast.packedGroup 6 0x3ca662e8ed984262be262bc5a31edd049e0cc8091196e3ca40938c79143e2fa463186431c5211ec60a412789f6124c2788cb7228247e462b817309f6124c2178ed9024212ec71a83dd18de08240934ed99d3e3f6476c86d4a3f338d463251a59eda3a7c0cd809315a93db636a86d9228e19242f382e898af38d45f5498598ca282c57c84478c86111a2a4d1a517b90f1e0f182b51ed9049e5f58c7918de28844c38985182e078c31c87cb0fa21f4c3ea86d30f1a1cf474f93010a5214bc8ad83a50246049c07281cb08a20a2c353867918ae152424783ff078d066604881990b2247d626a9098a39f0c7c4b7519f86c619828cbc213041e28c28c3c62d22ef1554302517381ea1762851c2132145354e2818d52a2cb1ba419f47678bfe17ec3b3502d9f3217f42c487fb0dd20aa41a14f99868a0d041528258931f083c51a4767846a16220ccc767012213ec0cc860b281a168c2d28cb71f321d9c04884fb0332182ca0685a5131e40b4851c20f147140b604881990ece084c4c7c4fb0c1650342d185a50c8a2c0c049842f213230342698c5f08f6263a3b3c1990122428c816849309f613c40c3860b281a12342d185a5196e1d9a851c199012240b424984fb09e2061c305940d091a168c2d281730c8a10bc851913d842647ea851c4471609426627d8493096a4d2c7d1c3cb1f0301541fa4f1f9f463ef2246c3770919066604884fb1e3e06627b7c8e51ecb168c7b74afd95fa082c5524ed98bc23b62794c5a31ede168c7b14f1f8b463dbc2d19098833306640488cb71f023bb47b281991f023bb47948091092613ec278907903323e04776842f1e3e3d7e1098afa9e3f19147af81e30f5e428c39b8f1e8333024465b8f81092613ec2788eed0c8a2c0c5ef8a1502e641e462f8093033144ce1058a9c888f1f1404986d70eca111a880c7cd0c7141e688084370062009400f84d320f14406230931a888f111c0cd83dd024212ea7e1c5a51ec53e062d280911ec713ec84c4f5f8c8a1ebc39b87c50f1a078c71485291ebe142462690a30cb60e827afc47b183138be090934a9b87078c9654db78b463d1a6d9c3632219368e15a910c9b4316ac7de91972751366e30382dd0c4e181268cc6151fb52cd62d2930c958345dc31a49b185ba0d1a44ecfbd232e1c02135c3e904d5214e109820f14511fee11b85888f470fa424f4767942e084c4db47018b56185c32e444385a61fea135d1330ef2127a0d9c1e31ecd024621781b30c9619442d285a3012209ac87a83d71c5e3f0c8cf8c3284d702440d985a30b4a38bc13581b30122168c21787010426168c2d2842f15de2bb42c784428e03191461a8c330fb61e8c7de9172862f082c543426b812206cc2d1826b042616943228e3315dd09ae8168c34812306cc2d185a50ca2192c217809128160f5c3b0826b062e284c50f913d14310c5e2f58c6d22ca2c32135c1b30b4a02443b086510c960f5c13583170b4610bc38091f914291c066e1842f23f21c023b0c6511b4636e42368db28e0343d4a0585a30ca619447c09186862f502c2d2842f062e26d45848da304923dea18bcdc30e02502c2d2842f07d638fc18b8249166a26c2380c5a30b4a194c3288f81135d1236a3285a50ca602343398d1908da16fc6cd80da87af188c7398f710cda10dca0c83d709e20ce4302426b831a19140d980910b46370c6c485a50ca6194421787bb228e09ac09490f51ebe428c2d4866d0c464402048c1b30b4616948e780911d72168c2d2848d042604a43b3448d98de190c09492030f89024621786450122368424645afa7ca129a246c1b30b4616948e7848d142e191421787c10f523ef45088eed0b1e2852246c091036616948e78dc31b12194c328826b812604a43228f63085e1f043e28e3d0e021d8c36b8173088a06742788d9f037203bc1eb82490dd236dc21b8f7b04d604ec22582191ca502460d985a5239e024424689b7064a10bc2d7468190a61e622d7c3eb0c8a428c3e08e3f0b5e1d8c2238441042a4e0c07291f4891b0244245c12907d619148b44091836616948e780910c8a168c5828e330b1e2c0a048c5a31b1216942178ac10abe0fac2d28651064a10bc09487610122481c1f58645214638fc3e285af0b561dec44e84a504124e0c245848d0d01481e2d291fb841e28ea560c6450b4616945828ac115fd47e63228da0a3d3142432e51cf8ca22cfc6d151018252473c46487150e2e1dec3ea936522022bd28e7c129184e2b12814c221080e40a27a2c54b0b563d127f1c20f1459110e573844315d139b63c687830ef618647364f758a121faa736c4890a123dd22ccc4891fc62322272c607281909f6311866c836709f40d985991ede39b471790f5085e3f0c272919fa14616a43368623232b084c57644e58c8a502c2178c2f09ca30ca7e1c64528163f0c3dd90a30f9a16a4336860d0c693f0e3228c2f1f862d027b7cf47229939b613e81b31ede39b475c842f21ea3dbca059195281639143228a1109ca28528cace45230f191450889c31f87187c8f74f6f89fa0d3459a8f6f1b7139b60d9859921ea09f47e181291cda0fac8dc88c904262b0a736c18d16022d7404988c91cda1c5c21b8649005e007c053813b194d45961f580930ec13f0e13e81b321ea10bc7e151338f2e501a7e1c6450c921f1438b87651c8a)) (q (ReplayFast.packedGroup 6 0xd146dc92fb069a066428081851f3200740d783450dd200c459f85152652150421b815702c613d42fd83149b73066428080d70a3236e46d7417d869a0e240be83409b3f0e1c2df866e98af140498f866c957b0e1c903833e8ec3066428085171b5e1d8433342e38a0612da0ccc2e322822af462e86450332465462f4abd98ae45040cc82e3157a31b46dd8f5e98af2af417191411862312c244819918da0d340c284fd18ae3bda55ecabd25d63d7c1a6818506820d5c55e8f75090e13f48a082e30c8a1f146cf877b26292af655e8503092640b26ddc50305ba0b443018185266a13d42358dbb024247ac3098615169940b60c293312669402e16283b69db7114c14980bc85c70b8c97a8603030a3dd499a851d09fa402a6ddc5031b750b8e7af8edb05c60d340c2834106ae13f40c2860f0fd614148d24edb9ebe3b6a44ac8950f9132de1c2862b22c90b8e0c28cb705c53d7e0c28cb7869a0d043058493196e3dd433493269db72af476d8abd1ebe0d340c28345049213f432287bb1c7e1ddc21784f5090e4c527afc21315dd0b8e55e819922824c247af8c7126a2180c30082e305ba1ebc3f68b5f0c3631b41a6818509fa4cd427a85050e02197463485a9223e40b29a8cf5f0332450455e930918e2317c3d787ed069a06141a083570cc231327afc1991ebe066455e9309069a061497a834104260d5c58887af0fda198457a52f5957a4bae3018f74a32b4f7462150138b7a2b9255ed01322822af41a6818509fa2c3c8ca8c4b16ba184c16992f4a32b19149cc93dd1695404e55e8199228230cc8a0819918da19143e2877b069a061427e8c4d18ae4d92221c61508853ca61a68185161d2af697581991e52066455e834d030a2c3c32285470f76084c57a901315892af60cc9195069a0614587821315d6346455e4ed9a7c61292572c2c507650666572819922823b64612934f8a064d3a76cc19922822b9462e86450f761ddc62192ef18052b960cc8ae51db1459616e916512dd2b9627e934f03323914572534f89263dba9a0c3eb25291ece16986210f65404e169862120254cfe28287eaa67305cc0d7532d8eaa1e621e7c3cf0cc13dbe09a84d5096d06660cc84fd030a0d347ba86031f320d1400e8b3f1ede148406391bd03614c9e9de8f98a34b02442794b3f89fa061459f84f29eeb13f40c2834d266a13d47b792649b3f30d460e86191ee93586153914e930b1f042a393c88f2b4dc4174444188f646ca0ccd141130a4cb40cc844116ba302c618847b05a6140c0c28493196e13d4282851d1b76149c0909458888306648a08d9e83334cb4303834d03324ce43ca847b07ce061427e8657264e14146b0849309ea10bc8d284409ac34504303834d09fa0fc49418d608f2b1f143b2847b07ce110421782130f2a2baa99cc34d17ea140c32b9327030a124c998c51d201713d409a8dba833306641f38db48f2b140c0c293e083334cb432287bb0f2a066456cc21315b106668058198a65b4504303834d093a0fc49989339181611ec1f2932ca6734cc46cfc645266e11ec6cf533795ba082c53d5331893a0fc4303834d1c8a0fac998932aa65b13f4996533189fa11ec996c6571b3e17446b0532b84262b7a873c3d508393b761f290e921ce10ec76e5329a42606c2993c4fd030a1d84279532581ae121298dd33122714c5662b84a0a6270bf419f5311a4ca13d297dc34525f60d024c2c38513094c3615a9460a413031c2904dc186ee48226cfc7af0f12061427e834d0a4e14140d88d9f1b8213ca8a4c39722914c26321864518f1450627e9140a60311ac21b52f598ae47aa977c3e522714bae0c284fd069a315c1eb52e58a0a19c2968c5df23dd4b3600e803107e54b1e304854f27014b0e30a861116854ade169861505e52b96542820b15c94abe15a839e9edf03247b7529d8c560c8a94ac48927954a2e923833ea4f715442b0526d88d611b413e526588d6148292ec34d035d49661a083430116491a926c08901160d0a86fd00921ba149486f524785c60b940194dcda012437c8228e23037e3732904c3430682022c2fe9208a3db47b4901523786ee0ec2919c3570ce148863ea9314a4130ddc8a48343240f0a9c337519b825a466c0f4520386ee19c28fdc3cb086d47e630791eaa3eb182417185530c0946be8d784408333140c0cc51c180ba47028e7c54b0b564dd49d451a5a682149a8a0c34d26b141e62d192769f43517c32f4f6f81aa07648a44eb9a01a0d8ca2f49858c4e0b741a68984833313540cc4c57824206ba587c2dd070a0d020cec1e31eda06724c2c33f0dd2473a403c629100d1526307861516d50f5e7d085db0bce47aa0ccc1350979049e04884fb024e124c83c84f0824f024427d812703320d2493b85a323e90666048860b09f6049c77a83d7196e06642178c5709f6124c2788173130a3ae42a48b0f17ba3cae1098ad4961f190c3e286d71d3e1236090844789aa4d2a093c0910332049c27d849309e2061c305940d091a16940b98cb7085e2c3c63c8a1f088e2c32587c4fb092613c40c3860b281a123430584fb281a168c2d28e350a932c3c1098c6e824f024465b819909f6182c0938c570a923bd62d288e48a93152477a4f2984262c322a4cf291d72502c27d849309e205cc8d281211b7612ec23692c507ba19cc3068f2b0a91) (q (ReplayFast.packedGroup 6 0x3e6427e809707ba38d43cf8fed0fde0d742498eb727fa13d42828173265e1cdc39a872522060cac2f091589d6f47ec06c80d725060e5475b927e8fdf2e145cf847b235e10bc3d787ef27f94cbe1ae92af05aa41ba994c263251d46be5c2847b235d49fe321907b06ba49fc947507b8416297a7f6ca5315ad1fbe282932e8f3f2b3456b8a3916122c341ae86170a9616ac32f87ef0fea1e7c39e8fed0add41be52f8ab506ba3a3a529c20b14e102b652980ad16172c441058ab8815b4eec5298f990b1613f42d180ad0bfe41bc2b040ad96164c243ed91d10f5e1fb40cc92eb09ea14140b9938b015a4dc49e49344a0df3e64529858b03322c2c04b855d214e097426c8afd0b9a2c2c0cc91a325064ca49e484d90a4241ec83750a78b46429a585c19916154eee7cc8f64a76f4a0c2ec4b0ba76e2c2a414c82920c1437e85490b90cb642ea833c08d21bd3ac60ec834095fb2bf483382671d7d2bf613182691d612b3e1ae832a94a7162c0cc8e35159e294c57e85050b1618e471a8199159e4f9c3e8875325d617fc2d193baa7cf4f9c918c5a32461505e05f80cb059d4f9e7cc819925064dcc2c585a30c721f443a98e35159e294c9f3850515f94f9e0cc8acf25d617fc9ddc56107ba082c9f353958a4213ca9b9cdb7086d4a0e06c9282a6ab0a6c12b532581864c928d1c0d523454ca69f29394a507031c1675165818a03649ba50df879600ca853c01d0062165284ec103028941f61648282812f025c7ccc4fd03013d86164827b07663926152825e9b0f2bec1058aa28303168c1a8818097a7165c127496b8a064d620c0c6090cad025e04b9355013b140c6c34097812e168c304834d2292027494184d9034a06a41a69275282e0c8c0b482dd05fe0d0204ec09726aa25ac2d18609069a45242c585610c0215442a984d9013a49d40438bd320ea00cc0c0912f04de4f1c7248f611e3f4c5453f4e49825e429a5e9c09d24ea2f4c0b881a911c92f4e93a808706462f4c090812f006637366138ea097a742440b48065006525ae2d18609069a45240cc4097812e4d542d186090ac215448a481a312d52f2e4318f9892d717fc280896b09e12df6188815d06310d961548238865f0ab42e240ad865e2c2a04bd3550b164e0c84e85a30c1215842a9907d0bfe13f493a818d22ca509c97584f1012e10bc21b941902fe036423082cf072a08e45be84d9015a2f2c2848bd517ae3c7c5e940ada6523924056836521be37328b2c4fd26024dca5becb0b02e64592197c32f1c6a2fa41258b7ca2cb38d49e4820b1c86297a83ec5ff09fa4eec21b846b08c213c40b9907d0c721f2c26c93c122c94eee27e9373a77613d283ecbb126e6390a83dd07d0cb641ea9b9d37316214cee30d933aa5c713149714b6d97620d645b6544181ea4f82a1dc35d074142769aa85a324f5382e705909708424272a18c4fd0936060ca139429a60213d2a13c4fd25d613c421b81832249508e0bf84f0a84311ec224541b8616059aa0bc1a902e1503e53f847b15454d562c59354965f18b49d78604963f2c7c5974b1386ba2c4a609c03900e1294e60b8c130c8a380460c4a3f94a229841ac8a72947b294c51e8a3ea7fb124c97553e7954a2a6c54090fb15654f9606280c307294f8682f85d8a793082c55a824b14bd4dce63c824b17612bf613086390fa61e348aa8afca6ab014c9c1937326a94ef62698540a777068c32b53b795ea142457d53af85be4eba903c06701a2481a9aad383276e168c9aa85d8a76f014c90953b383ae05ba585cacf161638d458685ab16112c2e32182230d1a4e2a567cacf16222c2c3238e00a6ab4e0c029905f2379429e1919091829a05a282fc0c5018e1712724c32305d6392432d8e232122437c0748dcc9c93429c724905f21ee03c4a605315a6aa4c529d7c2e100654e9e232848494a70d8c1b58a52a74b028c42c5393855608e29c5c65d0cc6185c5d4835d17c93df602f8f7c97972f2c5e68f1f179d4e26281849309ea067c9a54b2f96fa0dac597538788f614ba9c2d03d048638629c1c35316f7168c3049450865f0cbc5bd822305aa2df25bdc2d516f54e061ae915923fa0cb29bac4850bb10cbe321832f17d22f943468700865f478c11187cb0e4a0cbc5bdcb7b0b562de29b8cbad0b562ea29aac247048237a28b2d16517414d460b081aaa663180c1884e6b86ba39ac1964b1786ba0d8c58b5329a15e42241ce9002a64f0d741945315a04e090c7014b7185ce0f32003c061000d2c8e5b8836b16452c7e1b1835d163d4bee38e87eea5eb140493b41138222044c30252eb89fa13ba8b2cb8722ca2e4a953c2212275459623d9164a4bb2a8c1108c60a40f01940678395061d469604d81b0a32b1844629516587ca43a28a4c5010cad450626c8168a05b0dcc9534fe3830a13d27ccc61718a125ae4b584f49eeb031406183969ebf084c5844dbb8902120c9cf4b3f8c86191461f4345833214041a683450c0617dc32b8dbb0a02061427a94651d1614041a68185266a146428a92b52016120c59f4dbb833214042fb834d0cae180c7af8dbb03313d7e16e8603033214041a68185266a13d428c808d2292031495a4ef784263f8a6ddc51726692cfe98b8540868b1d8459f8185033214041a68f99068a49740d8801d275a484c6dcc3b702c6150259fc34d030a) (ReplayFast.packedGroup 6 0x1f2488180590c5a18ac29081cd120224343808904839b0734315860d0c661f4c3c693c903cb20fc43c85f109fa082c10788a712ea0d4c9ae41cd8c1a18cc3e9878d279218b43e4910301461f641ae81cd10621c0441a41cd8bf64cd446a405981a6033c02c86290a42245c30686330fa61e3439793c90bf6073446788130fb20d7499a88aa839b1834318807500ca018c3604059922e183431987d30f1a1cbc9e485690f921dfc38c80a30c62019403188b3123e1ffc16991eb024210240e681e500b212748a041e58faa1cf43e9878d03ca14b407883a4839b077c0a0836122c60732204c1030922133202cc045014601a4033806300b204b435886b70d2a01c420484cb1bde123c9da440988161024473472f80ea23ca2b4c0750ad21834318806500c622e4360c2d323d6048486c45698c5a15a44a582230b56253a32ec8f906c622e22b4c62b12ad0d060c2834d068114a628193048183019c032905d05de3eb203ac07501a6033c06085212931149e1ab87d8844f033c032806300420c6c1138371031604d40b340758ad205cc0608075122e1974306806500c641dc293831b044e0d5c1b891590fda1c940b3836f0242236c99e88d68a4f3a841e286310c5e158c1cd860d0c6612243e587c90fa61dd4881877f0f1a39b49b2913922f6523426585270a5204a41dd81bd08ba03bc0f386c1081d15a606980cf018214842fd8025086e13da113c06700ca3a8a060c0750cba245c06086650c1a18cc3e9878d0a4e11d459a80a3110e082c9d240c18cba17ec11380c128ca4baa060c5fb019e03040108017031613c4328865509f60284306862b0ad222e47bc881327de22d22b4c2d323d62024105907d111604a440744bf80d2018c71c856b1c95089e1bb82270ce5110e77a8198844f0ddc1a485cd076501d632e807503ea0f1430686290c661f2c3878505088612fc11388e2897f18ac31488c50bf612fc99a84fb106224dc285c1291191110e051860d0c5618cc3e584c5039214142219499122112fe2fd949288871dd49b28129088617ec4099335044e22aa221c0a30e4a0e6c2fd806900ce3ba422182211316414a221c121093a0e6c0328063101213f499a816909e221344c5817305de0dba1e2c0a312250dbe16a832a844f191c9ee407580ea07d6a4e891680eb197430686290c5601d445c82d328ce4f4c17b40758c5618a432c8505122e1974306850b0a0e01d446282d319023c443e4871905ee07d42449499126d07d61cd8227052a1dfc051806500c6133c0fa867d078a103c3a591990456082c1218241113e0b246df4227852a01940318647190a0dbc12181ef29761cba03ac9170a16197432c839b0c1a019403184bf0c661f2438c877f099e101ca3182d305ee3c442b48221044e110c3238c8523d60dbc01c872f0d2601d2a31c60d0c5618cc3e4877f099e101c4594f798bce4f7225fc62b0c521414034806700ca122425f8f79293251b28eac2d905e53f9624484ca9e4316a411148958fb20bbc44a8c80907701941778f968cbb20eca31949b0cba18ac465862912f601a403394b509b2414a4c5c06900c6019c6f781631e423f94094812b11db039c0f391d500e120eea4d89510cba18a44bd8407124d197648b94632936262ca4580d3019e148449f89510bf601a4033806511da41747d690f3107618348ac865d05de15ac465862d12f523b6a31949b09b120ee03280630fda1c943ba9365024204a40b3883b06360d4427e9335035e232c47681730f6d526e31d949aa93b028ca48549b8c4e033c03183211181518e83a9463293317ec27d9493a8ca13baa48c9130a1224aa8a2c5032289522e4c5850912a1522680692fb2275521e262903ea90b019c03286010bf20c52a40c64705aa19f2a3acde90ad6384aa34c2d906b20bca48bc0a3122d389615882411c4922f645e8560a8bf161c9c942f1807e0bc26ffc28d1bfd3f8e27e8fe29edf140c7b7484983b221226f0c0e11bc102b632180aca6b713ec9ad53f38c4e0c7c9f9488f8c8a223aa2cc05f291119fe02e867ea2c706e48b152e7837a4b9a970c05d296d387e0dd909c8f87109401e80708007387c21191270f86004400192e0a6871ebc39b826907490b1e293934322b10b0616382c101b5515e1bb83b3058e37029fec6230cda0ab473945c38c52170c3374b6996d213e4a264b6989ae4ff45b4544f880e42faa26c5170a754ff698e853509a62d149fe8b36a88b04a48ee544380aa0fcaa13c43920394ff65a683e522721dec3e9917f28162d8a435c4d310d54c862de9320a14b0a7c85253e787020dfc06d5237869248da3cac79528754f260f185289e9f026c7a753bb8112023427a50cda19a131485f538b81e646f279ac0cb1e694dc630085f906254cbe3648690a4ff06ac9bc81669797183c5e551af88c212125b6cb6d17d9465681982431c1d025e9c18096a0f7154c853486390c64652837c28105060b0c12f4b0b8a1246ca529c1352695025e2c580968f3f134c29d40978c12168c04b8fed0f3e02b47188b0a8f3f025c7cc85a30c123fb471a879f14a641ec16a820b20dd2b3e16a8ace9fdb0d348a44eb7826a40c25d7c40718b11fbe09090308e6b098c1cf4097812e2c2c0cc8e31015b191c3228bae813b0fb424a84ba812f162c04b809d0159025e0cc8643015a)))) (q (q (ReplayFast.packedGroup 6 0xfc22dbc2930b6d2e66008840c96330d741b18b188193032406d4b938236062a589c36316252d265a48b9306b22f1a5a8cb9916a20d645e8501f90a629aa80cc465264a1482808c31f061d402600e925a9fa304a47e891569313190c3228988921b04a48ab46f98df2243249bc08701164aa2066c9371bad032606680c9011a02249ca4feb852219fa744c0930891208e22a88229d07064c74449059d0624126c7cd8f04ce098c6c8480d81960324406838e9363022c044838513613f660c881e89107220c6fcc08b01120d241a147dd8fba49146f24d8f9b1e09a46fc4fb7806200bc1734fb38c5245da788c3531e213eb62d383ef0ac10b5e14080f50141048e16b812305d13e9e09489909eff108c6b54f7999b6338c67080eb20b53d6e90b82be99b733942eb8cda845b07bc121822c9e9b091467a4af7a32e44cc57b4f27841e3132790c1950abd01ee327864b00f649d413f4f158c12182c789cc25041e2a12788c2c107653c2e14b82891a753c260f78f05851208aa781c1c721393bee2a293d49dd303ac3e14eb1941a04a46154ea38c12182c9054e9f81b6074c4c54e918252266a740c3f1192939f604d82829cf7182c1a992ce8c6f4d2431b4e79803a49e2725c1d31d6138e611091d49bef00c40148023003a0d3494542b9916a091c15c4db189260b740c4908e990b0df41da4be78c1613ec32b4b79820606ec8cd4b718ca2195413f4b2b80964e2a4e6cac9041e289a4bdd13911f312248a548e792f6239c47c49c184d2038c898498b8c9e19340d7497b832a23e24bac195031e39e24abc5fb266125465f38b7906d62caa4a7c45d1b61252e153825e9287187c1109468927f118c20d4937a8ba4b2a497c92f0326063c748492f9d0206547db4905920a397a480c9011ca5249600f9116921b399478481911e31242678181911e25241678a81911e09240677d81911e1523e6746818f1cf9239e0c98fb291c7083c1058abe91b7165c49248b5807622d246bc03b00e11c263718708919f08f411c83052311232e1a881b0918b4efc12b42b9a42e0ae245cc1bd1eb522d6123806e91570f0422a840e914f00dc038489f89fe134c0b8853b02d212dc18d889583ae0462445c46123f521e621784ee90c313fc9de483f803620fa195c2d9065521360e9818a908f020c0408e7a907f00bc1fa483b806200bc5b84835a20a1502418d03705de42aa412c9c113360884504481f83f20a8c11b4813801a004c8d0480f88021582404c3cb26010bde02e805f05ed06b62d281ac8fff13e428b84f08f2b0aac11e475b81d251c403943d98bfe13c427a83d926010dee1bd83b48e9f1e843f8472f869e4862368c5a528191b0637e875a8d6f016c91646b1a31208ea32ec08b010e09e442344178b0a105a2b9c039020a063c0738177265e01c22b4c95d083a439c01883050475153e07d806303b22732296c08b0546036a293c45507821032286c105037205da261c1c924e512fe07d84918a6a4e9a247c4fb103d102e1108572874b1dd43a7422789fa49da111d03d05de42ba0fad1dd27c64d92060c5a5225901d61ab92e4800f005c03a83c5122e028c003892b0146142411185a903e9001e113800700ea0f1406080d3019e148448b816320ee142479080a300ce019403185090446102c7bf8feb1bee0e94793440b80d201942b584bf20323e9c7a683a581ce1f3c01c8946844f005c03a83c5122e32043e491030146184c06980cf0a4201a403282d320ee190c2848661044616a40fa822705de15ac7d3422780d2019c03290551efe1594261867c83eb01a40338859123e16242a7946e8183245c64087c92206028c06980cf0a4207d4060892a83eb245c051892b19021f2488180a300ce01943308357061e22ca060c0670a1207d43304075922e028c83a949105b5001ea0a90770242034c0678521122e019c03a80070a12411c16d905d203e039c11380c1052a5302113c5090fb24cf449f400780ea245c0908017125e089c287850d184e522c8c080d1019e01a4033806306da0c7c05188b9072e1974430900921b64114711821d01ce001a1b6c06500c605ba113c2db184e25420fac83b207d01d606980cf0a4207d41138017122e01d430c849309f613c40b98121019e01a40338065004243cc82e8fad098622541d2818d1fb2062c19291eb0fb20b5c14a81c725b249841b643a580ce124c27d84f1019e019401085290316204c16e85270631089e16d8493122e048400b8951044e102c16a91f8844f183c24984fb09e205cc321812100ce019411388f903c63a7c7b383a50da222e4168910320220c62113c227273222e21d2c79505d2102c38a86d71d3d0796a2e943a839b17f42fd8185266a0d34983405989fa06141a69316802f005c02c807585b641d202cc017122e01d402c895080eb079400b8917291618ac03a862912f617ec19188cb122e141406880cf00d2019c03283a51f2240dc17781cd071e4cd44848ffc874b019c03284c5296a3dda0f2c91700b3188ca4e401780b201d448b83a509f613f40108017027618c4032806303ca17ac0b3892f0a124a744a141e58042005c09d806500c6059c412850903ca0c8a1d2c3a500b1079631581e48817209499a88da874b17ec2829492839b01a40328f8d098a42aa02cc91700ea183406980cf0c66) (ReplayFast.packedGroup 6 0x323464d8c7f0376020c0778453042f040c33f416d8b9a024493a8ca2812304bc30382c9012209bc10b832305d608b417e82ff02da039c2eb85cd049e5304373c28f052e34ba127c0e700b6343c66b824f1a3a348c04181bb224e3b6a127c60b19ae1f3c8d68cc119da067c3ab416d842e0b243038323045a0bf4175809104de33dc67a828f298203ac0b6422d842e181c16486e702ba08b466a8163197e040c67f81c70fae0c8c17585d70b9a341c82e8d0d08a61bda116c7d70106085c373815d012200ec02d82b101ce08b466f81bd0522173466d8ceb08a6472434980710f86108c6708ea319c508b607387d703e2085c3738163012209840dd898b198e0a44041805b0bae17346678cd308a61a9c8e491c50d26093c3e18597199208b4666498b8376039c3eb81f1010617dc2f882c90c0e085c19186e702ba0c6403382eb0122021c01d805b025e182408187cf0d7a449c33c8695077201c42c985d70b9a08d42c2803300a6262c6aa8d7f1ad2117437b498b8f86108c6ad47d78bee17c41648607042e0c8c373815d0632058c175809104de00ec3048cd9198633dc3e780e7224e1a5403885930bae161469584231a511b9e048826f1a5a024430382c9042e09bc19187d71316355c0f8809100d6181c164821702d2182c0978757033e0c8c175826119ce33cc37391ac93170bac0aa8303197e330c6638cc101ce0a44a6047d78592181c10b832305d60244137806b024205a41818d091a5a347c073828f29811bde0418fea8dcf1af48e2824c8d233dfc6bc421799f6039c048826f1a4e07c402d82170486344c2eb85cd00ce35246a884530d221a3c46b87c308461f5c69f46918526020c13086f70f1e093c0db81bf0b2e052c6a7846b1a8d085e67d80e7012209bc69381f10076098403786910dce085c63d86070c16411469f83eb1c622a323ebcea31a8505b62eb8d06812300ec1648cb502da03ac038868f0d760244658860706461f5c1758ca51976057465587cf19511f5e0b18cba812305b465a812f04c21f5c21f843b131632d413087d7031a05b421f812f0c1632f4048813b02c601546b14091996a09843eb818d02da10ec21f812f0c9a182c2fa8cc90122333265ec18d0c9a182c2fa81951a0a0244680498b831a193430585f51a7e351c048c3cb012105b665a812f0c16098465e8d170276007c02a898b0c9a182c2fa85d7012205b268dc45f0f1d345e0c687d7131532f665e85d7199d32f665a82610bae32e43eb81951a0d32d630486070c16175c2e685930ac632d465c8d7f197a34742c28cef9ad210848234cbd81be33ba65ac6070c12164c2e680eb084632d421184250c12182c21d83f11aba447c6ad4cb58ac632f465a8585195e33be121921b233a50ca672c46d086d05b60b68d5e9317175c65c4091886e4c0406b8091031613c23abc051027508b602986090c1608b2361c055027508b61e583f882db10f46b9414b8c9e0b2c2d28747236a021c140412f8d86052c097801b059605b407380df014232aa0b6c2c90c0e05b419182eb0296058c087810d0d8633cc74f8ce72396235a0b6c6c302da039c67d416d82960434361860902da00840138747089601ac017801b0c0e182c0b78e2b1a920fdc69f822d084a1d5a0b6c14b021a043c67786c3005a19342fa82c302da0764278422d8f86175c6a4416d99ba17c42fb83131a7a08dc689824303de37c20a5c5d7045a17dc2fa814b023e181c0e9816d0c9a1fee30587d98a7a1362116c16d0d8600b430382c3045a05340ae8115046e33ec4c58cef18f63314689818f048626644d189910c4247ba116c5f70bea047c16481010c121b0c0b682c30042009c3a38e2b20ba00bc00d802d0c1633941fb822c8eaf1a643b8921f09b108b622586090c0e0ac42e685931afa08b434788d724361f0c2118d170b0a356a116c6070c12164c2b1844b0d761d5c1168d590fb211a42c28d1b0872345a3ecc5630be617c43fd82eb028602dc0e481c70b721f6482d84231b15416e30486071ef330341078a7e9ab3158c6b38d2320b616146b8422da3561aec12192d9045a50cc8d882eb1ab24ddc6974d7d8ac633ac6708f790f8616143478cd72356090ca194ce58d8605b401080270e8e38ac82e802f00363394847868f0896016c30486070c160fdc6af85cd0b2635fc2b1905b1ad211a423785851ae635f468e81c9052e4ec2847c6c3005e006c30486070c16235c90d8d1d07ee164c2c28d5f084235a282ec0eb01ce341a715c6070c16120426c416d8d8601ac08082c900761db4175814d02da339c7158143224e1a5474f807101d6175c6bc4e9f8d8600bc00d86090c160fdc2eb8d63084a35e2715c2eb016e02ac0e394c11aae0bf468f476d8c0e38aa361c01b0596445c36185d719351b0e164801b1e2a053464182eb0c12040401786070c1632243b683f70b2617340dd8143192a158c65186c3083e466464b858519160a5c0f782308edb0b2c74f876c9e2b181c1918c909d3f04bc017801b0c12182c1fc80a1192a10fc63e476d8c120b2c00d802f0042009c30582c30eda0fe464a8439087e326463e846b1d3e02823b6cc7f191203bc23a864d0a7a32843f285250eda1b8c0df81e902523c52682c43b032a341282ad3c70501411e1f88d5e99670fc46594ea380a63a8a822c6090c16)) (q (ReplayFast.packedGroup 6 0x35402d856905d6207c11e8e550b0a15fc1238e5f1cd2395c22e82910d26235c2118d558bae398a2b4cd8501ce396c06b8ca5048e395c72c85cd1cd21bd472f85850ad11bd60db829908ba1bd42628e6703a6393c9c68d51810219fa37ad2e11d76020c0068e550826158c9e342b99b0a396c1ce828b01ce0ae413082630dea39526a7c81f01063952401c5cf1cad1bee17582368b0f46843c780050df508d62c28e5e827b07e472a80831c9a161c15484c51cce07640f68563194a01ac67f8e6908ba353c11a8e61027a398c07e8e511cae091c3f34235846a07e40fd82a903b2139c7d984eb1005353e7268e65098a399c0f680290046036c232846b1cc6398409e8679990e361209ec3c100c200ec91786830e8a04f433c4cff8afe07e472a80310052008ca168e5f098a399c73292a303b233fc66b80fe8b0f07e472a80310052008c1498e691a9a4a8c73384c51cbe161ca164d4d852639a41438e570afe33fa6a3c1d502a132ae6558e549a5b0a2c14c8e571cd203f4233923c9a57207c72a4d29853a330c11e4d278512345a3d8c2a901f639440dd8ce7220a445c2a78e5d003a399c1dd8239098a158c3d88146924b24948884d178b9a395a687c56305463954041829d1cae0aac734805d050a4ee43c787850dba16e406c80d50cb2196c73385210a4639441ce81ea84630c9c0bd400f838e01741778d0d2392474c377800f04613436004800b21a1341e13c8263048e28aa682c28704c60aea67fc0fd1cc6341406e80f91b0a03f47318e5119fe394c0628d0d1cbe341c11c4d0d9ca203e46c281bb0106016c07e8e6301ba031c06184230006131446b8e670d1e1a64349878f0ee20a441498e5b1cd219ac90f85209a0f00c4063841c9a0b11342278e6126c6397a67fc08303760a3c12194c10fce52a4175845108a6396472d8e671cd233de1d58dd499eb06fc7284cf388a24452676c33b1d2533ae2eb8e5699cf006405f911699c7018c07c80da99bf0c940c6818a99bb06f4145878e8523020c14891c899b73984734857d26c53366144828f1cae490472a4cd788ce19ac29a852099ab1134669cba71cbd333e1ea910e999b08a48ce80769987090c72c83031ca533062e68e68997f15ec7264cbd9cae091c078828d278e0aec1318e54996b05447264baba256031c88b4b6d88b62eac73340eb81d601ca382c0f108fd1bfe13192628b6f0c0c72c436796da1ee215ec597050e020c9bf82630dfe471439987050d4e16dc1b382bc995f0a4ca0f49578536180c6578e931ca617fc2fd90ed01ae11b4234846b1cd2397c2c48e67258a15ac1ca8e5b0cb61fec55989570632090c0ac8d84995f139c0934cab903e32a617e8e589087020c4214ca79caa324e9bb8e4e82eb08bc8b391ab00021bea009c56b08ba471c377840f002605d2646ce65190f059472c4c7d81e20a5c1228c7b8846253a5d5c455089e3984731808d0a9d2076000800b10392e9e88f8e6096ef48ec7264b75a78e39525b6c3c10776329c9464b279cb205747324b1f9ca206e49bc8e4e8af7056472c45758af615d258ec353013606d2294c4b70a522282355c0db26421aac9624b1b963638b421190e89637107c2108e4091cf239c77e498b9e7a2f7a4a8cbbf06ba2e2a3fdc95117560d645b347d796c22f841ac8ba68f9f1db4594836b16ed1db61b1835d16351bde4a8836306ba2c72373cb1f16d909be593836b16e908b607381e683fb13f4a11416da7363d0a0a5c14b1ea210f4731414b887e04be21c8e60812300c40fe90a707f101ee048807b191201ec09781651a1104be67d807b81220b2c164807b05d63c5411682c90c0e01ec1758323198a09840978cb101223c540a58cdd02b61db20a5c195007e181c30581bb1c4e148c26c876c825f0b2403d82eb012205b203dc0910592098403d80670bae1f5c4c58f151936320c07781bb025e059c63f82fd25da040c3e78c9318fa1af413791c5191a07c437b824d08961144643814b03a63282097c2c90122262c3eb8c830bae326c78a86e700f6019c09785f10bee193c16582c30b4a058c18987fb0b0a415411c8c7b0062112c20e47fb8be217dc3eb82c90122262c78a86e702c60c4c64185d7193601ec033812f0596325c2278c7b00f602444c58c7d0bae326c37380670ff607640a5846b0876326263dc1bb01de182c043826f0eae067c646818d190e020c08591ad0cfe46dc14986e1194607a495185251941262e373816100f6193c2d2898b103e49d4140498b80f61b9c0b287d70bae019c097864d0be217dc32785f505961694189911700960a040da93ab0ff607640a5846b09e91fee32686070ff51f5e373809102b6262a373cd4d012232740af8607059201ec191830304c249d4373424f88e2517c2c38031083901ee048826100f6322c689815f02b2330466b92ed24ea32ba03dc09100f6093c3eb898b82ba32423ebc0911939093e03d815b02b2353203dc07b01220984127898b190631f497687d718fd262e03d824f02be059413086e79976339c9768cd0849f02442f885f705960b2413083151e2a32c466e92ed198a08b6026911680f701ec04885f10bee0b2418a816da4ea3c5203dc16d04de173437385d7012208b403d824e845b08b43ebc163193901ee025807a849f18242f985f10c0e16242c9422d9906) (q (ReplayFast.packedGroup 6 0x397c22e811f1ca615ac5938e4d0382020405a810105d619fc118c00b1cbe2c9c72681010042009c00680dd1956036c731846508c2399c6fe8e60823f00b4118811f028a0eb472b411f82e608c408f802d0dfa0afa08fc00b1cbe2c9c016845d1cd20aac11f82e10936047a118c02d04620aa465482368463104472d857f0462002c72f8e690aef117415fcb271c9a02040e08101016a19fa118c00b1cbe39a422e8b271c9a0704040805d016a040417587311cae051440f86a71caa1b24118400b964e39346798b271c9a33fc6948e531cb20bbc72d8bab1b0a349c68b856305d6017405a802f00360084013800d194a35440058e570f8e0eac7318397071e32ac32c8629248e15dc2be86051cd2047472780810d59002e05a81451a4e345c2b18bab1b0a09144218e55164e393467f82ef1cb60bac10c800b01020e6c649400b828a086415f800b29761c1a6a8c29f054a395c72a8145048a210a694c5851a2d2eae017801b1755349e017844b2255346e5938e4d0042009c00692a501fa396c91e82ef1ca5345e017841899ff33fc2378e67164e393422581c908c6398c6558101016a11a473080850cfd33fe017912a99e706ec72846f18de221ca398c29d005a1bea37ec2eb04751b3e36787310dfa1b2c37781f305de093411482b524d5336e6558d5499b31b240bd4cd5828a15ac10c4cd39cc2158c9b1467b88d63982208ccab1cc6104472842358042009c00680dd1956036c2338e62816b02d4142802d046e02d433d8e69053208d2374c4230de919ee05a8285005a49221a3d4370dd20d1a05ac2850042009c016800d1ca60a241478e571caa02d43a38258816b394c1478e55050a00b412f82971cd211b473084711cbe0f042398e670042334c731828f1caa0a2472b82951cb602d40598101064a0cec7278de50d9610e472e81ef0cf600ec96e8d8499a70a5c734800d08ce3362660c1cb163e0bfc72d4b75806210623dcc3970cb216e23b3c2df0ece461a127c45308ba11647318e5f1cc202343e34009838e1a4c02e8cab0522395434780090f1e0a54729857f278d00460e3805d195600ec3e1868f0d261d0c35d8143001200445e98e69049e397c22787b90522158c5ba47c3995632943e18e5d079a01c42118e5f0b0a10625e9c453053247224a3ce5b037a39423a4ccf5084632ac22e80610526020c05e878f0d5e449c347874d128e1d242b58e5312c60bac01d80731a5239342628b9909851d26041829308ba018465586af0e9a1e3c34784230e91251e0308cab0d5e1d343c7868f0846158c3a4d2290f711b161498bd28d4b020c1319190801b1bd400686c51cc61d2472f80d7084a173a006c6c51cc600343a48cd4801b399433c86c51cc632ac0068e530d4a020400080091c9e073c0e88e4d1cb6251c96c48918d321dc43f246a5801a394c6608e691a4e330473486c51cc632ac448800d1ca606dc35282451a2d33063628e6319561d2472f800d1ca6017c0db80d7052e472434987c30b9d32fe6608e56995703bc72848918ac61d2472f80d708351f9e9cd8e608e931b14731800d1ca6017c0db87491c9a07540e781d71cb6393c7338e51052a020407787e71b0a108c67947e78e9232fa3d8c41f25411d263628e63089e003472981b71ca203bc3a484c51cce07640e98e5b1c9e4e3414a82ef1aa11d263628e631ca2113c07780030de91b1636286f5991a3612362c00d1ca6017c0db86c51cb607440ec8e511c9e399c07380810dea397c3a485d7082a395c72e8289048a00f48c7474988be115c66d46f58d8a396c0e88e4f0102076473381d51c9a003472981b708b613147be8cea8d8b33ac3628e4d1ca2039c0e78e4f0102075c733800d1ca609140068e53052a017c0db85cb0fc639a468d87028d8b003472986c5048a33aa362c00d1ca606dca5480e919d5173e93e8e5c8b6f4efc12f457b8d1e01da2b4c32502f505160768e5080db03a445a400d828a00346c285b700d9003601d81451ca2039c02d81d71cce075472d800d036e01bc34b86930e1615a440f8e5511220a4472b845f08a239a42e78e628ad316dc0a242359952396a0a3c585047105166468e511c9a361400680e7028e39a466981f91caa00ec037868f0d2e1aec38581451cb6224468b4145836e074467f938d0289051e6c287e70076003411a80e7036e051c03780092789051e02d800d036e039c11a91cd231e393c14c81d11cb501b606a82370186494a006c06d1c9a15ec006406d828e01b4006414781aa08dc00e80c3222e0032036c06d0ac615fc2c28e691cbe117406192db1cba0bac72881471cc61ec472d86f5082303b4675414788ba0eec077841f0dea103c72d874903a20764893938d0986399a036c0c301aa4dea006c0d51b0a003411e8cc31c9a396417e806c801b361402d81b70ac615fc2c28e691cbe11740068e4d03aa073c0eb8e5b1c9e399c72882990cb6020407386ac801b15fc73485851cbe11746c28147001a399c0ec806c828f39640a3858f0645051e6c28e59048e395c1d5806d8ad23942006ce5f098a39a42b181b705d6051c362874d0822104c036800d002219fc14c82931956396a669c0d524911f9e22e845919a510462628410846b0bac40f8e550526020c06a8237003a08f406191171b0a1f9c22e82348ad336140738e5b036e) (ReplayFast.packedGroup 6 0x8e2170c0fb12490ae614691c88537397c729829b1cd231f437a429b851211b473084731cce1ba40428cab089632346c2803b19ea1ada11ace6908e6399c0308cab089607e472a828719ea1a920a3cb75028d08c620e83c907a21f9a0a4c96301fa398c08fce5900230bac18182fd060a0bec72680111cb5047672681c716ed02be155857f282102ae1e48800804306fc9d8400f9ca2361400780211005003e054800d001e0a8492740a9801600a400c802b011a398422a8e5f0afa50ba010c0af017200340338e530f7e3c8c12280a305d6396c03b8dd50d2a0e6c37181eb0a460082007ce511b0a395c0548e530156003a05ac2fb1cb1003e6c2800f057102ae7288d8508960034007866b0a42003497e40a9801e00347918e5b25fa0086335844b0a41003e15582ad1ca63c8c72d400b8016397c08f8e4f001e116c22a82351ccd003e728800f064e02a4733823105c22c9c72680b5020206ec354400f85c2008472980a91cce047c7278b271c9a02d408084eb1cc20214055800f1cd20ab472d81c72471003e055811f1c9e02a473384eb1cc20b840108e530016397c5938e4d016a15ac007923f1cb6165c1528e548157036417080a91cce2c9c7268101015632ac0a28e631cae346c150829b029239a472a86bd0eb20472170c0211ca602a4733800b1cbe0b8465581450462398c72b80d91a360a8414d8e691caa15ac43994ad02390b865938e4d19e60084729800b1cbe104472d82e1053e0a941568e571caa39a404181f30ad650fa170c2e1164e39340108e530732396417584111cb6002c72f8e650152399c02e80b5001a472435786930e66130c2b484c91cae33dc1d587b91cd1132612284c88ad3008472980b503de4682261c221080e01dc33c4411964e39340108e5305de0e665938e4d016a0404170867e804302a47338021054639541558e69010602d414e8e57028a2c9c726805d0552396c0e386af0eba047608f8e4f0016397c27587e11cc1008608f8e4f023a00bc00d8021004e00b46528237047215e459742e18152399c08f8e4f010a08d62758e6084630084013800d01ba32ac06d84651cc502a601680a91ca608d415486fb0152394c11a82a9164e39340e4800b1cbe131408f8e4f016a040411891d3010633b472a4231805a08c211ac0a91ca600b472d823505c2051472b829d046308c42b1823885c3396c0058e5f02022c9c7268235098646dc0548e530392131402e80b523a60a4472a82a3064d08d60548e530e62395c0a282eb164e39340e4802d0476343c11b40a98732395c0058e5f046a39a42b58411164e39340e484c5023e393c05a800d05c2020c0548d0d1caa003c1758e5b1cb20eac19d838e8823002c72f8b271c9a040414d829f1caa396c17786f109850b861cc8e5719b60b8211ac3991cae2c9c72681c90016397c26280b502020a8411a86a9064f047c727802d01060c9c72a4399964e39340e4800b1cbe131405a8101028a39442088e690d5200b40418e550732252a208c145164e39340e4800b1cbe131405a82bf8ad6090415f4399823e393c0058e5f164e393408083250676396c17784c324c24ba2193c18904bd0b865938e4d016a07240058e5f098a040435442bfa5ee204c209411f8016397c5938e4d016a02042088e57028a047c733845b25c5047e1708e690016397c08f844f02f7172c731411f85c239a415f8e5b0cd6104472b817b001a05145938e4d0382020402e80b502021a9c364811f05d615a41cc411f8102047c7298b271c9a07042088e57028a0c9c2b180b51cb2459c1228e65099305946c242bf8822395c08f8e53164e393417782be88230b84734811f1ca62c9c72681c10102002c72f80b502020084013800d054208d420880db01fa398c2278e5925c619fc73382eb05de33dc72d441185c239a45938e4d038202040058e5f00ba02d4225846d08e6119c3578e611cce398c3a684c8864f0b847348b271c9a0704040800b1cbe017405a8e57028a1044357874d064e11b423984671cc2399c73184c987821314374840c864f002c72f8b271c9a00341708e691cae05ec193811f1ca60bbc72d84c91cce1314013802101b605140e080b50102017420886af0f0e417c32c85128993009c010928101b510465938e4d023e394c19382ef1cb6395c0bd82e11cd2002c72f8021004e0034225845b01b64a0473343279cae05ec08f8e530016397c5938e4d057e396c1938b6d1b0a1efc72843279cae0afc72d814505c239a45938e4d038202040058e5f016a04040108027001a474c2628e671cca4a8c66b8c8701fd0afe0bd8145023e394c15f800b1cbe2c9c7268021004e0034225844f01b6398c07d8d851e4639420bdc2e11cd2047c7298b271c9a070405a8101055a0a9c72d8e55064e1b3c0bd42e1823e394c5938e4d038202040058e5f08ba1324170800b1cbe047c7298b271c9a0704080829b053e395472d832705de1f7c66c86ec85c3002c72f811f1ca615ac5938e4d02020084013800d05c2104406e8cab028a08c406d8e631cae0bbc23284611cb639647338e61075649bc3ee44118016397c22e811f1ca62c9c72681c101021044264ccd51cad10465938e4d023e394c2088e5905de396c0058e5f08ba070405a808100ba47843c282e10ad600342644411801615dc72f42e18016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x396c6468d85048e02a472982ef109502a66a780739cb601cc72980a90102393c0428e610106395465293c71cb215e431682fb09da1812054c2eb164e39340e3801101ba32346c2805b0f1e472436e91b701522c9c72681c7002203746468d8500b6002c0068e6301fa394472b91ad073a4b9c7278cdf045902a6646811f1b0901ce175801101ba3234a608d84802302bc72f80a9002211bc67a8e66802302bc72f801100e6394c05480b51c9a071c72d800d00d24e4472a8289028a02e434b870b0dfd02d605a8e63015e397c00880731ca60a246468d85048a002c006815105d602e434791ab045e158c11840b9816a398c0578e5f191a361400880731ca6091407585ce815302d473180a9015e397c00880731ca60a246468d85048a051405c8e5d007a109435b881d010a334a05cc0af1cbe0f240578e5f225602bc72f84691cc2021420c8563017103ae01e842501d502d62e580af1cbe047405a8e611cd202bc72f8463001a01a40ba8947272239542cb80731ca602a40088289191a361412285b5236105d605a8e61010a02e40578e5f023b158c49f40b9815200440398e53051232346c28245028a016c2c340b5815e051a054c0af1cbe02a47348459174d02a605a8e67002201cc7298289028a32346c28245164e047472d80af1cbe01a405492a2816b00440398e53051205146468d85048a2c9c08e8e5b015e397c034800d08a2117c22b8e631cd2398415691ba815f02bc05c8b27016902be005800d02ea0bac65a8cf3015d05d60398e53191a36140088289028a5302057c0731ca602bc731817b00220a246468d85048a0514005800d016a0544175817482f715ac09740b5815e398c05a812f8b9639a205ac0b50ac632346c2801100e6394c72680af1cc60a241228145001a253c22e82bf0146210c2628e651caa399c29a84650a424e4439040b5802201cc7298289191a3614122814500b602d4734856b08ba20cc2c340b582f602be1fe801100e6394c1448c8d1b0a09140a2800d18fa0a6c211844f1cd202bc72a808b054e036c0328e4d19e61fe405a40af80e6394c6468d8500220914144844f028a108c33b856318fa39a41fe829b015e396c156812f19e6393495e80891c9e071473381f18cd60cba097c0731ca6020c2278c8d1b0a108c0088289048a051405ac05b016902be0398e5303e6020c2278c8d1b0a108c0088289048a051402d80af016b1e3c2bd40af991a3614211801100e6394c1448245028a33340e3839880e700440a28c8d1b0a02bc1518e55016a398c0978e5f084601ca097c0b51cc602bc06c84170b0a39749b1812e828f447c72f40738076091c03986970e16341205ac0b52456397a05ac0b5028e222c7304147815e0a8c72a82ab1cd211741548e5b002205146468d8500b60af205acc8d1b0a397421080af0546395400882b11a0d02be0338011191a361400680b51cc646ec7308247016a398c033800d028e399c232852d01b639542e580ae828f02d473180110b9639a467a828d028a32346c2805b25e61a3c45a40b5802232346c281471cbe02d42b181f1048e32346c2823580760c9a0f8cc8d1b0a1a3c3a18366816b051c72f8011056232346c2800d0076091c19386970e1632f411c82352821004672b8011016a394c14e81478b0a051a05acc8d1b0a090c6758e631956395c0088069060a003472c80b5236a112c237846908e2399c7308e6903de0214a198297233209b48d040b59cb233ac7318cab1cae00440348305191a361402d800d1caa020c14791b10dde46640f880b501b6112c23791e11cce09b666094251c9902d672a808d10da02d473041f19caa020c6558c8d1b0a016c150829f1cd2396c4a38bd2816b15f4057ce690b2e21c2008c5d70022397c6468d85001a398c0578e55011648f405a8e52815f397c1828c8d1b0a398c0f88e61245e1d2c8cc8281015e394c147887304da1a0c1ccc2eb163e3932057ce5f060a32346c28e6303e2398491787450eb2004400680af0fc239a2140c1f11cc2397c6468d851cc6108c008800d0502394c057923d11b639a2140c305191a36149178745238a07cc14786830b9a39a44a386c5053e4842136c44f191a3614655805b1cb20eac72d894705de0a44377887283e30044006808d247a394c7318e5f191a361405ac5cd073239a2008ce5f191a361465281f10ca2195400882810b9a175c7348e63074e394c200905504da160c2c584111cc211ac73387491caa255c05a8604882310e472e83f1095e39921d3cc8d1b0a0e6614b8243191a36146558c7a85030b24008426d903e0a02008c3050b9a39a46468d850bae398c2118cab2506112c02d826d1ca639641d58e511cb600440de881f1caa235c349829084db32346c2842308960a5c72c83ab1ca2396c0de86831cc211ac73387e50cb648d43b741f19cbe32940f892830ba60e620f8c5d304c20c142258c8d1b0a32942e685d71cd2398c32b826d1caa07c43a48caf1cce165c33d4399a5763962193c42301d50c166aa85cd1cd20c14729856b1cbe158c9b18e610872463472e43059aaa158c9e38e55001a17347348293053a50441828e5f191a36142258cab08461d24733846b1cc20f042cb8c8d1b0a00ec14e823903da258c02d8ca514fa330c7268e59074e233c2748e4e860b0a740a34303a312) (ReplayFast.packedGroup 6 0x124c1b781730ffe123c51185050c3245624adc95b12bf0d4c2c58a15041e268a4adc3531436256c1a9834b27da27524adc353141a0d4c501812113de195424984bb07ba0d2c4ea864708f61eec3a890f8857f0afc1d0472386b21c8c409495782d2445c07c80fb2141251e5898b86927319c43c689258a0a4f2246dd089048240f245ac32302d5229e12282809117021c13c4873a14a0e52438c239278e0a7413c486d805e007c09d48638c620c8a425c11f05521ab2421c9b9100b201442189e4908f44dc361484386d626ea0cbc1291eda065a411c64706b2476240ec6471c61204e1ac832a900b0d741ac89ca90071ebc3c483e508f645a4297819527bd1fe630082fa8aaf2e4c2ab818a8fef078c9fb47bf9f8a3ec47df8f590f7e373a3f3c6550ca60f642b0471183c604a438847df93a604a45c747dd9d7a1b523ebc25f04f11f3ea0c84ee8f8f063ca1d47c38f9e1f5a2dbc5fd0bee180c2db47b9822e351a3d8c2a309e91dbe88f912b08de1d02330c36b0cc11d761b587b4826f04c409b80328ddb06e43764573837215ca3a6c61923d11bd601686f48e970d447a746bf8be61afa3a4c44f0f61037e06f88a6835b0b240d6450d831e14321bdc31b06f51d1632c8bca8de718c437946f18b4a1bc23a0c4fb12bd1cce03f88468e6303dc97847078b4a3d8237fc501263d1bf62d2906e8b2b168c2ca46fb89a64d7a37ac01b28611bce30788628de30d3c83e46ef86923702333c4fd0ccd1bb60708fd88dd301740e391e08d9f014c1e583f48d5b17ec4ad41cb8396196c35640eb963603ac87146c58e8242f235fc5f90c0208aa35bc2a9047918de1f586368d4b4cb487d42c78a120b1a221c4fd08851a0e2d28e7a8cf714242aa46798c0617ec90184e91b8d19de1a494568c5b187c71c45cf8b7625a22dac3570e5d161e8f28c808b070c84a3e457b8a3a4b122bcc37d075d15de2a294008ad30d448ef455583c60332205c621080e102a296c119253e12da202c50106a24da420244c982424ce2261c60926b911c62a29123280111a627f879e882f182c49c4411a6b60f749fc43a78a8a15b21ccc79d0f265002075c0eb21e104761a7811c832f04a40cb439384822702113c34d044d0e0e2aa825e86cf0a0c13c834b12950c9e7db83d4860b28ac2c8820f15b90bee189831505520c0a15fd16105e50af632382d90f790ae60eb8520855b0d7433041b183b219ac239852109fa06c41a881b50b9617346dc41b1855a076433584fd036206141ca42ab814641d41c9892a836306c44659478854f15fc3ca42a38316074c27742a191123e72047c08f04ca20a214dc3d522550a4615492ac85034f0c14083e514f50a061f593c284db497c338424f86b20dac5dd424d810a208a11bc05b0fed07ce0f986bf049908c63dd85e30ab508be2cd93d7065102de1a780b6845b0144911422b87aa10620fdcb17164907e628c81fc82f718a4311859282eb05d46ed82431fb905d612382411bb1053e2d292b48293053c16e8382828f0d4c0d7414589fe150209ec58526c504be1a483b0823f17ec3018312823b0b241d740eb9636109471b40bb86a20d240c540b98252512c25340b5869a4cd405a8fe2816f16945f340b59c964992057c1d90a4102a630085f9062101ce07682b880230d441d9400d83a206aa005d213003e475a004c0ef257d001602990668007000c175800d1ca62c9c7268005002235346954003991a001400880031cae03fc146812e800700347298005164e393400880031a9a3952001c0091cb600347298003164e39346468d850022037400581f900e6393c01d91cc8013004407e8e6300062c9c7268c8d1b0a001405d80b701ba0a6401d8e6900de1a3c004948e80e74eac8a184fd1639003e191863f02d100360068004800700140018e53001b0a2414b8cbe8007001405d8011017e32346c2800d0006396c1458d2d1cae398c08f80ae8007001405d8002800b001464680a9002203fc0078e6100e6051a007cb271c9a323422c8457001d02a600280731cbe004406380c5001a03f41278e63089a39a473083d1251101ce5938e4d191a113c22e845b1cc6003e734800f1ccd001603980051ca602a4001cca9164e393400880dd018a32346c28237047a091c72b80fd0b0a398c7288e5f027a000a054cb271c9a33cc03980051ca602a400880dd191a361402d803b231d02a604180811caa33b47274005816a004406e80a91cae02e41cd8f5b016a004406e8c8d1b0a01bc0758001000902e605a8073164e393405c8cf3000903ae5938cf31c9900160548e57016a2c9c726801101ba031c6468d8500b61e3c8e4918f1efa1a3c377800500ee08ac20385630836397a05ccb271c9a004406e8c8d1b0a020c04080b11caa393c40286f2815302d40398b271c9a004406e8c8d1b0a39440dd86f31cb20bac1d580a90106020465340a9964e39340088e51037603f473180dd018e32346c2805b0f1e463c347803d015201da05acc8d04863612054ce5d084649f472f4073964e393400880dd191a361472d80731ca60bbca6040738152395c0398e5b015f32346c2803b002205245938e4d01fa398c0e380dd00b647c440f81fb1caa160c14886930f8502a66468d85048e32346c2803b164e393472d81c7191a361402d801101ba463c0398b271c9a)) (q (ReplayFast.packedGroup 6 0x31f60038f1098f7001c99140c9800e032262bc00725150b0600382c0980b001c9f34bfd800e4c825f8c00720592fbe0038c5697a7001c6dd4bcb800e4eba5ddc00720152eae00392469707001c92c4807800e201a597c00727212b96003939e8df7001c37d4747800e1d1a37fc0070dfd2b6e00392a2858b001c16240db800e036a019c0070065125e003849695b300949cc4a0f8f4a1e72495c12128b5248e28b90f48e231c445f8820f14e91c4638889231c8a2ff2493c5170ffe43b427949238912246e01291068e232fe42448711004a246a388c71112462fc427e935715b1248e38884fd124613f49ab8213004a4d0456d4923a6ae4cda48fc12903e91c463888bf7004a4f745f7491b90ba4f32388c7111221244e44b917301491756003835109fa145c43f94051226195c2ea848309024f9c9ff471187d600943dd93cb0eee177c8f78710922f001c3158671071a315a489c00710fe145c2fa85f103f2315a488c4bb181923ce9ee8ada91ab4b5c27948b3a5a24f2a388d10b17fd12ee01284ba8d130df42b445e784be252c152866e89774f745fc40258c8619140128c16814704a453e800280c7029c49e805109750096012864500c6179c3448607176e2fd43888e730a0a145c6028443014627b2388c64500c62edc1ab88b3180a00943448607088627b42f38bf5070a1c4459b48b38a2e1a24443c4f9004521661a694508147179409480a28d1319142f38bf5004a1a24094812128b627b239acbf707d630322f3c5e7092621ac9a584d500c600943228bb7182a2ff46028c810fa621643c68735039a27b49e488638a0a279239ac735004921663228c0b09f6182c0128ef526551cd6003849309f612ec9f4860b013a0fbc8fa9247006618140c483d88bcf13ec24981210e6a135425a83dd0c8a179c1748713228e1e5c11885911815206627d84d128991e7e27d85170f3d1cd609086898c8a0f5c60a436d8a2e19b216dca0f1fea442a051c4a122be4f22032c321246d018e00380630a3e147401283771bf20d245724063804a47b40c38007004a0ddc3398df90692404a012c6470c8a2e0a011c4d70a75005e344852e800f00940118321004a008c032806306da0b6c2828017000e028c8c18e7306ee3a8448988d528fe07d22c3c42120950f1685f903d0ad6433a011c0232749034e1a883b6804741d4069802301463a844898c810f961dd405180250bd6082c40c888706a21404261910b1235034e011806500c60f1426c8c811d421f2c244877522fa1282011c3c50c26008c012806301a6227c18d8121014645e445940238146001c1058023110d15be249860488fb11f48d345439e36090c6d344c788424052206c48927a10db626b836c860315348de4023804a008c17cc1ad24d21cba15bc4fb268d0aae227840c8447169c73d41f386b21cd487f40d1835e374c0d5406786a609ea012c0a310b2083c48d858b0446009418f907501462164479806700c6247c30882ab05f203445608247048237aa068c0250146088c15582dd11aa0be418f907510b223cc48f917f0fa21e84308820f1236082c44385a701a20194031802306ba24aca1585a90b9a0d9c831825f0a9609ec2b78dab0482090c7868dd103e636fa155c22301462164107891b0c12082c44385a711e6019c03282ab06ae0c642fc862b002e158449584c706ba239446a42ab804a088c18f907501462164479891f22fe1f5439e87d10f421f2c3928611041e246c304806700ca018c56083a1056e0acc1238e25048236f46f581bb0602150c302848710c624ac2c382aa90c7028ca2388d505aa401c491454385d6028c2a1856f20c616ac22e892b165e511c1b788d48b0f16ac49142238146088c49380a328e62162270c4890c864f2a111c863004901a61118f94804b51dc090802520ea3734479802520ea034c48b9477014601a403281351032244c0f185871ed213147fe40d380ca018c269816e819f134c4634025819e019403386ad290a366c90380a32232034c01288d527e6135416d89131d4207d4282947b086e4baa067c8f301a2033c488839709c2163c5d5836320ed2eae0518067123e4d9c42c49358c4a1902488d11900ca018c2c884d502ce04844888bab1d4124469ce893512212eae25387790f2e028c831940712352e9e1238df4867b181419e88c4970f184430a8a4a8b6f0a942db4b77a3720ba42f385ed1f152dd60c4835481cb03940c981911e2d0396001818f1d29038e0718ec901e23ad2071c0e301ca421a5b6cff91f1a4bb47604b2f81024702593c34b067d2c9609b84b8963f1814444c49b093200ca150c889054239c421f8fa8963701740308f8494fb1b0c2b04851863e189c42849d78906176245cc6430c8e2ec20e1c50d265e01ba0e0c1c3038206ec0e38fb4838722e40dc81c31ed522e645c8f569087022c6ca433983a20ce45c94805908620144eb49e5824e1d024f1c5d90cda03ec9d349c188e617624dcc4f90a2a13ca037c03901ce01ba4afc083050e4722213c08300fe3ab21d2d139074a109a4adc35312be27bc1a9895b13f2280c97787730efe1de43a983e50912195450d90fb22e243e45068505261d256e1a9834f12b60d2c4ea89e314061fbc38689c113711fbe3f791dc93830d644e4835706ba288c4ddc62b0a2e19c24dcd1d12206) (q (ReplayFast.packedGroup 6 0x18dc31a87c90e321f443d087cb0e1e375468c863105a6232404e83e308fa1824104850b20f6162c1918a8b047630dc6dd822112864a9c1ab87df187e2fd477a8c21081640f42d485310ce5082668c8dd507c6082223ec6150c6a1f2c3878cd70a1636f21f1c09d0c2a18d43e5870f119204844f3435fa4ea0a0a04ecdd51a3218dc04e93990c2a18d43e5870f0fa61e34104850b05ee30a2104cde513ed027631b8d190c2a18d43e5870f1192048410486091baa1f4c3c687c922061f443a9809d27824e6417b8dc117390bde0f193870049027630488391402282c51093dd09f6124c15b8647013a0f741f789d31b7e2eac4f68189100e43ec50c42099baa346431b81238c2a18d43e5870f119201143e4871905a60bdc3ea873d0fa61e343c987cd06be335c091850b127630a4618820918410d7e30a86350f9a1f2c38788c902421f4c3c687932732178c5f182b707ba156c55d8cf518b908260a081e322b64f2411882090a5e0d7c28383e308f92f8e5098dc7046118de6f88d190c2a18d43e9878d0fa21e845ea8637179a162c5db8a6f17c6455420582210a0a14242d48d4f1de62faa6f8cd191baa278430a82d323d604840949031178518de68c8bdd0c2a346431987cb0e1e1e4c3e68637178623241188ddb8242371a409c6150c6a1f2c3928173102634643ba8ddb030a2e3a6eacdd51bcb185431a87cb0eea376e9cc88b31bb30f940124dd59a321a0c61086150c6a1f2c38788c927ba0484323945b171d37463e5877525de2eda6e7d2751bd137362d293d893eb18248a44937926e1d1c73e80da93e317f44a583370cdd22f632a86531179279e31882f4906b27c44fa840713cd0d8693a92dd05050bd6191883482830d840a082f49b8f0f7415b4ae595ca181241ac4ff09a620d425e4dc189f63bd26dfc4932852123a6a6cdbf1b76082c6a64dbf946e07cc52e4dbda38630c26ddc6151582090495b4db992c61e542ec4dab92c608f43ca91648eb709143ad4d958426365266bccd71425369e2d5859a990b10641e984b4981f0c6c64240b3869e4692058c0b301612b962fe8ae48deb00bc37a45b7860a303a19bc3370b6d1ee618387b887270a241c949038c8a240a686c05b231d0936030824c846f03a411b4707869e1c1a4c2c6451309023e158808e816302c46864cdd81da3372004c1bf0011024600e80908a53124c294494f852e253a62bd24d18ad36560f98ba29a9b0d645654a21938e2804510919f1415335e31b89f699a7334c21b80d71142335a572c6031a9a1ffa1c3c389070e2b926acc64516d23562086c16f021a351a6c5c6151489361609082b69a1f190c6874d7f8c2618545a5410d82e204340b7475b85121d6a6bed0011d1a10fc7fd4d798c2a18445ad47fb824e13ca37bc6f70ff525d628f8740920324044ba8e831f5d35ce323864514b9072e22f81ca9ab3190c3228b6a9aaf078c9004aaf955e346452547cf89f21f3a6aac1290b5d1f3e2fc87ce9aa3334c9a54abb860a303c5da836313d22aec6014d4d8a2e35326a7d3d3256d353619c86709a5b0d8c5404d2b82fe145c13648b3893e22ca694c70d0e3244ea24fc5e5093d349e323864515951f3e2ff85170f9e0db268dd42d253219b268bc0f5255533fe9e38cfe8b7f18ac18d831085830b041a783b287170e2c2df942a8d1b1a343a648799f7a141443c4835906a05c2687c645156d341e06292f099ff08e414e827a99ef17ac5104cf583c64e1a679d301024d33b698d8a9499d70a74467451b8c560e3428d4cdf8b5250aa03ad3c900ea456a66dc4f90cad33666249365185d20ee323883a823f047c1814cd7891e11ac6694cd582d605bc0269112950b3a445424cd3892613ec087c7b1021e13d2666c0c3241115be305856e997f05a417f8170994f007c21b4c7da4aa0c421c1c2a5070531be1c580da96df14840e984f49243036c27c89209643500c2398968825f0dc409744358a2a13bca02843523ad2c4e2398c7c95b30df48ef4abb804a276c5da497d8c861fa24a3c6430c8a31ba41dc645174520663228aa88f3f300c3308bf88e230dac88191d10f6a14141958173091d1016745840512f9093e3888b210e22093c5b74711928e0d645898b3a860b1c443cf918506090f1e9df825c860b1e7c38888510f3e1c44305883b09f63bd440c8cbd09aa4d2c0908305194e2ed453d8b3313d20f1c601483b8f3e1c4442887110f3e188c2bd891d09f6124c30584d526b614a441d843709e9247628f8e7303a2123a3cfcf790f3e333448e879f197e2b641098aba999b0df44794cc38c16451248ec91d0f3e00946609399166533063159403063615ec28f82c5190932fe05b87108f3f1e7c7bc4cbd8d06066265ac46f053523ce39085928f3f1e7c5da820f14c51e7e25d879f004a084c479479f89761c443cf8cb5004a1f143d7878d0f9645fc1078cbd281614149e48a78997b00949ee8bfa996b1a0c10789948f3f1e7c3884caf892e12da655d00f284e406a654cca9195610ec21c8ec2995742cc21f8ec699533b24862843d2169146e28d8670994f084c1824ca590760fd2515c2131455324e7db829a991b14743394843841e29da003c00710852c7e0038b1e9113001c4444b25800e2c9209bc007026d10160038404990f001c8dd4005800e0012355c0070d55) (ReplayFast.packedGroup 6 0x35544e2475f8eea4d344c8820b134d0be62c58211013a38d43af86150c661f2c387850b0eea41ec4db820b05f226a24dbc99925de26523afc6150c661f2c387850b0f921c644d28a1d0442082c95b85b5136d10b60948ed90a15084610880b701390846108842d0c721f2c8708ac2885b08446a78af90c2a18cc3e9878d22aa141456593988423082c2c58b870c661f2c10890e1146d08462c58b870c661f2c10890e11499084604e8d7b0b162e1c31987cb0e1e232409082110fa61e343e887530ebe168c1cd8e311a9e0adc1ee8d9508f64e1c8aa842d1d1206fc9064d958c8e29646c5c34917cd2b2e322864713ca2b2a57cc6390f9635ec8708af89af702742d1860909fe5034430846908ca4dcc2698d509adb3864123908896ab2e4c5aa4c9f804a327c6b684231af5093e0fd824f080e1bda6acd27525ba09e26abc6550505353e0128e309a0f40cc120907e927722cc49d46878bb61a1a24fc49f0f5d30b6683825e978f4f1c9894aefa5ba4f8496d49fb978e2bbc4fd8d5718593536052905f122534ae9e39314996b024c5764c8d8b9603aa32ec08713c2197258fcc7b163d197657e865c98df16eca058cb51fe526b61c68c6e8b930b142e48c8c93571ad46f782411c0d26a64d589ad25de26a2447c489111d34669ee8a9299db092c7478eff1205335e2d2893699034efc2f345c386fe170a61fc6131b1530961f58efa8e47078c3914bbb87620e042bd8bba97eb054428f84f697d7024c57a4be398be28540f18bde8d8b1b144d14bd981fa1212435c925091d1b1655a8a3914be29fc362824b01263ab212bc0d504ad204e24b886a82db382c0b68812975f2ebc60c487990f21c025eac10f086e4c0406b88a109e12f0e6118c39080e2fda39acb230e692ede32987e70ac2022463d4909925e24240014bad8c8e19145d64ba7a212464c33741fd8a3e07f23cdc79b0fb52c66309861118912c5e282874084df2c5c58c826e974342646a84b69a0be275a4a7cde71fee40847f49017201e377c210894e898f36b4a4a8425098d07e60fc80da847f036411f4b2d96d2435241ad0ab165a20d25b9d3b311812dae1ea912521cd2d666ee8b6b1ff52d4661e8c390b56310231bcc3d0c6e2e4258bcba117b20d645ac41fb96a207ec1b58b1716e52e7632191be96930f9c5a042d785ae09ea591c3e707ca30ca58acb4916460d741b18b1496d710847fe4b699c46108486d4b6398c6142462a4b55a62213c25a6c5a30ac12cde1f28c24965b0fa485449019202219a0b6c4250846424a0a5c14b02da3d0256fc2411b492a5e54b8a7895ab0fa498d4abba21e1622557c5a30aa7154c2b049018486240254bc509150127b64f68de8944313fc8964a0ba0a6413420f905893db40dc211903a93cf47c49c783b293c3504c5d3902e93a701541fb49b387e203aa4a1ca9f151233b4559492b927e24ac8874927a10642042108e02851f0a3c14b829520e5161e2c38926821b04341d845818b020a6a49dce35151d24ae2c083d4924f37cc6f6841f1bdd161e2c38425084641222c3c58720a1245601c8037000520e681189152055204e702841f1c0d07ae07381ea8d8b2a642038ab08bd31b142f494971c2d201e94b93a304f914c629890b68f9b13e449347c78c323d1231bc24b15d917a6a35841f1c2115265a28a8b044230da298ce19084242fa297c7c10f2e0fa42ad85e927950e961f283a48a0f3e1c6f3413987de04e415b436d8a3618ac27c89230a2e0db446a846d086e249c017818a88fb124c6df83cb09e90bde1238d0c813b0bdc04e43e3959e1f1c8ee409d9dda027459682f5138e2d545a681e319021f4c3c69387166d0bde776809d16d215246ac91ee85eb3bb404e82f516d22dac5a68eb7168a478c3e5877525de2cda17aceed013a2d3430986330f961dd459b82f525de2d1217aceed013a2d3459b8b55026a184c31987d30f1a1f443a991550a0a14245b582b728160f7487d8b62835f4dcc49392eb0bf634aa091caeb15e64bbc56f409d9a320274105861505a647ac0d78123134204a4545412385a618548f5812113ce048a04ecd1905a6185404e91eb024206bc0918631136604a417a8aea835f346404e861505ee18d43e587c90faa1c9438c873d1a9a048c169861505ee47ac0908eb70a020d3440981ae85ef048c68c8615179a3adc5e18dd10c65048e0918d19013a185431a87cb0faa1cf43e487190e4a353456a820b14dd048e68c809d0c2a18d416991eb02421f2c3af870f03320f8c3e9878d27320bdc105812308fa346404e86150c6a1f2c16991eb02421d7c1f193990fa61e3417b820b134111f62858a8a824734641698615013a47ac09086350f961f4c3c681990ebe0f8c9cc82f704160adc1ee80251a32185431a87d10ea6048c2c58aaf154243ec54b42f795f20bdc4d943e395aa2f544f085eb1786024c15b83dd28422eda091c61507c618d43e5870f013a346416991eb0242048c23e85071426142c8188c308a0f0b4c30a91eb024218d43e5870f042626cc285903115d511f623e82d30c2a24ac8f5447d8c2a18d43e587250f921c643ea873d1a99048e68c809d07c611f40cc812288fb185431a87d50e7a1f2c3928d951a4e4e621f1cd1907c62f72205c6350f961f343c9823087c7346404e8f2a8413083c4d0409d8c2a)))) (q (q (ReplayFast.packedGroup 6 0x10846b1421199d60c6209cc21102721a2403a8211027218c421a85a505924f3c3a5801107020dfc35586290b2510d603a8139086a066424f820f187e146a24fc1991afe127a28dcd7323dd127e41d91ee886b08442ea81398272084421a848b86fa1cba21ac631042204e403a849f0c6201d424581ad103e1bc41d78b3501ee4a1421a872107063fca245c48b093f16ec2c9448ba79e0b242d28b3513ae120460288f2875f0ddc39741398272083c1098a2f146e19149ee4139842201d409c83af0b9e20ec68c883b23de184423ec20b15fd0ebe1a48ad8827301d41088139075e296c9f88a48875f01d41d7861511c50ebe03a91ef04160eba09cc3770e421bbc6bc847d02722064718447d8c160ddc6fc8349030e13ec2e483b2827318cc3e5870f041604e221ac6310b2510062e68672875f191c56442f593a22e2c7968b94842338d41088d0f05e9084603a820f128e084217cca8f09162ada17ad3dd153508469ee8c4e83f33a2c280843503f1080e1a782c923510626556817f84162c1209ccae7135e142c55f4133a20a057c25e40cf87ce2cda056cfb7158d0236044808d09e502a61a8945080eb162c03a9383042202b43158075015225ac37a93e9027231ec5db856f07da2f2a054c0ad04220e2c2d1862b00ea182437a857b28a202a45db87e7003204cc0bf81a301b601e402b40a9815a08441c580cf20f618ac2bd83dd047218c420d84d901524b742eb8c9f1c6102a606786390fa21d4c3e580750332207405483ae819f01d405682110c56146c43f851717dd02b62a4807580ea084405680cf05f2168c0c48075042202b406782f9024616d403a4189955e15842a8823282470fbc1f684a90c5618245e5855d0c09033e315860905ba26c42498db10ade47d458f855107de08ca056c0750b460bd43798e35015a033c1ee8561155e15448f789890465033e37986330fa61e3409187d10ea63f6c63a8c1721f63192056c0ad00ea06242d185610bfe033a0c4c07507da0fbc2d1841709fe182410893e9031231ec019837904050c3626985b4846704dc15b4189831211f2101c2dd09a613fc249847d0ade0cd41018233061a233c0b74123988e2f446008cf5140902a63ba849e80eb048c304821100ea100421480a90c8e19145c741238c12084403a84010852048c30986330f961dd49b28e310c8e19143ef4123903a048a214c34b161e43d426f8ef488031bcc20043af97122dfc5c68a55080e1ad421441238bd6273a054d1ef0c2618444ff911d183d01d61d780a905ea084431586391c6248843e587d30c8a1cf43ba878d0246082c5508a6f00ea26821d7c0a906da0842054c0a905ea1fe471885db0a6102a605482f50c12168c1d7856119b613e41ec833306a914c68f78dd9167d10068f78e350c8a33dc59f40a9875e08442d1907b0ac218042fc80a9080231f49be93930472203c062937488030ebc05482110b46158431886bf09b215442fc86010bfe353c29880eb112e4c948eb92d309ee13bc0448655080205544508bc70631100602b909118f502a62d183af0ac217e43008211015231f4407907b272617649e382f50bfe15448a68d4d0de618cc27c87cb09de1dd429a88ea815308441d785a30ac235344598057127602a42d185610bfe15443798d4d0c1218cc66d84f917aa1f9c3e583350eea100249dc15702c64dc2200cafd127502a62d185610bf2180420080a902aa0c6249dc6f31fb6048a459c3af20f60bd42d185610bf218042ff860919b613e43f393bb16ea2c7a3fcc6390f961f543ba873d0ff10ebe1ee86f30c661f2c3ba83af11662cfa475cafd21c2048a3fcce35127622cc4fd47c981b2462a3afc5ff0ff116d66a8934b26b60f2c66942fb86a246a217ac58b05e9044e0898a7c85eb0bd410885b505f6168c6c580ad815a38c217dc2f505920bd410885b505f61bcc05691ee8153158440780a88b6b17344b4437b8c12336a17dc2f504224dbc83d93a085eb162c17a42f991d638c217ac2f905ea084460782f90422168c2da83b706f61d7c1da82fb06f21f2217dc609169a22f42ff860102ae0bea3e4c609096212a40b3855d25351d7e17c82110b4616d41bd85f9169a12c41bc941b076915e629092d313810dee10882f90b6a48c41bd8d5085f318c410882f90b6a0d442bc809685f3084417c85a7069e09ec18d907b023a1c1e1b88e4885f308442da837b181e0be43048b4d0bfe18042fc82fb25be1f9c1db42f98c6208442da837b20f6097417c84d9127a2bf469383af8de647ba1bdc34906e20eba1bcd10515dd0c1e1b8872e85f30be42d183070c1208442b086010bf20de42ff84f907b24b7c18d82fa86f30d248f94307860e0be61a882f8860f084460785a316d24b6c42385a30422182418d8cdb069244dc1bd83b502ce062c1bc830706164b2400c92bd1eaa26e22f0c37d076116d618d821085eb0d444b5421184223e6417a45498c62025a17cc5a313e90846108858b05f24b0c2a48fdb1689152604e85e10b16084417c92c30c661f2438c8eed0a9216d495b45e18b16084417c92c30c661f2c2f0820b21c22a2a2f0d0e115d50be610882f90b1641ec04e85e1035a09242f589c7138a152c30886330e0e1cbc3e583770f4a369c4e545e185f2162c2f08c2702520f944de45e18ebe1f2c31985e10c22) (ReplayFast.packedGroup 6 0x286c2648c6103c61c8c1d081730e6e1cec387878d23ba21ac3fc44c986de2ac2156c4c914362ac41568c7704062f94323836f18c2078c4ed835721ca1414295847b182113265588353055a31dc1018be507160dec1ab942b21ca16f428f8cd686f7191c324872d221a4a3c158824900cd0ab632c8b19055a3d7c04b8c68855b080c5f2835d06f64a3c39682ad06de31821bdc37b056209241318b0900ce2c621bdc20317ca0d7496042ad84062f943fa82ad18a10dbe2d2820317ca0dbc1ab88eb0b5213241a5861518ee0d8c5b282dd18e60cfc124898506f631a230ac4c90b4a0d2c1b783570a2e19c42f88cda89930dbc1ab820317ca2ea41ac835d16ca26ec63b436f8cc630e41b7881d17522c7c59b8a1a86df198c61c8615143613241b786ff0cd643d46398b650252191476a46ff98ee198c401461589920d2c2d2836f0cc625fc30a86ff100631da37fc66b02fa1bfa264cba90c8e1fbc1a985010fb619248e8871709911fbe3318c3914362c7c5d446638b4a182c27f88e50a9a0c321b7c5a511d6274c61c860b09fe23945d485a906de1c343f7436fa20647441b78173091e124c3ff85050cc631da4e9cc11166e286c475849d02522c7c5d48b550c1234f4663886d02be058c4e9942d16592d561a58b3f8b4a336a59bc3530a024d642c94b199436080c5f2864716270f8c32448eb8b2620745d486090c8e44842a691dd024240c43fc481d8b4a0d2c40e807b19b520762d2834b082e30e42ec847518220f9447587790ec63e7c22448038c861eec3bb88ea840725fc558881d17520b242d28b3704062cd44018c6113ae12045f84803903a2ea459b8ab118222c6450d837718ee190c4018b12840720745d48b3704062d941bb8c770c36190c1ab85a90fd12cde3978ab0903b2ac440e85a7069e2cdc5f38c38966f2c6450d8b1f825207d46284b19956220742d3860901512c4e05b8c38903b20746344b0b8c8a31ca101c20315632c241058ab0960f190c6d94b0581ce49c257ccd2d148126ce4d98304939327240948b468d431a841038de080cf16940334aef81064aca424c84903612bae56d808703612b9684582691d992b668518acb9556082c5814ac1a6522b02097c31d025d2b1e1568842958714244214a778c360bcc97d87b483cb07941564a0f941e0472117c36b045d210e4218bf914ee2fec01285911c022ffa53bca770b16083c5fc4a3f9b2209046c643e38e7a1c5c39683e2947b36dc6794a2b98322ee41ae8b84941f1cbc19142ed82060bb2108c5f90c0208449b8407781ce01da502c5a30ac2441496e85d888db168c7a38437260211b433949fb982230642d58c14872701840428455239108a60f7824107260a2411449f583de0e4c1208f0490a7214c80f820b15a50a461538290862f0c5c573425b8332096a4f8c20f145527460c294510bee44ba466c3eb1fa104de32a83d3169e2d9459c8407149e0d3c19183530ca6164c09b88cd206e26c43988db8919b090c1208e1325ba420a09bcb4f16ca101c1a783230ca623342a98561216215441f28b47026e22f24e7c7310aa5272e649912a938f0314061838e938b15f49d149c18b220c124dec6bb0e86131422d8b990db526e601e80711dd2039c7f349b78482414a1eac3d51a35248e51e8a3e85370a6c66789228523453c148827c9363207c4b18278935f031495847958d6e1e548a749a99d8a364c2108ec2934f117c22e90c093134a5c9d1866c9277106485f492388de14f231bc9f9178618dc65a8eac924324fc20d93a3276d03964848905083e03947dd80e51d0a3c1a02bc0570ac1154e2d38552892f17fc7d684968eab1d543e248f387ca4a52407c5090e9d02462d1880f012208e21e9d29726c610641e984ee91d7304462892ef1871166e507859a8e9f1864380874f1e89233e23d874a8fe739b43f9405780ae31ea459c60316a922860b9888b86962c3a40ec20f1561206650f812918791fe661c812914351f9e0948a8c8fbf2bb409489b48bc30d3c2f047d18a1218649b587ea8f47083c1098a36823f189c303811f061d1e6632190ee8ea7194c1db47458e8a45621d3c3e9074d1a961f386a50aed1d2e3218b0a874f101c30e913912f61de428287a1074e19b22f2c5e50ab518ce30b84070a1225ea2f2c5e50c661e6237ac47b2635177631585dc8a630fac29846f3975e31da344cdb51df6084c583468796c631e21d3c5a9074d18ce3bd87a28c6309546fb46158bee45222eec38512dd176e045888a8bab013c1fb45c986ee05f49018b130cdd03c607880e91c2d170628e85c128110c6618c8d6a89934774264836e8b7f04a44d045bb84a6036a205c39b01390bd61eb813900ea0bd42dd840b0c2647bc31a86450fa61e3462e8a1319ea302a205c07502720f5c17a85bb081638d462189fd189e456c1ab8c4b0c8a47bc3908b188b772f249ee864517b90bd62a482f527ba16ea17ac3d700ea191c17a89468b7738d41eb807506da313a17ac62b07ae01d449185bb05e9102e39b87390d0e1eba1ebc3d7041e102c1f58eed15150f5e1eb8ddb081516ee30584930f9e2b922dac5630b25152609c809c8817102c2ee85db27a914c61f38bf28a3707fc4f8449f89f636fa21ac08912410b0605f82c0870313e42a041cb8532072a1bfc37d0b7d0b1e30c82c68633)) (q (ReplayFast.packedGroup 6 0x4d481a819f03233a6c000843d264a26bc643903882f340f401b84d882df0b4c69488c8826b40f401b84d9022f16441f841118bae4c5204ad2db02dd00de81e84b1206a00dc81d8001026a01de9558802806f00dc81a80772072000409a92ab087a3a6a03bc001235d00de258903c800b105481b400180023a6c0798de901ea001481f8fdf006e40ec3f79315112201da002c1df0fde00dc81d8fdf0012001481a80951bd226e401e868f0d8e06ac7e08111087e23b40bc8e9a8223064474d8fdf03563f040c78f1d03be044400290350aea00dc08b903b087240e41e8876f0ead06ae0029035006e40ec27587fe8323001481a80371fbe40ec29587fe822f001481a80372076207408b8fc1031a001481a81df1fbe00243f78037207637a44dc803d087e1a3c4768e9b0d8e05e607a9027073a40cc3dc817702163dda08bc005206a077c7ef80090c0217f430187ef006e40ec06e80c51a2602546f4805b137210fc3498e9b01ea026c813833d09d6409481c844d12bd0256002835b206900160ef8fdf00121fbc01b903b01ba00146f480f901e6013c8138e9b00fe40f4949903700c2113c08b819102c23c740d5803f02f2025434d85810f1e40cc14681b1208106467ef80051bd2013c0798e9b207a045c07c902703be1fbc01b903b01ba030c06281910f720ce47bb8fc10d3e1c8a0c8d0271fbe40cc1da89d8822f06340c881951f823c742588e6e815710ec1e59038801306f40dd90330f723dda002cfdf022e3ddc0dd806b00b6077c01b903b01ba4a4c81b844f001203d481380ab0d26257c81281ff066e021404090391f82046c002433783be01ac7ef9293206e002407a902700b6045c7bb81bb006e40ec22780dd01561a4c4af902508a20cdc81940ab80d600dc055903a88a301ac7ef9293206e002407a9027006e40ec227805b19ba1a3c055411780d6016c7ef81df0fde00dc81d80dd01861ee408b815120660b7c1328f1d00724a4c03890370d1e113c00480f5000a409c81c808519b909960ab903c82f3077c30085fd0c060314689826104ca0cf4812400182f200021adc0f308a23a6a11ac43f2069077e00081df1d3605e601b903b087640e421f88092069002674d8de9006e1fbc00480ff0d961b8415880df0d1e01fc01b903b089e018406e843b207213ac7e081910372079c0bc878f06b64b020efc235206e00dc81d80f301ea02ac01b903b000208d481b8575206a113c3f780dd0d1e1a5c34c870b0ee211fc2918fdf01ea409c07980372076113c03087ef01ba160481986152082077c81c86cf00ea164478f41df851a018497981df262a37fa30ac66b199916061ab839d19ba0ed447a457581e637a481b87ef01ba00f4038868f0d2600dc81d8fdf01ea409c227806101ba344c21c903909d63f0404081b919ba01cc4af9033208215d481242358002031c689823488a300dc21f903a846b160494b4001800200dc81d903f0a4a3f7a000c0372076000474d888b006e40ec063843f23f640d2004c7ef0d26037a000c001206e40fc07a80f3006e40ec00480ab9bd24c5411a40098d321dc43f780372076114406e847e800340fc000800920720f440558e9b01ea1852055d03f0002002481c83d1015637a407c8615a04e0a346729040815700dc81d84510fde037495c87ef01bd002601b903b08a21fbc004876b0d2602ac81380f501f2185474d40ab806e40ec1469041015624ca004c7ef006e40ec21d8e9b01ea1c148134001806e40ec81f845111123a6c07980f5204e22bc6f48fdf006e40ec3f780dd00b61dac3b486930012000403848af8fde00dc382903a911710ec81c4889806e40ec435c43b223e40e23f7c7ef018e21ac93e903490d700dc81d84251bd220760798803887e3a6a3ffc43920711fbe01b903b13da40dc20f903501e61fbc74d47f982b63dda2bac33709ce15d494047ef806e40ec063843b23f640e2391c04f087640e41e582f107e612c478e452b832214aa01bc0370dff172c820452b89d63f0222ec43d2069023e4de81571eed00de07d8de901ee3a6c01b80dd011e1bfc47080710dfe40dc22e8723207e03f4813828d01f637a402d80f71d3601fc7ef80dd0d1e14ac3c781b91f811bfe047903501ee1bfc74d47239fbe06fc07b8e9b01f637a422f80fd204e023c81a805b1c121a4c30a88e10dff447c331c43d2071185606f8de88a57023c81a80f71d3610f42759038811f40f420a903708ba03f4813828d0b5203ec07b8e9b01ba023c03f8de9006e4c54686408f9fbe03dc74d80fd204e03ec0628d13037e06f40dc81bb207e40cc7e08f770a6a13ac9bc8ccd09be13a41858157070a4b7c58e88c5011e22bc98a8a368887188c13e92ad0cdd0dbe1078a58855b50f44444203984602e45cb417d84062f941568ba902fa286c558836f1872132463081e30ff2065c0b9844316ca2c2c76a4443a872222c1ab930913b50dbe3058ab1055a37045d4417d855a2ea41b781990b4a31cc0be8c77197a30e4221860918d20fec3cb8e4688870ab442c8ba882fb0ab45d4852b02fa0dbc1a6897f0332169422185f100f62af435580c7126d110e1b782ad08862ea2295c36f055a2ea42fb844286df14041568ba9069a0dbc9ac8b09042631a2156c52b04062f9455882ad16ca0d641bd452b84062f941568b6506b2) (q (ReplayFast.packedGroup 6 0x3c741558051182637a2010c06f2072010c002c077004201bc81c8005206a00dc78e8047001206fc21e8e9b012a40dc0a98393238e1a4c1f280710a4e01446f440958002344c887801f1bc64a140508dd3229101de01b8f1d000a40d402380951f8204140c780770259025681e8005206a01bc81c8d13012a10f474d810701ce03b46f490270096372c198827501a1041e04a903d020e3ddc0ad903d0a6e008401b8f1d000a40d4023806f2072002422b81bf0a0a02146f4805b23921a4c03884ef11c212648874107812a148c01080371e3a001481a804700de40e40048457037e0214000810316f210f4354818d1d36131481b9129221d03460d186ea812b40f401080371e3a001481a804700de40e40048457037e021406881071d36042c04a8de900b64724349807111c2118c20d858f09b1042e0738dce820f001481a806f0cc5034601b82b6812b40f4037903924ea3a6c0ad80d080ef332c2864051812a002201cc15b207900862eb85cb02f1001601b8005220a059a002c005220a37a40108fc101ce016c028806f2072002422b81bf010a105481b8077080e00e458291e10a121e142e585b9208101de88280211f8200e40379039078244146f480e700b6002422b81bf010a0e4c35386af238e1d643c384130866144c2d586fe8073073c0448001050a036c2339041051a01da010cde901ce00dc78e805b00a201bc81c800908ae06fc04281c30a1a1b3436380bd0dba079c1598076800b40f40838fc1011200140e7814f00de40e40048457006e3c74000805b0072039c038868f0e861cfc010828501b6119c2319041206e0f0445585ad0865001600480371e3a3ddc0858de90072039c038868f137a0012085c10b1085041e81e8009006e3c7408285730a1a37a436591b702b63ddc36d800480a300dc78e818d032a1cc474d4009a07a40fc0a38009020e037c02889ec822b1f8c66e8702820f40fc000849080a349d474d4009a07e000424880371e3a40fc0bb8de90072039c038868f0d8e1aec349805100de40e40a3903708aa018404280df1d36014c0048f77020606ec0a1878f026a074c0ec8fc120660da49334009a07e014406f8e9b00a6021c4218147206e01bc81c8455078200dc78e81771bd200e407380710d1e1d0c207861d0d26018404280011a2634540eb8135037200240de8fc1206604549bc8adb061641041e68565006607b433a8107021248942044135810e01bc81c845500c20214000878f050a04d406d902708e6410457793ad204905de0bb805082a703840738dcf1d350146000805108ca121481a806f207214d40214051a06a01bc028414780de40e40009293206a010c2378535090901be88f81471d363f7c06f806f2079053e0ad8de8828f054c6f48b2b1056053c01b84eb09fa051a0a9c1532076069c81a814f1fbe00dc78e8ee90d1e1b1c275850d1f81053e7ef8153207603bc0d39035207e06fc292819303d206344158de9084a053a0c9c193034e40d437086931dd237a48e3903f012a1d220d5c82b0a9a2caa0d3c1a71d36037c0a9d03d223e054a0d3c0530002028496a83cb07e6088c36741a1890a067e27f83f08327447c81b40dfa07608d406f817780024b6a06fd03b006e3c746f4817701be1a3c34c843b0d8e1dc481c8193207e13ac7e0850d1fbd064e3f28fde82ef40ec43589ec82a701bc7ef40d19eee034422e810b9eee00dc20a816b206e12fca4340d1806e3c74081805d032a00fc0428e1f0d7a449c359812d087a127481a804f07e60ee4350801480df40dc23080011a2603440378de9097e121481f81771d36012c8de854d105501be23080371e3a0004073806f0d2a1b8c085818d032a3a6c65380a08217118400084850a4614d40f481bf207d01be01b8f1d00d6044403740d1806e3c747e08105031e06e408580d11bd2039c01b8f1d1f8206e40c78461000248540f440d19f82118401b8001097e121481f853702a63a6c02580d101410646076924a82ef148c7ef807f08b6018401b8f1d000206fc070819524e207a414286e1190e46dc0e78f77098a42720a9c0371e3a148c08281c503263f7c376810b8dbe1b240bb40ab9eee040c36d4095898a1fe481e408f88760fcc0298e9a80a31ffc81d4043887240ea01bd03d006e010c90e90348087010c74d80510cc501de2eb902680a3447c01b40438002010c9554037806e40ec02890350962014481a804300024bc4a2180ab1d3500de0218037206a12c44234037806e3f7c29a903f02c237a40739037084200f4038808f0d1d014603b80439a2600dc0218e9b000201441804043812a3f040d08043206a00dc280903d0962064204acfdf012a37a40219035006e148c37686e10d2646dc06f8153207a00dc2588535288640fc0ab83c91eee40dc08586da82a7501494989ec812b010c81a800102c2054c04a4191a6b20fc20bcd041051a409a021c03704ca3ddc021818d0a4610fc81d8fdf0376389c2eb8269204d053e3f280ef0ed61a4c46b4135800201cc145904115b640ca03bc00100ed00de0a78001207a058409a803710da055c7bb8179221e40dc4708843098a4e9c81f4179829e000409a92ab206a200c81d414f82f204d481a81912076200c00081a7033e053a0c8c179000206ac0c881a7029f06a40a79276832304d40c890348357) (ReplayFast.packedGroup 6 0x2324386853b22064f6a16cc24b09ae38ba159c24b064216440f9947d13e10a6e18282698b22092e53f802500ea0c147198a8083cb301c60c8b8513de2ee40f181e4844f2cec0f985911672009471941f3a66e07cc5da84bb0b0630320f9c26903e6102c60641f383e62e042d2824b044e27a2125c1f317020d2c3038269166616941258cdb1805092e12585b684d307cc5c082dd069616dc1348c090c2e302c2d5854b05360d5c19f824912050a6e2db80250fd109a62c7891083e70a6c0f98b3304d20acc5da426994f60b642db835d04160dec56e41f38b6e0dac0f98bb504d21c6c392928f049206b499b42698b6e0c0414d41f385b20a6c18585b705b21fb43fa87250e7a43fc8ff81f304d10c2e2db8dd70a0a26043cf42d9853616dc4f482d9176a0f8c3fa830d06162cca186c5b727e62b1c601430b8b6e0b645da89e907c61fd414d8dd70a0a0c2c7b38121088e2172185c1e3110e300a16cc2d905350c061b5858f181218b453d42d9a66e0acc16486f1035a29ec93a881f06424c52159c31d14f6163c1058add05570b2437881ad24ea34aa14dcc0d05ea303414d813917690a6e2db8c0d0c1e18d43ea873d0f961c941ae900523fe2b04134c2490562019c56e424b9586155211ad25d16ad0476110811d0d6e0002111c4af07e1079e18e85e0838b0e343a341af825201420c9cf370c7e3d4a0c4c189032601d45cf41938b2206220c7c63f1c0506261b78b9a830f2fac501408d89f20232065c47b08924fec2bb40a3903e09ea046c5170a76145ca0584d700ab164c021c6090b46336c0d7859100864c7428b887f0f9e0db424084830b9628143e6867326f20ccc0e88c05283a4362021c59100ea162c26481af0c12168c66d84f90362023402a80a3175e053c13280430b564c24065834f1dea28ac3f440cb84162b82051c5910b1601d426481b1012206bc0468043814606c49848c411846010c61e40a387ca095a048c59100ea4c242c584c9182a27ec2a5879b0ad9015603a85910b1613240d8805500ea16442c581af061a279428281c480ab18242d18cdb00ea06bc2c8858b099202349848055080e2ebc0a78091012b082c57a409184c20d3c88d8b13179d015627c81af0c12024403a859100aa168c0d7858b0992023427c83d31a9a2c44049830d0b2201d455c86090b46336c1a48bed10c20ad46cb405580ea164402a8ab5012a082c5864095835e182427c80919dea0c3202ac58b00ea164426481b10a9616ac2b687a10fe21e743d284f900aa21e2046c1b1143e27bc5118a031e8a1e743ba87a525de3ef44fc842f162e1d3a02ac58b00ea164426481af09f2168c30485fb0bfe180c14d808d0ac20de402a8095143e288c4d181790b56173411a8e3a80ab02342c8858b00ea13242d185ff0ac20de4048849909261654029805520f609a430184f90c1217ec14d849b035e336c0c484e90a7a12042e585d7031e028c96b843506660aba051c58b00ea1644264860309f218242fd829b011a17fc24c84930b2a168c2b0805306f2024466d849b20f601540d7818909d214f42eb818f07ba121c9848187044502462ff8499092616542d1856100a6015483d860309f218242fd829b0936162c2c881af00ea336c77a895b031213a40c5853d01aa175c3eb408d8bfe168c2b084990926165402a858b035e126c048824b0bb212045b484f9011a14ec28c94110196064c6a680750b2211d45029309014613220c9c5a320f621c43988560811b162c24980910b46092c2ec93c7093209a424d81af09f2182429a84f3011a3bd474381e6811b13e42c584930122168c12585d90a6a02342c884750bfe281424c849b00ea4c2426481af1a9a165405180550ac1028e2d1805707ba0a6405193f903250a6657687df16ed07160e28c18835f06bc142c591012d06be2d1860919b60d447f684f9263a145c43f8481122e06ba134c4f92602475c29e4265982a101c62a425782522dda125c58b20f64e4a11ac24320ad08be1f2884284474f2c31b41f1a4ea32a2048c29d0121079e11c89cf04f1077e570820b14fd075e2a5859b0ad9073e6fd824720c107164fd8b9c8363185c30e8c58834f422c1238e1c832727e450180950749063e0bc8189066a095c0c541899202053c48240a395c227bc0498bf70b46054c0514179934602544d5417786ea514a0a9c01b005e16520a7c17d1532101c53f414791c628941098a48828744f40c441358abe2bdc0f18852825b2fb463381e31445042e0c284fd1dea07342fb857b068246941c3400586a209fc46582550009041e30c85090912190c87793f50e961f145ce87eb037a03bc3c184530532085c26641058fe6467a06fc34904a60dcc1a140d183c64c6431c835712721f4a055c22100010256501840713dd023e88b801b009a01de6a3816a80e351d470e406f89be43d2028cf130b2230a43228c2b23de184c60d40378a9616ac01b40438f363d1201cc58f0f2900de12582d9045d00863738ff8801311cc0f8400586763922000cfdf006e3c740008009037e001481d80df01de149474d8021206a4bc40c681e90dc246dc0219037007202aa021c0052076037c74d8021206a00049788053237a0d4c03790390792023c1fa8503098500e60029037008600e44f6404380de40e41e08693238e001481d80ef006e))))) (q (q (q (ReplayFast.packedGroup 6 0x101416c83438c0e068c0d28d890cad0b66311808500fe020c5d38eae845f01fc041831f1d51001e2809357000d07f67538ef10ad63b92003c005000e362497a4007869a4fcc4c08505000e020404188851126220443e86212702023445441e790fa186c9c041cd91a622b4478930d109d001e109820b008621a2002c007000a026e26b8036800b001c0f38d891306001c97c87ab0136228c00282d91281026e1068874800b001441e808100fe4bfa002c98303fa0734003850106a208bc4b892f90f5a1cb498588ef06ea0dcc06085a5059217dc0028bd30136501457585d8845f010c00341fd9146001c10981e7808625c20e6c72f114603261058874800f020403f80070192181c01b81cd09aa252448c80511b1202a4416897922a24bba0e6c1cd0c0e079c6c484e5015207f4420882705ee206a0fec4fd09f620820f3c3491b122f9c0f3894506421f4449841e7810201fc09489790daa1ddc2539365045d07360428083030223a471f859111bd060604080831c85037e2c688328193073441e84fd13060324477930b0e521ea497c818112e103260e6883d09fa0d440038081010a06640c280df01661b443fd85f719e2392c23580c8839b001c4c68643010201fc0e688a30c921f1471e86d90eca25040cd81e71b090736003898d0c86019405b894080cb020403f8e3c800f020403f8065000e23bc98587290e561d8c36b81cd107a25e40cd8d891282048415b81e70c1613ec89688a283cf0f740428fb8839b001c477930b0e521ea40e6897125f2260a0e6c3510c12103a003c34906ee19e44a981e7107a06140e6933503fa0d0c3378677000d079e040807f1b122f9c4a08129213625e2032c1e7082a10cc311808100fe460c032840b26161cac36b89790416217a205c6232306020403f88d9025225e48a8840a8867082c40544158c0e0d44207cd8928a1079e6c486230c0e01f405481e7081e20420f3d185010201fc20a819b03ce1b5220ac62300fa04a4446840f86420d3c5dd41e78eee451c46482e90bda128445b81e71119102e190923711b210269b288dc880b13f49ab43f58ad627d21f9c9ef16722ee460c8555180d00861c8802087ab0c8c65443d38ca20b5c3288c2d20dd011e5ac8ffb1bba3c3c7f780470eb50f2e53889a303c62a8a1e4d08321560e747fe4071848601c21e0caaf04710e6631881988727331432b404f897a013c657436f8c0e188c1ea41f58416083c4e681f515cd08fe30e8621149506ae87e895d0d6e2c9a08ec20f06dd00de1908591006e24d488c916d07260e640f981ab047e04741e0423f955a2a4c11f8a9c8783164401b916d0796051a1ccc393006e44641dc820f07322a6c3528aa48733083c01b8393077215141e08a9115420e643e343c1842651f4517880f146d0ee61078012847f203c55441ab96962d845a9880f16b905c687890f70ad64162047c419083600c411f40378b2224d40b88935006e51f451a4037926a45b41e0820f011e00dc49a935b1dc63362047c935011e16440d583b1931e2bfa0d5c591126a05c6105810d84262a9a047c59107e20d3c047834f26a612cc0b8407798a62d9c2cc8c3a806f06ac01b8935223201dc086822680ef06ac03b8935006e1644544820f185d01de1c981ab00ee00dc49a8129021a27ac17b81ae844f28740948c3a835f06bc5044077806e048449a822700ee307a113c935006e04a408689fe8357048403b408fa5ba0eda01bc12100ee089c0d58935223245b401b83c9151d00de01b83b1006e04848b6808f02e100de0d5822722da24d41dc800104420d241a78a55145a00dc54542278252089c0d59119079604344d243cb926a45b41e4c22100020ee635b89630769089e113839389f2076a113c129044e0e4c086859113f90e4e1078999021b45b40864227844e004c2c8820f03e5089e094916d0b22089c1c9810d86a2479c086808f876e03e40474393940e083c4cd422787ca18ca0d5c121035601de2c886410bf612e441f84b70caa01da0d5c59122da089c5a08b31126a2d0c59e81210c0e0fc41f386a500a210144df839326f205c40d5892e844f16448b683f1044e29141078b4a844f16441dc8935223245b41138a4b0783083c5ad42278782089c16dc54505b50f0609483c11386101417b8b5287830fa485b43b9a23245b42c88b61041e29421c9c12102d50e1e09489c280ef45b403b83b086f33adc17a436f84162bc21b6d1dd03110dae5fe80db0cde0a7c2ec43698a86091c56f435b94de26840f18aa0867b14947cb43378486385a198d3150bd2004a18ed4af0ef10c36169836328c2090453b430ba4da10da180c12919ea0f94a414191837a064217bc3e50de909a62fc826885b3182c51041b18c2206c201dc03b05ed0b06045865c856718a4637429b8c861a32099c165026509a62f9875e84970d4c66b41418c4205020f0c0c30581076e26b93f30a8214ec5b9911319aa006c71040138496076c26a8a530025076e421802514ea1224134910703e5004e009829b10862a5c53c82b314c62654048c0250fed004e14d8a810566298c4ca824b10ae216c9f98a4115f2186c16c8a750252142c7b3816f0e1a1c3c0ed81e122061cdc3da900d073e117c14b80732322004c109809103e50b6614d82b314c6092c9f98af91482135c54084ff05b2) (ReplayFast.packedGroup 6 0x1e2e185c101b5001600380c9000e001403e92f8800f001400380650016261c8f187cb0da625b4021896126060a1441b4065800a019403ed1010f4d0196002800b00ca20cc322858b1c6625da032c08501060202005c005000e0e6c04e80850106002c3e587250f4a02c4419807d070a0194040c54b0b3d01f6058883300161f2c3d28725000a001c1cd809d0102019466f807c81030204058883300161f2c3d28005000e0e6c04e862b008650ac2d48f2900fa20dc068896080fb0214041807c810302c4419800b0f961e943928005000e0e6c04e8085010625b4040854b070a337c2d040b180161f2c3928005000e0e6c04e8721070a162c0404007800e04e40024081a616237a03fc4dd024d01f62a585a080cb4c2c474400780ca001c47f406580ea0012005c6390009001e1078854800b00140038845000a001c005820f0b22226a003c00b0b22084c1058868800b0604002808100fe001c06f806511a60d2c05888f712f204a43ee4065800e01f400580652606078c36c86d70f221cec1d08357124a39ca03ec00b00ca023406f8007010201fc03e87150dae25e4028848d033501f604688c90a161234028406581be001c032800b000a243c0c1807d12cd060e98186d5228e23242858121088e251206fc06501be0604478834b000a243c003807d12ce4c0c05886d5128a1ddc094936512b101f60c0806511e20d2c0058d8900f9037e0c0800b0c0e023406f8189085222fa06fc00b0302181c6c480df09f6239442888ac81bf001c0c0800501be234c46c930302521b543bb840881bf001c6c4800b0c0e00141a588e500de22c445b930302521b543bb9365117501be0378b0e816336245f34007800e002c2c78085010620cc7bd883680fb13e493b4065800a02040418065016201f44748907268a1cac36b930312c2010c4b680c9841e21ba03ec0c900ca0214041930b00fa38fc46f407d80ca0324985800511a602c4321804300fa0622064c00b010a020c39487a91e7e096a058c00b000e0214041883701621ca43d492f91e7e037c41740b1800e00140408083102a4d1440b406580ca0d2c321800b000e02c441b935309f201f44b040b18696190c058800b000e020403f935309f213ec4168e3d00a102c600386430016021403e88270a12227412d407da6664c0a032c34b0c86001c002808100fe205c2d28be71c7a23da005c007107a0014485800b12ca4c0c36c89830c8a1922005c04312e2002c10988a28017002c4a0860b09f202040418ef51c8623ba005c08d131a190c00380651079001e003800b1146001c0c6895b010a020c4c18e3f16f625c2005c0c9000f001400384050332060c058800b00fa10140e6831f0102021403f80831d8e3f5483481a5209e42b41ae81fc839b02c4313800b00fa10140428083110207341ab831f20d237147ff8311073a07fc9aa9084839b020404281cd063e3f520e6c08501060734902904f20ca0ad442741cd810a0c7c85640b1801601f4040808500fe0e4405881cd11e222b41b18fd71da6068c0d2808501064d6446f8e3f11d1073603e800b01620e44040808500fe0734468835906563f5c7698729034606943d4935912ee4be44c341cd80fa02c40408083268a1cb49f540b18102234c48788fd11621edc39687f50cc223ea005c081001614140fd80b1039a234c45887b723fa1d720e6c405001614140fd80b103ce01f40e6808101064e0430b861b042620cc2c688c283cf020404181e71101060e202818281631014058800b0c4e181c27383c683f710140588dc500fa002c235890f115223c411781fb06ae0ae480841fb8102020c0fd832c845f23c4454890f010223441ac832b03f71c9439b92af10f502c603e8405045e1014058818385fa2212058c07d001613ac04080830162060c1c888ad06c63f220c1c0810106103a058c5050102020c9c0835d0c2e186c30c8fc9072207641ca82a91f8e3efc17f80b11eb1002e041818303f6002c03f8eb3034a01f420281fd0106060c0fd807d04e6234c16c8391115a0d8c83842d9863e41b2139c40500fa07ec041827301020b6430c938105fb082c42a42d991f607ec04180812702185c12d42738102020c442888111524e0430c889283f707ec12dc58f106507f60d181fc845f22a4105887a83f7158c0c1800b00fa10149b181fb05b208bc4ac825b084e101c496425b834606940fe422f8102020c284861711ba39ac47d41fd9152084c83c897683f7060c005807d0ac64d8c1a1807f0106109c2b58e9903f647dc75541fb845e0bf20c1c00b00fa1014303807f1b8a4424827825b01aa060c27683c70c4e18940a89363106609cc0fe81fb05fa3a742b58ed085fb196c48788f106b223420fdced71dce39dc26281fa84e713f413981a324ed002e202800b04b6097406c8d98801702040418fcf080a002c2c88af6801702040418733080a002c7e685251f610b660408085010623f44b3818912c24d149eb859c80fb1014303862305b249b41b983751ce64ff45d3807d015a10da03ec38d00fa036c175808101061ccc7e380f301ea0bfc17e87be86eb0dcc16c84050c46181c040808306ea102c207c31f1f8d102e056930086eb188c5d343738c4610145d382d9068613ac73993fd03a208bc1c742d9880a188c040808501060b645d38fca85b3)) (q (ReplayFast.packedGroup 6 0x1f2402bc0570621055635f82f513f617fc654814d02be059425c8edd16a10536075816309b222f45f340578bf218042ff860918fa08445be8155029a1afc075892900ad05a614282f50b22162c0d8817c82334c2408c8bed025a3d2208ccfa10cbe2fa487087ec822b0a0c1a585d9135e097a089c5cd06cd00860be834b026e008411083ca814309ec4a5801d01420a0a03fd2750de100260d6947d06361cbc03f85a7270602dc02185910b161bc400492750bfe126c2b08d470229002610d872f23b6169c164800909ee3d54197407f84360d3c3048043166a4c9416485a70af202dc2c884d90b164e0c32b872f04aa0c1c03f833b0c5e13dc2ff8119140a044c0b4421b843609642c88a0e84b30ddc05b81ad04ab41ec72442338c560342113c68300c908668068dd708be0d8c169873d0d160e7c1d0913b01da06fc10c41dd952a07741078c4883bb16440ee421b891602720eec17d078e01d46244077844e01da0ead0e11879068e0ee81d51782068c5e28a65041e01d45df41dd94ca010c1078bbe83ab162c5df820f14c9068e0288591177e2ecc3528bbc82db455c2f693cc821f0b4c501888f103102ce19180b2820306f414581910dc602f204ec591021e0e2c2c5816d013a0754660862b02ea05b41c5858b013a07542d181a3018e04020eac02904720dfca0b82c0813b339c2d181750346031c3158cc1013905b6315860103aa28140b685bd0b9a02fc607810083ab168c0ba804300ca180c30086090b1618ac1c5830303aa068c0638075020202ec16689e083ab019400c802b0b29068e1c5862b01b61aac590928282eb0e340b8c51f21c905b696d8b4c821f010c03284d8813b162c03285a3008616444c484d9020212141b5851f0ce20e340ea809d06463e540be90cd04e5040606180c500ca010c2c884d90b16262483d8075047209640be80bb02022cac6718afd15ea2c345768ae10c8a23ca080c4d913c24e142eb85cd0646327c337817105fe361c0b4812108f62fdc9fa88428177004c5468a99281e053c1d2408187da49ea032c5a30b1602044908f6500ca0f6c55780a7a7d208ca042c16d0b0e131c12083ca80cb02047b285a30b1624842c880a707de0fb403a808500ca02ec9c4893c8177162c2d1892107de01d41ee80430202444c0ef817d0176082c0a7940f21e1040603a817d07ba04049e381df15fa02ee57a8afb01762c32080c07507ba077c0808af504162a62080c40713562ad455180bba1f619143aa408582fa00a40458027010e02fc4948877114a255412a92db080e1ad46c74065895e4d6404286090aba12a430284b10b22162c03a83ed07de02047b285a31242048c5d586b106aa0c8c2c5804309ea1d040d193790a0a49fc03288491409029e04280810b4617347b29417234619bc14f84fb09262f9c27a833306aa50741c78d5302460b8a042c5a30c520204490862b013a188c2fd80431eca13ec27a874126f214143348dab00cb0c8c0be8065000208d4042814f080e088459c40859a8a3e4441884411671020624983fb021e15742c5859100ea46342d18cc307de029c1f680430c1213ec5f3849f281a100404287410102199450240858b46489c1d4846c81034fa466084fb02fa1ec43a08975005a0404332851d010a19a405d825d0102036c0bc80dd0d8a05f41b489ab02ea09940ca8a3f122a0774123883883bb05f411a828f1dbe086c0ee824c88030fb424f84fb0ade15ec08d91fb05450fee2d18cc3021e1824259940d07da12b45ea410f8b46330c30484fb09260adca06810f1b6e334a1edc49507b50f1e1078a948337066c29741138c12044a08ac6c3228100160028114876700149434217800a085a083c005020d0e8e0028b048077001401d4395800a49c20e5c00503950dd600286e8846f001411b4073800a01ca1b9c0051a190d0e00291a68433001410c432d800a1ff2195c00528b10bf6002867e85b300149da4015800a005205ec00501790ae60029190855f11cc33580ae855302fc96d42559e6a08e20ecc043188a16941a5826112d6280c13e8c59016e190c324873d179e07646e18b4e83b30b745e78643069625541fd86490fb61ea41d1910304aa315424b91cf258e05f2008c645069600443e087db0f52440c0ec82dd03f231648e782a883f30d2c037935883b31694191858b20f633fc059c06502f900462d2834b12aa2f9c0088c23140631543228eef060e2d3a008c2c90b4a0d2c27e89d110b206143338f5d04a617d42fb8011016607642e481f90af10aa62c5817c84fb2bd4101c58b02fa2a6479385630086080a139c5630d6e0192101cc45108611ec62a86450b4a080c73d80b7140638a45e74203988a210c23d8a9918460f941398bcf04fa280c1d7820284fb4e0c2c942739c52083c50193831899099e2a98e4884b7135401b422f806e18fc1da41d383a2074c73941ff8c7e17a20fec5cb04f907ee24293a71ee1079e0f885e8839b090484141a58c7e00020cdc3e90bc617920c7c2d519d9060e3ca80aa8303063c706412784ce20a206fc5ff157503261078c6c817718ac314823b019200b405d40c98c5618a44b183b2816318ac44183b30802021628e851f0589020e31585fb26f22fd2040c2a3005a08ec12e82ae80fb316c54e822116a501965a780ab1531002e33785cd0769) (q (ReplayFast.packedGroup 6 0x4a43404087869e01642fb85a500120b2466d830502ee15e202cc0590a0a045460380b5010e0d044f78091177102d60088304810f0d5c08980b5010d01662d2834b1c96210c4948009059202dc182857917ee1cd41f884f90a2a336c2448d3f02322fc41b8848316721504216805913dd04661a5833f03c216ea08ac8430b4a0d2c20b8bf70912010c48d81f28227210c26d85a50bea195c77a8353069e0792068c08d00730c1460e80d116822a1c04a8c33010600e42c78c2f131208842038111834a414a068c051012a30cc2c7831f0106262461789c1183a101c6a2847b236642f428281fc8163164460e400b8162002c2ac830501a20fa404181111402163c1d38a18822302e41078a5d075e1e8a068c559012a03260648ab4801702c404a8c3d0642002c5a2858f1516060c61b400b812a30f4190808306fa002a058c0950162014461e89c10b1e30843528c3681630344088820f016226841ad82d50426065c52e88a1146d034606881118e26451c3cb83eb04610346068812904110346464820f149902c62df82e8812b03442f58095016238c4322820881a318e43e5809501a243844fb40b18162042e2a48011013902c631c87cb012a02c42f580d182720234041805101a2068a058d0e1142502562a48175012a0e2c041857b0495029e1a9810a812b023431c87cb03320274044c7af1a4e084c41d4083811a015e02b862b0a91015e04480570c462a34008820b15d9015e04486230c5205f4315860d00ae004404180bb012a029c1058acc814f1224110820b15c22c34203854b057a1e742b84083949e00441058ac480af02240088199011217e40a980890b4617e453e862309b228f404180a706ee015a053c6230c5622d2044c623011230cc3118c4d091218ac5af82d30c5205f430680b118da19142a585ef0e2e142c05340b18c462b62053c623142a17c42d2895b28a102261078623151a2a64311862905b605f2042c60317263edca144057869202c2023c829024e098c75a40138086168c1cd83230026025c1139383124213640a790be8027004c52780431546268c0238ab900ae0c04546405780220192023c0470aa900864e285d8802f50ac0e285d880234e0c010858b0b2201d40be80430c12015c008862b071650ac0fc89890b5217345d682030c3a005c5518c070312318c20382d50a96075c9218249090e09e418192751355005e2c880750042015c00881f9175a43942828009002e2ee43fb89ee802f164403a8011040611ec02b8021002250ac2e685db0b9618ac2c589890716164403a817d0012010c20390f1217a1364091816507820212008c59100ea002402180111446319c5f68c1919ea1e248708c788023010c2c880750b1605f40088c45180e318c870879d0f8d004602180090b2201d42c5817d01120044043811508f6078c00b40118b2201d42c58011014e27ec14d401180ea16440048bcf06ba2e5c0ec801118a9029e2c8858b00ea05f428482f722aa1e243c5875121f60f742a98b4d03aa1544053408980ea27bc501880f143d015e004859100ea010c1ab8057010e02245118a0d0226280a044c0430012164403a835700ae021c08a8089025a078c08c81110fd90466021859106ae162c0be93a90e8a16ac343411597ae2fb45e7811388f60b1a044c0430012164403a835700ae021c1d08737011204468708c6281131cec3c68cf4810f2ee460389ef1832210c0f183ce80af015c1ab80090b2201d401080430c560e140888bad0226021c4ad8bb913b6301a043c11100420e1431585a700ae02040898cd30b16164403a817d04c2256c13e84070caa04442d3805701021064010811502320224043411987de048c6574087810e241208ac1110aba0084315805705be15ba089c3ef0b4e18249ac83d305ae12ac9df41118b4e015c0408553014d015e010858b0b2201d40be80090086169c83d80bb09b20d9402b862b070a26240888b4d04ce17fc2a8811524ea044c37e8279078a19b432a895b0596057c98091170df2006c151411593c217342eb866d01d64c045dc8c0713de078c65541118042015c1c2862b20f6010c2c884d9108e179c6ac8cbe80af00841ab804300ea16442c580bb09b241ec1b28057108e15742d381110226281465f40578b22162c03a817d0362008400480430b4e2d3402b86bf24ea27849c282b10bae04640a689fa82231cc4a2092f08043164400483230b4e010c2c58dab0042164403a817d0012044496e92db06c244141a581370bb227144e38001044229c40a783c8822301d42c8858b0086000411a8111022a0d4c4b580ba822b010c03a85910b1600840008235022200241e5918d029e3ff2088c00102fa08840888b3908f60cda023c509153100862c5855304762d342a8859100120c8c010927504c2010c03a9383008e0454000817d0b4e176413a8d1717ce05541108b3913923e0a0aac01313461f9c7c14047a4ea00042eb9251045a4c541e58046822b1734400833080434e0c2d380430aa6044c08a85d7169a15442fc858b047601d42c8800907aa0c8c6798437000241bc2bd802080af169c0218553022604542eb82b1169a162c438828505ea1644004816900ae0d5c0aa811880af17e43008056822b045413c4155969a15442fc8601050a0bd42c8858b0086175c0aa8cf3086e) (ReplayFast.packedGroup 6 0x152c3d994490e4e14149198328845b13ec04142118422317c6388c4d0457233c0124211832e2f7c1a48c710c8625cc11582110df60c6c76a8b5e8457089c50a805980b230ca0cbcc71032e08aa108c227042108ae1cd822718be2f8c3cc8c4c844f2b2c10dc18d0411086623d8024832f2aac27c819700b62b2a108ca15024204a48188c32832f2e941cd898b04162c0c16a8197142a0f8c3fa8c4d0c324564282846918661cd46aa420992b606962d281a484070f9401241fd87ca2d220fccedd132d03ae075802483ef036c5978d6083e719446ab415582aa3e020cfc19f0a8102b60568bc9041e299a056c591179e18e43e590e11799008601080ac83d7008449541e5804232920f0c021064d077e01085c683b300844e541d780420c0a054c0210151075601082b28397008464041c580422daa0d8c021045506960109450818300840604197804215320c2c0210aad060e010876682ef0084472417580424aea0b4c0212819058e010918882bb00849df415580420f320a9c02122590536010865682830084302413da3fe098c993413781da0ae2093c021069e2cfa091c4c52179039e2f48024819f190c61240558c86015205ec3e70049021e38691031b92375a03dc22102dd01ce1f4802480b7008477a4055810e0242024c0ed037e0ae201ec3f105024232010c021007a03ec01080490c9a1824327864b24ea445c141804d00e6059402a8cbb00b63422039c64b0092193c141864d0c120e4c6588cfb00b706d4790403d807a012432585d8807b00f401080490c12181c0b28d370b2649d42b1857f197627d468f4055804205940af8cd0807b172c01e89c51a8500f60128d490c12182c20f83f11a7d008602d8c9d007a182c3038021192e00948228c95083e015464d405b807a01cc02d80212526358a010c03d0092192c35c85350041016e039803d0092181c305807b00b6015469b405b80e6016c03dc0490c96008202dc60b0c12181c0128b23012a00f4039805b08de19342fa911f0a6a2dba039c025007a141430486070c160fc418c8073084a10845918d690a6a44fc0674073804a182430583f1063200f4303812300ab14d426c403d8c12182c09b8025007a01541f8831880b7182430583f11ac648ac4538d1e80ab049c231864d0bea44ac1e884ee807b182430583f1024e05340a0813700e61ae401e8025009233e42108d030c12181c3058593050216147a6403d8b96009421086090c0e182c5918055037e039c01e8d71051a117c01d403d8c12181c012860b164600f402d845f08ae35dc09e88a71a45016e0df823700b60a341438d2302a634ba02dc1bf0a46016c1d1818d05e901560df80e70a46016c02486071a6a172c69d845f02aa02f4371807b00aa0f0c2b181ca82ab012469d8f0b0526344469281538b0a4f1a039c07302a6115c88f8d5c82a734040a985cb1acd054e0df80491a66053e074828d007501ce68081bf009234cc02d8d5b0b96116c6b38073236e057467084c502c642746644141829a04dc093814119d205746c04141809234e43048607029e09142c98d210b0a05046b7414f9a1606ec0248d390b96360c14680e9004a41146b2803d08420dcc6b78459223e35d20a6c0491a6204dc09386090c1600941f88d3f0842350c91588a700010506304860b004a10841f88d64826f328409b81271906053464b84c50281053630586070c120fc464a8735004a11d41fe8639296210aa0a0cc9708b601840248c8f0c12181c30583f1191232540df83bb0b96328c03991c70b6a104a09bcc9102ba3272093c0490c96176432686070c16271409387d91939049e012864d0c0e182c3ec86908247356c6af8423192903d62be8592813f108c012407b837e07aa029c387168101262e686090c0e164c02980250c1217cc2f886070c16175c03d809f0b120ff488f80f51946326c6458c9908b22b6402f829703de02540a18c9d1922183c0ae81630946320c6448c7f077a012408180ef03760d0a07ac6090c0e03e488b801f22564a0c09c8ad8813f01ec2eb829d0b0a027c07c82cf0272048a04fc60900a600943058c9b192e107c74040538bae049c30486070c1601ec0298ad9012a0bd40a1818d0c861b949ee811c80a70094304860b00a632e42128cb280a7182430385cd0b26182c029809f0b0a3a8c68e8d5f04860a0204fc0250c12182c677405381ea009430485f30be2193c3058423084a04dc6ce8589013e014c14e83f7241e00c46a183ab0ad2279a09bc0f50c0e182c3258ea31ac646f448984d9003e4a44a0241278c1209843058123012a38d40a141238c12181c56c41199592082c52d4115965a444c875411382c249d447340b586c61c6c39b87ed227605041cf8dd7201a0a5c0768511072902463d786490fda0862012c025077207ca043c6490e2e1ebc3f6871b0c2e15140fb900d11920d8c99d8dd723b22c1c08485b30b62130419640258b22353c01240598e6a095a012c1df004a13f41a993591ef1009602c89ef170a0b540128011060a24343248c1917ee0f8c05b8bb880b330540088305010e30645dc8091030a13f43fd8505004a1ebc3f68dd716720b7402c4091982a0044043830503e60d2c2d2802513de1eec3bb88cd17ee105c4f2850500b20b741f9408783e6169404380b70cce2fdc39a89ef1c8e)))) (q (q (ReplayFast.packedGroup 6 0x3dc41581fe802f0114019857b00de214400883f1010a0c7c0048989004a0bac00b80fb1352249c13c8e930452000200bc045018600cc428801107e20c7c88c802500de0e2c2d2800903fe005c0ad811f0cd6235421b803106cd021618f911910a200244c480110caa373401285a507e200cc022835f03fe01d607b8282801701d4428800a80f33ff431f901680eb03245d18a1310a230c448f8c4a808b18ac2bd838b032d00ce165862b0af626b40b8874680530d2c6e6402783c21072010c075004202142c88009011a201c0148027018624740e9851f264a26cc2799275222e013427e80a0804f01d43118029006e0a4432080090042201c04285910116453c2e5803300f2009c4d9804517f901e67b78ba0808b009493a807902b2079408a8a0b028e0bbc150403380ea00a4045914f0b96164401b82910012201c022849b0932124ca1e8027136600cc03c8bfc811701d43118029006e09b40428591052200240108807008a15ec046880d138e07ec1b586510ca6022c24984e9055a26cc93a804d0d0a028637c855e811713d40c28529136649d488b804d286900a603a8623010a15ec01480a1229e203404582c5272d022e04280750b2200243ca863f0142453c014862300420094022808d014a037c4e38f0101a61d4c48989e30116061427a408ba62a121c04540df811a002403a80210b220fc431f8807004a07ec0f340a589aa01d2050c07509aa01d42c8800900420fc440380250b9618fc0f881fe805301d401080850b220234061891d03a6147c99283f109e613f431f80a51951008631180210615009e03a859107e2188c004808d0052006401380bf05ce07140fd8025222e0282045c047145a28dc1358a32810b021404685a5008a01d4311857b03f62f644d780f716e2054c2e58442810b021403a86230012037c072808a810b01d4311859100121a0c24984fb123a06141ec84f1010a15ba072c1e12859037e2d28075166a17641618442817702ec2ec408b80ea16441f88025008a022c93a80a183fe03aa045c1ad00ea09e416185cd0885011603a86230af61644004808d0116072c7498ba70a36179c24d8499092616941b7801d03da0944050914f1ce6147c26d84e7112a13a40fb8747049649dc06e813b04e20fe42e580250176070407282a1029632a40818165022a07e450581330482011414a9095049a424a05dc1ff1919028603a8623039602345d385e704a2160c22182af26ee271c2d28499061613cc32a84fd0b9a028205bd315008e02ae5178a31146a1a945194075816e004401280650b46002483d823b015602ec105825f05360b541f285af015201d205dc009016e0044032808d017502ae008800902fa0c8c0558013046102ae10580ab04b102de02c8303041e001c0468249045a08c4411835906f60c1a004c58b0012163c19440a3935e153a004c58f0605001e093807f016e002416485a507e2001c26c80f4800f4c941a785a500124f3c16485930b96037c39085cf000e0ddc0bd85c1014603dc0ec8589070609fa06fc72f0b9600242c9834f0b4a0b24197827b274e4a148d780df03061c1a06fc81f23b613dc2fd849901bd0cbe07b86f081eb176407a80ea865b03cc141432980220c9e064864500b21f043cb85470273500401240c9827203220cec35d06f503060f1819c80eb01d4060431980ea3ac202cc07500b1086e03a821a841301d410440b380ea02ca05dc0750175004e03a8012862301d43f3430780ea0f2a0c3c075030d0a6603a8298860b01d43ef417980ea05e2096c075025905f603a817c860701d456c430180ea503a17fc0750de50bde03a8bac85eb01d445c42e380ea308a16dc075169d0b5e03a8b96859b01d45eb42c180ea268a15ec07514190ae603a89b4856701d45a342a380ea2a8a14fc07515710a6e03a8aec852701d457d428f80ea2b5a146c075162109f603a8bec84e701d45d8426780ea3162132c07518cd098e03a8c4084bf01d4566425d80ea2e4212cc0751589095603a89d4849301d452f424580ea288a11bc07515e908d603a8a98846701d451c423180ea29c2116c075149d089e03a8a02842301d4546420180ea27e20fec4f900b504e603a8138819301d406440cb812600941f380ca80df0d2c037805a834b01d402183eb00b1042e03a810a82730044586820b1569042e109805882030b740a0409581da0402044c3170252157a03ac0750c721f2c04483d7128e1eba044c0950112042c17a868315ee0de404a40898216025404486390f961a0c8708138832f26b40b880da82730f5c09c8549142608cc5ee4089832e0bd429181990c7202243e54197813a15220c7c353034904ce0fe82210a620f9401c41118c46101c4c48110821f164462d40c181820194041858b02fa1f7c40c81290a96063c5c840c180ca162c0be809d1392043c4fc4059844e285402c8a1502662c0c108886108ea134c0608c710c861042099c211032e2f7c43084ff04022e9416a80c118e225cc1a786fb063604cc5af889f02420ba4388870c842331340608c5f045631c2100c0c10421065e0cb80c1844e03045ef808d18be285463690e10f1233d401241d5995a11e20ced3430339030656582c928aa31b42458b5f01822e9416a8c4d0c8a009411681ad04923a4c2f381cb0a36080424381d502fa) (ReplayFast.packedGroup 6 0x2c1468107046d03d6106829a81d319ec15940e589424f8c1b640e18252030206fced505b5036e0838226816b02d413140d385a6186c15f40d19b160bd2065cf810969025e1808096817f086414940bb9602082c55440b786520d1205ac129048902ce18882c08157010c04d80a7800e0c0a052c29b04160842051c0a309ea046c42640a389f613ba050c20f00b102760b984f481334fe4149409784664fe4160408b8a124f22012c403004902161ef80248107107c012407f88ee009203ac421004901be212802480d7101c012406592a2011202bc5911cf1013630f915280970904784404581a230d201ec00b050900ee02e83b28073002c439403781d200ea014c00b012d006e094916a80330d8c39b80b50741005615c81e3051d004e23a9105001a004c2c782e10b96175c889801d0032007c00d801509262c9200ac475220a0034009858f05c2172c2eb9113003a006c11d803524ea00942c88015005200e446d8159006e2c6c7fb909f205e3afc7c481ef028e038420183ff043a06ec09f8342806f00dc01e83b1056a44d41f48bda807b068c15a8ae88073101c4db902911c500a60128029080e0a048714029954e28d40148a88802b004c2c78591002a01142c880391526002c0678a9a807316445168213150d00562c880130072002c2c8800d0026163c2e585d708ea44141709113003a006c01b823b24ea009402588e3044200f4014801480970f94826403d96b62bfc6358bdb0c860d8c6d14039983a0834571402987d244d200dc23b24ea00942c8806b0c7e135426b801b000200a40ee822104822cf45a583e9210100a60008029080e0732014c591001600a45ad810f185e31ac163810506ae0ed45ed40298052083457440299e720fa418e401b847600942c8800b0002006c0148ab3154e2a2456a8a9e8053009420382812161006e0ee8a2f15062a4c57283e90ad642c200bca2f04262a4a00ac20f15fd004e130800d0b22002c2c785cb0bae444c93a807f003a006400d8035009a07cc438805b26ae0054027910505c200841c880fb002e4e9c99289af00250086012824f162a087c3e14017a4ea005c29192751a0e056429d884d038239fc0108e9d1c4e3f82010c20f0065005e140803d21ae410c86983f51d9d0056889801b09ae18fc26a82e1220a000400b8113109a062c06a8014802f0e440128805106a00ca00ac0fb264a004e64388d4801b189c2c785d72226003493a801d063e07cc13c88710c82016c0ad8e4920210036026804b0b22189c175800b0b1e172c2eb93f3063e19040ad8269001a035442592d30202050c0098ee1061e0ed49e38853008e27341ae8b6c8027002c0a1815b04d2212c08080d525a60094025801b08ea0d5c152804700264bac57b842f002a0b1c57940158286005457f880f15e1005689e8da1131d004e0c5806e801b0c7c313864102b64fcc00c801d0472404418a854f05ba003434e82fb1e0222ca006c04d00960744006806e8017002c00a8021014e004a00ac0290016101400a80290b22023400b88510071005e1078029002a084c4288a2c802b00a40058405002e00a401285910012066c08c82eb0c8e4f049f687bb0f0204ac092877700ae28cc57f889915e2081400a4057824a04ac103820b154e219454980158c3a12242039171099e44e417683e1224e0052014c0290042015c04e830280af086c00540298016063410480178ec2002a009c00b011a0664010400b8026009400580210052005c004808d02fa164c19180650106367c11e80b313121364a27401380ae00940098017001600242c88795028e11f4110820b02222bc202bc20f0027004c02b8029002e023403a859114d628a44c980cb14d101d601482308027002c00480750026005c181807580ae005c004808d0b22201c01280751466267454e81e3012611ec0428a93080e075444b90f0810b18fc26a8e2907e20a046a04075842602aa02bc017001205f42c88045821a28d2014c00b0042005c1bb86ef005251542e685d302ea137c3394029801648dc010400b802e002404e800b0b9a00a41be822f0b2500a6014800b03be005c04e800906aa164c87a82dd070a005c04e838b0c560024022863f0bba0d1c27481d68017009400b809d00120234a15838500ae002c0468017013a50ac4b483570c8a2bdc42989db0abd015e0be805905ee11c2014c6550ca2005c04e838b0c56002404680251312015c2c9863f196e2e9c014942b12d219b427d857b09b6244c1f881d700ea02fc04285d7014602da042c5d901f207fa03ac08d059e4dd2014c5cb002e18ac32a8057001202742c9863f196e2624012885107e207fc0ad8029071a01bc271818480df044c2af40578012005c04e80458c5645bc2c940298716002431f811e802f169404680170c56015c7b18020802f005c0108d9f0052016c1a585a5008a15ec1d7806f0cde19c42e585cd0a3e137c06d9437065a03fc172809902a204ec007816680df005c01080450af6367c014834b0022169400483890652036c3a3832d004a201c1f880bb0af600a41c487471b3e036c1a585a500e9011600b8fc3004100ce4e1899d0442284200bc0110012164c428801107e20c7c88c800913120094046857b002e006405f8485222e07fa00bc85100220fc418f9119001226240128045002e)) (q (ReplayFast.packedGroup 6 0x26e04480070b4a343c0468a8f008a2a9453984fb13b605dc4288922811b2a6c24480111a1e441c55640459a1e00445568045011a3adc547408d800e004455680bd156e151c9f98a5105a62a6c310840c80cb135c0034045934a0be4003885114a2134471788c91daa1c4c2f187970271010e27d918d1909008e04d8043004601140448051034619ec52180070b22083c5a040458016001c0228a8e804702340118a8f000e008c022c5910089008e032809d0142022400381a3061a13e42828022813b02240d1805500cb001c0218591013a2d02021c089000e026c0d1804300162a3c9f9805103c61e62021c00700864fcc02840438112001c04d81a303c6189c18f85910b1e190405393c90f221cf490083a106ae019416e896f06264f1c0ad8b27008633f43448ae680cb02241078064814f001c2c88509008b083c022409b813602c400340a1800e1644543409d8112068c02a820f1485026e1078a828113001c19080070112026c0058a9b0c8600240ee859101422a4a04dc0070112027404d859101a1026e0038089014e026c2c880be8137026c05a86210112002400580a70ee61df43bf87170a1626944cf850900d63f9204dc007016a022404e809b0156030205ac0070112027404d80b9016a02ac0288a47091204bc07240b581720224004800b014e027405a8a4314a2292c4c8823f0a1201ac47c8f3a816b001c2c8800701b6002c044812f0012029c06f8489017e1dcc3bf80e9016a142407084cb042601ac55340e9934a511453040e18efe440c044800928fa02d4284874d144e28d49b6948081bf022404e80d081b7029c044809d0e2a1dec00880bf01a32a1ca3e8213145902e60038089013a029c4cc8a83148a04bc52b80b900e603260088a92818316640284089800e164410780a70182001c04e820b023a0c5c044859903ea04bc55f4089813a0222060c009055502ae05580a7013a2a1205fd1391e7601cc4ce40138026001a05bc909120a01d443340b58c2e18640ee40b387e20a0485a40a9883a039a053c351076e174c05440a5a4ea4d4204ec25b000d026685d90cb0106430a04bc41901cd022e11e823b01aa00b40a84081a1aa436c03a8e2280c7045c00340439bba001c0378075200207ac03c4029933a29ac54e8a4903662ab2008c591000f0ca40038011015a0c9c005827d008608ac1664011864e010c00884fb092600a4031800b000e02041468265025a091410c8093195a38a2040c0290102190c008849309f61f043d787630f12022c04b8099057a0f7404982b7088a0484217809d26c1025e32186490db200443a580a5030e089c1ee8d851f350206321801101020adc1ee80290166025a045c2370572022c14940818052190c3ed9103064e168c008858b010205f400880c919a6218c380402980520c9a052c6430e96061c9ef409981320af2051ce19216e01d485f4007814e162c00340a1817a3bea01ec4fb0f61001e003803c80b317142ec403d8022029c01e84fb0022168c0b480290102334a01ec00b0022029c2d180d1008605f401e8081083213ec24982b7269605a41ee83ef0aba025c02c817502ca0c6c3178dab028226ac0bc80a300d610bc4a6823680b3004427d849300c605f4050848f014a4b7c02c80b52226059a02ccec505fe082c02c40a1999a4e9c88b80a1016a3b1404f8ec8816b061c03590bd0167082c05f40a19b26028470940a5a1823b2c050c06b030d01661498509046d004605a801100b2028418d8011000e002c05b80b3014902de08780de81674fd432180e1051902860088007060a082c05940598142016400880070016082c052828d0526190c05a83051daa03fa05ac011000e02d2050c0590086028202cc011000e03d4108823509120044005829f0c860a8c9e687d106a202ca00ac6430912186433e4011802a016419480110c8e1f6c8e893c10e6e0b5400580b704c604f414d40b78c8e1f143bd87db23a24f0439b82d5001644e4133813d046d016600a80590016036c05b82f50182097206dc059002a004400580db01d2095c12284e1044d03a61318051040203a417140db8652005402c801100160a6406d826300a2041410040db85d6095c12280db057903063d787ed04e603040c4405980b203b4194829a81db010c085405980860164005820f053e005402180590202083c32383250a4600441ae81070f5e1f6c3e286490e6e47443bd8acf02e60434094811501d9043625284870bbe13e499f84f0820f010c02c820f0c8e148c0c682130c9203b616a873d0e5a50ec8ff8acf264e03b40dc828705761c240f44101808601640838043016e040402c41078022084c1948298802b002c13e86430346004494a80ac80230054083828f0022068a083c015041608c207ac0430605005600a80b701ea0974052800b033a098a07ac0f500230fac008805881eb02d400a40c1820e0b5a05ac03d06050056005832901ea04440868015016a0464060820b0581046632180e184160a7a05ac00b016a190c3d787ed01c10056005828d060a00548b58236822b002c122825505aa04f2070c0e1044e0914083d19f020d04460d280f4821f190c133410d80160994321831902d903d6194829b040204340288211008603d402c410d8016098c082c6430f5e1cdc0f1920104210406107824881ff) (q (ReplayFast.packedGroup 6 0x19c1078c4e80cf029c03d81dc80af0034055820f00ae002c5b04057841e015c0338b4b0196006e0f1801a801b02b4005808d22ea0032034c009004a0484034800100a602b4037cfa702522664412899f133a18840358073012e25ea029c001001601bc107805280df08840ee81af00ee142418680e080d308f411d80c5003a3a5a033cb530b32310a02bc9fd0b32270a025d0a9010642aa012c065000b00140258025001224fc00880130902120c05181a10a75012e0128533026100960088005004a051414083f1216d0096002802500d2012c0088147024a0c342828538804b01a40124029800246540388126804b002401280570236001400985a50bb214fc239927524ae09e2012c0090052046c0128041127e028c00885d70b4a172c00289d70902068402d80e3262a0222014c06f00d200a440f80090b4a023c93a8db900ce1cc4051406f80d201bc4d8404b809602f407f80568097012c037c0ff0179012e008811b00960176046820f18d5012e08d808d00960174062811b011a02f4080823b003a445c6b6405d80ba08f4034c1010179017608d808d00970004110811b011a004405e8101041e2d82002c009023602f408080572112012c2e589c5054e010485f844f004a018404190b725b6045480190af11b6001202bc5d70082009407c92dd222e42dc00f80831275012e0258025008224fc05185d1017a04046b6811b1b5626bc0319325078a13ec29680df00d2292a025c011002601042ec85a504322bda01fd0a921020e747fd4025807e00948c690be807f42dc0378e18805b080c10c8050804b027c70c40218062031406380dd010203ec07c80f300160044004841d027e045411e802102be056401685d501d60094025803e805b0204010815f09f6015c25e4021802202f42fd802109f639e425a40218102002406380fb005a030c09f815102d6002c08a8031083a00442ea8021005a020407d801d070204ec05b81150731012e0258ef91cea3e9407e8f8880970174025902f1e4a3a940789052809706f414a82ef00963d2c03f821680970bbc14a81bd089e0dd41958217233201ac0258f2e807f01e47fb8f191ee63fa4227828b038e040c17782fc804b020407d901d010203cc07d8eeb010203ec058801d032a00fc8788957004a018404a403f807e06540de808101f203ec0f692cd1f563c0c081803b236e02143708191212d008601080ea81fb0184078c44f032a0252075d0db21ba020c86a40e181d204a407840b782be046a040c0b70102031c0188009083a030c005801101c233cc2908740816f004480480c70062002420e808101d6052c1a6802d003a04ec1a580f701fa02dc2af40fd810200240a58141017a031419a80fd287a042c11e40fd8102052c1a680c70062002420e8011201203ac1a585cb01c2050407b80fd02c6278409a894e8297031c0188009083a004480480eb0ba2020400e814d0296315c5c1814109c605720a5c00b027e04520a0c0c30202041c46040fd818e00c4004841d01fa015c0754081810204fe080810b01790206008808081c3120c0cf80ea8103030c0058009018a03840638031083a015c04080a5004104f609e809f00f1022609790ae805300244b1400d811200a2003c00d000d01e603c800680af015c00340218112008209ec507000d04d6044813482730604003413381121f22098c1db000d003e044800e825f0224491411f823e001a096c08904dd04ae9ab80068073022401c412781121bda092c08910a5048e808800682374464003411981124a0a08bc08927c904560448f748223366c003410f811210c2086c08922b9042e18f8006820f18f400341058c76001a080c627000d03fe312800681eb02245ee40f18112277a076c08914d503a604481a281cb02244ee40e381120e42070c089071d037e044839681b7022453740d181122f6a065c089165103060448a6c817f18fc00340bd8c82001a05cc08915a502d60448ad0816702245f040b18326001a048c09b07e1013632187db0e320d8c0268090815f008c4f940ad8046265a055c023137d029e04480ac814b13ec24980cb269501b627884f508d602ba020c0070b22001c86384d700822bdc03680171a96029428291b2814b432404bc5090127002c046406d800e0224020806d1c2e431c26b8af7066e04741238001210e0a74167800b199a024c0a1406d800e022486384d709aa056c93a8f93200204d405283f10166047465484eb223e048c8644041a18e0984020908700da3b240718279012e385c0ad81611f263cdc80092ed05e20bac351881f0e1600041449262812f091c053406d84c249d40038e1700da1a5c385824701e2163c68282bb20d60a249e380008083001c86380411d9249d413b8275014e0cdc000829d029a163c11c82230062025a020c00704c2431c020858f05960b0c055815b02c24b7488b8f931e6e400485a801d003e040c6f0823908321a6c00090bd07760b62055c007218e13540538337000208e40189009012d029e00390c709aa02ca049c509219100f627d84930126004404d934b096a04c47d1803c813b001c31f80790a0e01d47fd409b89aa001a049d34f000d02360038093134a02349a78a8e8127001c0468a8f09aa38bc0448a73008a2a9404d8a3b1eda024c7cd409b811a2a3c04d86831349) (ReplayFast.packedGroup 6 0x110012002c000805d00060014000800f001a2a9c00382d31d720904a44400d841e000c000801d1495001e0008012800b00140008009041e0302002c00100120342000c007031e0044002801b002e0004074800d01ca04a4285870d000a0b4c0748563001602cc03380190029006e000800d003d00060088003003600342b180210066270c16980010016285a000c001291100860c7800680370034008800b0036000c5b080050046002c00881290b32313a00dc6430f5e000430b8011000e00343f6900d0cbe000c3b68b4b000a40340088023003607f45a94017800e003400b8093002200840018a48804300440768001201a1fb4387850b031e267200cc54b01e9001e0038093001a0044005817e800f003430b800100320044001800712f9006600880190006238a00fc0110006032a00cc001001a0b4c11094890022082c05c4017800a0284006c20f000a0034056818f1ded0036107800b019e0232003c0ed06c62922002c00709f6001400b8021055212f2002c00709f6004401e800b0012016c021800d197a006424984b5003e406409a8004803f3e8c3a0400d800e00440528861000e00442eb800900060034018802b003e1254409823b118e04840aa82d1007a001c27d805b0016004400182e9004e00940a3402793c20112012c0870249008604d84fb002e013c25e802125b5003e004800f000200945538001009a0342012c00f0002083c00ec0550181003e000800f002700245ad400f800200241078a4a800300442d58001000629341078b5c800316c42d986170c860b4c0008545001e00941b1801d00be088400940258002083c2d580da8033026c9a54013804a4cec01780270e6e1ef4260802c801f084c000c011000209842d580ba80030b4c17585ab0b6216cc2b186590b520064110802906c60c34953816f01a61c7409081bf0e720e7c158803700222c0400080e30b4a1764009800f011637aa000c5a900020d2c2d285d904f6004c129800f021e37aa014c01101e9006600c801101d9006600c80c8804f0e84014839e80330d8c16985b10b66185c321801110ca009489d933b0ace00bc28484c1153a1ef403280191fe204849a58026805f03340149460805b029c30b83630426151416985b10b66190c00e805f04420894012933b005e51841cf821503921cdc3c9870f0f7a0ba4084802c805f16c4053861706c6084c2d9801d00be0884012933b005203340e482d307421cdc38782e90c8615143de81090f260854112802d80760efc2ad4029837604da012c68b0e3a1fd439c9159074201241cf401d8a8a0b4c1b1861701a60bcc53b81bf0e3e1c743d08739041e15c41cf8061026d00060d58000801f003c000401782be0002006c1070001001e05f8000800b04f480e400382160006005800500ca002400880050136018c00280030002175c2e5893f0136003400b8007199a027414090b9210242ec22f81bf029d001e00080070909005e00680050006026c1408e10801b000c00085d7001a4c549e3893f002e001c24280f7199a09e470d814315ee142408e4007800a000c00085d70b9624fc04d846100c6001c98a81a7278e073c00680171c26385409c85970fc21b049bf401780ea091c841400d9c22091c8404007800a000c04d800100c6119422585d70b9624fc23a8281011a250c70890b9210242c485d85b3006e01ac2878a90800300340028003013604040208007002e46344e281b1252e1ee4184800100220074121802d1c210076002809b0502437c0464017800a000c073809b00c5001e00280030136001c00b841b00c6039a00bc00d01b204cc08f4007801a0014001809b02020b740d883150626039c966836480070014006810102b649d40b0826900060b740a48111062a0c4c425937d278e0d94a0880fb01f2516c13c800501364b346be80110269000e006800502b649d4080800302460c4c9be93c705be106c08f83ad10e2031402392db000e010401282190169000e00b8117000a04cc242804124ea00340ad92db222e00741b2800100be106c086816105d600e406a81b703a2044c0018d7d01de01642e68099134e0a5c1ca82170679005e0029275001a056c08b9117003a04041b283150d5a05843288653036a0ce4036400d8012005c002808b02b6055c032809b005e0044000800d006a014ca2d8029262900d61218da8801b003400b800526f2055c0ad800b28b6038c0978e0f1fa63cc40e18ff8801b002400b800501160004032809b002202b4037800c805f106420d802f01ae0542013c129004500961e48083007d005e004803500ae00940058011004e0234321804b0f5e1fb457b8147024a467c00b404b80220634130868302560fc41408e1102ce06a43728ec2804f00440028091004a015c01a801100964c542eb8005020a039c013818f0231009e94b93631b5e009a025c23d047603644d780311cf202a2014c00b0b9a00a201ac0050136009402b81610022004c1f88041001601a401a80c7022a106c025945b025900d6002809b004a015c93a801107e201a4028818d222e007401a823b000201f41f58f8f1ff63b0c0dd82131c4d01a600982190081000e001843f1e65015e002809b00ad00a6071802880af0044012800900d2003402b800b00e2083c05740718b32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36910 : (runProg 6 (evenMask 217) (s36910,get4 s36910 0) p36910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h44 h46 h54 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36910 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3935,(R (R Z7448 u28 28) u80 80),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5025 u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R (R Z5679 u100 100) u107 107),Z1768,Z1768⟩,⟨(R u121 Z2962 121),Z6824,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R Z7689 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u82 82),(R (R Z5137 u84 84) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u120 Z2064 120),Z5959,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩,⟨⟨Z387,Z4450,Z387,Z387⟩,⟨Z1374,(R Z5299 u117 117),Z1374,Z1374⟩,⟨(R u126 Z2390 126),(R Z6318 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,Z7059,Z3531,Z3531⟩⟩,⟨⟨Z631,Z4707,Z631,Z631⟩,⟨Z1589,(R Z5526 u100 100),Z1589,Z1589⟩,⟨(R u116 Z2647 116),(R Z6690 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3718,Z7231,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4083,(R (R Z7485 u44 44) u80 80),(R u65 Z25 65)⟩,⟨Z926,(R Z5053 u117 117),Z926,Z926⟩,⟨Z1822,(R (R Z5757 u107 107) u117 117),Z1822,Z1822⟩,⟨(R u57 Z3034 57),Z6851,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4235,(R Z7723 u44 44),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6018,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3376,Z6964,Z3376,Z3376⟩⟩,⟨⟨Z440,(R Z4495 u100 100),Z440,Z440⟩,⟨(R u76 Z1439 76),(R Z5431 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2452 u107 107),Z6438,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3579,Z7100,Z3579,Z3579⟩⟩,⟨⟨Z684,(R (R Z4917 u84 84) u117 117),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5571,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2745,Z6732,Z2745,Z2745⟩,⟨Z3789,(R Z7268 u44 44),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4119,(R Z7596 u28 28),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z971 18),(R (R Z5090 u84 84) u100 100),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z5788,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R Z3120 u128 128),(R Z6874 u44 44),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4346,(R Z7751 u28 28),(R u71 Z319 71)⟩,⟨Z1210,Z5217,Z1210,Z1210⟩,⟨Z2202,Z6118,Z2202,Z2202⟩,⟨Z3427,(R Z6992 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z512,Z4583,Z512,Z512⟩,⟨(R Z1496 u125 125),Z5467,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6539 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3627,Z7146,Z3627,Z3627⟩⟩,⟨⟨(R u7 Z716 7),Z4959,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2868,(R Z6754 u28 28),Z2868,Z2868⟩,⟨Z3839,(R Z7322 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7633 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5114 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5845,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3234 u64 64),Z6895,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4400,Z7797,(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5256 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2326 109),Z6202,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3471,Z7017,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z587 76),(R Z4659 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1559,Z5498,Z1559,Z1559⟩,⟨(R Z2611 u82 82),Z6611,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3674,(R Z7184 u44 44),Z3674,Z3674⟩⟩,⟨⟨Z772,(R Z4987 u117 117),Z772,Z772⟩,⟨Z1714,Z5642,Z1714,Z1714⟩,⟨(R u57 Z2941 57),(R Z6786 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3876,(R Z7414 u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4050 u84 84),(R (R Z7457 u44 44) u80 80),(R u1 Z12 1)⟩,⟨(R u26 (R u18 Z873 18) 26),Z5037,(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨Z1779,(R Z5693 u100 100),Z1779,Z1779⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6833,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4208 u100 100),(R (R Z7693 u28 28) u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5152 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5970 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z6933 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z396 1),Z4462,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨Z2407,(R (R Z6334 u44 44) u80 80),Z2407,Z2407⟩,⟨Z3548,(R Z7064 u44 44),Z3548,Z3548⟩⟩,⟨⟨(R u109 Z644 109),(R Z4720 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1595,(R Z5542 u107 107),Z1595,Z1595⟩,⟨Z2665,Z6715,Z2665,Z2665⟩,⟨Z3759,(R Z7244 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4088 u107 107),Z7581,(R u65 Z29 65)⟩,⟨Z938,(R Z5060 u84 84),Z938,Z938⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5770 u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z3055 121),Z6857,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4251,(R Z7733 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6034,Z2164,Z2164⟩,⟨Z3385,(R Z6972 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u26 Z459 26),(R Z4508 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),Z5437,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6466,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3594,Z7113,Z3594,Z3594⟩⟩,⟨⟨Z696,(R Z4925 u100 100),Z696,Z696⟩,⟨Z1634,Z5579,Z1634,Z1634⟩,⟨Z2825,(R Z6738 u28 28),Z2825,Z2825⟩,⟨Z3806,Z7278,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4130 u84 84),Z7605,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R Z5096 u84 84),Z1023,Z1023⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z5802 u107 107),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z6880 u44 44),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4356 u117 117),(R Z7760 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z5229,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨Z3443,(R Z6996 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z4595 u107 107),Z519,Z519⟩,⟨(R u126 Z1530 126),Z5472,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2515 57),(R Z6550 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,Z7153,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5619 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2908 120),(R Z6760 u44 44),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3858,Z7334,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u84 84),(R Z7646 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u18 Z1088 18),(R Z5120 u84 84),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3256,Z6900,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z340 7),(R Z4407 u117 117),(R Z7808 u44 44),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5272,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2334 109),Z6222,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3495,Z7026,Z3495,Z3495⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4674,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1564,(R Z5504 u117 117),Z1564,Z1564⟩,⟨Z2629,Z6634,Z2629,Z2629⟩,⟨Z3689,(R (R Z7192 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u12 12),(R Z4996 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,(R Z5648 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2945 57),(R Z6808 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R (R Z7419 u44 44) u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4055,(R Z7465 u80 80),(R u1 Z16 1)⟩,⟨(R u26 (R u18 Z881 18) 26),Z5042,(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨Z1790,(R Z5700 u100 100),Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R Z6840 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4218 u107 107),(R Z7701 u44 44),(R u38 Z265 38)⟩,⟨(R u7 Z1143 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R Z5990 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,(R Z6938 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R Z4474 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z5312,Z1389,Z1389⟩,⟨Z2418,Z6406,Z2418,Z2418⟩,⟨Z3566,(R Z7073 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z654,(R Z4906 u84 84),Z654,Z654⟩,⟨Z1601,Z5549,Z1601,Z1601⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6720,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3764,(R Z7250 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,Z7587,(R u65 Z33 65)⟩,⟨Z943,(R Z5066 u84 84),Z943,Z943⟩,⟨Z1883,(R Z5775 u117 117),Z1883,Z1883⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z308 7),Z4319,(R Z7741 u28 28),(R u7 Z308 7)⟩,⟨Z1182,(R Z5185 u84 84),Z1182,Z1182⟩,⟨Z2177,(R Z6062 u28 28),Z2177,Z2177⟩,⟨Z3412,(R Z6978 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z470 76),(R Z4555 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1475,(R Z5444 u100 100),Z1475,Z1475⟩,⟨Z2481,(R Z6494 u28 28),Z2481,Z2481⟩,⟨Z3611,(R Z7128 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z702 u80 80),Z4932,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5586,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2842,Z6743,Z2842,Z2842⟩,⟨Z3821,(R Z7295 u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4136 u84 84),Z7613,(R u65 Z66 65)⟩,⟨Z1050,(R Z5101 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R Z5809 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),(R Z6886 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4367,(R Z7767 u28 28),(R u71 Z328 71)⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨Z2280,(R Z6154 u44 44),Z2280,Z2280⟩,⟨Z3451,Z7002,Z3451,Z3451⟩⟩,⟨⟨(R Z545 u107 107),(R Z4614 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R Z5480 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),(R Z6566 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3654,Z7158,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z745 71),Z4973,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5624 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6768,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3862,(R Z7349 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4176 u84 84) u117 117),Z7657,(R Z163 u12 12)⟩,⟨Z1110,(R Z5125 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2022 71),Z5862,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6911,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4419,(R Z7823 u44 44),(R u7 Z344 7)⟩,⟨Z1361,(R Z5279 u107 107),Z1361,Z1361⟩,⟨(R (R u109 Z2344 109) u125 125),Z6270,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3503,Z7035,Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4687,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1580,Z5511,Z1580,Z1580⟩,⟨(R Z2637 u52 52),Z6650,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R Z7197 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5012 u107 107),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5666 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2949 121),Z6812,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3884,(R Z7436 u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4074 u100 100),(R Z7471 u80 80),(R u65 Z20 65)⟩,⟨Z919,(R Z5047 u117 117),Z919,Z919⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5707 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3030 57),(R (R Z6844 u28 28) u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z285,Z4229,(R Z7708 u44 44),Z285⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6006,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3359,Z6959,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R Z4487 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5424,Z1393,Z1393⟩,⟨(R u109 Z2431 109),Z6422,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3572,(R (R Z7078 u44 44) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4912 u84 84) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1605,(R Z5558 u107 107),Z1605,Z1605⟩,⟨(R Z2740 u54 54),Z6725,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3782,Z7262,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u117 117),(R Z7591 u28 28),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1925 38),Z5781,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6866,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u107 107),(R Z7745 u28 28),(R u7 Z315 7)⟩,⟨Z1203,(R Z5192 u84 84),Z1203,Z1203⟩,⟨Z2186,Z6082,Z2186,Z2186⟩,⟨Z3418,Z6984,Z3418,Z3418⟩⟩,⟨⟨Z484,Z4571,Z484,Z484⟩,⟨Z1485,(R Z5452 u100 100),Z1485,Z1485⟩,⟨(R Z2501 u128 128),Z6522,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3616,(R Z7134 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),Z4952,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5596 u100 100),Z1659,Z1659⟩,⟨(R Z2850 u56 56),Z6748,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,(R Z7300 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u84 84) u100 100),(R Z7623 u44 44),Z88⟩,⟨(R Z1072 u117 117),(R Z5108 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5816 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,(R Z6891 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),Z4383,Z7777,(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5248 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6186,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3458,Z7009,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z580 76),(R Z4619 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1554,Z5493,Z1554,Z1554⟩,⟨Z2560,Z6598,Z2560,Z2560⟩,⟨Z3663,Z7176,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R Z4979 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5637,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6780 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3868,(R Z7373 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4186 u84 84),Z7672,(R u76 Z178 76)⟩,⟨(R Z1123 u82 82),(R (R Z5131 u84 84) u100 100),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2035,(R Z5871 u117 117),Z2035,Z2035⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),(R Z4434 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,(R Z5294 u117 117),Z1368,Z1368⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6306 u80 80),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3519,(R Z7049 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R Z623 u45 45),(R Z4695 u117 117),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1584,Z5516,Z1584,Z1584⟩,⟨(R u116 Z2643 116),(R Z6674 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3712,Z7220,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u102 102),(R (R Z5674 u100 100) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3903 u84 84),(R (R Z7444 u28 28) u80 80),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u1 Z5 1)⟩,⟨(R Z859 u82 82),(R Z5027 u107 107),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1770,(R Z5687 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2963 121),(R Z6829 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R Z7690 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u82 82),(R (R Z5148 u84 84) u107 107),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u120 Z2076 120),Z5962,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),Z4451,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨(R u126 Z2393 126),(R Z6322 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z7060,Z3545,Z3545⟩⟩,⟨⟨(R u109 Z632 109),(R Z4715 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1591,(R (R Z5528 u100 100) u117 117),Z1591,Z1591⟩,⟨(R u116 Z2648 116),Z6706,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3722,Z7240,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4084,Z7567,(R u65 Z26 65)⟩,⟨Z928,Z5056,Z928,Z928⟩,⟨Z1825,(R Z5759 u107 107),Z1825,Z1825⟩,⟨(R u121 Z3045 121),(R Z6852 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4247,Z7724,(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5176 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6026,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3378,Z6966,Z3378,Z3378⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4498 u100 100) u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5433,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨Z3589,Z7102,Z3589,Z3589⟩⟩,⟨⟨Z686,(R Z4919 u84 84),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5573 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6733 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,Z7273,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4122 u84 84),Z7597,(R u1 Z42 1)⟩,⟨(R u18 Z973 18),(R Z5092 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5796 u107 107),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6875,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4347,(R Z7753 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5218 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z6122,Z2204,Z2204⟩,⟨Z3428,(R Z6993 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z514 u12 12),Z4586,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1497 u125 125),Z5468,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩,⟨Z3642,Z7147,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),Z4960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5613 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2869,Z6756,Z2869,Z2869⟩,⟨Z3840,(R Z7328 u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4162 u84 84),Z7636,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u18 Z1077 18),(R (R Z5115 u84 84) u100 100),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u71 Z2010 71),(R Z5848 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3235 u64 64),Z6896,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4402,(R Z7799 u44 44),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5268 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2328 109),Z6206,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3472,(R Z7018 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z588 76),Z4666,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1560,(R Z5499 u117 117),Z1560,Z1560⟩,⟨Z2613,(R Z6614 u44 44),Z2613,Z2613⟩,⟨Z3675,Z7185,Z3675,Z3675⟩⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨(R u38 Z1718 38),(R Z5643 u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u57 Z2942 57),(R Z6787 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3877,(R Z7415 u80 80),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4051 u84 84),(R Z7461 u80 80),(R u1 Z13 1)⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z5038 u117 117),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1782,(R (R Z5694 u100 100) u117 117),Z1782,Z1782⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6834,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4214,(R Z7696 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z5978,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3339,(R Z6934 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),Z4463,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z5306,Z1386,Z1386⟩,⟨Z2408,(R Z6338 u80 80),Z2408,Z2408⟩,⟨Z3550,(R Z7069 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z646,Z4730,Z646,Z646⟩,⟨Z1597,Z5545,Z1597,Z1597⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6716 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3760,Z7245,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4094,Z7582,(R u65 Z30 65)⟩,⟨Z940,(R (R Z5061 u84 84) u100 100),Z940,Z940⟩,⟨(R (R Z1843 u44 44) u52 52),Z5772,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z3057 121),Z6858,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4314,(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R Z6042 u80 80),Z2167,Z2167⟩,⟨Z3386,Z6973,Z3386,Z3386⟩⟩,⟨⟨(R u26 Z460 26),(R Z4510 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1470 u30 30),Z5438,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6474,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3595,Z7120,Z3595,Z3595⟩⟩,⟨⟨(R Z699 u80 80),Z4927,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1637,Z5580,Z1637,Z1637⟩,⟨Z2836,Z6739,Z2836,Z2836⟩,⟨Z3808,(R Z7283 u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4131 u84 84),Z7607,(R u65 Z62 65)⟩,⟨Z1032,(R Z5097 u84 84),Z1032,Z1032⟩,⟨Z1977,(R (R Z5803 u107 107) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3204 126),Z6882,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4362,(R Z7762 u28 28),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5231 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2210 u44 44),Z6142,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3445,(R Z6998 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z520 76),(R Z4602 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1535 126),(R Z5475 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R Z6551 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7154 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z4965,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5620 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6761,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3859,Z7337,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R Z4170 u84 84),(R Z7647 u28 28),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5121 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5856,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,(R Z6902 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),Z7811,(R u7 Z341 7)⟩,⟨Z1341,(R Z5273 u117 117),Z1341,Z1341⟩,⟨(R u109 Z2336 109),Z6230,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3498,(R Z7027 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4675,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1566,(R Z5505 u117 117),Z1566,Z1566⟩,⟨Z2632,(R Z6638 u44 44),Z2632,Z2632⟩,⟨Z3691,(R Z7193 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z783 u12 12),(R Z4997 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1729 38),(R Z5649 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2946 57),Z6809,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,(R Z7420 u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4062,(R Z7467 u80 80),(R u1 Z17 1)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z5043 u117 117),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1791,(R Z5701 u100 100),Z1791,Z1791⟩,⟨(R u57 Z3021 57),(R Z6841 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4219 u107 107),Z7705,(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5994,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3353,(R Z6939 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4478 u100 100) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5419 u100 100),Z1390,Z1390⟩,⟨(R Z2427 u45 45),(R Z6410 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3568,(R Z7074 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z657,(R Z4908 u84 84),Z657,Z657⟩,⟨Z1602,Z5550,Z1602,Z1602⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6721 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3776,(R Z7252 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4103,(R Z7588 u28 28),(R u65 Z34 65)⟩,⟨Z954,(R Z5067 u84 84),Z954,Z954⟩,⟨(R Z1897 u45 45),Z5777,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6863,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4322 u100 100),(R Z7742 u28 28),(R u7 Z309 7)⟩,⟨Z1187,(R Z5186 u84 84),Z1187,Z1187⟩,⟨Z2180,Z6070,Z2180,Z2180⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z477 76),(R Z4556 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1476,(R Z5448 u100 100),Z1476,Z1476⟩,⟨Z2482,Z6502,Z2482,Z2482⟩,⟨Z3613,(R Z7129 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z703,(R Z4933 u117 117),Z703,Z703⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5588 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2843,(R Z6744 u44 44),Z2843,Z2843⟩,⟨Z3823,(R (R Z7297 u28 28) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u84 84),(R Z7614 u44 44),(R u65 Z68 65)⟩,⟨Z1051,(R Z5102 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z5810 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z6888,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4371,Z7769,(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5241,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u76 Z2281 76),Z6166,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z574 76),(R Z4615 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1546 126),Z5488,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6574,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R Z7163 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),(R Z4975 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5633,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6771,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3863,(R Z7353 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z164,(R Z4182 u84 84),Z7659,Z164⟩,⟨Z1112,(R Z5126 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6912,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u100 100),(R Z7827 u44 44),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5281 u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6278 u44 44),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3505,Z7045,Z3505,Z3505⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨Z1581,(R Z5512 u107 107),Z1581,Z1581⟩,⟨(R Z2638 u52 52),Z6654,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3707,(R (R Z7198 u44 44) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5667 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2951 121),Z6813,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,(R Z7437 u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4075 u100 100),(R (R Z7475 u44 44) u80 80),(R u65 Z21 65)⟩,⟨Z921,Z5049,Z921,Z921⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5754 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3031 57),(R Z6845 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z287,Z4231,Z7709,Z287⟩,⟨(R u71 Z1158 71),(R (R Z5164 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6010,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z4490 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),Z5425,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2437,Z6426,Z2437,Z2437⟩,⟨Z3574,Z7096,Z3574,Z3574⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4914 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨(R Z2741 u54 54),Z6726,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3784,Z7265,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4114,(R Z7592 u28 28),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1928 38),Z5782,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z3105 116),Z6868,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4335 u107 107),(R Z7747 u28 28),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R Z5210 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2187,(R Z6086 u44 44),Z2187,Z2187⟩,⟨Z3422,Z6985,Z3422,Z3422⟩⟩,⟨⟨(R Z491 u90 90),(R Z4575 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1487,(R Z5453 u100 100),Z1487,Z1487⟩,⟨(R (R Z2503 u80 80) u128 128),Z6530,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3618,(R Z7136 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),Z4953,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5597 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2856 120),(R Z6749 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,(R Z7302 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4143 u84 84) u100 100),Z7624,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5109 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),(R Z4386 u107 107),(R Z7778 u44 44),(R u71 Z333 71)⟩,⟨(R u57 Z1250 57),(R (R Z5249 u100 100) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u109 Z2322 109),Z6190,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,Z7011,Z3465,Z3465⟩⟩,⟨⟨(R u76 Z581 76),Z4650,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1555,Z5494,Z1555,Z1555⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6602,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3668,Z7179,Z3668,Z3668⟩⟩,⟨⟨Z761,(R Z4982 u107 107),Z761,Z761⟩,⟨Z1706,Z5638,Z1706,Z1706⟩,⟨(R u57 Z2938 57),(R Z6782 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3873,Z7378,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4187 u84 84),(R Z7682 u44 44),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1124 u82 82),(R (R Z5132 u84 84) u100 100),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u38 Z2041 38),(R Z5915 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z367 71),(R Z4435 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z6310 u28 28) u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩,⟨⟨(R Z625 u45 45),Z4702,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1585,(R Z5517 u117 117),Z1585,Z1585⟩,⟨(R u116 Z2644 116),(R Z6675 u44 44),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,Z7222,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),Z5020,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5675 u100 100) u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),(R Z6819 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3915,(R (R Z7445 u28 28) u80 80),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R Z7453 u80 80),(R u1 Z6 1)⟩,⟨(R u26 (R u18 Z866 18) 26),(R Z5028 u107 107),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨Z1771,(R (R Z5689 u100 100) u117 117),Z1771,Z1771⟩,⟨(R (R u121 Z2964 121) u125 125),Z6831,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R Z7691 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5150 u84 84),Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u102 102),Z5963,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3328,Z6927,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R Z4454 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨Z2401,(R Z6326 u80 80),Z2401,Z2401⟩,⟨Z3546,Z7061,Z3546,Z3546⟩⟩,⟨⟨(R u109 Z635 109),(R Z4717 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1592,(R Z5530 u100 100),Z1592,Z1592⟩,⟨(R u116 Z2649 116),Z6713,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3756,Z7241,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4086 u107 107),(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨Z932,(R Z5058 u84 84),Z932,Z932⟩,⟨Z1831,Z5768,Z1831,Z1831⟩,⟨(R u121 Z3046 121),Z6853,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4248,(R Z7727 u44 44),(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5177 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6030,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,(R Z6967 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4500 u100 100) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1447,(R Z5434 u107 107),Z1447,Z1447⟩,⟨Z2463,Z6450,Z2463,Z2463⟩,⟨Z3591,(R Z7103 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z687,(R Z4920 u84 84),Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5575,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6735,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3803,(R Z7274 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4123 u84 84),(R Z7601 u44 44),(R u18 (R u1 Z43 1) 18)⟩,⟨Z976,(R (R Z5093 u84 84) u107 107),Z976,Z976⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z5800 u107 107),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6877,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R Z7754 u28 28),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),Z5220,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,(R Z6130 u28 28),Z2207,Z2207⟩,⟨Z3430,(R Z6994 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z515 u12 12),Z4587,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1498 u125 125),(R Z5469 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),(R Z6543 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7148 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),Z4961,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z5615,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2877 u117 117),Z6757,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3841,Z7332,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4165 u84 84),Z7637,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5117 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5849 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3254,(R Z6897 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z338 7),Z4403,Z7802,(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5270,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2330 109),Z6214,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3473,Z7019,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z592 76),Z4667,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1562,Z5501,Z1562,Z1562⟩,⟨Z2625,Z6618,Z2625,Z2625⟩,⟨Z3677,(R Z7189 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z778,Z4990,Z778,Z778⟩,⟨(R u38 Z1723 38),Z5645,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2943 57),(R Z6788 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3878,(R Z7416 u80 80),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4052 u84 84),(R Z7463 u80 80),(R u1 Z14 1)⟩,⟨(R u18 Z877 18),Z5040,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1787,(R Z5696 u100 100),Z1787,Z1787⟩,⟨Z3018,(R Z6835 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4215,Z7697,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5155 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5982,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3341,(R (R Z6936 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),Z4466,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R Z5308 u117 117),Z1387,Z1387⟩,⟨Z2409,(R Z6346 u80 80),Z2409,Z2409⟩,⟨Z3563,(R Z7070 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z652,Z4731,Z652,Z652⟩,⟨Z1598,Z5546,Z1598,Z1598⟩,⟨(R u116 Z2694 116),Z6718,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3762,(R Z7248 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4095,Z7583,(R u65 Z31 65)⟩,⟨Z941,(R Z5063 u84 84),Z941,Z941⟩,⟨(R (R Z1844 u44 44) u52 52),Z5773,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3059 121),(R Z6859 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4315,(R Z7735 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5182 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z6043 u80 80),Z2171,Z2171⟩,⟨Z3388,Z6975,Z3388,Z3388⟩⟩,⟨⟨(R Z462 u12 12),(R Z4511 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5439 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6478 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3596,Z7121,Z3596,Z3596⟩⟩,⟨⟨(R Z700 u80 80),(R Z4928 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1643,(R Z5582 u117 117),Z1643,Z1643⟩,⟨Z2838,Z6740,Z2838,Z2838⟩,⟨Z3809,(R Z7287 u44 44),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4134 u84 84),(R Z7608 u44 44),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5098 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z5805 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),Z6884,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4364,(R (R Z7763 u28 28) u44 44),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z5233,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2212 u44 44),Z6146,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3446,(R Z7000 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),(R Z4603 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1536 126),(R (R Z5477 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2524 57),(R (R Z6554 u28 28) u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,Z7155,Z3651,Z3651⟩⟩,⟨⟨Z728,Z4966,Z728,Z728⟩,⟨(R u65 Z1694 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6764 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3860,Z7338,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z160,(R Z4172 u84 84),(R Z7649 u28 28),Z160⟩,⟨Z1104,(R Z5122 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2019 71),(R Z5858 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6909,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4414,(R Z7812 u44 44),(R u7 Z342 7)⟩,⟨Z1355,Z5275,Z1355,Z1355⟩,⟨(R u109 Z2339 109),Z6242,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3500,Z7028,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z596 76),(R Z4679 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1574,Z5508,Z1574,Z1574⟩,⟨(R Z2634 u52 52),(R Z6639 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3692,(R Z7194 u80 80),Z3692,Z3692⟩⟩,⟨⟨Z811,(R (R Z4998 u100 100) u117 117),Z811,Z811⟩,⟨Z1746,Z5652,Z1746,Z1746⟩,⟨(R u57 Z2947 57),Z6810,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7427 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4067,(R Z7469 u80 80),(R u1 Z18 1)⟩,⟨(R u26 (R u18 Z884 18) 26),Z5045,(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5703 u100 100) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R Z4220 u107 107),Z7706,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R Z6941 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4480 u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5421,Z1391,Z1391⟩,⟨(R u109 Z2429 109),(R Z6411 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3569,(R Z7075 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z663,(R (R Z4909 u84 84) u100 100),Z663,Z663⟩,⟨Z1603,(R Z5553 u107 107),Z1603,Z1603⟩,⟨Z2732,Z6723,Z2732,Z2732⟩,⟨Z3778,(R (R Z7253 u28 28) u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4106 u117 117),(R Z7589 u28 28),Z35⟩,⟨Z958,(R Z5068 u84 84),Z958,Z958⟩,⟨(R u109 Z1908 109),Z5778,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6864,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4330,(R Z7743 u28 28),(R u7 Z312 7)⟩,⟨Z1193,(R (R Z5188 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2183,Z6074,Z2183,Z2183⟩,⟨Z3415,(R Z6982 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z479 76),Z4566,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1481,(R Z5449 u100 100),Z1481,Z1481⟩,⟨Z2485,Z6506,Z2485,Z2485⟩,⟨Z3614,(R Z7130 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z704 u80 80),Z4935,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5592 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2848 u56 56),Z6745,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,(R Z7298 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4139 u84 84),Z7615,(R u65 Z70 65)⟩,⟨Z1054,(R Z5105 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z6889,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4374 u100 100),(R Z7772 u44 44),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5243 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u76 Z2284 76),(R Z6174 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3454,Z7004,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z575 76),(R Z4616 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1547 u90 90),(R Z5490 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2548 121),Z6582,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R Z7167 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z748 71),Z4977,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5634 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2920 120),Z6772,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3864,(R Z7356 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4183 u84 84),(R Z7663 u44 44),(R Z165 u12 12)⟩,⟨Z1116,(R (R Z5128 u84 84) u100 100),Z1116,Z1116⟩,⟨Z2030,(R Z5865 u117 117),Z2030,Z2030⟩,⟨Z3317,(R Z6913 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R Z4423 u100 100),(R Z7843 u44 44),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5283 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6298 u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3506,Z7046,Z3506,Z3506⟩⟩,⟨⟨Z620,Z4690,Z620,Z620⟩,⟨Z1582,Z5514,Z1582,Z1582⟩,⟨(R u116 Z2640 116),Z6662,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,(R Z7199 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z825 1),Z5016,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5668 u100 100) u117 117),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2952 121),(R Z6814 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,(R Z7439 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4076 u100 100),(R (R Z7479 u44 44) u80 80),(R u65 Z22 65)⟩,⟨Z922,Z5050,Z922,Z922⟩,⟨(R Z1817 u107 107),(R Z5755 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3032 57),(R Z6847 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z290,Z4233,Z7713,Z290⟩,⟨(R u71 Z1161 71),(R Z5172 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6014 u44 44),Z2136,Z2136⟩,⟨Z3373,Z6962,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4492 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5426,Z1427,Z1427⟩,⟨(R u109 Z2441 109),Z6430,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4915 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z5568 u117 117),Z1614,Z1614⟩,⟨(R Z2743 u54 54),(R Z6727 u44 44),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3786,Z7266,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R (R Z7593 u28 28) u44 44),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5088 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1931 38),(R Z5784 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 Z3106 116),Z6869,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4342,(R Z7749 u28 28),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),Z5212,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2188,Z6098,Z2188,Z2188⟩,⟨Z3424,Z6987,Z3424,Z3424⟩⟩,⟨⟨Z506,(R Z4576 u117 117),Z506,Z506⟩,⟨Z1490,(R Z5464 u107 107),Z1490,Z1490⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6534 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3619,Z7138,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R Z4954 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5608 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2859 120),Z6751,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3835,(R (R Z7303 u44 44) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4150 u84 84),(R Z7627 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5111 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5839 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3232 u64 64),Z6893,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z334,(R Z4387 u107 107),(R Z7787 u44 44),Z334⟩,⟨(R u121 Z1274 121),(R Z5252 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2323 109),(R Z6194 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3469,(R Z7012 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z582 76),Z4654,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1557,(R Z5495 u117 117),Z1557,Z1557⟩,⟨(R u116 Z2589 116),Z6606,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3670,Z7181,Z3670,Z3670⟩⟩,⟨⟨Z762,Z4985,Z762,Z762⟩,⟨Z1712,(R Z5639 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2939 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3874,(R Z7412 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,Z4195,(R Z7684 u44 44),Z194⟩,⟨(R Z1125 u82 82),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u38 Z2045 38),Z5954,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3323,(R Z6922 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z370 71),Z4443,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5297,Z1372,Z1372⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z6311 u28 28) u80 80),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨Z628,Z4703,Z628,Z628⟩,⟨Z1586,Z5519,Z1586,Z1586⟩,⟨(R u116 Z2645 116),Z6678,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,(R Z7223 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R Z5023 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u121 Z2957 121),Z6821,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3923,(R (R Z7446 u28 28) u80 80),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3955,(R Z7454 u80 80),(R u1 Z7 1)⟩,⟨(R u26 (R u18 Z869 18) 26),Z5036,(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨Z1773,(R Z5691 u100 100),Z1773,Z1773⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6832,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4206 u100 100),(R Z7692 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5151 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨Z3333,(R Z6928 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z395 1),(R Z4455 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1379,(R Z5303 u117 117),Z1379,Z1379⟩,⟨Z2406,(R Z6330 u80 80),Z2406,Z2406⟩,⟨Z3547,Z7063,Z3547,Z3547⟩⟩,⟨⟨(R u109 Z641 109),(R Z4719 u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1594,(R Z5531 u100 100),Z1594,Z1594⟩,⟨Z2658,Z6714,Z2658,Z2658⟩,⟨Z3757,Z7243,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4087 u107 107),(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨Z935,(R Z5059 u84 84),Z935,Z935⟩,⟨(R (R Z1839 u44 44) u52 52),Z5769,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4250,(R Z7729 u44 44),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5178 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6031,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z6968,Z3384,Z3384⟩⟩,⟨⟨(R u26 Z457 26),(R Z4506 u100 100),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1461,Z5436,Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6454 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3593,Z7104,Z3593,Z3593⟩⟩,⟨⟨Z695,Z4922,Z695,Z695⟩,⟨Z1633,Z5576,Z1633,Z1633⟩,⟨(R u126 Z2816 126),Z6737,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3805,Z7275,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),Z7602,(R u1 Z44 1)⟩,⟨(R u18 Z982 18),(R Z5095 u84 84),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z5801 u107 107),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6878 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4351,(R (R Z7759 u28 28) u44 44),(R u71 Z322 71)⟩,⟨Z1222,Z5221,Z1222,Z1222⟩,⟨Z2208,Z6134,Z2208,Z2208⟩,⟨Z3441,(R Z6995 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z518 u12 12),(R Z4594 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1499 u125 125),Z5471,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),(R Z6546 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7149,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R Z4962 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1680,Z5616,Z1680,Z1680⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6759,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3854,(R Z7333 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4166 u84 84),(R Z7639 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u18 Z1082 18),(R (R Z5118 u84 84) u107 107),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u71 Z2013 71),Z5852,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3255,Z6898,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z339 7),Z4404,(R Z7804 u44 44),(R u7 Z339 7)⟩,⟨(R Z1282 u90 90),Z5271,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u109 Z2332 109),(R Z6218 u44 44),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3489,Z7021,Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4671,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1563,Z5502,Z1563,Z1563⟩,⟨Z2626,Z6626,Z2626,Z2626⟩,⟨Z3679,(R Z7191 u80 80),Z3679,Z3679⟩⟩,⟨⟨(R Z779 u12 12),(R Z4992 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1724 38),Z5646,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2944 57),(R (R Z6789 u44 44) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3879,(R Z7418 u80 80),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R (R Z7464 u44 44) u80 80),(R u1 Z15 1)⟩,⟨(R u26 (R u18 Z879 18) 26),Z5041,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1788,(R Z5697 u100 100),Z1788,Z1788⟩,⟨(R u57 Z3019 57),(R Z6839 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,Z4216,Z7698,Z247⟩,⟨(R u7 Z1141 7),(R Z5156 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z5986,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,(R Z6937 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4467,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5309 u117 117),Z1388,Z1388⟩,⟨Z2411,Z6402,Z2411,Z2411⟩,⟨Z3564,(R (R Z7072 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z653,(R Z4904 u84 84),Z653,Z653⟩,⟨Z1600,(R Z5547 u117 117),Z1600,Z1600⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6719,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3763,(R Z7249 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4099,(R Z7584 u44 44),(R u65 Z32 65)⟩,⟨Z942,(R (R Z5064 u84 84) u107 107),Z942,Z942⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R Z3069 u107 107),Z6860,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z4316,(R (R Z7737 u28 28) u44 44),(R u7 Z306 7)⟩,⟨Z1177,(R (R Z5183 u84 84) u117 117),Z1177,Z1177⟩,⟨Z2173,Z6050,Z2173,Z2173⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z467 76),(R Z4554 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1472 u30 30),Z5441,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6490,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3609,(R Z7124 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R Z701 u80 80),Z4931,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1654 u128 128),(R Z5583 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2840,Z6741,Z2840,Z2840⟩,⟨Z3818,(R Z7294 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4135 u84 84),Z7609,(R u65 Z65 65)⟩,⟨Z1046,(R Z5100 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5806 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z6885,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4366,(R (R Z7765 u28 28) u44 44),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5234,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2213 u44 44),Z6150,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3447,Z7001,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4606 u107 107) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1541 126),(R Z5479 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,Z7157,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z742 71),(R Z4970 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5623 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2914 120),Z6767,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3861,Z7340,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4175 u84 84) u117 117),(R Z7656 u44 44),(R Z162 u12 12)⟩,⟨Z1105,(R (R Z5123 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5859 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6910,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4415,(R Z7814 u44 44),(R u7 Z343 7)⟩,⟨Z1358,Z5276,Z1358,Z1358⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6254 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3501,Z7030,Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4686,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1577,(R Z5509 u100 100),Z1577,Z1577⟩,⟨(R Z2635 u52 52),Z6642,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3694,(R Z7195 u80 80),Z3694,Z3694⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5000 u100 100),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1758,(R (R Z5663 u100 100) u107 107),Z1758,Z1758⟩,⟨(R (R u57 Z2948 57) u58 58),Z6811,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3883,(R (R Z7434 u28 28) u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R (R Z7470 u44 44) u80 80),(R u65 Z19 65)⟩,⟨(R u18 Z887 18),Z5046,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R Z1814 u100 100),(R (R Z5704 u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3029 57),(R Z6843 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z284,Z4226,Z7707,Z284⟩,⟨(R u7 Z1148 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R (R Z6942 u44 44) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R Z4486 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R Z5422 u107 107),Z1392,Z1392⟩,⟨(R u109 Z2430 109),Z6418,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3570,(R Z7077 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4911 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1604,(R Z5557 u107 107),Z1604,Z1604⟩,⟨Z2735,Z6724,Z2735,Z2735⟩,⟨Z3780,(R Z7254 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4107 u117 117),(R Z7590 u28 28),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z5069 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5779 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6865 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4331,(R (R Z7744 u28 28) u44 44),(R u7 Z314 7)⟩,⟨Z1199,(R (R Z5189 u84 84) u117 117),Z1199,Z1199⟩,⟨Z2185,Z6075,Z2185,Z2185⟩,⟨Z3417,Z6983,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z481 76),Z4570,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1484,(R (R Z5450 u100 100) u117 117),Z1484,Z1484⟩,⟨Z2491,(R Z6518 u44 44),Z2491,Z2491⟩,⟨Z3615,(R Z7132 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z705,Z4936,Z705,Z705⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5594 u100 100) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2849 u56 56),Z6747,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3825,(R Z7299 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4141 u84 84) u100 100),Z7617,(R Z87 u82 82)⟩,⟨Z1070,(R (R Z5106 u84 84) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R (R Z5813 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6890,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4382,Z7775,(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5245,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u76 Z2287 76),Z6182,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3456,Z7008,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z576 76),(R Z4618 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z6586 u44 44),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,(R Z7173 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),Z4978,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6774,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3866,Z7364,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4184 u84 84),Z7668,(R Z166 u12 12)⟩,⟨Z1118,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1118,Z1118⟩,⟨(R u38 Z2031 38),Z5868,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3318,Z6916,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),Z4431,(R Z7845 u44 44),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5292,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6302 u80 80),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3517,Z7048,Z3517,Z3517⟩⟩,⟨⟨(R Z621 u45 45),Z4691,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1583,Z5515,Z1583,Z1583⟩,⟨(R u116 Z2642 116),Z6670,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z827 1),(R Z5017 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),(R Z5670 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2953 121),Z6815,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3899,(R (R Z7440 u44 44) u80 80),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R (R Z7483 u44 44) u80 80),(R u65 Z23 65)⟩,⟨Z924,(R Z5052 u117 117),Z924,Z924⟩,⟨Z1819,(R Z5756 u107 107),Z1819,Z1819⟩,⟨(R u57 Z3033 57),Z6848,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,Z4234,(R Z7714 u44 44),Z294⟩,⟨(R u71 Z1163 71),(R Z5173 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6015 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩,⟨⟨Z436,(R Z4494 u100 100),Z436,Z436⟩,⟨(R u76 Z1430 76),Z5429,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u109 Z2443 109),(R Z6434 u44 44),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3577,Z7099,Z3577,Z3577⟩⟩,⟨⟨Z683,(R Z4916 u84 84),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5570,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2744 u54 54),Z6731,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3787,Z7267,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4118,(R Z7594 u28 28),(R u1 Z40 1)⟩,⟨Z969,(R Z5089 u84 84),Z969,Z969⟩,⟨(R u38 Z1937 38),(R Z5785 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z3117 116),(R Z6870 u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4343,(R (R Z7750 u28 28) u44 44),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),Z5216,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2200,(R Z6110 u80 80),Z2200,Z2200⟩,⟨Z3425,(R Z6988 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z509,Z4582,Z509,Z509⟩,⟨(R Z1495 u125 125),Z5466,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6538 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3620,Z7145,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),Z5611,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2860 120),Z6753,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3837,Z7320,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4151 u84 84),(R Z7629 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5113 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3233 u64 64),Z6894,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4399,(R Z7791 u44 44),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5254 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2325 109),Z6198,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3470,Z7016,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z586 76),Z4655,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1558,Z5497,Z1558,Z1558⟩,⟨(R u116 Z2598 116),Z6610,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3672,Z7183,Z3672,Z3672⟩⟩,⟨⟨Z768,Z4986,Z768,Z768⟩,⟨(R u38 Z1713 38),Z5641,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u57 Z2940 57),(R Z6785 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3875,(R (R Z7413 u28 28) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4196,(R Z7688 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z5136 u84 84) u100 100),Z1126,Z1126⟩,⟨(R Z2055 u56 56),Z5958,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3324,Z6923,Z3324,Z3324⟩⟩,⟨⟨(R Z386 u80 80),Z4447,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1373,Z5298,Z1373,Z1373⟩,⟨(R u126 Z2386 126),(R Z6314 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,(R Z7058 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u109 Z629 109),Z4704,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1588,(R Z5522 u100 100),Z1588,Z1588⟩,⟨(R u116 Z2646 116),Z6686,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3716,Z7224,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z5024 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R (R Z5678 u100 100) u107 107),Z1767,Z1767⟩,⟨(R u121 Z2961 121),Z6822,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3927 u100 100),(R (R Z7447 u28 28) u80 80),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36910 ok36910)
