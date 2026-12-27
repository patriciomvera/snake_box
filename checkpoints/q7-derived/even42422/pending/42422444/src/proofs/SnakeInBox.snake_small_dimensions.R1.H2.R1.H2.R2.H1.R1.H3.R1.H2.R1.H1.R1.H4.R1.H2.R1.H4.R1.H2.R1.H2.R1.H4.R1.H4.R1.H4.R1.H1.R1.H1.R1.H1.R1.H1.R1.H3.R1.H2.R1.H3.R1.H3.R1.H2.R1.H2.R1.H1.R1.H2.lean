import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33909 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740903416971292) (lf 7674755358550294872112) (lf 90117)) (node (lf 88859811120685952352403462) (lf 5771952168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174300739) (lf 134703730999304) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 3020038157) (lf 100064618414134) (lf 3020038157) (lf 3020038157)) (node (lf 16040583343) (lf 1026915279752052780) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1103492970520854566) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 909828289731313684) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 123154362794070) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 102261695627322) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 891794094777597960) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473717) (lf 936833390257373210) (lf 3473717) (lf 3473717))) (node (node (lf 103914386186389) (lf 864776897476165660) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570617411) (lf 1117019159478976584) (lf 5570617411) (lf 5570617411)) (node (lf 15503777959) (lf 882809985133166600) (lf 15503777959) (lf 15503777959)) (node (lf 3277151) (lf 7453250308979743342630) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 936857586492899398) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 7114244136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254455284219916) (lf 1103496267310956556) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7986667575) (lf 891813890684928012) (lf 7986667575) (lf 7986667575))) (node (node (lf 253963) (lf 102260353220619) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 837769593363054646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 134703463465030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178773) (lf 6272586621870053474326) (lf 3178773) (lf 3178773))) (node (node (lf 14295408773) (lf 136347495645195) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 105560230395968) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457250336) (lf 999881586956746760) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 7305766421785276301338) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 1035913683048022044) (lf 2080595991) (lf 2080595991)) (node (lf 6778560579) (lf 9150611997831264501844) (lf 6778560579) (lf 6778560579)) (node (lf 109412288176133265261412394) (lf 936859778536783880) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 7969849215037097885734) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106501) (lf 9060401192) (lf 7969930293024530235454) (lf 106501)) (node (lf 103915728511147) (lf 7822239236948668891180) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 1103475377260806166) (lf 14966989007) (lf 14966989007)) (node (lf 1007707) (lf 8781587004781436207116) (lf 1007707) (lf 1007707))) (node (node (lf 1433735) (lf 9060401224) (lf 1433735) (lf 1433735)) (node (lf 34638307680295) (lf 9150539923744552026166) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 1103500669115629636) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3375389) (lf 999881586956828694) (lf 3375389) (lf 3375389))) (node (node (lf 14563860629) (lf 126450951569419) (lf 14563860629) (lf 14563860629)) (node (lf 11732412989545260630046) (lf 8486529200181396406336) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 118753161641992) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 972868784883023904) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 94563771711528) (lf 53330676293661) (lf 53330676293661)) (node (lf 47833655337027) (lf 136347495776342) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493627121710) (lf 7010429357724455305228) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3539315) (lf 828759099868315690) (lf 3539315) (lf 3539315)))) (node (node (node (lf 40134926016521) (lf 94567060275244) (lf 7969930297422576746566) (lf 40134926016521)) (node (lf 7449485359) (lf 954857684640268332) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1103500666297057306) (lf 15101206735) (lf 15101206735)) (node (lf 16510730430) (lf 882786895388737556) (lf 16510730430) (lf 16510730430))) (node (node (lf 11879456909) (lf 136348770959432) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 9150611981338590085174) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 765688905285599240) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 891813891356016662) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 774704902646890524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 126450683002952) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 936842186350477320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 891820483057057824) (lf 3424597) (lf 3424597))) (node (node (lf 368681) (lf 102259413696552) (lf 368681) (lf 368681)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723101360) (lf 6272586616372495335436) (lf 130857723101360) (lf 130857723101360)) (node (lf 3506557) (lf 891813893100847152) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 954848888546885643) (lf 7969930285327948841008) (lf 155659)) (node (lf 1035927981061849222) (lf 126450682888232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13826089098) (lf 118755510910984) (lf 13826089098) (lf 13826089098)) (node (lf 1859763) (lf 7674593209172499939340) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 100064886964278) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416572945) (lf 1026915279752085548) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531272257522515988) (lf 1103512761730449446) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 7305793440084505690132) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 7114244107) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1116994970223067194) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393488019486) (lf 999880487445102600) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408183) (lf 7231871359099246788634) (lf 3408183) (lf 3408183))) (node (node (lf 121506572181645) (lf 1026906483658915868) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 1026937269984608340) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 972881979022753800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 7674638259462424887334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 94560953106443) (lf 936859785516154954) (lf 1335435)) (node (lf 783720904639398026) (lf 126450683035688) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1103473178103300116) (lf 5436465227) (lf 5436465227)) (node (lf 2023607) (lf 7305766414088694906892) (lf 2023607) (lf 2023607))) (node (node (lf 647199) (lf 1035930178205564986) (lf 647199) (lf 647199)) (node (lf 417811) (lf 100061330079798) (lf 417811) (lf 417811)) (node (lf 48934106587159) (lf 134704671424600) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293461) (lf 7674539171474529533974) (lf 3293461) (lf 3293461))) (node (node (lf 47830836371475) (lf 1026943867054456843) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559197) (lf 8412670166292385923136) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 792718200033984520) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506497) (lf 7674728324857902694426) (lf 3506497) (lf 3506497))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 123151745499222) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742821) (lf 972891874627551240) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 8191237165519779430438) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 125353386082344) (lf 8191246189211708604484) (lf 10000375941)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1103489670912180246) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7674521155976508391444) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 123151745351691) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 100062672371766) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 972886379418288198) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 7969741119849947774998) (lf 3178785) (lf 3178785))) (node (node (lf 14496743572) (lf 136348770959466) (lf 14496743572) (lf 14496743572)) (node (lf 12953575611) (lf 9150620994035402981440) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 855775192826560520) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 882802288551657504) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 1035922479140667432) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1035953265466703962) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958095) (lf 7674512144379207122956) (lf 1958095) (lf 1958095)) (node (lf 3424633) (lf 891813892698193962) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205152083120300038) (lf 94567328825388) (lf 8781623065464292442182) (lf 9740205152083120300038)) (node (lf 4228243495) (lf 1026915279751938092) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 134702925594656) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 972858889278324756) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 116554273030155) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 954865381221662778) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 891789696731021320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 7969876227838769135638) (lf 3244331) (lf 3244331))) (node (node (lf 837756402579759242) (lf 774704904928591900) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 175926222913568) (lf 125351037190216) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 891809487940616200) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 1071964470836232224) (lf 3359063) (lf 3359063))) (node (node (lf 827437) (lf 1026922976333217832) (lf 827437) (lf 827437)) (node (lf 44535120453641) (lf 134699569741832) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899)) (node (lf 9060024331) (lf 7305766433879904206896) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548883) (lf 85771235803164) (lf 972881985465417790) (lf 548883)) (node (lf 2751782921) (lf 116554273030184) (lf 2751782921) (lf 2751782921)) (node (lf 7315529803) (lf 666609718919331852) (lf 7315529803) (lf 7315529803)) (node (lf 2007269) (lf 7453250294686092181516) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 1008906381418037302) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681310224) (lf 1008900881645305900) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 1103496269324222506) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 7674737328758622568468) (lf 3244301) (lf 3244301))) (node (node (lf 5704425491) (lf 136348770959446) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276715) (lf 9150611983537613340730) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 747680004065902600) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 828755800259641370) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651873420) (lf 954848890023739420) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161600707) (lf 1026937269984641108) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 972885277557686280) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 891813892429758502) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 102263641554984) (lf 999913478834339920) (lf 1597603)) (node (lf 3288703019) (lf 123152416636968) (lf 3288703019) (lf 3288703019)) (node (lf 5302214727) (lf 1103489670777962516) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 7453367388276404027404) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1116994971498381370) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1035927976699035702) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 909831586588475454) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277079) (lf 792716001010778134) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044682629126) (lf 123154631311456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244535) (lf 1008911876090413120) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095056) (lf 936833390257324040) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162439) (lf 7674755346455666966554) (lf 3162439) (lf 3162439))) (node (node (lf 14966579355) (lf 1035913683316555804) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 136347495645270) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693613) (lf 1071975465952673800) (lf 7315693613) (lf 7315693613)) (node (lf 3309935) (lf 8191246172719034187814) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 9060565032) (lf 8191291225207982391364) (lf 73735)) (node (lf 1062946280693907596) (lf 837764094731173932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 1103512760656707606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 7231817312605183361044) (lf 1941693) (lf 1941693))) (node (node (lf 2214731789) (lf 125351037042699) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 100062672404534) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 972891876976427088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293473) (lf 7453250300183650320406) (lf 3293473) (lf 3293473))) (node (node (lf 14497022100) (lf 85766739132444) (lf 14497022100) (lf 14497022100)) (node (lf 12953575583) (lf 1008922871206674504) (lf 12953575583) (lf 12953575583)) (node (lf 7315693667) (lf 936839987327189000) (lf 7315693667) (lf 7315693667)) (node (lf 3490125) (lf 972874282441244704) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 100061329932328) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1117019159478976602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 5682272791614206427148) (lf 1958125) (lf 1958125)) (node (lf 3539321) (lf 7674728333653995716650) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 1008900883859898412) (lf 8781623070961850581072) (lf 352267)) (node (lf 11879702695) (lf 954857684774584364) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 134704133701664) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 7453232284685629177876) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 1026937272333533268) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1026922976333332538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388194831515674) (lf 1071933684510195720) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178801) (lf 7674755344256643710998) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 8486322014807327686684) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624304824) (lf 1026943867054456904) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911075) (lf 1071953475719790600) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 936859778536783904) (lf 3277145) (lf 3277145))) (node (node (lf 56628003282983) (lf 954868679756480552) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166948361) (lf 16441933832) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 7969687071156861091852) (lf 811091) (lf 811091)) (node (lf 9060401163) (lf 7674728336952530599984) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1138821) (lf 1008892084880637963) (lf 972885284000301124) (lf 1138821)) (node (lf 32438747504683) (lf 1117009263874179112) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315480589) (lf 1103473177566429196) (lf 7315480589) (lf 7315480589)) (node (lf 8121147479) (lf 7453277316283856453644) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907278172292) (lf 1116992772475125814) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1103490772168654896) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 7674755343157132083220) (lf 3244303) (lf 3244303))) (node (node (lf 10537312403) (lf 126450683035659) (lf 10537312403) (lf 10537312403)) (node (lf 855787295844221082) (lf 105558888218688) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332689952801) (lf 891795194289242120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 909828290133966874) (lf 3211583) (lf 3211583))) (node (node (lf 2214846491) (lf 85769021210652) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1008922871877861460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 936857579513495560) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 999900283486847014) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409359877) (lf 9060286504) (lf 7969876249829001691198) (lf 1409359877)) (node (lf 7315234859) (lf 1117018059967332392) (lf 7315234859) (lf 7315234859)) (node (lf 7449731143) (lf 1103512760522489876) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 7674737324360576057356) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302667) (lf 105559156588555) (lf 1302667) (lf 1302667)) (node (lf 837769598262853778) (lf 8265096208204882935862) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907479) (lf 1103490773510832196) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195163) (lf 891795194289324054) (lf 3195163) (lf 3195163))) (node (node (lf 12282159251) (lf 125351439925259) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148511) (lf 105560230543424) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 107756703186952) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 882796790993436704) (lf 3293511) (lf 3293511))) (node (node (lf 35736342749213) (lf 837764092583575592) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 125351439925334) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 7969930279830390702118) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 7674755370644922777670) (lf 1237127)) (node (lf 1433647) (lf 864785691287486508) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 134702523695130) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577847487) (lf 7969687075554907602964) (lf 16577847487) (lf 16577847487))) (node (node (lf 5435957257) (lf 9329000520) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1008906379203444790) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565960) (lf 675616911396012040) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162407) (lf 7674638250666331865110) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 1026906483658653724) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 1117009263874179144) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 101166478606344) (lf 15369789637) (lf 15369789637)) (node (lf 3293521) (lf 118759604551712) (lf 3293521) (lf 3293521))) (node (node (lf 15235113123) (lf 1035927976698888232) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 9150612004428334268512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040730801) (lf 7453160222693544607756) (lf 16040730801) (lf 16040730801)) (node (lf 3391869) (lf 7969885246033140170794) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1400971) (lf 1116987273641295883) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 954857686116761644) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7231916391796985692180) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 1117009263874179079) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 954865382698156090) (lf 16711622839) (lf 16711622839)) (node (lf 123160135106716) (lf 747678904554258440) (lf 123160135106716) (lf 123160135106716)) (node (lf 3309873) (lf 855768595756744730) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 9150422815860589019164) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 1035953265466703944) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 114361557975048) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 972891874627551264) (lf 3473755) (lf 3473755))) (node (node (lf 88858040197222780681601030) (lf 1026926274868150312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460473106039078920) (lf 16443179016) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023669) (lf 891789696731185164) (lf 2023669) (lf 2023669)) (node (lf 85771235426332) (lf 7674737344151785357360) (lf 85771235426332) (lf 85771235426332)))))) (node (node (node (node (node (lf 155653) (lf 837755296490422283) (lf 7969903263730184568880) (lf 155653)) (node (lf 127005875298467) (lf 6040387624) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 111058929401864) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 7231871351402665394188) (lf 2023635) (lf 2023635))) (node (node (lf 3020005381) (lf 100060390408203) (lf 3020005381) (lf 3020005381)) (node (lf 1450033) (lf 94565114232876) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1103496269055787046) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 936849887495585812) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 123151745466379) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1116994970223034426) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690001999) (lf 909808493555515400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 972862187813208090) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186381) (lf 954848888547246108) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644359235) (lf 136347495776328) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 891817184522125320) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 972886383511928902) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 136347495612456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495254454881517580) (lf 1103500665357533196) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2040055) (lf 909828289194442764) (lf 2040055) (lf 2040055))) (node (node (lf 385035) (lf 102260621656075) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 9150422830154240180278) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 108864000188486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670533) (lf 136348770959450) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107373) (lf 1116998268757803072) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 1071939182068416520) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375425) (lf 7453340374375221149722) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 85769021243420) (lf 4228112411) (lf 4228112411)) (node (lf 5704851525) (lf 1035944469642133588) (lf 5704851525) (lf 5704851525)) (node (lf 109412288167125515646877738) (lf 972888576092618760) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 7305793449980110340134) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 9328869416) (lf 7453376426261984362564) (lf 4630618117)) (node (lf 97318390292621) (lf 819749695953223724) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1103478675795738646) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 5682272796012252938260) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 6040387595) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 1008906378532274230) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1103512763743715396) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 828753600967917590) (lf 3440925) (lf 3440925))) (node (node (lf 14564139159) (lf 1117019160485757030) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405495) (lf 1026926275271098432) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181459523) (lf 130849265942536) (lf 7181459523) (lf 7181459523)) (node (lf 3490121) (lf 891806189405683744) (lf 3490121) (lf 3490121))) (node (node (lf 10625612834976808796176) (lf 94564040146984) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56629748359235) (lf 1026943867054456922) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648378493358686254) (lf 7231790286609372577804) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3252619) (lf 7305703380186586021930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061023700435124228) (lf 954857684640038923) (lf 8191291226307494019142) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 94563771940908) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 134701314785312) (lf 15101206673) (lf 15101206673)) (node (lf 16510599358) (lf 891794094777696276) (lf 16510599358) (lf 16510599358))) (node (node (lf 14026940557) (lf 116557292945492) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 1035927976967716918) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 792710503452475400) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 8191210135125922136086) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 7822194192156302082076) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 7114244168) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 972870983906312200) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 936856480001851424) (lf 3473749) (lf 3473749))) (node (node (lf 6778363945) (lf 102260353220648) (lf 6778363945) (lf 6778363945)) (node (lf 48933166964805) (lf 1117018059967381604) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007735) (lf 6493947545257412608012) (lf 1007735) (lf 1007735)) (node (lf 3539325) (lf 909828291610361904) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286731) (lf 954848892238331932) (lf 8191291214212866113584) (lf 286731)) (node (lf 1035927981531652230) (lf 7114129448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13624688778) (lf 134705073340424) (lf 13624688778) (lf 13624688778)) (node (lf 1728691) (lf 7969741114352389636108) (lf 1728691) (lf 1728691))) (node (node (lf 95117487743109) (lf 100061598367755) (lf 95117487743109) (lf 95117487743109)) (node (lf 91880723694654925561987088) (lf 94565114265644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544182333624451366932) (lf 134702523826218) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 9329000534) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 8412724206189379584058) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913148743045081579550) (lf 1071938082556772360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 7453232287984164061210) (lf 3522871) (lf 3522871))) (node (node (lf 846763051944411276) (lf 1035913683047874588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161584323) (lf 1035944469373567060) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 891820483057057800) (lf 1892581) (lf 1892581)) (node (lf 3490145) (lf 7969786164642314584102) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 94567328481320) (lf 972888582535184458) (lf 1597579)) (node (lf 837765199746654346) (lf 7114276904) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 1103475377126588436) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 7453340366678639755276) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 102261695397899) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 100061598515254) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 134705074077790) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 7969687076654419230742) (lf 3162391) (lf 3162391))) (node (node (lf 47832446984211) (lf 1035951068658057312) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 8486457142587358347328) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 882790193923571720) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522881) (lf 7969876230037792391194) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 8486529180390187106332) (lf 6375858207) (lf 6375858207)) (node (lf 6778691653) (lf 125351037190230) (lf 6778691653) (lf 6778691653)) (node (lf 893035) (lf 999913472794427400) (lf 893035) (lf 893035)) (node (lf 3162479) (lf 7453376409769309945894) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221601413) (lf 125351036780555) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 130304007577741) (lf 819749697295401004) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1103490770423824406) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 6125012668180596998164) (lf 2007261) (lf 2007261))) (node (node (lf 7600842271574581133446) (lf 123154631229512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1116992771199778870) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 1103512763877933126) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 8191102048734865047574) (lf 3211553) (lf 3211553))) (node (node (lf 118759605059732) (lf 774704900767809564) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691372703) (lf 1116998268758081600) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 882796790993436680) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 891809487940616224) (lf 3342667) (lf 3342667))) (node (node (lf 319523) (lf 94565113888808) (lf 319523) (lf 319523)) (node (lf 56630151012419) (lf 125351439925338) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958063) (lf 7969660049559096819724) (lf 1958063) (lf 1958063)) (node (lf 3449251) (lf 909828291207708714) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 94564040146955) (lf 8781650087062056714310) (lf 1138699)) (node (lf 7449468967) (lf 1035922479140896812) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 134703328296992) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 116557561413716) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 102260353335354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002698) (lf 909804095508938760) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260715) (lf 7674737329858134196246) (lf 3260715) (lf 3260715))) (node (node (lf 837755303000948874) (lf 9150359765465805717532) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691421881) (lf 126450683035720) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 909823886718533640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408215) (lf 909835981346619424) (lf 3408215) (lf 3408215))) (node (node (lf 10773348923201055637508) (lf 102261695397928) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 48933166964745) (lf 134700106678280) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007715) (lf 7305604284502109274124) (lf 1007715) (lf 1007715)) (node (lf 105562176487435) (lf 7453340386469849055280) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 548899) (lf 85767946993675) (lf 891820490707484740) (lf 548899)) (node (lf 26940786663433) (lf 1008922871206674472) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432397) (lf 1103464381473275916) (lf 5436432397) (lf 5436432397)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253))) (node (node (lf 702640716170477700) (lf 1026920779659116598) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106114751783085) (lf 9150593961442522431532) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 1103500667370799146) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293453) (lf 7969885233938512265236) (lf 3293453) (lf 3293453))) (node (node (lf 5704491029) (lf 123151745499147) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276699) (lf 9150620990736868098106) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 792716001010696200) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7453250302382673575962) (lf 3506491) (lf 3506491))) (node (node (lf 8117414155484147122316) (lf 85767947468828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 116555346821204) (lf 15235342531) (lf 15235342531)) (node (lf 16644882660) (lf 999906875724562440) (lf 16644882660) (lf 16644882660)) (node (lf 3424613) (lf 909828290939273254) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 102263909990440) (lf 1071971072872398928) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1117015860944044072) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1103490770289606676) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 7674728317161321299980) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 105562176553024) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 100062672257078) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1103496270666399806) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 101165136347158) (lf 3293463) (lf 3293463))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356211759) (lf 105560230510656) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958062288) (lf 972862187813158920) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211591) (lf 8191264180520473935898) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 9150620974244193681436) (lf 12819095703) (lf 12819095703)) (node (lf 125358554259650) (lf 1026943867054456918) (lf 125358554259650) (lf 125358554259650)) (node (lf 892973) (lf 5534689831825006821388) (lf 892973) (lf 892973)) (node (lf 3342703) (lf 8781541983078813581350) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 9329000488) (lf 8781587035567761784900) (lf 188423)) (node (lf 8707709976289488486540) (lf 8412553061706957799468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 134700509429786) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 7305604288900155785236) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 125353654517832) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 1116992771199811638) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1103503968455868496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 7231916392896497319958) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 1026937269984591944) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806341) (lf 972868784883023880) (lf 6778806341) (lf 6778806341)) (node (lf 3178833) (lf 107764488110112) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 100061598367784) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 136347495776346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040960209) (lf 675616912067182604) (lf 16040960209) (lf 16040960209)) (node (lf 3187075) (lf 7969876238833885413418) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 954857685043019820) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 134704670638112) (lf 5839151171) (lf 5839151171)) (node (lf 3285391) (lf 7674593213570546450452) (lf 3285391) (lf 3285391))) (node (node (lf 1812127763) (lf 1026937269984591883) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1035930175722291258) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 675621309442588680) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 7969930271034297679894) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 819740901202378780) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624304816) (lf 1035951066443415624) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007367) (lf 107764488110088) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 972888576092618784) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 105558888153128) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 134701314785288) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 747674506507845644) (lf 811059) (lf 811059)) (node (lf 123154362793995) (lf 7969876242132420296752) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1204357) (lf 1026906483658555403) (lf 999906881764573252) (lf 1204357)) (node (lf 32438613270563) (lf 6040502312) (lf 32438613270563) (lf 32438613270563)) (node (lf 7315529797) (lf 134702523580428) (lf 7315529797) (lf 7315529797)) (node (lf 8121147447) (lf 7674638245168773726220) (lf 8121147447) (lf 8121147447))) (node (node (lf 139275) (lf 102263641669690) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 1035922479409578028) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 134702926594110) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260687) (lf 7969930269934786052116) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 7114276875) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844155546) (lf 1008911876090298432) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 909809593067159560) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 936849887898239002) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 1116978477548617756) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 972886377069330440) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 1071957877524906022) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73733) (lf 9328721960) (lf 7674737351848366751806) (lf 73733)) (node (lf 59926403964941) (lf 1117019159478976552) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 1103466581167652886) (lf 7449862223) (lf 7449862223)) (node (lf 16711884985) (lf 7969885229540465754124) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433739) (lf 1026926274868150283) (lf 1433739) (lf 1433739)) (node (lf 417813) (lf 8412670160794827784246) (lf 417813) (lf 417813)) (node (lf 65426780905495) (lf 1103492972534120516) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 909809593067241494) (lf 3244315) (lf 3244315))) (node (node (lf 12282224791) (lf 125353654567012) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 1116998268757950528) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 108856349032456) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 891803990382395424) (lf 3342663) (lf 3342663))) (node (node (lf 53328528793629) (lf 864785690750451752) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276495052932) (lf 1117018059967332438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 8191291208715307974694) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 819749699509993516) (lf 7969903275824812474438) (lf 1368199)) (node (lf 3288719403) (lf 864785692227010604) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1103486372645683226) (lf 6510223433) (lf 6510223433)) (node (lf 16577716415) (lf 747678904554356756) (lf 16577716415) (lf 16577716415))) (node (node (lf 3288604689) (lf 136347495497735) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 9150593966940080570422) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498056) (lf 693631310173929480) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211559) (lf 7969786155846221561878) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 85769020833820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 6040502344) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 882798990016725000) (lf 15906676933) (lf 15906676933)) (node (lf 3342673) (lf 882809985133166624) (lf 3342673) (lf 3342673))) (node (node (lf 1017911383730471075) (lf 100062672109608) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 126457193447558) (lf 1035951066711900256) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941713) (lf 7674521151578461880332) (lf 1941713) (lf 1941713)) (node (lf 3416479) (lf 8781541985277836836906) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 1116987274916986924) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 101166210834470) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 7305703368091958116372) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 1117009263874179083) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 9150539925943575281722) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 792714901499052040) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 882790193923620890) (lf 3375413) (lf 3375413))) (node (node (lf 1279039888305635340) (lf 864776896133988380) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 125351439925320) (lf 4765294659) (lf 4765294659)) (node (lf 16040911015) (lf 118759604551688) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 1071975465952673824) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 105560230330408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 134702925594632) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 909804095509102604) (lf 2007267) (lf 2007267)) (node (lf 774704906874748956) (lf 7969885249331675054128) (lf 774704906874748956) (lf 774704906874748956)))))) (node (node (node (node (node (lf 286725) (lf 85770967253020) (lf 8191264192615101841456) (lf 286725)) (node (lf 819750800901554310) (lf 123151745351720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 134704133701640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7305658327697637818380) (lf 2023603) (lf 2023603))) (node (node (lf 3020136461) (lf 954863185889493046) (lf 3020136461) (lf 3020136461)) (node (lf 35737416622121) (lf 1116987273641639980) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 1103500667102363686) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7305766418486741418004) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 126452897726550) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1026922976333479994) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001951) (lf 936830091722391560) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522869) (lf 6272640667264605274138) (lf 3522869) (lf 3522869))) (node (node (lf 121506572230797) (lf 85767678918684) (lf 121506572230797) (lf 121506572230797)) (node (lf 97322144410151951708749891) (lf 116554273046612) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805726941383) (lf 909831583300042760) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 7305703377987562766374) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 1116978478823964700) (lf 999907981276201030) (lf 1597575)) (node (lf 102815948431523) (lf 123151745499176) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495254455284170764) (lf 1103512759985618956) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16712130743) (lf 936849886958714892) (lf 16712130743) (lf 16712130743))) (node (node (lf 385031) (lf 1026922976333217803) (lf 385031) (lf 385031)) (node (lf 450611) (lf 7822284278442500816950) (lf 450611) (lf 450611)) (node (lf 9003002018649834291348) (lf 134703731900490) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 1026943867054456839) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 954868679890862144) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212121) (lf 84664543035400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408193) (lf 7969849208440028119066) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 1116978477548650524) (lf 6375596059) (lf 6375596059)) (node (lf 6778593349) (lf 9150621005030519259220) (lf 6778593349) (lf 6778593349)) (node (lf 109412288176132714901618730) (lf 999910174259494920) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457387) (lf 7674728331454972461094) (lf 3457387) (lf 3457387)))) (node (node (node (lf 172037) (lf 123154362794024) (lf 7674737355146901635140) (lf 172037)) (node (lf 103915460059277) (lf 819749696221659180) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 134702523662358) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 7231799298206673846292) (lf 1007725) (lf 1007725))) (node (node (lf 1433759) (lf 123151745351687) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1026920777310191670) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1103496271203270726) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077))) (node (node (lf 14564139157) (lf 1117019160754192486) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405487) (lf 9150611986836148224064) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181459491) (lf 792724797103849480) (lf 7181459491) (lf 7181459491)) (node (lf 3162443) (lf 909820588183601184) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652048) (lf 1008900880973791272) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 123152416637018) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 7305577262904345001996) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 7453277332776530870314) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205138888510980100) (lf 954857688331354156) (lf 8781587036667273412678) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 94564040376364) (lf 4228243499) (lf 4228243499)) (node (lf 123159329751184) (lf 134701583253536) (lf 123159329751184) (lf 123159329751184)) (node (lf 15973728446) (lf 909808493555613716) (lf 15973728446) (lf 15973728446))) (node (node (lf 14027202705) (lf 116554004594699) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 101164465094664) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 7305793441184017317910) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 774704903586414620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 136347495612488) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 101166881308680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 972885277557686304) (lf 3490133) (lf 3490133))) (node (node (lf 827433) (lf 102260621656104) (lf 827433) (lf 827433)) (node (lf 40136939708425) (lf 1117019159479009382) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 85770967367708) (lf 8191327243009885143088) (lf 548875)) (node (lf 8486322024707295297670) (lf 136347495497768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263322349706) (lf 134706147213320) (lf 113263322349706) (lf 113263322349706)) (node (lf 1108019663920054450) (lf 828755799320117260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 95118293082253) (lf 100064886997046) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 1116987273641672748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531270608053633044) (lf 1103490771766001706) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 136348502523990) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 9150593969139103825978) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321423) (lf 693636807732150280) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 7969741122048971030554) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 85769021095964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 116555346788436) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 909834881834975240) (lf 16711999717) (lf 16711999717)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 100064618266664) (lf 1071967774337515594) (lf 1335443)) (node (lf 837765199679471754) (lf 136347495645224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7674701295563557027852) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 102263910383674) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 1008906378532159542) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 134706147819630) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 8191048005539336503318) (lf 3211543) (lf 3211543))) (node (node (lf 47832447049751) (lf 123154362876000) (lf 47832447049751) (lf 47832447049751)) (node (lf 864795044787617948) (lf 954868681233039424) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1013431976714764496) (lf 891797393312530440) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 7674737332057157451802) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1026906484061798428) (lf 10671579287) (lf 10671579287)) (node (lf 5704818693) (lf 126450683035734) (lf 5704818693) (lf 5704818693)) (node (lf 7315742765) (lf 1071971067906097160) (lf 7315742765) (lf 7315742765)) (node (lf 3244399) (lf 7674737338654227218470) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 126452897726504) (lf 7674755369545411149892) (lf 13221666949)) (node (lf 846773498580123788) (lf 9150404810258172526636) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 1103496267982045206) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 828747003763834900) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 125351037042695) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1008906378532306998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 1103496271471706186) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 828755799991205910) (lf 3244321) (lf 3244321))) (node (node (lf 118759605059732) (lf 819740897712603164) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953575607) (lf 116554004594760) (lf 12953575607) (lf 12953575607)) (node (lf 1035953273856082082) (lf 891803990382395400) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391821) (lf 909823886718533664) (lf 3391821) (lf 3391821))) (node (node (lf 352291) (lf 1116987273641295912) (lf 352291) (lf 352291)) (node (lf 56630687883331) (lf 1117018059967332442) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911055) (lf 8191020978444014092300) (lf 16040911055) (lf 16040911055)) (node (lf 3473785) (lf 7453340383171314171946) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 94567328858156) (lf 8191291228506517274698) (lf 106507)) (node (lf 7449600047) (lf 94565114118188) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 134703462531104) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 7231871355800711905300) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 102260621770810) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844703002650) (lf 936825693675814920) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309867) (lf 7969885235038023893014) (lf 3309867) (lf 3309867))) (node (node (lf 837756402512576650) (lf 819740898920677404) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 7114276936) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 936845484885409800) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424599) (lf 936857579513495584) (lf 3424599) (lf 3424599))) (node (node (lf 30239321546787) (lf 1116994970222805032) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 134700240912392) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007699) (lf 7453178237092054122508) (lf 1007699) (lf 1007699)) (node (lf 9060286475) (lf 7305793455477668479024) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235835932) (lf 909834889216999492) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 1026937269984591912) (lf 3288670217) (lf 3288670217)) (node (lf 7315480645) (lf 134699569905676) (lf 7315480645) (lf 7315480645)) (node (lf 2023543) (lf 7231916387398939181068) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 1035927978913873974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1103512761998884906) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 8191246162823429537812) (lf 3162383) (lf 3162383))) (node (node (lf 5704425477) (lf 125351037190151) (lf 5704425477) (lf 5704425477)) (node (lf 105015911211163) (lf 1116994970223198266) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 101165136265224) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 7453277323980437848090) (lf 3522875) (lf 3522875))) (node (node (lf 990895282651824268) (lf 1026906483659030556) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161633475) (lf 1117009263874228308) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 1071964470836232200) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 936849888703545382) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 105562176487464) (lf 999917876880851032) (lf 1089541)) (node (lf 59926672416811) (lf 1035953265466703912) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 1103492969312894996) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 7969876222341210996748) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433745) (lf 105557948629003) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 1116992771199664182) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 1103500668712976446) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326231) (lf 855766396733489174) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211743) (lf 1116998268757917760) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709823844560) (lf 91262015504392) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227975) (lf 8781559990880253329434) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 1116978477548781596) (lf 14966579351) (lf 14966579351)) (node (lf 116561454579844) (lf 123152416637014) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941733) (lf 5682263784414951669772) (lf 1941733) (lf 1941733)) (node (lf 3482023) (lf 7674755353052736733222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 136348502523944) (lf 8191327254005001420868) (lf 319495)) (node (lf 1062952877763674252) (lf 837764095804915756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465225) (lf 1103473178505953306) (lf 5436465225) (lf 5436465225)) (node (lf 134156258083004) (lf 7453178241490100633620) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214731785) (lf 126452897726536) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 8412724203990356328502) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1103512764549021776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 85767678656540) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1035944469373550664) (lf 12819325111) (lf 12819325111)) (node (lf 7315693637) (lf 1071947978161569800) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 108863999754272) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 1008906378532012072) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8486529217773582450784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958097) (lf 7231799293808627335180) (lf 1958097) (lf 1958097)) (node (lf 3219847) (lf 7453376411968333201450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 1035922481624170540) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8265096202707324796972) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 134706147213344) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 7453250299084138692628) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 1035944471588290644) (lf 3422773267) (lf 3422773267)) (node (lf 12953526455) (lf 102261695512634) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 693635708220506120) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 747682203089240090) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 837755298369716252) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 123152416637000) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 108863999754248) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 999910174259494944) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199971) (lf 105559156588584) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101460473106039095364) (lf 134701583253512) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 679987) (lf 855760899175350284) (lf 679987) (lf 679987)) (node (lf 85770966990876) (lf 8191237171017337569328) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 1335429) (lf 85769020735499) (lf 1071964475802632260) (lf 1335429)) (node (lf 58827831877675) (lf 123151745466408) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436383245) (lf 1103490769752735756) (lf 5436383245) (lf 5436383245)) (node (lf 7986798679) (lf 7969786150348663422988) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 102259413696523) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 134703329247300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293455) (lf 8191327227616722354196) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 9329000538) (lf 117108525670547) (lf 117108525670547)) (node (lf 846779546229620890) (lf 1026926274868215872) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315920) (lf 936831191234035720) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 999900282681540634) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 1008892084881145884) (lf 4228128799) (lf 4228128799)) (node (lf 4899512387) (lf 8486529211176512684116) (lf 4899512387) (lf 4899512387)) (node (lf 109412288176133265261609034) (lf 999907975236206600) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539303) (lf 7305766428382346068006) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630585349) (lf 116557292929064) (lf 7969885257028256448574) (lf 4630585349)) (node (lf 3288702989) (lf 136347495776296) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 134700240994326) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521802424) (lf 8781559983183671934988) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 105562445267008) (lf 1695883) (lf 1695883)) (node (lf 20669939732) (lf 8486457137089800208438) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 1103496271069052996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277083) (lf 936831191234117654) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 1117018059967332363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893935505438) (lf 1008911876761583680) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6778806339) (lf 111055640723464) (lf 6778806339) (lf 6778806339)) (node (lf 3408201) (lf 909818389160312864) (lf 3408201) (lf 3408201))) (node (node (lf 53330676293663) (lf 94562832187432) (lf 53330676293663) (lf 53330676293663)) (node (lf 125358554259588) (lf 126450951569494) (lf 125358554259588) (lf 125358554259588)) (node (lf 61030076833839) (lf 6493920523659648335884) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473779) (lf 8191327237512327004198) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 837764092583575563) (lf 8191264204709729747014) (lf 1630343)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 6510223377) (lf 1103489671180615706) (lf 6510223377) (lf 6510223377)) (node (lf 16040845503) (lf 101165002129428) (lf 16040845503) (lf 16040845503))) (node (node (lf 5436088337) (lf 136348502523976) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 76967961526280) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 8191147084731138834454) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1116978477548240924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 123151745466440) (lf 12819292319) (lf 12819292319)) (node (lf 1099008066820260036) (lf 891806189405683720) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375445) (lf 891817184522125344) (lf 3375445) (lf 3375445))) (node (node (lf 368675) (lf 1116992771199516712) (lf 368675) (lf 368675)) (node (lf 126457663250566) (lf 9150621011627589025888) (lf 126457663250566) (lf 126457663250566)) (node (lf 1941681) (lf 7969669056758351577100) (lf 1941681) (lf 1941681)) (node (lf 3441021) (lf 8191264189316566958122) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 837769595577647158) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 94564040491052) (lf 12819226791) (lf 12819226791)) (node (lf 116562394103954) (lf 1103489671985922086) (lf 116562394103954) (lf 116562394103954)) (node (lf 3547567) (lf 7453277320681902964756) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 6040502283) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1008908577555529786) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 855765297221763080) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 891797393312579610) (lf 3391797) (lf 3391797))) (node (node (lf 1279038238836817932) (lf 864776896402423836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 1117018059967332424) (lf 5033730115) (lf 5033730115)) (node (lf 16577781959) (lf 122058139484168) (lf 16577781959) (lf 16577781959)) (node (lf 3539291) (lf 828755801064947750) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120682653817520134) (lf 1116998268757737512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181295691) (lf 134703328296968) (lf 7181295691) (lf 7181295691)) (node (lf 2007251) (lf 936825693675978764) (lf 2007251) (lf 2007251)) (node (lf 774704907143184412) (lf 8191246178216592326704) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 548869) (lf 954848891969896476) (lf 8781560002974881234992) (lf 548869)) (node (lf 1035923583015338118) (lf 125351037042728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 134704670638088) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 100064618528822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1008900880974168108) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 1103503965637296166) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 7453340371076686266388) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 126453166162006) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 102261695660090) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 972858889278226440) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 1008892084880998428) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 1008922871206690900) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 936853181466918920) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 7453277330577507614758) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 94567060045864) (lf 1071965575314260038) (lf 1204363)) (node (lf 6862972516324592599178) (lf 125351037190184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 134700106776596) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 972878683977744396) (lf 2023655) (lf 2023655))) (node (node (lf 385055) (lf 1026922978950807610) (lf 385055) (lf 385055)) (node (lf 483379) (lf 954863182198407222) (lf 483379) (lf 483379)) (node (lf 48934106587207) (lf 134704134553680) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 1026943869403299936) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 954868680159297600) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212113) (lf 765696601867108360) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440961) (lf 7305793443383040573466) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 1008892085552283676) (lf 4228112407) (lf 4228112407)) (node (lf 4899512325) (lf 1117009263874359380) (lf 4899512325) (lf 4899512325)) (node (lf 1941613) (lf 1071967769371164680) (lf 1941613) (lf 1941613)) (node (lf 3506539) (lf 7969876236634862157862) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 123151745089547) (lf 7969885260326791331908) (lf 4630683653)) (node (lf 130303739125901) (lf 8264961094718503436332) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1103486372377247766) (lf 14966972619) (lf 14966972619)) (node (lf 25502367852) (lf 7305586274501646270484) (lf 25502367852) (lf 25502367852))) (node (node (lf 1695903) (lf 123154362794056) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 1035927976699150390) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 1103500669249847366) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 7674593214670058078230) (lf 3522845) (lf 3522845))) (node (node (lf 12349259924) (lf 136347495776267) (lf 12349259924) (lf 12349259924)) (node (lf 106115691405471) (lf 1035933474525855808) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 101166210138120) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 101166881308704) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 1026915279751708712) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630151028807) (lf 1117015860944044122) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958119) (lf 7453151215494289850380) (lf 1958119) (lf 1958119)) (node (lf 3408249) (lf 7969786166841337839658) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060389932) (lf 8191327255104513048646) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 1008900880974020652) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 16443179040) (lf 1728595) (lf 1728595)) (node (lf 135255903944894) (lf 936830091722489876) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 114361021636748) (lf 116557561380948) (lf 114361021636748) (lf 114361021636748)) (node (lf 135802505322647) (lf 1116992771199942710) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 882782497342062600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 8412490002516081475612) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028256) (lf 123151745499208) (lf 175926223028256) (lf 175926223028256)) (node (lf 65427854647335) (lf 882802288551657480) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539285) (lf 999906875724562464) (lf 3539285) (lf 3539285))) (node (node (lf 368645) (lf 1008908577555300392) (lf 368645) (lf 368645)) (node (lf 48933703852103) (lf 16443179131) (lf 48933703852103) (lf 48933703852103)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931)) (node (lf 85770966892555) (lf 1071957878195994672) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 286739) (lf 85767678558219) (lf 909831590682116158) (lf 286739)) (node (lf 3288670247) (lf 116554004594728) (lf 3288670247) (lf 3288670247)) (node (lf 5436432453) (lf 1103463281961631756) (lf 5436432453) (lf 5436432453)) (node (lf 2040053) (lf 7305676342096147333132) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 1008906381149601846) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522401300) (lf 909820591472197674) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 8191237155624174780436) (lf 3195149) (lf 3195149))) (node (node (lf 1946329107) (lf 136347495612427) (lf 1946329107) (lf 1946329107)) (node (lf 103916399583387) (lf 1026922976736215098) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321375) (lf 82465519747080) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 6494019610548032061466) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873428) (lf 1116978477548503068) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624729795) (lf 1117009263874195540) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 936856480001851400) (lf 2040039) (lf 2040039)) (node (lf 3375461) (lf 882806693175001126) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 972891881070067792) (lf 1597587)) (node (lf 1417261) (lf 1026943867054456872) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103486372243030036) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 7305793435686459179020) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 1116994970222805003) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 1026920777310076982) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1103490773108179006) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 747680004065984534) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 123152416636939) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 9150539929242110165056) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 909811792090447880) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457347) (lf 7969885237237047148570) (lf 3457347) (lf 3457347))) (node (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 7114276950) (lf 125908377182403) (lf 125908377182403)) (node (lf 893029) (lf 999917870841004040) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 126453166161960) (lf 7969930296323065118788) (lf 1105927)) (node (lf 1062952877965025450) (lf 837764094462738476) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16040845519) (lf 1103500666028621846) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 7010456383720266088468) (lf 1941725) (lf 1941725))) (node (node (lf 1140957193) (lf 125353386082376) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1026920777310224438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 1103500669920936016) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 7305676347593705472022) (lf 3277089) (lf 3277089))) (node (node (lf 14497022102) (lf 864776894657396764) (lf 14497022102) (lf 14497022102)) (node (lf 12953575599) (lf 116554273030216) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 909818389160312840) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 936845484885409824) (lf 3457357) (lf 3457357))) (node (node (lf 2886000675) (lf 100060390408232) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 126450951569498) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 8781316788803793485836) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 7305793452179133595690) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 1008900883591462956) (lf 8191327260602071187536) (lf 221195)) (node (lf 11879702699) (lf 1116987273641525292) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 134703730999328) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 7305658332095684329492) (lf 3227907) (lf 3227907))) (node (node (lf 3422724115) (lf 1026937269984591879) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1008908577555415098) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844702937114) (lf 972854491231649800) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326251) (lf 8191246163922941165590) (lf 3326251) (lf 3326251))) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 136347495645256) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012120989734) (lf 972874282441244680) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490135) (lf 972886377069330464) (lf 3490135) (lf 3490135))) (node (node (lf 30239724216359) (lf 105557948629032) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 134700509380616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007667) (lf 7674539165976971395084) (lf 1007667) (lf 1007667)) (node (lf 116557292929035) (lf 7453367408067613327408) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1106053) (lf 1008892087498440732) (lf 936856486981271620) (lf 1106053)) (node (lf 1400875) (lf 116555346772008) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 76974068596748) (lf 5033730061) (lf 5033730061)) (node (lf 8121147495) (lf 7305703363693911605260) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907479523466) (lf 100064887128118) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460911) (lf 1026915280154820652) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 1103489672657010736) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211535) (lf 8781541973183208931348) (lf 3211535) (lf 3211535))) (node (node (lf 10182981046450943836164) (lf 125351037190155) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855787295844221098) (lf 954868679756546112) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018337) (lf 882787994900283400) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162431) (lf 7969786158045244817434) (lf 3162431) (lf 3162431))) (node (node (lf 1302559) (lf 1035913683047989276) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8412724220483030745172) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 909835981346619400) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506533) (lf 972878685722574886) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 105557411561483) (lf 7305793463174249873470) (lf 872488965)) (node (lf 3020251149) (lf 125351439925288) (lf 3020251149) (lf 3020251149)) (node (lf 6375989319) (lf 1103496267847827476) (lf 6375989319) (lf 6375989319)) (node (lf 16712130777) (lf 7453376395475658784780) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695889) (lf 954868679756480523) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 954863182332723254) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1103512763341062206) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 882787994900365334) (lf 3162395) (lf 3162395))) (node (node (lf 10671546515) (lf 1035953267681312868) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148527) (lf 1026926274868363328) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 12348293128) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 101166210138144) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 819749693805658152) (lf 14966841503) (lf 14966841503)) (node (lf 125357547602052) (lf 1117015860944044118) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941677) (lf 666609712812425228) (lf 1941677) (lf 1941677)) (node (lf 3359091) (lf 8781559997477323096102) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 136347495235595) (lf 8781623064364780814404) (lf 581639)) (node (lf 1062952877965025420) (lf 9150422824656682041388) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510223439) (lf 1103475377529241626) (lf 6510223439) (lf 6510223439)) (node (lf 16577847519) (lf 7674539170375017906196) (lf 16577847519) (lf 16577847519))) (node (node (lf 3288473609) (lf 9060565064) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 8486511180285328752694) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 666609712007053320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309861) (lf 7453277321781414592534) (lf 3309861) (lf 3309861))) (node (node (lf 50029859659795) (lf 85767947091996) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819325103) (lf 116555346772040) (lf 12819325103) (lf 12819325103)) (node (lf 1603340847750594628) (lf 792726996127137800) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260753) (lf 111063023042592) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 1026920777309929512) (lf 12013887651) (lf 12013887651)) (node (lf 113263053914246) (lf 1026943867457142880) (lf 113263053914246) (lf 113263053914246)) (node (lf 1958065) (lf 7305586270103599759372) (lf 1958065) (lf 1958065)) (node (lf 3375485) (lf 7674737340853250474026) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 94567328989228) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8412670155297269645356) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 1103475378334548006) (lf 6107586627) (lf 6107586627)) (node (lf 3326211) (lf 7674611227969055965204) (lf 3326211) (lf 3326211))) (node (node (lf 5570256915) (lf 116555346771979) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 1116994970222919738) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 81366008102920) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 765696601867157530) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 837755299711893532) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115490054320) (lf 1117015860944044104) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577847527) (lf 111063023042568) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 1071967769371164704) (lf 3440987) (lf 3440987))) (node (node (lf 56628540203047) (lf 1008911876090232872) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460469257547055112) (lf 134701985955848) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13651140118577370775602) (lf 882782497342226444) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 85764591550475) (lf 7453376415266868084784) (lf 85764591550475) (lf 85764591550475))))) (node (node (node (node (lf 1597573) (lf 85771235967004) (lf 909835988728627270) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 125351037157416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495254455284219972) (lf 891789700288266252) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7986798647) (lf 882806691430170636) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 954865381221548043) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 1116987273641803820) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 107764488560708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326223) (lf 693636808134836246) (lf 3326223) (lf 3326223))) (node (node (lf 14295474325) (lf 136347495645191) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 1035933474257174592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457315872) (lf 972859988789870600) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 1071957876719599642) (lf 3309887) (lf 3309887))) (node (node (lf 6375612447) (lf 1026906483659063324) (lf 6375612447) (lf 6375612447)) (node (lf 5704818755) (lf 1026937270387376212) (lf 5704818755) (lf 5704818755)) (node (lf 109412288176133265261609002) (lf 1071965570347876360) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 7453340380972290916390) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 116553870016523) (lf 7674755366246876266558) (lf 1409392645)) (node (lf 7315234829) (lf 819749695013699628) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 1103473178237517846) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 8191291194421656813580) (lf 1007723) (lf 1007723))) (node (node (lf 1302663) (lf 116557292929096) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 954863183674900534) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 936856482887630916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 972859988789952534) (lf 3293467) (lf 3293467))) (node (node (lf 12416376981) (lf 1117018061242564708) (lf 12416376981) (lf 12416376981)) (node (lf 11732417495893667069982) (lf 9150593972437638709312) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181492323) (lf 114354578259976) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 936839987327189024) (lf 3424585) (lf 3424585))) (node (node (lf 53328528777233) (lf 954857684640038952) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 1117019159478976598) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 828743704692031500) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506547) (lf 8781623047872106397734) (lf 3506547) (lf 3506547)))) (node (node (node (lf 40134925950981) (lf 837764098019508268) (lf 8781560015069509140550) (lf 40134925950981)) (node (lf 4228259887) (lf 864785693569187884) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1103496268250480666) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16510730462) (lf 855765297221861396) (lf 16510730462) (lf 16510730462))) (node (node (lf 5436219409) (lf 136347495497739) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1026920777712959542) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 747674506507681800) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 882806692101259286) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 6715389547731715719196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7084410014100092207262) (lf 125351037157448) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 909820588183601160) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 909831583300042784) (lf 3391829) (lf 3391829))) (node (node (lf 827427) (lf 864793387331960872) (lf 827427) (lf 827427)) (node (lf 1035941177349128326) (lf 1117015860944126048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1712305) (lf 6125012663782550487052) (lf 1712305) (lf 1712305)) (node (lf 3473789) (lf 882806693846089776) (lf 3473789) (lf 3473789)))) (node (node (node (lf 24740957921293) (lf 100060390408199) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452263) (lf 1008900880974135340) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1103490771497566246) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 9328869462) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1026922976333447226) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 882786895388639240) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 909811792090497050) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 126450951569480) (lf 5033746499) (lf 5033746499)) (node (lf 16577781927) (lf 130854232637448) (lf 16577781927) (lf 16577781927)) (node (lf 3244383) (lf 7305676356389798494246) (lf 3244383) (lf 3244383))) (node (node (lf 88859811120685952419553286) (lf 116553870278696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7181393995) (lf 134703462531080) (lf 7181393995) (lf 7181393995)) (node (lf 2007219) (lf 972854491231813644) (lf 2007219) (lf 2007219)) (node (lf 819740897712504843) (lf 8781541988576371720240) (lf 819740897712504843) (lf 819740897712504843)))))))
set_option maxRecDepth 524288 in
private def p33909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a484451ed8882178234dc69b0159466e02a919aa3d7039421f80caa3d311c484751e781ca110406546a78f5e1a9a8f2c22f0519478e1ff8a02a3c315ec10351df80e2457225ac4b5096242228eec7310d0119d602880730cea46f28edd12d0e6546de02d91b6a3b315a48ebc7b90f3146ce1bf91b2a27744ec05651d584c6444a3a3c7d50e8d474e03c826f01951a5602880ad0d2a1f4c3408067000a445a8e8c29d0195450605691410261103603d840ca39f016c13880ca800f0144003440980f6111c20451cd858a1b828e5c223001e056a8e4c6212111471e21e9158a38b15942e1469d815a1a748e1c7830f62170a8e0d15f0dd146f6214805106fe46f28dfc051237b0fa41e846998d3202b28ddc07904f608b40188449081946e603d844908111a6634c915f00cd46de2c083dc800f001c032469f8d3e02b28dac051026146ce2cc8404a3630cc40e150998a32426211ac235211146be34a80aca22f445c0fd47b98fb61ee42fb51ad8a26117a8d5c38709320ed28d4c051042200ec03151a785360dca8d2c3010675468e8af86f4a3430354109825d0dc1467e06b914b86c60a42891c51908bd1b86028914b0f061b840fc800f000a448a8a5c0510d121acc8a5513ba27607fa38ec7af0e39467611782a0a33703cc0d0807106020b140ad918d2333450c35d512b802a02b4895866ca32f1e0c376473b8e421cea8cac69701594266056845f21321a528c9c0e1054146468b081c2a31f0144067808700ca1a468af8690a31b03cc097421f8602087a8c5c47109fa13b28c4c071043d461e08684c302911c3e3ed870ea30b014406a819b038604bc8c1d1430d9946063d786ea87af017421f838707ad45fe37687830d2545f63e48726a2f709c410251798c6245de32387c70fb61f628bad0ff057945ce3c4851e8eeb1f6c3ba50f38c3618c2386d0f30e191f263e587c8a2e31a74056516f85ea0dc23afc7db0ebd45b615382bc8cff0d9433f870ca2d7110c06551698442459e056912b0dcd45963e986e4a2c71f0c36e51618d9a457e3e18684a2ab01541099154a2bb014c05691410269456e3f2870ca2b301ec20450ffa1fe18c28abc0750129452637391490519455601c80628d1f1f543475111a2220a32844c5f70c8e42243db511b8bee446c3c746db80e201540e7915104421b6c89fc7d50dcd44ee89f86dc8cf301548a846758e7602b433c869e8cd71b64370866b0cea1a0439c913aa2a71a64056513ba276019a39ac7c30e6945460e781faa29f0dfc25b83d4a29b03cc339514b80c6000c09751498faa1bca8a3c07b087a032a8a2d141015919ce33980aca2871f0c35751418d5e44fe3e186988ce719cc34d513d815a1a7414786f98cea1be289dc00707a11aae3e986aaa273014c01d80d5221f018c056910f0d0144de13e805b05ae081289ac7af0d791ac60f28bb28ce719cc358812e812701d4049511fa23e1b62899c1a1025d44c63e986d8a25f0bd41bb512d8faa1ae2398c7d30e6144ae3ea8696a2531b240e2416980ee05a2893c0b30541449635887af0dbd448e097806322431aac88fc7d30d01447636586a38faa1a8a88dc7e50f6d445603c9114a14701ec85151198cea1b823d0c7db0f41445e37080ad0cea1a7288ac279045505b603b816ca227073c0fc416d820205b2888c0ad0de2443e3e98694a21b01741c383da8faf1f5c323510b80ee05b2385c5c70cc119f633e870aa14b4294386510983a6075430651078c461384882c60f05f618f2881c6170c5d44060aa8178a1ff1f1c37ec7db0df918ce3e386328cf719ec3e4862ea1fb1f2433d872706c943ee1d18486a1f318741e484bca1ef1894876c60f05f218f2391c6470a4243b43ec467f8cfe1c8a87ac761091143ce33f872306cd43c639187078fca1c1a877c75f21db1f6c3c350eb83820d9a874c11f031d42963f286fa8dff0af432390a50dfd439e22d851c8f771eec2fb47618f961d823b9c7730fca1b02872c6230cc1438e3bd878d0e2543863ae90df8fca1dca86ec7730fca1f1286dc4ed0bee1ddc3e587baa1b312f43ae87698fca1da286bc31906360ad411450d58d86434e3e586fea1a30a7c14b80ca8ba3174432a50cf86521952866c279044d432e13b8228a19318bc863c51d0f131f243e58788a18b131c861c469090d430600d802f076938d671a823d1fe542fe03d8445071e103285ec28d0db21f4c37850bb86460c7285cc0b3016e144285bc44b036a144238bc25f051e0cf437887d30e2d42d61938654a16701741eb50b18e6e42be3d786b0a15b0f64855c5730afa1832854c0bd018600ca853c6470f2642963e587dca147111c20650a1889e032a84fca8506462c0a84ec3491619426e30786230c7942663e98752880f01ec1c48406a12f10fc84ac05d070e0f62203c43d080d424e21f83d6a123191c1b287d90fb61c92847c64107fe16ac846c4eb2117191c3b990898fca1f5a843c27b0455168632085ab07fe16823c8c7db0f21421632083ff09e1420e084818ea10304240b3507f89ae18d283ec61b0c6541ee23c847b006541e632182ab06620c1283bc1d104ee083283ac64109fa11c42754b318996116c8394b1b966213342678b1a96632c6426b8b30958741d455484d7158541d626684cf15592cfe59a8b3f09962c8a839c3c907e9) (ReplayFast.packedGroup 6 0x34f28dac6770df546ce140865e84a310fc1ef424d84a2194412650cb839e096c11890caa35f0a04065517ba2f608546a751a5888211928d0c76f0f6d467e86f84eaa3230d8417e518f81c6024a8c5d0df09fe13aa8bdcf3d22f6353a8bfc19902e200e434b517b81b6096c118914ea2d7038c8ab5155870e0ee28a8c0490131453e0e6803b04424704031514b88b207128a4c041039a021c8bf8220a277045c2638130a273191c3958366a2670e341c5860ca24708bc048511780c6444e890900ea1d305bc04950cd81ae096c11881cd2197452411050ad8fb21e2c28e509388d643ea36fd0770dbe42bc80742e985d21814178469384ca1a4a59fc055222d1f9602a913a8fc701748564675886219d2335c0570cd51f860cd91388fbf09948d2421f80e2087a3eec42d22451f6e12f914a8fab01cc8d947d38866453a3e5c06d231d1f0e58d8b3e8f83066c8fa47bb80ba47aa3dac19b23691ece0cd91a08f6310ac8df46db84c61b6a033c05100cd018e028806280cb0144032406980a201a22d2c63f0b49168e31f85a28b3f18fc2cf459d8c7e1672277c64109dd13ae32084ea82b701bc0ad41f980aa07e2110c07104410576037815c82c301bc0b043d180ae0f42043c06d010d0f3e02b83ce87ab015c1ea43d380ae0f4a0afc06f02bd07f602a81fc8403015410041fb80aa07ea0ffc05503fd04d602981348263014c098413380a604ca097c053025d088e0388222880b01cc20243058c860c12278c64109e113b632084ec8613190c18443078c860c1a3d7c7cb0f751db63e5876c8e7f1f2c39f47938f961e4a3d5c7db0f811d363ed874c8cdf1f0c33746a58f861a923c6c7d3235d19a63e986688e8b1f4c3d5472d8fa61d12395c72d0e551c5639687148e0b1cb438246c78e5a1b1a3c5c78d0f151dee3c6877a8edf1e343b747658f1a1d923a8c78d0ea11d0e3c687428d8b1e3436243858f6a0e123d2c7b50f491e6e3da879a8e9f1ed43a747418f6a1d023cac7b50f2919de3f286768f3f1f943cf47218e421eca3c2c7210f091d6e390875a8f071e0c3d846d78f061b5a3c0c7af0f011dc63d787708d9f1ebc367466d8faa19b236ac7d50da9191e3f186468fb31f8432347c18fb2191a3dfc7df0c8d1ef63ee86468bef1f042fb47b78f7e17da397c7bd0bed19de3db85f6870b1cbc1c240158cee0052338c671002919be33780148cdb19b400a46698cd2005234bc0d500a21a5a840c279069208b283bc05523a9403e079805322653fae27b90e88d0b066434246ed887e46da373c05b22f51b96320918a8dbb01e486546d980f2433235fc05d2125026603a8098840b016c102440b80f6102a106c05b0419082602d8208840f016c103420b80b6082a116c0790459089e03c8226845301e4114422b80f208aa24fc613093d04f602c813c812301d4048409780ea025a2aec6110ab9129630984a48943184c250449d8c261272251c613094518f6307863c8d6f01dc840416780ee059a0b2c07702c905ae03b816a87b701741ed43dd80ba0f722a0c05b20ed0cf6140916a815b0cf40568f9f1fd63d7c7918fcd1962361411a8e87027e403a11ac21301b606640e7806f04ba015407681710072455434087d30cd21adc36c86e5002a1a140ae9151222608842a084770606187c11a43998a8e0e6234bd19100c502b619e80ad1e2a3e1c7e2806f03460c0413481cf04461bb43c186bf1fc63d34342813f1cf91a1603780ed02e2056a056c33d015a3c4c7c08d5f03463d141b186851cea04fc7e5468581ae05c48c89154815b0cf434b80ad1a5e3bfc3428e55027e3c62056c1cf00e2097c02c8301015a088c37387d50de61b7409f8f571aee47ec8cf46dd84be482234bc25f1a9e3c2c79e80d703460c041b191ff1ce204fc7c946858426035c12f915507b31a143e186f5229502b612f8071039e0c0411186e70faa1a5c37487c30dba1a1433781a300aa03b48d281711a7a035c1098039015a454400a8067084e157c1bc83c307b23daa904cd031cca035c901c213229547fe0b886b9038547f606b9154831b0c9c127418b831a194c0c54dfb9bf605cc0b88dc69bf737ec0ba8e648d2701c418082230dda1e0c34991a50006021a8e5c25f01b60d8c14551a580e2068c18091fd02b51ae603886cf0d961ebc3ea86eb0d72472a8c6c20f051946060d187192306070a357c6e90f861abc38cc1a300aa0b148c6433d867a3e7c7f58f231f9a1c646c2409580ea08bc04a471981ae073c037821304ba08c48ff433da3023e1c7c08f0b04be0c040d18f3d06c6469437387d50e320cf28d2c07104be0734111518184d246041628ea71dae346c768806f0426035c18081cf04461b9c3ea86f322963aea8c0c269230234bc78a8ea701ae084c0d386e0a30309a402a806f0346460418081cf04461ba437387c30faa1abc36e871922264694901918d1dad46060d1826923023f12903c1731e790f2e1bc83cb0abe109c902cff707bf01741ef520384260d8c69e51819da2357c1099180a403450c38d51ffa29208828fec6bd0445460606b86e08d7b460435e471f8f061c7a8fdcfe3042635da3a5c7210e9547e63e986b6a3ef01b4069823d0082021a8fac0eb025d47ce01783baa3e301dc0d891e6a3c3016c8f051ef8272042a8b3d1670445421e03c908689d3)) (q (ReplayFast.packedGroup 6 0x115e07b8e71015a115c07080e50d7238ac7af817304c6401235ccfb504c6073c03880550602088c37486eb227e457c8a191350d9e465438c86b92442000c07680651b4a369c09f8f57229640a26d3cebb22963bc26d2ce6522963a6235ccdfb0d7237640b98eba9b0b0fcc0328d2f8d161d6c22f445781ee39c410884569807177432a46b9827e1ae471144579f6a02b473880f704c6073c0388055180632c411183011c5600dc03186810d0e1e343678f5f02e6071422b85df207d32c6131807100aa1ba489f915f22c6465403180690cf2109c01e8037078e157c71890951c6d300e73880f71a5e098c6018f5f196211dc0af8e8688ef098c0e7807100aa03b401c817100c61a0434391f90cd21b3c0ae81c508ee4232697c263039e0c041118d1b8dd2340e8af91a8980708bc8a7415f8092455a07bce71015a03dc0af8d2e8d7b10ec2168f350bb23cc20afc263039e057c05980e101ca33ac69e8da102e606646018d1b1aee04fc3498d0305fe03b435e4c03833209cc13181cf00e2015407986bd05fe300c1af82bf201e42bc8fa869a98070db46bb415f84c6073c0af8d1b1aee04fc3498d0305fe088c37591350d0a34f20afcd7701e609cc13181cf00e201541b68c0319d634f40b9815e98070db4079827304c6073c03880551a7a300c0afd1ff02bd300e69e80750342300413181cf00e201547c08171045e092c1248d030442012489f9195235e368490b865482bf057c15047df8d5644a235cc1731ead1a4e0d9827306da0b641af44ff8332068475d415f845e088207bce7104c6073c0388055015a03dc07080e51a5e361469e8ceb1f6a368418081730d72088c0e2913f08ae465207bcd2f1ce2098c0e7807100aa13fc7da8da51806361469e83010fbe1a4c35c822301ee08ec0e286eb227e44d48ca87d72316057a6d2c1731a7913fe7388263039e01c402a80ad1f6e3ed46c28ceb1a7a0c048cd80750d72088c68d81c50dd644fc02c8513226a46540af842709fe36940da90b70196365c13a84391b4d3ede7388263039e361469e830102e2088c68186e922861c6468d813f1aed3ed60d181991ebd3e060b780911a7a01240b88d029ce302b47c08fb51e163e046a78e711c0e481c06790049f6b099c2eb8fb69f3f099c8a94f3d81921192738cd4f1e1601bc7c080ad01c23cf40cc80d51ce209cc02881cd1f260db47da82a09ce339c47c08f0b1f3e489c7858f811e7a3e7c1328e711a9e035418081990d7207149128681015a01bc0328051039a088c89f919508b2487a738c0ad01c2353c0288f0b00de3e040b781cd1e7a066406a81711ce201240488fb5845e175c2ef8fb71f6a099c2179168a457005c0495229836e0d7a846c0510f1a453c27f82392119489e00180050fbd4896180826523f24594910800f0445488e0248092a4430c040d1815aa43f177c7da51ab865616dc12a517b868e032a8b0c273036e479a850c1b721410f2e1bd83ce815b02b41e58fe2a29303e409e433d8366016419e513b8d1e1b2a1e5c0ad07963f2a866c03702e61a5a865c44b07bd0e161c2872ea1430a048504fc588960f721e5c3cb015a3fbc6bb4f87a2c207127a6c3871c33112c85940ad815a432c7c38f151f8a38641318f4d02e60344802500781a21a1c36790910385401611b9148a007457c352914322760192800c2a706093fbe10990cc9daf0afc1af4e7d809a46aa1e5d17b1f0102b605690cb1f0e3c547e28d6b1e9a400c800821101c603540cc806f04c6073c02a8075065e3fbc03186810d0647e489891650f1a1a8c83b86790446109c155861f07963b5c1668059036604fc38480cb1cfa1dd414080ed02e2045c803866902ba11b421d84ea879701bc07983ca9fdf038c13181cf00aa00d401e8fef22ae08bc11086db0dd244fc2af915f232a425c03483c71fed0f2e13181cf00aa018c34091310f1a19a41e58678a00703540cc807520063b5c0d9813f1cfa0844802521d8a360712802c03901aa0664037826322fe018c1b08681200a02d48f550038422400a902c57907bd400e079806f240a00f401c8fef1cfa4874340806907e60514801521d84c60154898878d0cf2109c215855f212a3fda902c263039e0154031868122621e343348679084e10ac1bc855f2409486e21f8464a433176c32a500581b2098c02a80630d0247ac3c680c12009432e05690cb1f023c4c6af825d00de084c06b92191cea04fc76881a101e63d1402a81cb235200ec3f086810d0619b421386ab22620de409881fb079a157c1ef8fd4a433035c789806f04ba015419780ed00723d140cc817123fa1a04341868723f21e3435186cf0d0a057408b81c5054e0c1423584ff0e261dec275521781c606240495215870e42ca909c2bf05f9484639085c0a41f00c41db50cba2f6083c865520b8c1e1952802c42d241606dc802520d896e04d2905c427085e032c1409006a4131e3489451b78e2a17da865d17b219646da8d7c427085a10ac2178da51b2e369c0db805d235d432e06d90caa33304c48cc815ca3ff0664375913f226a1b3c8ca815d038a109c27f85131b4a06dc28851f5885a10bc8fa51b3a3660d7a8fdc6a70ce147d66d2865d1b4d46de8bd91b7042634f28f5c1cf226245940fc8223057e475617f835ea37f0c0c84446bd82b61af411151b7a19a) (ReplayFast.packedGroup 6 0x4a46244928f857a4a2e38287669c87390c0f088589c874a3c43d4dd1a5160b147218e9f02ee3742947c32700ea01e442c81e504aa16e449f528d8172009c09e45718ae21832945c07500ee3bd472581771bbd094e2db8252a4fb1efc3ca85569fe73fcc2cf491d82aa24726fac6430f550c1632183049bcf01d403b8df51bcd397e30d928a9beb49f472f81751be93be638787089bcf379c77c528b859a4a26317867d0fa14a1e38a8306a50b16b444b5283854e1bfa940c88509a6224293fc07500ee13d40c84def82ee05c46f750f5a1ea1ef2727d211090d379e72781771bcd49f60b881731b8137fe0ba8dfea4f709dc0e88206a4f344840975277942a0e944ff52758bca17c425e43058b5a08743eb915b060907660eb81d90c1949ce83a84cd09fa1dd43c3851ea4e301c412d9170a4df45ac1958092a4db01540e58668a4d710d41bf856507a949a60799140a4cf01cc219878ca4cb034c06d8cdca4c7145c28d8daaa4c303841219156a4bf06bc18a8164a4bb11341ee525ba49a032c03b831ca4b30eac1d188cea4af104c2078dc2a4ab45dc83e4e719ce20f3a929c1a101e6056a348c23323fa1a4404352518f161f62927c5990b81493603c82790195492e07580f31b6949262db9156a48f041c88552458cda1a0a8a0c053228147068e09188a48708cc920c1cf231148fe0e68237231148f612d81cd0462088291dc1ad020204f2913c445244d45160cd9145026548e60d7831504f20d7a36cc3150db148de1a182af062d48d623484c5091148ce27184f50a5d48c62798654a45f13cc24e522d81f60592913c38f07bd4896363817ca4431e4c3d1521f8b6a195290bc60f077b0cac2db865487670ecc00f83bca4231d943ec52078226123a7c0c5a91f0147fe3af87910aae17c424351f58756108a8ebc06f00da401a8e8c7bf0f4a168a8d8c71121a645b28d7c4c9233745fc2444fb580de01c47da518b8f0e14728bfc76522fb1f3c31751698a92151c01951678c0215728a7c29523a1452e1918654a277172c2e480cb08c614c2894c5cb019543368be8366a11b137c296506d823e127a81fc6c5200f044c0be500589923dda7f9c7a50f7d25061978366923324642d589409233250431f806f00e601c43ec87d70ef61e7c2d185f109e224627eec145031d0c263eb82a722b60c227e6c74f0ef13ede14d85e09f6b0a9c1844f8180e601c47af4f77a2ee18ba0bdc06f00da07040bd4f758dca19ee33d87769ee3110423180ca9ebf14ec2d14f5788d613c27a2c0550e721cd488c8f35a2a6002c0fd4f3380e610d43c64f31a3ae15aa778c1c32276021a768c04b01250d0618083409d770f448ee80669d4f014c25b87d3216204d2346c03f00a6034474c87c10d561a3274cc177010d0cee12f836306751c7e12f836322e21c7c19d4e8789ea065273ac03d07ca0f44738d1dd00c9399672a8ffb07e23fb272ac3e507d63fca71ece3d0aca38da718c0770a1a032c01081669c57021c89d81c49bf7069c162812e9bb3012c8ab45858b0a10b421b90588b0b41b4215905c8b07160c2c2860c9b4f092432a4d5f89ee1952658c6290cbd323e1c983910c191c6603882650602459a23bd11f03f50aee1628719224a07e207bc7810a1102b607b82bb015a036406a847688af44cc1da42bb81ee02b469e80dd0bbe368211dc7af0eee13aa07bce71015a03dc11d845705763f2a29ec5c90cbd13fe23584ea857708441978f13191e0a0c15d8e75027e3b440d0853d1c2200dc03186830d1e13fc04385b3200e3d1229ece75027e3b4407981a106da09cc0378c8f00aa038402481cb007646a488b86810d061a1c15f82c905861aac8fc86690daa1b3c09884730a7a056c0ae82ff06be06dc7ee8f4509fa071229ec16f012208bc0f582bd0a7a46d215dc03900c61a048fc8f1319620aec6af8ed10d263d1417f86849abf00e403186870d9e1a048fc86ab01da0cbc0d0813102b6057418287130ef63d1483a81c4996305c47a2445781ee3f2c07b8e710476084422b44ff82e63d1222bcfcd04d23c4c0d191cd1da213fc22b46bd839646a488f81f889ff09a40d191cd1da213fc076803900c61a048fc913102b61af419886eb839607e235ed17f1e8913fe7a2817108af04fc73a423b9abe03de73880ad01ee115c108823b1e3209cc131836d235213fc340819723d513fe139826300e201548d486810f1a47ac35e81b71e6508ee11d81991eae08ec0cc81a50152098c0e784ff1eea1a4c17f865d04463ddc90886ee8477084411d44778bbe3dc211dc47704751b7e216878c8477073c1318cb104421b7c111832f0c860a0c7118f57219a08ec84846df839e098c6588221045e088c17f827306da1a4c15080b323d60d7c34082bf00c61b7c01b8dd888ef084413191a90d02073c8b28221045e088c32186eb1eae369c23b8e809b4f03840af4da580b206cc06546eba3521a0413181cf22ca088411780e104e60db4150445788ae3c8c6d380f708ae02b473886eb1e4608446f6803704c6073c65891cd00c6088c7538681226241dc1988f191dfe1a5c0bb8da48dd73c8c3758da7833a3bfa375cf231dfe084478c8263239a3a9c0e786eb1b4e1a04343913122ca1b3c83b91b10445369e03180391b4b04fc72a46eb81c2098c0b7914f045e025a35cc36f0ca9))) (q (q (ReplayFast.packedGroup 6 0x4b0e178909aa5830fac25788c0910f241444381f310814afe100912502694af627b83b4a5770d241908372a56b4a2c8b6503180b601641aa82af05e521260f988d485e3188c26184e10c760bc4818483390820f2441c42f1a56a188c2c785911092009400b83b925720bc446a88f5126e0ea41088d7285e3009400b83b903e620cc17852b980ba462e1088d749067159441942f180b601648c582f1110120ce02e805b00b220cc1e4865d05e2221a424c025002e0ee402e8841107220f4426884907920ea480952b780ba35d41098fe0a317016c02c88c1117e231c46a88cf0c3a11a40f9853911020d54177889b0546190c3dc918aa56b017402d8025002e3e447ca8d470bbe16447c183b91f1e0f9410a8838a56718748d090f8a063197c2ea9030a563030c957c0b108c94ab6061802508194a9e2678838a53f1a1c39b83e9000e0f3a19dc19d06754a6e12e8b3e8cd719ac0fd5295855e4a4e1918318a5230dec1f183cea51b072c943c26b03f542a685483dea50b11341ef52818712103291bc6290cc1034e13080d322a548b68848204a44b139c0b051f380e201bc6b083151a6146660d080f30269436e02981a922e143361cb860ca04f02c40578389009a00ca80ec263040140160e882289fa3041409e4fcb834203cc0b891988b7f16fc3714f1f84421bbc2dfc7210b7d3c7686686349e3306049164ecd8656064474380fb22153a8e3df87a50b391de63d287789c9b0c8491b4de7804a005c1db4de580b205226f1c1e903c2212247fc05b040e00a406548ed8c820aac0aa90da91d71dec27648e786421952465c5c70c4e197a454c5b3083d21c62d78870912f0ea4448c53b0aad22262f385e92521221627a853090fb18a41a6866290e30e942ab415f8ca2193c0c8815f031d21b63a8879690d31efc3a7842490cb006c8f9485f80960262419d01d1afe0f9481348119a8e3e3c1f28f9090173df47c985991f351fe6129807e8e17138431e447788ee019a11cc4d71eed01fe3fc807f10be21f405d8029040a20cc11c81f31152162c44b423990be01d403c8f7d046e3802040c40f1f1d01fe3fc808100fe188c400407f8102374403f87f910f620940428239043a252211cc07500f23832040c07f0ff201ec03c808110f6248c11c89488a43187c29f908884330cbc041c6270e15020604080830a42190c43488e70b66202c10c846b11fd202e3fc84c32135086603a80770fb21d940c5810d0911020e10c80810ff2204405e80b900ee23fc2888082843302043fc8219101623fc432807b00ee01e405684e700ea379443480851021202e47f886900f201dc10e881102aa3c4210cc3290ff2188c27d8218843716ac949408181020ca43fc80bd0172188c28882198cbe175c1bb40818c461fe431e84e10ff202f405c851100ee020440588ed043223aa041c1551e39020694687f9043618f426184690102020a432c0bb0ffb00a4102421b817a02e4288807710e21ff4436821982aa13f478e40839196190c2d983a31c9d020605e80af00ea01ac015801900f201dc8598465076a02042c888d303c620ea040c3a308b63ca47738fd1208a38cc0d080f300a6086410d83c1078a020c040912a90b7494428f480189c618f203fc7f910b601fc432888511122002446c61920092226446815500ea01dc0428de4910b4a343fc885b0c3616cc32186470f561c143e3916d0c5e0434261814a90ef13ec43ac5bb0cc921966e88875112120563db823f8eca121a11cc21d07fe3f2a03fc85b00ea01dc03f8239047e0ca46f3423f90b601fc40a8643047e1f5c86f881f10220ffc83a423f8b5a207a11cc86510ea1fe4432861b0c8601d403c880b09a618bc3e387ab047e08e470648758556190c03a80770316043415e870525352196289864300ea01dc94288010a424a0444287d90eca062c08692948a430ca4912407f90b6190c03f92850fae437c44681550dca222203fd28d0ff201fc42d43398a22199203fc61b0c8601ec03a806b00f201dc2d987d90f561e2c3e3862f099a242c155821d060a3c447668e0d1f960ce419b807f02e649a421484330a41216e3fc885b10ea219443b87fd00ea009c00c8077024a044c72e8e4d02e636fa43bc61b1ba221c4269862f0f8e1d7c953487590b61fe494680bb00ea00a403b886d040a20ac7518de310b601ec03c807702aa3c4478c8f0703e621d42e38f1f0b3221da751c86d0556190c03b84f70ffa05549528ea31e0e191c16292869c871f1c37e916c9bc71ff41948de28ff30bec72187f9253e094c42d861b0c864a948bc52ab8f8e18c2954c7050fa218ba953c07500ee062c086929710d94a962d58876a54301d403c8254a53f1fe442f8253864e01d403c829b04a5229e15282bc8ff31fe4453522580ea01dc6f3c4f71bc7047c0c94dd1865249fa48ec63f1159229e0f08832912f078c45347f980ea01e403b929f112e07843fc884302aa02146f04897a51a4a7c05d8029040a08746f1836d0c86225c40f891d1ba204342d98085244a191a6e8c07500ee37446f34de39bc64a7c95052a38422083c6ab52a1843a24726f1c07500ee08dc1188de2923b247440f529f80ea01dc0c5810d22da1c14321929aa53b0ffc2ce529b8b66191a94cc3ff09d54a5e2358488a52b1224235888ca52714ec10e83ff0b45) (ReplayFast.packedGroup 6 0x3d5448085df0c323f84317906f0f654bf6195886ea5f7122c97292f980ba05146ba52e580ba4b9474a8d9aa5cb225406180b100ba3a5482383ef25c92256486812b1266225424552f780b64ba442252f58bd20af274ac90d02563a54499506f8f8e1bf44534e9d858a40ea44ac8951d2b133c4804895818602c42328025002e0ed424c888700ba34246cd488780ba016c7d788871f59122e486805d00b6122c7378d011a12122c02e88951d223a3e02e8d0107e63a4c67e92c2912b01742458e9500b2342c44a4e77a4de486244ac90d09160174680805b1cde177c7478e7a8917122c4868895256239da747c213108939de1f4805b1ce634261088844912b122c1f292df07d60fa448680b100b6016401280171a123a3c7248e731d163a6c2928e6701aa066c26f8895077219542a7803b039608448d486830d0e1b5436781eb038a071c117816f06c202441968dc902e608dc72b830f1ced3a3e02c8d0b8a520522684ce9d1d1e33f601280170707137c1da43818aca09ac8a9873507aa00441c1838122ba0b2416189438c5e19dc3e244b39a0e0f9c682448b99ee016c67c8d0900b233cc02e8025002e052426192f50a52138c26f8d0525860f841dc85590966342c2b2848b0fe3189c2c444b380b205242948d052586137c0128017077203741f0842b09c6130c67984b30792162c24544b380b633e402c8cf3009e1fc4837865d19f9122e4a188f5120a12cc25d917f09154bd66848e83818602fc288492d873614dc2ac8927125a16a42ab490d818602c4289845b1d0624342328d04a5e71cdc39a90af22a60024098490d8a262432978c4651b51243606180b11d06119448652eb8e861f3a486c45b02564bac4868da8a5d7116c973c1451af14b8e1e381fa9d074b8c97381451d054b9e22d92e707d6431c97552ef8f660b0c15e52ed84d24732975d2e707d6116c095805b10aa4ba610882151f72177c7c552e78256243422d812b00ba016c8308faf0bbe3fec10992e0a5cb119483052e388b6030c058805d25c6119474852e388b60fac958805b1ce604ac10892e190aa431e8638634a5bf009400b86130c220ee46184e8388b6030c05892df08ca3a0a96fc059029e04ac272849900ba116c95892dda0424b6e1f29016a5b3084c7ef52d7830e024295bc05d00b63e442ef92b6a5ab126427252d3822e11fc272522b816248aa6f5cdeb1dfa05d46fc4deb82ee05c46f552cd8d5604ba90fc611243d092612482a0a0df0b141349144921b135c265890c9c8704ac2724d25804a005c1784cdd834249a2440c36b05f9212602d8d5300b2347c31486570c4e196c96488491b111fb672186348c6f156c67b8cd702e633d22adc55b19ba05d4692455b82ee05c466d42f18ab60eda0fbc26b04ba35fc2eb8d6482570bc40fb863b0256138402e8025002e18dc9668d748c6f009400b83e907c241ba1e6c63b00ba009400b84e11202163c2c8892b07720f24156cfbb1ae904ae0fb86371102230431084e1117e11a4463863b25aa1fb4178805d00b601640278025002e20e42c7859111aa233c1dc81f30a723e446a38ec318f63e3c1e680d902561edc01e82ad248a019231bc05903ee18ec31b805b05de0a8c46384e1117e230496a870300b24b4c15e50efa1de123a75dc013000a3aea96ac0590eca48d4969c10d028d4b4623490f8a59f0c9c14d8376a59b0fa41f785910772404a965c059028d41be8378d72a587017496192c787d20fbc74452c380ba4b0668083e119fd3eee1f483ef2025225601280170ab60ee2424c2c5112920ce2dc865483ef2124178805d21360be44198841105a07dc9638d9a83ef036442088450fd2017402d8059009e20e422c83e91dda163c096884d1f5e46a434081f70f1920ce02e805b111e20cc1f482111f5d20ce02d8d530b22163c419488f8b2207944674849911e43dc7dd82f100ba009400b859110920f9c1f983ed076e362a837c591077139d61bd8e74a01b017402d8d4d1f7f08547c24fbb85e2221c02e805b118e146c79d805b00b223042578eae910f017402d83e707e63532178d2c305f20bc44478887018602c4232805d00b601646a88ec725823eb249bc05b1aa208547c448939126231c26389009127131426888c0911f211441c84cb1081221e424858f111e132c443483383ca224c0f9893685e34b0c17c8fbb05e220ca7dec20f042235ba6f1c7f503823dba419c05b0b2220cc6a98fb90bbe175401d8de31f163efc10a80d704c2410403148338b22163c41982111f7a36a2419c05d105a21340fb900d0baa4b242ef883320de3fea964c05d1b6215946cd506f81ae378c8d49041a3460a32806c05d00b23bcc83082c50aca410432e90709f7b016c6a985df1f79223e44781f31255348e02e80591a32348c689900b8aca3ff6107884c9f7b083c6b74fbb85e23ff402d8fbd20de3eec805900d05e201747fe90671f764b1e2c7883907922132806c2130bbe40327fec2f11f76402c961805d00b601647fe8ecb1dde0fac17c8839109322042c78848a58b223c49581f310893ff602e8fbb095e418c178900b1ffa211426588389ffb016c02e8fb10426177c7fe500b80ba01646d78d21095e36727ddc05b0c46197c80585d51f75402e4208623258a197c10985d70c46197c2ea900aa58b188c32f85d51b55)) (q (ReplayFast.packedGroup 6 0x3a4c1f98e90906b0fac1f48e9a896701742598d008de7010427d884d0bbe1bcc2968835078e12ec25583e7121b240428b8d3e906b016c02c883507d622061f48ef325d212dc420483586de0304058805d110e08441508841106a211419584cb1bc51bce02e86f311020fac482c3e9205d2206811885587e64082426c05d18064b6497b85df10620fa41f283eb209d20c666283ef197112ee02c8d411b52347c245c519096e24021e3c4fb00ba016469d8d9b24c6346425689008083122c25d892d008220c41f483e507d621341e385df0a6921366be90550a4e413a1e3c4bb125a14d425d892d008220c442a83eb07ca030405f805b00b214bc1e38f6520323ba47d38e5501aa066c3d9821304ba473415f903906d60d7c32e830d0616415c7958fd3087215940378827839e2cfa1e3c48b125a010441883eb10aa016c02c83c71d7e3b6c764821304ba213496b8ddd047a209a426c05907d6016c76481cb01aa02fc02783231e323aac037819923521a0489892e30f190f1e245892d008220c41f5890d00b6009400b83c71f163d4406a819b007608440e591a90d021a0c34391650daa1b3c0e281c706c2213411781eb0a9e0eda426c16f00b63e2c96b832d1c3a0bfc0b98f17061e3f1c131923e878f122c496804110620fac486805b01ae0f1c7a0819b0076085403186870d9e07140e3836106c63e844268323061a4b5c78681731c15213606080bf00b63c641af8f0d057e445a1e3c92d008220c4109825d07d6009400b83b70baa162c42687e9078e15943f08f7a90ab0f941f5888124322152440d2d9198121561f583e507d2009400b8ccf209e0bc617886549063122c25d892d00820174418885507e20fcc482904490ab017483083ef120a411a33cc2630cf120c6020892d00ba20c425d848b19be3dbc06a805b1f5e243442a9047007a220403182130bbe3992440c05900ba3bb47b7819b01aa016c7d780c3009e009434086870d9e071c2ef8ffb04ba0d8c81e865d20d23ccc206905a90ab24b402c805d10623bb40208f6f00b63ebc229839b07ea1cf437e85df25de3fea418c92d00b220c40a7485184221af2418c04107e212ec245892d19be149c440883110a2379c678859110aa4a9c420485181ae175429380c3018202fc02e805b00b200947b08ee51f4632e482587b3058a084c12e8e7724320afc81b8e2f06be00dc1858063081a3f3c34090430b3247aa418c05d00b601644188f611dca3e8c65c87b3058a48641b590369063176c060805d00464b6473b921911ce42d46788329044e20c441387f5010a214410e8e0e910317542ef805d00b6016464c8e651f0a3b547a58fff2432379c06a819b04d6164410886bd239a0afc4408fe899e30a0c109900c99bf017483383f120624122020c92d0976122c02e804119be366c6cc83ed120a362a66fccdf1b520f844828d9099bf0f9c1f18d8f120b35f429a46f380ba35d46bd83e71af101064968059029e12ec245892d1b5e2434020404386460592020cda30a4e0174020804325ee39dc67483e319cd010e02e805b004a005c96c83b71cee33a466f85df0baa162c671900b19e101066d1805d00b601640278025002e01b40208d4d1a2234d41f185df0baa12bc0cd80d11a9635146aa83b704c210e42c89145047a0afc8c8913c8083368c02e8025002e010c1db854f120a34ec06885df1ad2072c020820f047a09740f5828d0daa1bca482c017004a0edc2ef85d50b16348c257890500da013c1e385651a8635c40cd80d104ba083c11e9110808701742ef85d51ffa010c6c585651b29010e02e83e3008635a27fec05d0bbe17547fe8d6724cb0f8c6b44ffd80fa01b402e8059009e097493280431b16345c69c8d95095e066c21c914125e600441ea404380fa499402e805907c6010c68c8d3b03363ff411e8e2a9ffb02fc02e8021002e05bc0b981251a5a1adc9174da38186149c0128c071cee33bc7fe8d91081a105c6d14ffd80b6354c0128017076e177c2ea858b1ade4b247fe4e778162005c73b52d78162005c96b52f9a2c607ea97bc05d180e2ffc1f18bfca5e3083c94d52e78182008c1178227047a08c467052e5a1fe229a96cc025002e184c30883b89b5f01746d78d9d07c6364c818c52f1afb009400b849b076924b625d848b125a40c429481451af940c624584bb125a40c496c814509be0f8444a8d72a5b3122c49692e691e349641d288f0a06324b497c848aa03718a4818492d8976122c49683e507de0e6c02e92d90a52406a96cc05d028a4b72496c4bb091601744968529028a137c44a8fbb202d4aa6954916ca5ab035402d80591dce3e940cd8848a0df3d841f48f62a0370514812492d89be24b27fac5df1fe924b644a8145203522560128017076921267c391a88977243444a84bb25ca24aa25dc4bb0256122c96a890d0916225425d884900b624b46a38d7307c235e42ef8d651d2b083c422492d897605142454849804a005c42484990b160ee2424c3e507d2017402d8845028a4b747c785df25b112ee44a890d09760fa41f592f689772254486812b1266016474a8daf1a3e41bc972892b120212ec424862f00ba016c3e38791125a171c2c452e587922402837c0c3016236441f092f0912b4bec24592e509862254486812b1266017402d8059028a3eec96e8f911dc2) (q (ReplayFast.packedGroup 6 0x304058824888b3084480643f783e2010425c86cd08b20fdc8af80d50072017402d8059124e3b1463f80eb20061b2c7d7492781aa46a2365c52b1ced11660208453021a01643658e8708b2052426184df09c6201c40688210c3218bc3e6874107460fd2365c1f10082035401c86cd22be018c365868f0ca2193432989271d3208bc95b8ce523524032672c0c101621ae4150492780ba016c70291fd0bbe385a25cc51303e203540e28459817e05bc010805d00820fdc0b38dea87ef05bc91541f180ba010402c8bff1a3203ac0f883f71b3634ec0cd813122861b3422c84b91b3214ac67280d1124d3396295851300ba016468c819b17fe07140bb89279cee33a225cc51300ba016468c819b01d604c48a186cd0162005c06e84b888b3017402c8d19008207c469d819b01d604c48a186cd2562366406e845b038a05bc0bb8ce900ba016468c819b01d604c435986f90162005c048822f08b2249c6ae445981ba017402c8d19033603ac09891430d9a1ab489f805b1a9a02fc010807104c6073c8a0918908b20bfc0e2816502e234b2493c0b1002e0244117805b00ba35341218d69041e097406d828c8de701c40e7866c87ef01648c341f180ba0fdc3798d9903e2366c1f68d8b08aa14d247ac03f02ea045a41ac6a50d751156012801709e60ed20f8c04107ee1bcc26f805d1a7601746cc80dd00b234640cd80eb00b635340128017076a362c478858b009e11541d187ef11ea20f40f881f30ce51bce1fb805d17fe010408680c3004a005c6f2852b09be0ed473b8d8b19d2103420b8d96897307140b78177012633a21fbc0c3016211941fb448b8c0e128a1fbc05d1aea016468c812b1b3618ec02e8d990082016468c812b1a76122c28c842d097203740cd80eb00b6353449983f70fe6013c1d289270b1624ac9628845057e07c4339448b80ba030c05f85111b390fde31792eb07ed04ae25684cb099e04ac4994041818602c402084650de6122c02e88351aea35cc1f08d78906b122c379883491c70174433cd391a7e0f8469d483591c633ca2edc3e11aa10f1e67683e119cd07de6b383e11ad9010637983c7008207dc0a28cf683ef01043798d36808320d4379848b078e010402e819f0bb62fe46ba8d73086e0f841bd8d790a56219c0fb8e7719c907de027806d01a207dc34f486780ba35d402c8d15096e10dc39d83d50aca17546bf45db8de60f1c02e85db028a34022edc3c7008213ec24586f319f2176c4334cf98a5605146794cf580b2345c619c3e11a39219e37983c71866010441a88670ca933ce9618d04986705145f545db8c9e176c298492d80b22fb468b83e11a3a2436295921890cf0164433814519e5219e25b84fb0ca614c421b819f0162005c93786530a62219c2ef814519f5219e06d825d121a02fc010886706560c8c6a1816519ae33d40369268921b4b9c1928d43047a335a41ac6f3078e016c6a3814519f11bce1e3805d00b61bcc41a8f91028a39ba41ac835007a1bcc1e3804100ba24b468f8d230a2634d40cf890d1cfe30cc6a1c021002e137c0924c3381aa05bc95c8cf0921b0354295851300ba01640a28c331c8e19546a18d450bbe39ec1098cf102de24326a2cc330d720dac73d8d071d09243602e80b1002e02446e280591c8e243406a85df065a39ec1098cf1239a05cc742830d1ca5350e02e80591c8e243461980d5018202fc85a83230bbe39ec10987b3239a0afc1af8e849a6b017473181451ea9348e06192af1a3f20d41f786f3078e017481081451d21341e16287b299e33e1c031492d906a0fbc379892d11c601742ed8e90925b20d41f7848b00ba176c96e48358de6122c1e3805d2026051474446f380820f1c24583e507d21bcc0a288348de7016472284b70de520d61f483e50916010402e805b00b24b7476f8f8f125a177c7ef46f3886e016c02c804f25be3a2c7228e6d256206a429585df1cee39e46e1806d1931122e1e38025002e0ed424c86f30082030c058805909be119441a8cf319ee122c682483580b601641f48e49106a39ca66fc059033e06a46874893818202c435c8da705411bce020805d11261bcc7488cdf0a32398a66fc05d1a02243421680591c8e016c7378e631d1e1fcc10887e0921b016c02e8e6f04ba09ac73d85d71d2d1bce37988e3828a0f1a449c3c7110f33f49584881817e0084885832502cd1bce0128017076a0f1c24c92ca8977009400b84b3892e0ed21e3c6f3004a008400b83c709ea13cc1da84bb024a12ca426c6190c5d12ee0108017024a017425d8d0107e23a2225dc3eb07c633fa1e3d2b1078d12ce02e8d071d260f9474643c78de6010427d805d096614cc25d83c7110e21348308f6f0a323422426c05d00b2224c1f883f3208a3bac24d84ad11c512ee27d85330976224c1f583e709560f8c471849b1b1d12ee02d8059110212ea41ac4b704222102379c04109f61bcc41a884d19be243429684ba921b337c27d83e7095614b44864cdf80ba13ec02c8d991b36346428a84ad0a5a2402426c05d00b2337c4438cf107e63bac7fc84ad109933c602e888709f601648308ffb1dda10b4109825d0a5a3dbc28c87f30fc1337e02d805907d60fa47dc8ef3125a402264cc0d7042609743c691410d02000c031492d896e21361098840906b4ac402084fb0a5d12ce02e84b3106a) (ReplayFast.packedGroup 6 0x24c1da816f070907be11e8086825707c4020805d00b604ac7aa8f3b03de3d2c16183cd0496084405880170126017463680c3112613d4232884508b63db21e6c0b1002e455a164c5dd11250b0e02e80591d7203ac02d8f3b0072013c01280171bf201b406782c32352072c341866d0d460e7408b8f6108fe0ed2161c05d1bf2033c02c8eb900b63cec0b78deb05863d740d3826904224732161c021017e059417f80c1016201741b6925f1e86467402d805d1e76073c13180cf1a3646220f7c04100ba01640958eb901d6016c79d81f1017e00848fe825d0d0245943558dfb1eba07bc0b782c31bf237ac92f81651e860bfc92142c3808207c4095805d03de05bc02d8f3b23fa1a2437c825d0426035c058801723ca02420f7c05d00b23ae4075805b1e7647f434186a30072045c23f889507463d82095c04103e200e402e805b00b20fdc16181ef0256029c0cd819d1dc23b147758ed507de0fcc22d91fd04263b9477686810d0618ec89886a3112a11fc08b800f01de07e472f84df126504ae0f8804101aa00e402e805b00b20f347d68eeb1ff203ac8fe821304ba1a0467886ab0a261ed409590610fd20b221e6c1f10082035401c845b038a1b348af845900c50e1623f811683df1fec1c2845b03e20fcc1f781ef05861a4402080d5007201740278025002e12e4075819b08020db40e286cd0d4a450c08b87c108fe0afc1da82fd208e138c1e644018d2207bc0f8838507de11cc02084b901d60b0c06a8039080211fc08b86a70d0e46a2200c04103e20b0c1c283ef07ee1a440f78473097203ac20083610336035402e80c10162013c0128017054216dc2eb83b5106240dc825865504d20b1421784f50ce6116c3f9447380ba016c012801718fe11cc7d144b980ba0164012801718963b94239d2bd1805100601c819b04221a5a1c2c1ef05861a441fb81f10082017402d805920423eb477580eb08e60e141b0836d1d3a46121c2c05d08023cb425c80c101620a842db805b00ba3eb466285d70caa41940c2826b1c7201b41c244b980ba3314012801720c217741f88655257a4112200c05900ba3bac086806f24a60bfc25c814883df0b0c34883f703e2010406a810d00ba016c02c87e7028e052420081ef1f5a3bac796847324a60bfc25c836106da460481d44b980b20174775805b1f5a030405f804f09721a0416486ab04d233ec3e044b980ba016c4938fac88e7035468186ba83df130c3f381f10082035401c804f07de345428984df09c61dbc403880d1042067c21684690c32071431786cd0d921f148af91430f1a1da403184c10f8207bc23944018fce07c402080d5009e10041f7847309723454289876f033e10b4904447380ba016c63f84731f4512e6010805d04d221bc92f85d7097121be02e8caf206e11ce25d8c02880300843f3805d00b63eb41c2826904c640ec92f8fd6870b016402e8eeb00b63eb406a91a90593066c07580d50072013c34086830d0e1aac3c686a30d9e1ed408b81c508fe144c2818e4285870fdc0f8804101aa02fc058805d00b60164010801702de05dc0b882c31f5a3bac71c8f2d033602440b2822f05fe0b241218fd72352072c13191c08593008405f816505fe016402e8eeb00b63eb47fc8cf723fa084c8e686812076459492f92411fad0b0e020817702de01740588059002e0b0c0498dd6858705bc020817700ba02c402d80170586024c70242c383360104075816f004207c41f7886f07e605dc34880d500720174027922b183e38bc60e8e3b0976300c70b8cf723fa084c3d991cd0d021a0c16482c31c521aac92f87b51c1e01c47f786f30f1a11cc2008543070933de02e802104ba09a41318fe924be3f0a437c16f00ba02c400b8d0a8d230fdc0f8804100ba02c400b86530d2214d44378cf702de05c468483ef19f2342e0498dea9a13017471c80431e5933de1fb86530d2214c427d85350a2607c402080d50072017402c876f1a123bac67b819b19e134260f880410d220fdc32985350a6213ec3b7886f0a26035401c805d00b20fbc67c8cf700c61a1c36781c5033606647524cf786520cac06080b119ed33e602e8025002e010c1c18e2e90df0fdc32986910a6213ec29a8041021a02fc010807d02ee1dbc192910b03151dbe26184df09c6201c406882108d2186425e876f22f91a461fb81f1008200e43488d0b00fa05dc4378cf908b63422685c3f70ff61a44020810d00ba342c0c58deb1c72345622d88169a171a44329864d0ca207c40208d0908b6211422c86b90491342606a8039018202fc02e805b00b23eb47758f2d033605c410886970fea445c1b08325057e0b141af903a8d2307c402e80430d2238e422d805b00ba342470247fb808204349654691808205dc021886f03e200e405f805d004233e422d869102ca0c8c18787fb046e3f5a348c05b00ba3eb406080b100460c941958329044e3f5c34882a11ff133ee76b903a8d2305dc06a80390d2133e60cd80d5018202c4715881719e208bc1948cf785421162437c04100ba01647758dd708b621ba021c0bf0162008400b818300860242437c0c100ba01640118177102e0c94195822710de08dc76743f787ee066c02c805d033e3bbc020810d1a164ac21fbc0c301620fdc23241eda28603ac3e081ed0cdd33ce909868c897309ac1318fda8493))))) (q (q (q (ReplayFast.packedGroup 6 0x343c020803f01a205dc02c805b1a22013c2ef8d1304ba465434781ee878b1944692892c878304ac0f68cfd0707016467a83e507d23b9a1c0c3e11b550bc624b82f0849711ac24341f183964bc20f6c3f703da009400b838303e107d687e863483e3010409587fb07ee07c40f692ad03ea009400b845b12020f24495858b076d07d6075805b009e009400b824b00da00fc4438da11aa234fc218837f033605dc06883b508fe137c270811707821a84355866903ea1f02187d2510a45092e443824a859314a4288424b9a7e33b41258d6d09764b64164424b9b4210c4039805b1aa203ac12e83c5096e36ac67e8e8283db4ab40f641f78a5619520f6c12b07ee07c40fb824b03da0104075805b009e0c3c69e8d4f1b1a35ac0cd837b008e036c12e84b8861f04ac1fb81f103ee07b402080b1002e10c4187926f049603ac06180b100b6119429484df0702352c6b38d9304ba12dc69c83c58336036c8a04381910204342ad818b0746201a187c3f703e207dc06180b108ca14ac26f92190c2223c45fe428f8c26183c272424b8496030c058846509be1b2c3f783a317f9092e039806d255a33aa113c06f00da01c406080bf0042008c1248cdb19c20c3c113832b02c90926058801724dd07de0f8812b070207dc036806f078e010c69883e11a5507de09581f1049607b40fb825d11c6036c0cd804101d6013c124828f009e363c1bd804709650e0609581f1049607b40fb825d11c6036c0cd804101d6013c1478d8f06f6011c1c083c509730924259c1cb0cd90f1601180710fd6358484083728703092c12e80db0182008c1b18d87070201c48f9822d1ac10e066c7804706f6066c12580eb009e092435186f31ac20f141d1811684931ab41249194851f04ac0f8824b03da07dc12e88e301b6066c02080eb0162005c1f0845b051e0d841b18d81096607140b7817701260f1a147c25d01b6066c0278023038e1b34368838122861be4038806f1bf60a3c6ad8d2b1b0208bc36c44b3833603ac02786cd0702450c038806f0f82356c6958455857e48e21e2c02102de05c492f8d30878303ac3c686a125a50e0636686c922861e34124c3c5026107b60f883f70ff604ac02085df11c618ec12481ec86df034477842498bba1934329836f0492339425983c683db04ac0f885df0bae0e0421c824b0aca238c0cd801703da363c06e83c100e201b46ad926119cd0f06135804f0d3907b609581f100821fec1fb85df0bae0e0421c824b0aca18ec47180eb07c20dec6028c03078207b425b82c321620f520f6c12b07c207c41fb84c31b5614940f692e110890f0600b807100da35849308cec83db0104095804f03d90e066d683e11b2907b6135856508720dec02381ed0f5a170a125c05b0bb6352a0f8c24b03e204ac1f283f700b60e044438f38870307c42ef81f107ee221c125812b07ca01040758f4923fa097434086ab0e8a0b0c6fd8f671eb619747b484392389092e0f8812b07ca01041fb80c30162013c12584b908ca03540758025002e144c29484df07020ed40cd80eb0782450c36681c502ee177c70a43818a26066c06a80b1002e0e141c083c185863fd21c2d2d90709092e0cd80d503e204ac1f2804107ee03ac02d92b10a52137c12583c10586321c1c28fa88783144c06a80b1002e0e068a186cd21d20712125c3f70a52144c0cd804101d604ac02d88951c063ea40bb87df058507c609583e907ca010401c83f70ff61a9422a838103e203541e084c10496018c164893684970fa41f2805b04963e92260c0d507ca0fa4352804f097246a412582c91fe1092e01c80eb049512e60cd80d501d647f4109825d0d02457c35591310f6a0f241e28f34878303ac1e080d507d2016c704821123521a04355913105861ed46fd8e3f079238b4946865d1c810f0631d80d507ca0fa4352803901d605dc1e084b900c61a0c35192d2897312e449b43c181aa00e4075804f078112e660185dd06de3394259c22f19e50f0603683c083e30f941f4803901d6017402d804f20de3cfc0f88dfd00da033c1e0c1cb096646a41e0924483e3016c79f80390422072c0f844b38396084403680cf23521a04355913124da04c41e180a703f50e06020812b0ff60fdc22a83e500ba009400b8381096641ba1c0c3f709760fdc3fd863b070213dc272438187ee1fec09583e507d218ec65f805b1f4a066c06a84c3008202c40278017012638cc0368177102e208431a87cf0f16147421b84b719320e047f885d720a511561f483e5018602fc01280210972115427a852502ce10347b190511e52413425b84e71f9512e626f851307ca0fa435284b909821a4444a8f6318060924719817725a91a4601c80b100b6009400b8f4f1fe23e2406a819b0772153c10891a9039633c4341816f02ee1b5470d912303d51306352805b05ea130434882111f111a9696c8cbc8d230dbc60144c186c200e4416883d108204b408987f50d2e0ca46388c031e9d12e61f484b90506084c49b44b989be035c01c80630d0244c435580eb00b622541f483e51f4a3d8c12e87b503960f240fd447388fa183222cc17702e237c2200c20f06d10fde020810d1bc90e1669280c30162005c232926f08aa19520f8c0b1004a005c1db915703e2153c11786a90dae07aa161c1a9096e04c2125c6830d4607c60588025002e) (ReplayFast.packedGroup 6 0x25be6fc8e1a8903232c24085ab1196382c31f89ab1c8226ba240c5ab1c1e18fc4d5896f0a7e187c15287bd007e3ddc8698481057939163ca88909c8716ac31f86470fb21c143a88e0b0226390c04284230746229c5574e43914e2922720c53f0f7e188c3d28e3f8cbe38e62dd859c9c67185c3184e318c7e45e2716c3ab0b561f6441e8751046e108a715c469091138a61ca90cc9c3737fc2064e158992134c5d94dff819202dc6ff4e0f8b56382e1d58e058a7618fc93e4e038b5e16cc54b4dff8542252a6fcc397071215726f8c3b50ab9379e08988449bcb16ac6f1c1c1227137761d58040908b22244224ddb8b5624026ebc01f0125375631f8f769ba716ac4184daf865e19924a5c43d129536b608992e49b4f0d546c3c6290cc52106420848c996316ac65849959b4218fc6c38113135e26542d5882c9b0f18fc6c38bbb0b56368e23490f49a1334245ec4da197c62ee449389ac9b0f18fc44485ab1eed35f622d830e9ae30eac8614d6b875616bc7274d61872a10326aac63f0b561eaa2adc55b0cc5353e2d487aa9a8b0a9423890889a87054c2774d3f8c7e14ec2d48ea29a7b175432f4d35899a2eba698c07b20f6127424f8389023a00ca601cc031359348e3e38775167241d45994c039686300c5dc4d2189ae133c5da4d1f802e2372459c0171165347600b88d69a37186440b4d15a0ea2efa687c4cd1711343610b883c9a1716a47af4d09898a2eea681c39b112133f68a785e099f718fc29f86170f724aaa67cc643250533de3b2879699eb1de427846a78fae238c86f86a699e7132426a8b6299e3134c2648bb499db0a948da88a699d706b40808166908b18bc3e386fd0ebe2112672d28b0911337e1cd855c99b71eac3de87c721a6336697a8630997f48442464cb18a7e238a657c4cd09ae2d32654c6230a79321e2358f5721c2121a63fc1131345259e4b3853c98db079451e492788d2249a60fd0d30eed300e0e0927292cf17e432a494b8892178248ec46912390f361e6814e926f0a6412b4933854a1482496c53f0c3a19da495c0c10065249e089891d8c3246ba486c7670e0a229a484c5f3057924063de90d3114d23d6029914491c718fc8e8489789a2134c5be4805802e201244ac017117d224e5c484cb16a5221e0e8827704592206311866290df134426984c516c920f631f85a91079211624488418bea0af2184c643061120f629d91d0906345dc31a482d8c323dda410c2fd1951205e2668f76901b0704187480789ea3b3238cc1a30e310bc606c82f083db03540f647fb81b24a7a069c06d01a51fd606f82908fe703540e247ef83523a9a1a0c26506811fae0d88e30857709a415d467581b219d23f3c0ed11e91f7e0d292248fbb16a444b47db81c6492210fc265043d1f5606e87dc8fa7036c3ed47cb88621f523e0c0570fa51dbe01b87ca8967074c25946f38362059a048c0e101211b76071926e8db3014c3e0430d83620c32058c57501611b462d992a48d97190c48e46bd83621ada354c56507851a9e2f884f08d2316dc2da869103ca078443946a5845200c420646a1889e09ec0654691909607a4414467b841e08446b5466b823e128a2edc073121241d448d455b8c0a0c5a295c2af05d5130633d907489770d3491b44b984e2082a259c2d304110fde8908064879b45240a843c781c6025a1e2c23123950f0e75d866a8783073c80e43bd88b237fc781438589e6127a1c1cb5302262622186c10922150bc61f9851b08bd09262bc928483ef074436e41ef84223efa0f6c1a10fbe403a095ccb106bd030e06181e103ca259a061c94b03d2256205fc4f5077902c630085fb0c0e442404ac271040d0246121804b0121013e03780f3034244aa020c5af0aad00fe1529088804b1594943401787ee01640f6812b007e07bc0208d0f018602c4012801707ca02fc232838305e20ed2020c1ef007e07b4095804103ee0f9405f80d507d200e402c80c30162016c012801708ca0e0c76383b5076e125c2a78c031db208440e591a90d061a3c36a804f03d602546ed41f783da01645f681ef007e04ac95883831a3a12ec22d8c031a26016402d8e951a2107be3fd803f00b207b40958041018602c40f78d0f03ee119468e41f783da01643fd804108b607dc689824919b2010c1e68d0d065605c440b424988b601040bb823d25fa34520fbc6530c9a194402c889319ca33641958177102d07be329864d0ca2016402d803907d24ac476382111d7a03548d486810d061a3c0f78ed9112633946ed822f1d3107be898805900b63b1c0e5825d03f60f0c0278ddb00863aa403780ed24d9013e0bb81ee807f07b43fd812b00820f0401f83e503ee194402741f7921a02fe02c92d91891013e29480c1017e016c02c804f014e02740fb8199033a067c7568ee31d96177c186836b06be3b7415f82130d7907de04e80a700b2030405f805b1d5e3b042ef81a503563ac474f8eb504260c341b5835f057e1af2027c3e5007214a402c805b009e07dc75b8eaf1d820e142ef84371ba63ac403680cf0426097488742278d02018a0fbc3e503ee02c402c801724de33f46ea41f781aa193401c852b0a2605dc0e28e2b0d9a08bc8af806319ca08541f2805919fa3b4a01fc3c100b207b40958bed078a07dc124822719b201640f683c1025614a46908cdf086e)) (q (ReplayFast.packedGroup 6 0x18fc5684e7f836239fa764c3491d8f435c18d8ec584f61982760c2af06aa18a44bd82f29d7f03242884ebd822e44740e24ebb8692198a75bc7d721be42126d5c4f71b553ad6029914c9d6316ac2d98a9e9d5f13dc752c325243d3a8e2d98a8a9d3f054c18c4e9b82a6421273fc0c5036e435a40bc61b102d120631282af064a12026d5c4e11d3934c60a98ca9855e0d5418c4c6d855e0d5418b4c0389a2252e3208e7e907b1eac392836889030c5c0fb8d30872f0e242054395897a1db43bb4239890220f48ac8239072e0e54654894a92cf1dec2d787d892970fec5f18bd30b5e190474f4395872e4564224843d072a17dc19185b7047212041fd894b0a7a19944b38615065e13dc74d8c6d1805252e5e28bd70c8216bc8bc86150a790e5e1ca83970815156e828906307ca36aa1cbc3890b6e0e5c2ae4395881608e4256839522b232a454f81e917c50e562ad8239081612b4701803122b203241148389072a00bc22480c70902252c0b3853d0cca181430a832f063a19443298e9b093a2ce426186411eed252e701840b07120e5427b894b0c822a2c0f48bca9807300c5e54e9f8fae437c7524e9d823e1292724c5b7229537e636186c721a6191c2f782bc9bab133426b8b6284733a8c11c4d3185f214aa471c1e903ca271211cc481047220f627991c7211908e68ac8da70a7a112433283490c0a232c11c84810c260fec41e84f7064a19542d385b70b6a18fc3eb90df11c639244bf90751a1b07a4542497f83d22a32471cbcd12fe2f6241ec40b22b20e241cb802f018e0fec0b388e30b6e42ec10b855d0b5620f2471c389072a00c41fd84ad098234342d586530946043431f87bd03d2434c4538a4c907b20f4471853f17c1343631f89af15322f645a28be10b5a070429f87ab11c61c94118836897ab152c3064b4181c2178258dc1e903ca27324bfd075177525f62d591788cd713dc335497b83ee0c5a260c31d063209e411442399d3e4ab4240823922b2102c018801f163614f42248665065e185426084f7064a34c44b384c30b4e3752260c3fb168225fc4be84c112f52d0631f8e9c938707a44e1423987f605bc11c91590816031c0178167168214f43028d0d21752d06205802f02de4564063816707120e540188481019208e42d4863f045214f43028615063a194c757494b8f7a434c24e84a30986043497a8f76847305bc1fd91590816031c224802f072e0e240b382390b6e232c29e86651296181430a832f050642ec10b855d1bfe32c45a04b1b89e637e211cc40b005e05bc8ac80c702ce00c4064848107f608a429e896f0c0a16ac18e86531bf218fc3df87a50f7a1f244658bd5163616ec2ce85e50a7e08e45bc4b1b8c8e1cac332865f065e18548758b1b1eed2f567198bd49d5f391c24e4ead809a0eda755ca67099e29fa754c4cf17653a9e0f08a2e9bf310f4846448188161204256c5b51bf1120624084ad1d4e29e40f48b9e9d4f12042568b9308160e241cb91590c8216dc753855d173d3a9e2d78ea719522e9a753c7bd0f9238cc4658ba2895b456465484ac9a8b3a5411444ad9d3e12b2593c61b0f6d2a962388a708f6f16ac71845f78b6e3eda256c4811a8a2cbc2408da7154a0a944658b2b0a7e18fc30d8b2707f645642248665065e2c9423887b70bee19dc3bd867d0f8a13ac16684ad0c5d351674c84811b4e4564224853d0cca1854197863f1a8a3a7674d85a722f13a6e4a582831bfd351631f8b950b562e845608b8f0a7635126ffd0fd0c61348e157831e898313342604d0988e22e3a393c61722f1120674c8ea309023a7c8ac840b0192031c21e84490a7a00c401786650c0a17e430a832f0e4e08a46848e9b0a61342674f848122b214f430285f90c2a1124332832f0e4e380c2058031019208a41fd8d230ca20c740a98d091bfe2f7c5e08bd3098a3a726ffc6310f8e1dd47ab8da183d22a2a684cbcb0c823422691ce9f0902456429e85f90c2a1124332832f1bfe1c9e8ac83fb0b6e452c4a582831a4613d46d0872718db07944fd472786ca1c9c3e4863118d9348e1418ea716962cf469186309d4f0d9439287270eea1f243188ea597be2f0483a8bd289033a8c2408e998b6a26566fc840a8fbb0ea43ee823f847e1e5a240ce99238e456420580c90062265411484809d37194c27a81670639390e2358e2d88d22ec2240c53d0c2a18141fd84810c9e1944296831d0986054c2d5863f1d36375474e8e2c89033a946d38e4309013a9619284f512cd26568ac840b0a7a17e43028e99005e031c8e383fb0b6e452c27a81672176085c41e8e85132925be2da896e9d333a64751cca922b13a6674c8e9f869246e43324e999b4e4564205802f05fa139474c46a583d207944dd455b86420d24332855b0892172c3524e9d8756321a684ce9b1c2a342274dc7d90f561dec3e38f570c5e2f3274ccda7018e04f40a74e97840a162274ac5490ab93a3e1d58e4e9d1b13441d484869d0b130c2994e838b5a1f6273fc46b1c9d38b67168a8c92870a944a14e7b875647fa722ce450ec6121a73cc94b22b139de2d787aa9ce7078450a4e6f842e342a736d28f091d38b631f8e2c99cb131c2348ce49cab0a9430f86769a1f343c5cb490d921a48d25aec4c909aa2d72724c1e91525391e2618f769c83188c32f4e1b8b763a8a4d5c61f22f1) (q (ReplayFast.packedGroup 6 0x1f643bd8bcd0a4232a43c38bba8a432a645f18bcd08d6199c31f85ad15c20a94290808317c1300e1928ec68ccf2d142d6863f065e42441438a388b3f2ae43eb877b0f3e13b4333859e94ff23445458a450b524952333c4fb0b76199a4a1c61b128529d610b85bb0b3d154e2a98a751a1a300c31f85a9111a07a453f4d0d802a2f7c5db8d0d1e6a2b6a686c4690a7616a431f8d0294eb07a453a48158c4220522a9c11519e23a8c2a984d303d2234492a888d1e6a290a2a9cea3002a154c2628d0c8aa7005479a897f1d5e154c4a54eaf9daa1ef44bf846b1da61ebc6864ea3802a39fc7538f351d453a9e2d885a914f13a8e0f48a7914e2290431f88169cff07a453d4e45a516123271cc8db0df5382e7e6841e861f467c3c74015822a00541878dab9d4e2a3a187c015061e300e0f48a9092f70abc4bd852a861f120400a8c0303d214ec2d4863f150e291c53f82a508e2188433b878f061d1f9e44087e70a21340e3d787bc980700547078ee2938707944e147af854a18843d74a5b82a6063a52cc7430f2d28de2628d7092830a8c18c49158a76167a477c4c516bd2346320863f15152316320863f179522a613d90e4910707cc2b547e7a1ca113c440446d888e1442210ce290819064e3bc859c802b0c9473f8115032600541d3ca9703c228da00ac193002a0454240863f119a33c43ec874308b60e9c5c88dab1756163c1cd84cb20e62f221d3c63f08b61f643a887d707fe231420f842100de0e6c1d3839d1b5618fc53b88ef15760a943f34193802a0454678832508da3b246d086410fae437c22d83a510d201f40f48a7909ee047c54181930f0f054c37247858c822db2236c11519e211b41d28e0488db045400a863f19e21ef43c9830f03d22982187cd031b55044627d8941110100fe1ff841e802b04546788883002a2dec1d184d112962f2a00ac88314b233c4240816f05fe18fc01f88cd0f7a434c3ec87650ea21eac3c384d1122e2b3c5448915054a116c1d182bd03ce0774187851d1c9e22a48628111037a10cc285846d0f0a0052466ca6903c2281a01fc46b073e18fc46888cd155e0ffc152908f0fae1bfc27d879f007e39042f28e3894b333c47518b36910733c46018a591c163b242688883151529666788c031672296426883a903d2296c2348e4494b307a452c4c039d5e0eac6018ec983d229b2757c46b0c821f643a883ab07fe423c4a58515083d3a8e58e839f168539be1ff83ab0496321c3b181530f4a39bc18e4b5187562d42741c4711d9d38fe15284712391350e1d5894a99e316ac7014caf991e0f7a462d0df0f3e231255cc63f1d052a9e30c8f749267031c232491f8b7613ec72048f9819209ec19c48df82a63cea46dd0df09d923161ff908509de17c427d859d0b763902441cef116da1c943c3845b0a3a13ec440832f1dc228aa3bfc02d006211f2240c355090104562c881148ce30d247644545874643122a1c4fb1c7d140627d866288df1814330403f8c821ef402282a50fb21dec01f854507590ff627d8d42875b190484787af210a06942a180ed0ce1045679a8114873f11ac1ff84d10746116c243841f0e9e1d8a08ac2ff02de3abc47c88c5075a3ac476a87ab0fb21e1c3a88765073e2dbc5e9891f12422a3426883a308b6393c24790c5061e147420f846d08de04540cf83fd0a162a9c3bf439f9d621f643bd87651d5e05bc437846b05fe12244a58111022a0e8c1cf88df11b629bc5c1908f0a0242121d6c4d3075a3a8c77887c720fa134c7658aab0fb20e8c3b2848710ff179c7bb43ad89a61904499846b0c82134c17f894b0fb249541d683a3073e1d943bd888310fe2acc51f8489210a423c08885018a02056c35d8aa783ba19ba499c5a71ece186c7af48c98c363d6a462cf03118a3b7c5e38bdf1266423c27d88ca918b3cb478187d90ef63d4426a8cf1195e2d9c53388c511920ffc152861b08d63d5c37f908f211203b408a81dd034a150c33848f99d5e2ae47a78eef0fb21d445538ac1172a2d645d388f914f623ec152845b07fe22a421083a7073a1f9e37f81dd046e1a9c07691fb0fcd2a9e7a78eef0f561f1c7bd84d721e62a9a7bdc7ab0f8e4954881858b15792ae67a78eef17362ae47b4c61b22f13d9e2d985ab14953d7e23582a50c5e1f1c3af87b90496337e29b8cde9eb745fc125467182b644d43384f518fb21d9492a8aad21262b327a7c5b30b5629e27a1d08b1e853d261d1894a9e8711ac2764f3b88d6421279cc01d00620ed279ac3251e3332a40b18f189de31d7c3d586410bda18fc77884869e5b190431f8bc49e330d546d392371e2f17242884f0d8bce393a751c5ab1d453c0e2d585b315213bce2d58b989de30e8c5b64eef8c8218fc5c94eed8c36185c55e49339daa2b6c5ee8edf12662f7a774c2a50c360b2a771ca1303c229d2770c28706c93b7e5e3846b173532be55c84d515592d462348e4e90df2d444378caf1dbd2d7615a831696a32d445ae8ee096a32e1c5cd84cf16a1130603b802909813b865bb84c7176d3b7e5c784cb16b139fe31183491d7643942278511017239fa76ed1591db7111c2248e40856f01dc03c831a856b0ad415b80329d930c6c18c80790c0a3b2276cc34906e13b5e1928fea9dab190431f8bd29da72b4c5658ae71d9f13f48474ecd8c8218fc59c4ecb8c82) (ReplayFast.packedGroup 6 0x3f3630c86329f972b2426184df157e2acc2348fc70f8e171c8818ae29f8f1d7c87d4fbf8cba14c429984f31566130c2718abf15ce3ede56483a3218a1d943e7910311962b8a18dd0d522d90456330827b022a0c6c0838166870b137c1c24fa98b9244a27d0c50d0a793e261a8834f01953b661908ed89f0f070428f4f85957e13245644937811a24da7bdc04b009a062a495c0bb12553dd689686829ebf0ca47434f5b88d612327acc5491d3d3d4612a8257052a08b279ac11f09be14bc0c5830d093d3bc626f852e9dcf0c945204ee584620d92771c23120013b862d987bc9dbf085c8004e9f8b6a3a7a76bcec50bc135f62d98d7c9d4701ec7514e1d836e0c62709ce131f8e08dc70e4e13846208f47094ed3815e02ec1504ec984de08aa762c0c91d8924ce05989329d8f03148934ec5816e0a82760c4ad08192a5e05a80c9152d3ade0d7910a9d5f2ec41ff8bc09d470e240194e9f803a00c46f84e9d8536095a74dc4330b093a3e14d824f06e639fe13c822c9ce716641104e6f850e28b271fca711419212606a8199109138b6175814305e5380e13e820699bb12dc66e4da19ada3fc41f28ff883bb07747168b949acb159451d4d43941a28642688a329a63283422d8a329a4b18ac601860c9a2f00e40324d0b854e0c12684c2ef020a1832681c4e502a133ce26f853498070ac46014c99809645aa53fc1b5029d29c653f8a7098070acc0194b85802e20e25a8c27f040d2b5602a8c989573116c2914aa59f2e08446bd4a9788ca17821cfc5ab073d29fe10a820f1a8d29f609d814894e740447f283631eb129c67c182111ac9298615c913285d319740da82e8948b13d490540ff81fa03fc3064a43946607cc5ee4807819602344034a4189ea19524bfc34522f525ee4bd84d50992298a4bdca71099e2982492ccf316ae133c5c64815902a13542648b5a902b2e142678b4e8dff0ea470245d39dce345c1f48ee4898307a454e41e783ce1bfc00a84f50c260c9432a84c10ba6180c83645d3802a13d433085d30a69130619284c106263faa260c35906ae005427a8613064a195426088150a5e14d46928f70902b005427a8e9c8dff005426f81e689031184231925a87fb14ec2ce41e787fa079c1578a4309010ff61fe85a903ce0abc24081e91a8629fa1fec1e7055e12042d4863f03d2495452041e789021bfc0f383fd1b42190423581e91496250c2a8925487fb1bfc1928e6f0a7618fc0f48a4483cf079c0f48a7883cf1bfc24083fd03ce29ca37fc817002a0c9426084f51d8218a41aa901b1b4e1e1c37f897a87fb12047538325102a3bbc1fe481583d229ca18ec3550105079e1928a4107fe41f43e387750f42342c10b831d03ce3a6a1fed25515721ef43df877b0f921e941ff91031a162af410b88cb07fa0c72240c481124a0abc1518ed51cfe2a5c29d897f08d607a454288151499249600a832509ea138c2ff859e902b0eac40a48db91b61f5a416c4e32209205e192835902c60c6237fcf710dfd1e1e1ab85cb0cc11bfe0a185348a43143433244818a4212040ee864119e20c9437f853b0f7a39bc0ee8641171e1ebc5538d3115811bfe7478ba6890319046788325090207a40f386ff1d1e29e237fc1e70c8214ec7378a411a0629c2333c4fb0759148667885211daa2e545a88bb08a430c94307801509ea14842cfd2190a6914862718014875b13d489d865e83cf11ac55241dd88d6342208ac3571d8a0c5a00ac59f0cce04542908bc317ae2a3c00a8bd905fe077479a8ad483bb18fc2d687d721be1ef427b8929124a05bc30d82a50f0e1bfc23381dd03ce0eb2333c59f002a04543338be3102e13345dc4817822a167c3338bb9022a00542cf866717c618644628e031eed199e79a85ab0ccd1e1e1528a7d24a9199e08a859f0cce18fc3c38a49102e2a023c3c667022a167c29084f70c7e191c38287871a362b1473982a509860af4086849f1dae119c0a98aa68f0f2eac2668e728ccf04542cf8015153216b431f83250f0e04542cf8015177620b408a859f002a2a642d6863f0c0a1f5c86f8bcd127e1b943338153180520b62cf8015022a2a645e683250c7e16b43eb90df0cce20b45dd4a439c0607a44688a4286ef43441bb4a7d898629f424f4bb3885e099c34d47798b3a1de42774aa78c7e3ada53ec10d0dfd167e2cf88e28b6313ec847459f94fa16c42cf84cd03d22a0a53ec5a90b3e130c4e1852109ee1904192811f1fd6127c0a984671d6d20b674f86e48b3f167c4e185b1022a20b2521d255149520b632081e91506380c416459f938616c42d4832503d2290c65481530b3e07944e04a438c8220b492a8a42948b29cc5228a7d08d2250a2d8cf35002a16c43208553152e14ec0f48a4d1c7e2a1254bc1e9153d16c600a897e8b3f133455345538b6216a454f45218a42154c2cf8115172e2a3c5eb85ad0c7e22345d9459f8a42154c08a8d0d0b3e2a5c31f8a8119e222322cfc521022a154c6868325118a167c7518f3515bd3a8e2698cf124a9167e46284d30b5a3a8c1aa8629195231b40a98217111a3ddc2f285e70b3e2eaa751c5ad09a649540f089d69ce718fc2d69255105a2b12686ce7314ed14862a98015022a0c945ec8a9917422f8c31f85ad0a421e1e3388153179a422c3728bba8a43045400a8a9917c616b431f8bd9064a)))) (q (q (ReplayFast.packedGroup 6 0x177c602477989922d7a3abc29b003647cc09c8bed057e1844074802f0c1e184c5f887570772164c2eb819b025e2ff42af8c0d0d660f8488c8bff0b022fcc13581cb04011d5e14e87790ead47ce30782fd17f11de608c802f0036184430983bb01262ff420e8be88eaf184414e801b005e00840138613052a1d5c1dd8bfd081e10746008be9088e1de4049475797d62fc406e84530c9614c460587d50a321d5c367819f038a044c8c04c6f882605dc63751eba4f609528f2c3b3197921a60258868a3bb184430983b2a3b7099c92751d180220f3a8e5c1b102d1472635289f8954f16ac55351018382440266cc11319b147060aa8f22927716bc2d5893a891311a426484889cb3087403d807500f201dc0428e111bc20ffc0aa88ac877b0ef472c51ab80ea01e48d54cbf8b5e32fa0c9c3ff0b56064c27551b984ca19ca8dac1c1107937ce0ba8df29ca737ac7294ce380ea01e4670cce1046e08c467151af817602e403f835e9a4701e403b83551a45469e0b981c49aaf00ac00c83b68f831f048ed87de99c3338411e8d56a34700c401782b8a33f16dc9054bd58c4e2f52154c25501c2024a087c2a9021e0af28c8c3e9198d46266218c4b1892036473a5187a3460a42621cc4d0bbe310a0fec1cb042207f28c2c60f0c2621ba6d5cba103ca2862471c8e31b5538160f28bba94434614308860f230e461424281e50b5e381451046b18d6228728c3cbbb09aa2d7a8c2c6110c26283c0f28b88a30318443098b9722ff0794509517da3ba3fea88dd11b0aad45ee1f883f31979455629c927ca29b036414c51458226263a89ec5a91c0933d62318534912f1844307861316e2225c5a948698c22184c8aa4779819606c473145f18b5e21a22d0c77907fe16842f88cf4a25b2dd46908bde8ef316ac1ff87789107187c441512981f61bca893c08d04ad357e309832b1abd448e13e922ca24347fc319511d803a483a70ec1b11c393efe0f98fbea20b014402980571a3143a686e821521d1432630c84fd2191436626f84a49d7b03ac0cd8ebc9193134c464430f88d614ec1d5804107fe0c3a77dd0c308d24362734c4712531128e27b84a29cc71934325818e9bbf05dc0b88dde8d5310e43544e6184f608b2573c61f03e62b9a72dc43f07b919fe83c83310cfd37de7c486628d4f18fc3534de99bd205d40b88df69bd337a40bb8efa9ca7394c6e24e4b9c9636e272ccdcb1cb205cc7344e519ca205cc7304e539cc605cc7294e4b9c9605cc72d4a4983ca078452451038b3223623fec7fd0195437601d90dca1ff00ec03250fd8416081c16f9108a1f71ae40a74087806e021a87cc0f3026143d687f916ca1e70ca40c850e9a3460a2a871c5750c19437610a8062a1af12bc26c50d586fe10c41e850cd806e0192858c61b0c322aa284ac4f309be05442978149093e0bd40da8fd099e713cc679507d803641f2846c2ab060d422e038806f1bc141f601783b694c300c40178a60a0db12ec03f506781ba4872832c1d104ee081282acf4507a2004e0068013167d414e058855ca0a30e24851504d80a60154167418d8b6e0632820c27f041540ee06b904100cd147e27e851e86970d2c1ba503185ea0dd248ac7a51229407619391a6a033438c276501189ce3c1a806c5af17c51a660288698a0174424104482b80f201d4126882aa013160484a44b389660f7c657803105be0822801c43725213ff603c827701953fee218837f079d3fe6076819902b9145e28b819f0fe53fd608086f29fe306a49064fef8a5246927f5c0e3087a3fa6049801f08193f96270909a8adf07cc2b7473d8ebe1cf27efd16d251648d27edc5b7216914061978500897f0434972447581d611d425f4fd789ee41b2372c1550dc93f362eb83729f97044c4534fc7854e0c1a7dfc2ab05953a6e27b90ce8cef190c15386769ce3351c2b28d7495cf0aac19882ca922b2b9c48a48c7802e231a573c217049d2b8e141820f2019122e245855c95bf161c5a847f584c21fd21a0c1a306812a8627d8e9a87fb16a41fe49158b522452448c5a911211fee31282f9100113a632084e88ce7014c339471f833a1c7a3dac05325e50a661f7803d00c9000e3fd83e9215e1ed400880031ce10a4e14c82930195276e311865f050222024b9c5d521c9173e31385cf0cc117ce4ed8ae715c617cc5598aa10c6a1f1c3af8fbf15922b7c2a28f67157e25cc30992189f7f13cc5689093157d2b7e76587aa93b7276c2c881e515bd3ede0aa84ec95c7138c5718ae69f0b0f248114aa1899e2b224b9c65306560c8c2978973154213ec5648ad10c3211c40aa863121ba13b2571c5f3098614a426f8abf1f6e2aca4a0c11322d917ce5648f850be614d426f84e315a22afc5738ab308e218647e38632911301341da45f389ea25cc5648ad108e213cc55f8f850226122444487630eba1d9c3b287950ed21c143e782bd0be62acc4a0862f15cd25062798abf074625045648ad108e23e1472084fb21f20104571858d15bd3e1656484c30a6a13cc7e58abe92833efc5648f8515ce220427184fb0a6a2b4432984f309ea11c455f8973022625042448fcb898e2aca4a0c75d0ece437c38284ed22da0af40a9894115413e165648fcb0a6a14cc27984f509f62b4455f8f8512e611c47e6875f0eea092c24484ed09d605c47bcc40f1ef1) (ReplayFast.packedGroup 6 0x18446208c2b18ca1b6406a90af0d0e01942c985df0b0232441f48c8c827f0a6c30780f505fa0afc0a682430232184c392813f02921d140b7817f0576315c6208c9318ca07b428d85df19210aee0a6860f053603d412182fd0e4a04fc0a4861302321d140bf82bf045e073415d8c69187a1a5c62942bb829a183c14d80f504860bf4392813f0292184c08c874502fe05bc15f82bb188e316c65a81ed0a36177c65942bb839a0534307829b01ea052430981190e8a05fc17e82bf045e0aec6278c610d2f1a5c80742bb839a05340a4861302321d140bf822f0fe630ec10f86ef0eb60aea3f9c19d029a183c14d80f50292184c08c874502fe05bc17e82bf0c9620843f986cd228604cc2ef8c18904306740e6829b0c1e03d417e82bf045e144c28d918102661ab489f821f0bbe317a09fc2bf027e0b746138c2b185e30a406a826510a11c9614d860f01ea0bf415f814d0486192c086814914fa016416e81370e4a47fc90685348e4b31cc6498c8501aa098c42846d580e246e234bc6ad227e087a0add191199d03d663380d5029a090c64581cd00a203d41088c790bbe175c02d8ca7195a10bc0ad868121fe0a641f488971939056e1338071045e45943c68221032e067c2cc81371956111c65240f598ce03540a682431916073401d829d050608bc03186810d0645948fc86d503d620840b78a21021a05fc62c821f03321a5c1b287250dfa45b415e80f502b528865f3860f0c26054426191dd193a15541d588311431225e4348ca090433b440498c9d003e177c653840b081e32923b7c5df18e1053601d829b112e053422980d900ca1a04355876f1836183c17e8821057e303c5108143182a1b646094a219042303c3258c231442306629a91809043183c17e82bf0c96051409f8c23182614d46128c148edf053420e841310420a6c44b822f0ede05bc0a680d90076019420e86810d56114c08c864b0c1e184c17e82bf183230740928145027e013429a8c6b19823124612d181033604ca60ec14d082610746188397186930660bb8c6f072e31aa410cc9d072e32920a6c8970232184c1178c19183a049400f804d1042177c205814c984310ec3c64c1d82de1dbc4104c199832177c61b4c19912e08bc2ef8c210ede05dc63848978c22183c30985df0bae164c2af8c191842335444b8c830b0233141f291e4912f033c44b4c198c1e18442c985d701b20fa460c83e907de18443098413076632ec85f8cb89833157c6128c1d0b02306444bc2112352447c9464865889210320a6c14d197920862ef8c208eaf10b428a8d848e8b012409241fd8096184430981fc86fb013409241fd87120eea0a6c417199904de326829d0b6e453c8e9807504a90466308861310ca1d5c14d860f029a0bf415f8137023203ec07c801b053a1d141be81fd18ba312480790af0d0e177c8bd90fe8e8b03540678093182907f614d860f029a0bf415f8137028a03ec07c875703fa0df215dc2830bae310c628842f05e107f615d81fc86fb0a6c307814d05fa0afc09b814501f603e43ab8c612422313c88990fe8577192c1f885df0a6a079444b41fd807607f42ef864b0c2614d48bd8e7513fe134c50241fd98c2445c627414d8eae053406a8c66829b04dc07c87570c2205340108027229e109c017801b0c1e184c0a78821194e0ee464e81fd07de1d120a6c13701f2311407d8c590eae00b414a814d036e32ac63380d506fa32740fe82bb0d02072c3558c79201e0afc373437d8c22184c43242bb8eae04dc07c80fb18b2319c06a8c4500de00ec02880e903fa1a04355866905860df465090bf194907f614c85df194d053662285f90bfe0bb464d820518f208440e582ba826f177c0fe85ff0bfa04dc085860f036205343258c4d8c2630b629884e483fb05348fe87570c2200b43078613052a07f409c8143020208146338e6318b22f9c6168c7902e208444ac895312aa25744a684690c423ddc2a8894283fb17fc2fe810b053603a43088757029a0a540108027229e2084907802f003600b43098c4d077207f23a2c68b0eb646b427241fd884e184430782830bae164c66981fd0d0243fc8d4829907d231f42c08cb883fb183c30885930abe109c355874503fa32dc74b84450b0232042078c7c9d2f157c2fd85f91d2e0afc09780a70b8539d6308860f19972df40f28a0c996f157c6618c891cea160466541fda2621aac1088dfb03fa4a3433c82bf196e48e464a4cd38abe31446249189053216043408c3f226208449464c4d8eae05340108027229e2084907802f003631349098681084e0144308860f0c260ee465e85d70b2633542af8e75198a11142258581199a334c64181a904d6499a909c757005e006c308860f0c2643fc8d48c830772164c2c08cbd07ca3312907c0d901aa31c2410c60f0c261184272414da3fa1d5c074829b0076208415f8139029a313c907812f215e1a1c908806501b2177c66752118eae00bc00d86110c260ee42ef8cc107de333a907c2bf014e02740d38851196a0b5c64248218c1e20828fec4c30042009c14e829523fa4834065813702914836307861308c221ba8fec4c30c9614d48fe4d8581b236128ffd181144147f68fe91818c22183c8ff918109922f640f28a32a3ff18443078613098a13346d551fd8c22288461b8c2723f7146c35847578eae)) (q (ReplayFast.packedGroup 6 0x346dd83d50abe49ea627ccd71b820d8c12f80d521d208bc11890051b75313683280711b75312e2ec8dbc97ab0afc1024227967e1e3400282268b0f16046e2412983a236ec0388db30b0e09f425b8dcd036e07242af8c0f188e373c21c8c4b17aa371c0948dc901ca36dc6de82150fc12f5605b81d31ac22f52625cdb3096e37340e480290046032c22084471b92371c66b812986fe015c01d91bd0cea1ccc094866c988f15ec01892851b8a12dc622c65d1b99161e0e88dbb006200a401182671b9e308c8508dcd096e37142c392849847099c6e7825b1b7a15ec6114c43836604f25f5cbeb1b75310612f826d1b7a373c0728443239d30fe8328dba987b07b46db4c3b84e230041054c3984ba30de2eb8dbc8403157c13b8dbb04e236f413f8dcf00a609648e19270801f069c02982c5186a454c8ae9163001e080261ac00900164afa618c27d10d236e2617c25904e209cc6dc8dc1039e0b14615c201224a4662614c24d046208544de428d84b608c41464c258a26071a611c0e51b9230a40668cd701ca37246db8c251b7202d46118dc51856081a611cdb719ae066c038805101ca372406683e9000612dc87f8dcd0d02457c3c6826504ce308c6e04c2b806202dc1ef4c29885210ac613cdc7244e3712612c0710336098c10887e125da10b42178dc11b9a308e32e8dce97eb12dc5fa4c1d833e36da60dc42d2131221e18a88869833177c6de4c1585fe05bc0b24c0d833a097c3c6426580e209948a9413b981a04ea609cdc71b9e15e49134c0d828636fa4f9c42905c31eb46e2413b884e303c0a882e105aa0b646e0813b1b9210ac2178dc51b9e15e4657413b9b6e372c09d80e51b7a335c0a8836305ba0bd417c8db9042627f44f984cf13dd04ee09d8059057e372c6078cd702a20b7417082d51b7230346e28c8f0d7d303604f80ab084e0fac21884391b8e373c03d80cb04f609d46dd8dbd039e084c605c1f9223e01a2600c2111b7e0b746dc4bfb8bae373a5fccdbd042a037c130927b051a08c46dd437986f2117a5fac13d1b652fce06c806697e3037c22f4505846246321bdc2dd1b7d0de61f484390f6246f41e9837b1b8e14141bc8dcc97df166491e86ef0e42476a5f6c2671e3d14f63018d61088e14f25f5d06517d30b5c6df482780e2209a5f3cdbb176748e46da4adf832e067c6e68a2188820b223f2c1ff0fca44c40008226912f084c66b486999ae208606f826b04261fce1f486a888ef000400584768f5b42fc6e3476fa39a36ca1bcc42b0ede1eb439a837907a11dbe130842b0b851c966da8697833236da1bcc37921450dee1bf8dc706f6370c006826101be10ac02b869f0eb61a5c8288dcc8dab49ec6dd46978faa36da346cdbf0c9b050c66b83eb1b9515de6db8199247636d22b8c56506f610e41ea43bba3623f1a177c5770ae10aee195808d032908860658fa923da14f2101c2031b220fa4827420387c20f946d4413f8c7e04fa0eac0d5038504fe3208643160d04de2078dc6823300c40ea8e9f077503d607a8bf101ea0a6c08c82bf23e5046607a829b045e04fc02d85df040647cc6028bed01ba066c08c814717d60b5c34680eb0db22fec5f486ad048644fc5fa81cd0daa087c213842d17de04dc0d88c0a82330a6c07a820317da177c60291f3044204fc02d81190bf217fc326829d052a16dc0a282ed057616048f5820705de00c421383de857717e42ff8203053603d48f98221028a0bb45f685df180a04fc02d8119053a2ffc21582ef027e03d45f485df180a088402d82bb036e04dc223841318010bbe0cd80dd0c2601d4121874502fe2fd40b78bef00e203cc80786732286099c3668c0d038a428428c8c0a8577192c3078c4c8407088407a8202844303d43258611180e177c29a8c05230247ea0fec44d15be161c01883de827f03d45f980f5027e07f4101c14317f107f607a860f0c26301c43780590c9614d42978461036a04da0f6c42b0a360f9c22f413f827e03d4325860f0c2608bc0f68bed17d21a345f58145180e177c29a886e827f04fc0f6c0f50bf217fc14d82ef23e504fe09f82430bae080c2ef80f50c962fb45fa8c0503da01c406e842f028a23d460c8c0683db2fb45fa8c0517d6066c03880dd085e05360758672827f175c60680f58232183c14d814d048603d417e82bf027e0b5c16c81ed01aa177c2eb81fd10a2080e131826b192907f606a805118ee30fc0fe8c83191201c40cd90af176507f63098c3f0db2403c6148c5502fe1d120f6c0f50536183c17e813f05ae0afc0a6824318ca318c131885101b21dba09fc0f50c1e0a6c09f814303fa30f40a28c2701d631a40d381ed05fa0afc2ef85d718e2483c63a842f0da907f60f6807101ea04fc0a1814d0076014414180d503fa311c0ce82650bae310c628842f22a6457c032829907d231244348c4a83fb03540f681cd01ea04fc0a2814d045e066c1018c2f04ca01c402885df0bae30dc61c842f232a454c89f915f04420a642cc8c3103fa30d2101c19b01aa07b40e680710bfe17e414d860f01ea0bf409f814305e6016c15f814d00ea00ec02881190c2203ac36c86ad215e19b4343837900ca164c2ef85d704061604019804b057632cc66a8cc508721b5215dc29907d232e20f6c5ff0bf20a6c30780f505fa04fc0a182f3028a0afc0a682430076) (q (ReplayFast.packedGroup 6 0x454c39a80e9005a371c11682ff0fbe37342258dc50aca0dfc34683d082bb03a4016844f089237346e387e10fbd027e0808db5020603a4016832f013e0b8489a8161089e11240ae8dcc82c3027c0828103181e0bbc0b042c788620b062068dc682c300bc3a481610347428c6e34161805e027c3a481bf020236d403780a3034607dc6dc8055020604142c19171232e0b8438e9135065e03a40168c0f185636ec32b81cf06020d0410f860d0e32058416382c10a6e16b42744749820236d4017810305c244d419780e9005a3734206815d9b8e1f7c180815c8b07160c6e684370def4a146e24583a50a371485184311b8d0b8604f81bf020236d40d181f71b72015403781050206028c607869b05c210ac2148dc51b8e160c91342e1805e040c082809f020236d40d1806f014607dc6dc8055037e1a6c013802102660b846e686f71b92479c6db8dbd2406335a170cc0f086e37142c19284837f00840138133019a315c06584431b91027e0808db503460cbc08180e90042009c01681331b9e0b840668c570196372421f8441087a37146e68dc709ce027c3a487cb02bb30ac6dd409f98ae37242208dcd087a371c273809f226a1e040ae8507037e36da170cdcf187607dc6dc802f05c215941ed8dc4984f10e421a8c269877373c2af82e1820236d40d1832f03ee36e402a8103014600b46158dbb039e0c0417082230b32371c66b8c3b0422209a61dc02f084e1032170c06f014644fc1709194985708b4949822883ef0dec0fb47e185fe08b20fbc02d0409028e0518259005a081405181f71b9e09b43f046bb87d2335a0fbc0a304b200b48f040a5a52607dc18f40a384b20084013802d026636e412e82631b7a36ec051914f0451028e6dc82631b760964016822d04d6373c2248dc7089a37141bf844f1b9a098c6dd82691b82029405180e905fe0c546da87df0d76072c337803b19ad1c6e0d5857705b23702018c03107b51b5613584b70aca30aa19fc42f087210d46e48dc51b8e01ec3dd41fd9b6e066c15f80cd015e36f409980e71b7e0b5c6e08c4106c60cfc38d915f21b900260d3915f00a6315c1328dbb0d0200243c682691b7215ec93d4011834e014c62b803b05321a048af87310d5604bc00480111872373c0fe8dc508561ec4132855f0da90a6662b8c0f0532370c899806507d237142c083da987310bc1369152986f37040ce8db6982703540324007983a0fa462b843900ae099c038869b0f1a1a7c85786810e76304c00385651b7212e415f803b00ce30ec6d984b723a23fc2003c07104ce10e402b8c570d3e1cec3c6868107d2001a609c05718ae1a7c39d878d0d020fa42af8007800e1ec24f9d27b040e36ec0e488f584ce39ca1fbc071046244420cbd119078104ce66b81331826372447a8dc5018e0fbc62941339826372409988f513e504ce66b8c131b92315c0998db9032e01bc00080091b6a06b40d78db31b820fdc6fd46958d161d6c3ea4197826636e462c8dcf187231646e78c131b92315c62a81331b72065c34a8213186d31666098dc918ae23d46e281331b7201540cb80c704d6454c8af829918a52fee5fd8dbc98af03746db4c558abe23d46e280c707b9306e92b8dc691eb304c6e481331b7201540cb88f51b6606cc0d681b51b8236d46e68db704d201bc06e8cd707d2306a47acc131b9210ac0998db9032e36dc06e8c55096e37340db81b11b8236d49258269058a23d262acc131b9236dc21580dd1843000c66b4c1399ae04cc6dc8055032e30846e081af036e36dc6da8dcd01aa01bc62a8dc51826177c1eb8dbd1b860974109803d221d304e21d8433182531566108dc1035e36d403781b71b9a06cc6d981331b72065c21b84b715aa3062610cc1918aa36cc6db80d5035a36d403781b51b9a04cc6dc8213026636e41348055032e17543e98dcf18421bc262ac1331b7231541098c1898ab04cc6dc819725da035c60c4c53a42a370a623c1d904592fae34080688967036c6db43c581ae4372099ccd7007612cc6db80d500a206d46e681b31b8204cc0cb80630d12457c37c8beb20ca36ec1e282651b7a10ec2168dcf0bb237225f5c37b09651f865f48dc08b0f160410344b39b6e36cc66b813301aa12cc6e787e103a236ec01d80630d021a2435586f90b0e37041e28c368b0f065c0d78c47249604c2259ccd705c200ec099858701aa065c2598063001249e2259c0510266065c06a8587222e443c6da826d035e37021e9c0db183104ce0628cd70266082c6008db31b7e0b5c1e9413399ae01440cb855f0af616046e78dc5087204cc6d981b3035a37046da8db704da01bc06a869c826715ec6e785811b8a10e466b84b3026637340db83d2896736fc259858f05f912ce66b8dbf042a36f41b683d3896636da099cdc5096e373c2af8197057e04cc35a873b07a60f54030800d002219cc136826717d637023f0c0c523c1142625590030a121e0439b42e1887210d417043d3896e0f4a2c3c2bf20ca36ec1338071018a082c66b87e10872161a259ccd701aa37040cb80c500a212cc15f9065041636ec2c0857b042a37146e78dbd087209948af90ff07d21ed62ef8dc88967335c06a8dc1018e303c10a8dbd1b7e175c6e787b51b8a160425947b5832e09b421c87b5096e37340d88db5249623d603786728f6b1ed447a807118a3) (ReplayFast.packedGroup 6 0x6a425b80951b6a028c09981fd00e2026c61a8dbb001e0afc6e08dbf06da0c541af415d801637140128db301d209bc1398dbb1b820b140ae8ff083fb0a446de82c103f906fe1488dbd004a36cc0d4800b1b8a12dc05180e904ea06fc8a0830b805e01cc4328dc6852300946d981a90016371425b80a301d212cc6db830b1b9e450401680711b760a44730430b896600946d981a90016371425b80a305df159444b8012852302546da800b1b8a00946d980e905fe0c546e082c51fe2480419d41fd804a36cc05181a90016371425b80e92281004e7a2801307a902560058dc5004a36cc051806f012a36f425981fd1b9a10dc66e42238baa37220fec1fd1b9e0b8404a82231b7902560fe8dcf012a36e40128db3034201bc0058dc5014603a40108027026609d40df8291019603946e4842b19ba19cc6e682c505c319746e0429183fa373c0128db3034201bc0058dc500a6028c2138449089e110c34f8dc71b9a372439d837f096e1aec1e74223812a36e40128db319ae341c6db41fd812a36e40128db30342002c6e280a30aca10e40fe82911b7a12cc1118cd7058a12c46e0429183fa03240058dc5012a36e42b280251b6604cc13782731b7637040e78c2f058a1b5425782231b9a372c62b82c91b9107f60058dc5012a36e42b280251b6603a40108027026607f414880cd18ae12cc04f80cb1b9236f41628441087a37046df8dcd1b8e0db48ea87c0852300946d980951b72002c6e284390342028c037805322e21e0c8e2422380160bbc6e241fd8016371421c80951b7215940128db3034201bc05180e9057e19cc04fc00b1b8a00946d980e90042009c09980cd18ae032c6e48441087a37343f78dc6812b00b4111809f096602546de409f844607f4016809f052107f60058dc5004a36cc0108027005a04cc2138439086e10ac6e78dcd1b9209fc8f3820d019607f466b422385c2157c2bd8223001637146e782ef88720a460128db300de068407480a30ce5088e0058dc51b9e10e40128db3034201bc02980a3005e00b415f81051b7a12cc102906522e203246dd8783081a371c2cc85c4801700946d981f7004a36cc11183d91b7236fc1628dc119ae0c2c177855f057e014c051802f003600840138133181e12c40058dbd0f760db46e4835f18ae189c15a85730af218346e781091b6a01bc34e400b814612cc18582ef0abe335c10988271b7600946d98223058a370415f81f1001601bc1b08bb2801712cc0f8829100164be437a44b184e609e46de8dbb0966084c41343d98b020bba185c02f084e42ca180c0251b660084013813322c203946e091cf058a36e2177c02f07b5088e111844b1b9a00946d98427035210fc6e48c5701d2028c2228dc700e619ca111c02f216507e6033800503f107de0cd8db682bb44941e0410584e200b45ea409f857e0822012c02f004a373c08286f7013e00946e782751b7a09fc6dc88970502370425980a31b7e335c326806907b236da082c0251b9e04140818c0f05dd00960fb809f020236d403781050206028c60780251b7a09c40ae8223060242ac6e243019b72015421c91950583315c3da422382ba027c0128dbd04e236e402a81011b6a07dc03780a3184e0b848ca415d820236d404f80251b7a09cc6e0826f1b760c041388db9039e0324051802f227e088c2cc82c0804b00946dc802d020604146078dbf05ba08242bf90e2804b225c0178025085e10e46e486bf1b89009602a84b303ee027c0808db500de041408180a3005e45c437c9119004a37043e98db6804b032413c8dbb039e00940ae8dc483ef0404392415d981e1f8a04fc105020600bc607815d013e0c2a0b0cdc70abe489a04fc09f1b9e058401380210266057406580cd03ee36e40808db50146159421c86970d1a415204fc161004e0084099815d0196033404f8dc103ee36e402a81011b6a01bc05180e9005e00b432e8dcd034a10346e3843324ce1a6c8b886f1226a44643ef82ff045a36ec83b82bf06be0d8486882911b7905860ae8105020600bc607816106171f8c6e24161804e0084099815d019607dc6dc81011b6a028c01781611b9e159444b8dbd01ca335c6db8dc9033219d41604161804e057401081330196027c6e081611b7600b4116822906160a742db825682c300bc0808103020a057401380210266032c60781f71b720bbc2c180cd013e370402a8db500de028c074865d1b9a069434d869f226a1e043a5816105810d0616c8dbe82c30694608837f09ce1f7c20283030b36165425a850a82bb027c6e081f71b72040408180b705c205740b088971b7a36fc349836d21760a820b0c2e102ba36ec0808db502c237142258445089a37346e38dcf09ce16645154161868237240fb8db905c205746dd81cf084e01540808db500de028c0748c1102c2373c22784491b9a371c0d284e70d760dfc34d91530d3e2cfc89a87350e96158c2b387df1ff6101418184b10b2a42220b0c1cf084e04046da80a3004a159437188270e7606940b08dcd06fe0f4e2238dc686830b840ae8dbb084e02dc04f8dc103ee36e40808db50146009c21f833d088237146e78dcd0aca069441342e198ae37241e98db682bb027c6e0815d1b7e0b642bb415d82ba111c0168239045905863d88cd682bb04046da806f0146109c0fb8db900aa1a6c89a815d1b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc003401399ae370c1f2801104ee36ec00382831851004602d800719ae04cc0098dc9228e371c10a80131b92016c09980311b9a11047fe80cb1b76175400840318026372400385d51b9e307413084b319ae0144799868121b9004e0038cd700623714009855f0af6373c027821519ae014e01d81a2809f10ac66b83e909661a0434587310eb60de2009c0311b8a001c1418cd7026600ec10a81a30d121be45fc8207021223fa003cdbd000e004c6dc827100631604018401399ae084460c8dc918ae36f4003805d009e04cc6df801323a6109c2258445089a37346e38dcf039601cc946826b223202c459f40139b7e30646e48c571b7a001c02e804f19ae01440998dbb00e2098c33c91632232014c00980cb084e112c8b88dcd01631c6c86d8db2802736ec03d884f0026371a029cdbb00e2315c66b805104ea09cc6e78dc1186e30e2009c5790023373c2cc8852800f177c0038dc519ae04cc6e480131b7601e48e780111b71004e6e2804f19ae37240098dc7237a1ce488c81bf00a636e413183c1016219d40acc2bf0aee36ca029c1bf042e37140278cd71b92004c6e391bd0e661d1c003813300b609c43fe8053239e39346e7807704ce16643e58db50cea056445641bf8026371c6e28cd71b920fa40038133037e36e402991cf2206373a0dfc04f19ae46f4399913f039e098c33a85d71b9e30dc47a8273233902c62158cd718ae01446df836d1b8230dc162826522c60f02009c007026601ec8e78db91b92371466b80118bae07346e740079b8a013c60780070c9e194c00885d70bbe373c6e481d11b7202c48f581bf0afe162c0fc8dc70a7a004c30641f999ae315c8de87350eaa103c6e183b3092e30f46e541d199ae0736135821119ae315c3f941bfa0ca0952008c04f0bae373c66b85df1b920fa462b8ec5084e01440df8db91b7e0db46db8dc1002206748328dbb21fe457c13241bf99ae0fa4213826b1b7e0db46db8dc1033a19d46e384471b9a1f548e18758800f371460780071d8a17740df40078bba08bc027842719ae303c2eb85df1b9e372432a82411b7607340038bed1b9a16641e941bf8d7236fa0d1c3e917e5013e3da85d71b9e013c6dc85651b8a157c9138dc7081e44346e141578422072c01d8bf303d61b5c344404f8f6a157c93d8dbb0266175c6e7826700e209c447f81a31b8a335c01d82070392109c028800b18ae0fa40038dcd088e17746e3837f0b32013c762822f23d627cc191832b0dd21bbc89f81650cde1d2c8ca8db502ae1f2a027ccd7007609c410381c9097249ec0288c0f1c9a282c6008db31b7e013c87e830d1b69068e1388030832f4424103415d84c2454a09acdc51b72097402b8c57084e002c09988691b9e11242278dc71b9a01cc1bf86bb183a45c43c6915322321a0439a83cf17ea0afc0fc8cd68213373c2278dcd00ae315c21381d11b76096c60e83f6806300c42c3410587be0e1c1c78c1a814712e40728dc9013f36fc008c2bf05ba0b5c16f82d31b6600446e040959b66069c3b7405384fe15ec47f4025870e0922007c19f24cd00366db8cd7001a003c625400d804204cc006827523cd00860058029003200ac03d8dc7086237142bc90a8801f016c0078db8801b36dc66b8dbd001e36e432e800c80270b4c6df400d99ae0034627400f9a0e0b82006c27f050236e46838dc0801700bc0058dc5001a109c163400d9b6e003c0098dcf061600346e6809f00a600946d980a301d2066c8a04013801a3734007809f00a602546da800b1b8a00946d98021002636f48f88dc9184236da009c00b1b8a04246dc8565001a3734007809f00a600946d980a3112e07dc009400f80a604246dc800b1b8a00946d980a3026a04146e78565001e370413982791b7a36ec44b8c310cf23724371873b24d615c46e384071b8504d60648053021236e40068dcd001637140128db301d2027462b84b31b9236f4180827504de04d46e78dbb0d6615940cb410580a604246dc80251b66028c074828104f637046dd81a7058a477a029c00d1b9a002c6e280251b6604cc2578dcb00a6315c04f8dc901920b22029c0251b6607dc08280251b6604246dc815d034637040058dc5001a373402980a322a61a7c8af8721037e19742e18dce837f07cc1e4806919ad068e0128db3021236e4162815d804a36cc05180e9020a19ca084c00d1b9a042413b8dbb00e2028c1388dbd096600946d9805304fa37040d3878d0d9203240998db706c6069c6128510821302546da8109005e006c0108027005a303c10282070aea3492082c00d1b9a00bc03981a2813f00840138133019a315c06584411b910036016815d1b72003413e8bd502ba36e4006827d004a36cc0d4800b1b8a12dc04a8db5014603a404f915d00e2221c6dd409f805a027a006c15d1b7200b4082800d096636f4138809f813e157c103400d9b8206fc0058dc501d200946d981051fe21ad439d914302ba36e40d484b7012a36d40838053014600b48ae8265001a36ec1ea82770abe083431482ec837f002c6e280e9004a36cc0828ff10d6a1cec8a1815d1b7206a425b8053014606fc8ae826518a106fe04a8db50212303c2598dbd04e243f42af809e820b05746dc81051b7a12cc15f80251b6606a40168209040208120aec2911b7a002c6e281bf1b9e15940ae80251b66) (ReplayFast.packedGroup 6 0x27820fdd0d1001107e62348619233507de0cd81c483ab16a437f41d38af641020e8c6270a1a173432f41cd8c3a49d42b641bf991e42ca0d3c27d2451068e93b81a30746281a0d1c3ab24ed06468d9866282c306cc13e835e82bf0644024818e82bb073c357821e82b31ef42f58556827703ec0b341378092463a09acc8f07b504ce2d985af151104a62db815e821306dc04141058c32185c5d681050b162eaa082c1e50c32286a058c32106e102ae0d8846c8153080c1f78d9a814f16ac1ff8e0b1cd1028e7d08cf50195027e08992b5091d019e2dc855c809f13246b840218c823d0a008c6090c020baa006cd2b04223c22005c0db02b900261948372800f037436f400580963a8a001c003057e00346dc80111b6600140038c23187d000e0028007000636f407382610161000e0068db9000a00446d980070006308c6dd40038012370400180111b66335c00380cd001604cc0108db50076445a004c00701ca372400180111b66335c00280ab014e0334136803b1b9e018c34080092599008618a910a80270bf431d8148801b00340024003800a000c6dc800d84ba09ac5fd4003800a02ac00380af19ae04cc0018dc104be31046de8dc9013e013a001c0050156000a002c0050042001c073800d1b8e004c033400d802236cc21a84330019008600280131b8a001c05b80b50266039419f8dc90852373c6e3838f2409004e0088db3085610e421b8dc9001b373c0068dcc800b004c0028db90042000e5f480111b66001c06680b519ae081410582151b7a03942c08dc91b6e37140948002804300446d981f7002600146dc8021000e033466b809580a200ec887402180e201bc6dd88871b69001604a8007019a00846de80a306c2461c04a8007019a335c03180a900020012051c095002600446d980a303ee0012054c01103ee36ca002c0211b7a02540088db3000e033405b8cd700a21e348a9910f15aa1a048b1800500d207ec1e4855f07ba3712051c0111b66001c0668cd700e201bc0508dbb1b6a11543704021812a004c0088db3000e033466b8db703361b846df82bf06da0084038806f17cd00860088db3000e36dc0cd80e51b92033405b8cd700a21e348878681007a008403440958422335a010cdc307d248546e24013802236cc00380cd19ae37040098db9058a2142009c0211b7a004c6e0804f99ae00ec00380a3002236cc0728dc9034e033402886e720ca074c6dd857f04ca457c14c402199ae085466b803b002236cc6e081a719ae014400380cd221e004c0088db31b82335c10a80211b720b144174021989a004e6e080131b7200840398dc700e236ec00380b7181e49ec6df85750c560b4c6b0860c80430afc0088db3034e001c0668cd700a21e348a986c9228600840088db3034e001c0668cd700a2002c0998dc901ca36dc6de900f06c61c7c6da8c1503a9008604f8cd680270afc00380cd10a2335a008c00b026604f400883411b8100460058133027a0afc0088db9000e033466b826910a10046005813306f604f2003c0131b8a0084003844b183a3732003c0131b8a001c0088db90042013c6d981a71b8204cc02e924d1b76097425980950d121be4282404f809e37240098dc5000e00446dc825d19ae084c0058133027a0afc04a8681226207fc2af8104812b013c6e480131b8a335c00380111b72084c0548c528043013c6e480210026371400380111b72097466b8213096602546e1803d07de1a6423b807302c102560098dc5070e004c6e290b3002637142228dc700e60f6c2af8094815300f41f78bf2809f17540098dc50152013c6e38dcf0026371421f813300ba042461b924d1b7616640088db90042001c12e8cd7042616fc33c4109809e371c039809500263714054c55f1cb502560108007002236e412e8cd7042612cc0288226809f004c0334021802637140108dcf086a1eb2010c0a91b9a001c0088db904ba12cc66b8213009e02546e080131b8a017401090a08153001c0088db904ba12cc66b8213009e02546e080131b8a0174099842d087610cc6e48dcf1b8e0a048a3404f801604cc0844013801604cc00980a9009e042609d813c802700446dc80131b92042466b80070426097409a84b307860fac6e58adf1b6d04d60088db900263724084800704ba335c10984b3001604cc027813d057e1f92084c5650161013e0098dc9009e02c62ea8dce809f013c2af8cd7000e00446dc8db30026372412e8213096604cc354843905de005c41384b71b763734220924d0105013e00380111b72097466b8213096601440278dcf0aca10e448c8226809f088c009c3bf000e00446dc825d19ae084c2598133104204d41f4842b1b9e004c6dd807904f6032c02c8db303ee1fa40274013802236e466b8007042620846e783bf026a004c6e08281016207dc6d98da500ee36d40d28c44816300446dc80710856335c1f4800704ba084c259804f80a2013a009c0111b72073c038842b19ae0fa4003825d042612cc0288013009f1e345f5401399ae0fa400380111b72097410984b31816069c0ac4011800e12cc66b801104ee36ec0098dc9016237141f4804e8163004c6e48011019240242c08dc3244e04da033d0bf1b89013e01d821500ce00c634486f90519004e00986ed1b89004e0098031080e371a018c01104ee36ec13f8dcf0872)) (q (ReplayFast.packedGroup 6 0x23b448f8f308cdf2dcc558866f131515de155861f236e15da2d8c4e30a690b7e1a682de86f71f5c8ad81551196020c27d832f06f6236a275c22d1cc209e433043fd8c322d7a160c4fb05810c3e00b8fa11ee233f2181c30309d62d3c5a98b57061e16c41ff83fd1c8113ae18184eb0e16383c5b6470b875616bc39c87330b1e2dfa275cb6908d613ac46584fb211e2dea275cb6908d62de45bd853f09d616c472044eb87fe16ac3868e1a861f11c45a643038e1a0c0c5b48b4f16de16bc3de8761009e2d6a181c70b0e1a1cec2d7830316ae2d641ff87d90ef61cf45aa88cb09f613ac2f3917886070c0c46584fb075616bc1878b83124a252a1fec5bb1a7d0c0e23583ab0b5e1c343a383ff0a760c3c44883fd09f61e3c3ca85bb0cbe437c3cf86151e76168c181872e8e8f1c348aa8b7e87fb0ffc1fe473d8e1a1c9a39dc70b0e1a2d4c5be846b16f616ac1ff8aa7211e13ec4658b790c2e14fc8df8cb08e172bc457b8aed15d20eac2d7870b12951ce61d583ff061e247c1fe4735865e0c1a399c70d22a91c96089869f00051c865ac83ab16f91c7e0f489888e3b45145ac471b9bba33dc6b8471985f63b62386c63f0f091c2e57584c915d11bfe271852e8def0c540b446f587ca3e92378c5e30bda466a377c1531fb9005e00b8b8480470c9c13d4017802e078401188608d5f16ac94e459b899a43222b5c1131219117622e912a85130f947b64043817e455a011c043004605760c69081203903062dc8d5e80bb0cc4772907880b7063c36e818a80b30cac1274043802e20e40f288cf0b16166c02e82f91a3e005c41c88b300b6235430b828905a2010c6ff8215041e3522021c05d002e166c14482af05a20be468f883911aa38cc3e6879b0c2e079446781e110c216e40608059004648dc2dd85d704463474116853f049e15ac021820f04224a8c694815d1a250a262cd805b00b20a24197862905e50a2602e859b05f2347c00b88391166235471987d10e561f343cd87c70e1e185c0f288cf0c22016c02c8dff06ce0a24142821515c6083c6888d4903360b6c357860d08ce005c80d889b054e33ec46b46af857e005c29b856b08721abc80d8fc71135166e00b859b11ba005c44788388dd319043de42ef899a0bba1e0c5af0781166e2cd805c891f067c0e2405da59604342478d1f00b2017444a814f0986211202ec8b3091e347c37488c72596005c02e8059029e047c2618805118207041778eb3096e3d52374c05909be053a373c4df245d123e84d84c300b216442708147021a1b9c24788948dcf496447888be891f123c3b18795002e347444888ce8dc7359c9328d6e8dc318fc6e946df842a354a36bc6170c362762182cb7b060a29a236ac2790add1aee27b84a487fb224491083fc82eb1aec0ba81731ccd1aee00181711bf91ad62cc8fe28d6701b40398dec8d5f01bc75a45f1875617c2354c53d09411a8626484d3143910be217845e8d3f0df42ae462585f21894385469d8ca2169c1aa8c6d14ea198234cc4630bc104ae0958664861316bc184468d89d23dd4346469780f21a82349c349062f0c8418b468d80720354031425b80e2096c8a94679869200222a9c553153216b45f146759cca35ba1fac4c7218a1cf41fa467386560c8c4bc82a70c8626944cd89b50b561f5c23890df1cd213ec465892d136516260df8588840308041b34671a5164a5a337c1c102aa17ea326c5771df22b9a18dc31b220118ae45390a50aed17ee198870d0aed17d6331878b09f63e1a2eec5011e39176629f88828b9b01d412645c5805e007c09245c382aa38e48b645958b2a1b322dfd0192119166e31682fc8b2b450c0d04587a1820df22c1d2b5252d05e60898df902f115fe3218331227115ee32188308aef0cc484645759e1e3bdc7828ea10f66349a2b9c3a9013d15c64bb811315f115be30285ff0c16311a2b3c1031885158e5e681e51459152e27e839588e20e54734453d8236048401940d183320342285c5af1cf507b606e81ec87bf0ca449b41e78a9e079a1e9c0c507bd0b962fd83d282c30b940b04505819e43320c6c29b031913b6255900289d305c47fc434b85ea0d2a1ecc5b707b112d6036908a82db06b40b644b381c63b4208ac357022912c62db8e8e88ef13d489d445585663422226c5b71ea111262da8df087ef13d479a43df869e23e21ecc3271d3908ce190867081a303448d341a1834243e2043c233010d0f560258389076d080e0d7924c815302a410183eb07ce0f8c6c740a981520f541f883ed1b310f5682283f31b1502a60549046855b0ab481043d38c02182409a43cf84fa082a1e1c387076d0f061d584d322410dee2fa830686f30e6c598434194b22cc219fc5b71abd0cee30f8fbe8617171c25d4301865e4072177d17310990bb617d92ce85c314e443842df865245ba16ec621079215ba169c7fb02790b263c885370aad0b1e27984dd0ff63f448a4849e858b137c7eb42c182aa236a14cc4f50a690a46235929709da0a360868a5a84ff1354849427b8c2220ca13bc6650bb20dca13ac5a71dcd09be29c85af04d3429c438426589e63bc2131c6132461090629c8568815302a48304179822605e2113c54b0459088e12b824d0646398210fc5b30f5508362388411083613ac87090c2840343c416541ff8c860aac3dc41fd83ca) (q (ReplayFast.packedGroup 6 0x2bc45348a070e7a0a1c33f821d16f507f60f3821b057618943d6833f0b1e07f42f8830510a20554337864d0aed064628881908cdf19bc58f464d82aa1c34326870b08e22c622bbc70d13de273c5008a0908e215da3d6c33f09e6137431287e284771c3429c81e51402187423887ad04751f8e2c786230e3e064427d83050be207f43f1885183ca280a3f1c7e303ca28223f1c5390c3e23b40f2847114010c160f289ce8577079c19f821b163a2bc44c4858f16f20aec5b881c116be0c1439ec625155d0c1630e82a7066208040f98a068577079c19f89890436137431288508437332c10c821b06920c1404183030e1a3da438687271561086e15d85af04320c1410d870d1ed22aaa10dc21b060a086210dc7e305761c3439e821b02aa21a43eb915b211a0cbc04189ab110521a60f48a3e84371cf415d821b03d2258210dc1e704320ca415d87e30e7a086c30d870d023e391c3f9421b8e1a28fc3eb8ab30f3e086a39ec2190fc6079c19f886902aa0a6c193870d0fae456c39e8fc690d31c347b4896c8fc707f415d4305869a0c7215dc2bb06090c1e3098e9a860b2bc410c830714d20a9c5bd821d060a0cbc0418b7919620ffc5b44307854e079c386832705360cfc5b4898902aa1f5c8ad83070e7b0cbc1b9437b89e6137c1c2860307f90866665821906f51cee19f801487fb1c7c3f142198606086218ec0830b250c0e2d782ba843308641fe873b03ce0c0c18e873d03ca1c344348de3065e020c504486983d2299a18ec1e7060600542f843038e1a0cfc32387ab0e561f1c71985f10606346c43f90ea86070c74181473b87fa1c3439d43fd8432079c1fe873d110e020c1aa8868910f13cc3098e49110707a453547e38f0e028a38fc50f0a5d167e19287e2843308641bdcb1d058307944f742198b3e16bc2cf821905821c340f48a671a36298a160c2190b3e079c386805b05821eac3e38e3303fa07a4532837b14d50b0638f89608433167c0f382c111061c343d587c71c6608640f28a090e1a0dec50142198e1a2bbc57982191bc5220e19f85f08583167c38687ab0f8e191c38281e7067e38cc2f881fd058204348b642c183ce137c279833f0e1a0e1425284670c063e84160832f21220a0c29785350a1e118c25987950499167e15d88cd03ce0cfc2cf89888e771cec5b8459f95e20a9c3868b5f0c322da41bd847116f2167c844487f84322d82160c70d0106198c57982c116d521a638690b122f10ff638683fd22f121862388fb690a3079c2798af116be2abc5b4852f08e20cc40aa85bf89f616fa427c48d093d21360aa9084907306dc75f835e8d3b18a434e483383d2281a417cf651ef23dca413c0e70f81201e40388219042104c2078e1e9043405420e8e22900f38948148417202d20161a691af0f811ff628786628fe713dc24f84a508f20edc02581948fdf442c87947e9a2d614d23f2c39b0d751f8e08f84f709be065429a8c990d75162675584cd14c50fde8d181be858b181c305858880b713dc1fb82c5023e137c35d85350a5e012c186805a8a43143c1b9829f0cce1eec290438386920e0c75d47398cc21814349472f931e13244c241e783ce2d4c0f289fe8d2f18648bc423f81c2025a0f3c1e7047e1a5c4778b708d2f1cbc26281e5140108fe0f3823f0d2e1c3439c84691ad51a5e5b88b5f08d22dec7678b68802f005c34b46a9802e1aa229ec0170a79080e00b820283f7005c0fd40a3802e028a3f0c017228d001600b80048443005c11047df802e45a23e9c0171bed1f2e00b8b5c8527005c14947c1802e3e223ddc0171f511ed600b897e875b005c1d64481802e12023d9c01718051ec600b880686ef005c1bb42b5802e0ad23cac01724991d9e00b914e88ef005c23b4759802e3dc23a3c01721411c7600b91608ccf005c86840cb802e032a019c0170065123600b907a863b1c347b44303955a0c745b9423f83ce21bc11f830287073c5c330430383ce1d1a15dc5ab16f5079e0f38383057611a42358b5a85770eac089848d0ec61d9c3ca8705121237720f3c38306060aec0f385f183ca25421c1c3030576079c38683830ff6163c5578b5f16f218842348ced0b3f14fc5bd41e78c1e0c9427a85f103ce130c2cf45f1802e13d4311878711a6138c919850f01450aee15d85f10e3a2d94181872108d212343ae876721be1c144538ab51b4e13ec5c18e6916dd17c615d86670e1a16bc3d587bd0f8e434c3b08cd9009e261215dc66706060c9415d8e430be1079e05f81e68be316bc39084f50e1a1ec4727810d09863a1c29a807d08a617c215dc01706060c9493f84f50e1a1ecc2ff85f9102e1e1c7d080a30196130c422810d057616bc3ac47b3864a1c3452080bf0b4e1d6644687588f631c343908cbe8e93369c55a46678e92005c5be88d306061c3419284f516be132430c88451eee213408685a70f8e063c520875f0eea2da40b185f90cce0a423d6d1e314151ce65b1873916b51e160898fde8edf1d94244475983d2298a3a5c3c71682025a11fc3ab0b5e1c343de8e4f0ec2179c7bb823e8e932df45af838312391d1e3868b7d16e22dec2d5873b9a362d7a399c0170c52198c1ae83ac8e5f0eac89e8b748c6721fc727423f96ee28dc5b2404187560f042f285e7047e0102285c50b0c6515de29c85768e1714e4155861f03e6) (ReplayFast.packedGroup 6 0x9fe593804f0c3618c43e4801504fe1f3c3c582dd0b662a444b481c11166135c4c542dd964e013c7b488d103c21904515427f94be16cc3748b3883bf013c593861b0c621f241d381e9151633c437441598c621f1c3e4879102b107360f2895a825b190c7b4404f8c3609fc31887c50e0e1f343cd87c70dfa013c593862d114e04b40e681df0c220c0c7e58f590b160bf450b8209174627640f98ae7065e15c45ab8e49171a249416e8f970b7614943324303964e013c0e6861b0c621f1c3af8991131a15144cc41df8c3618c43e386fd114e1e443e481df1f96277a0efc979135a264424285af02b10736096861b0c621f1c37e88a7021a2802096c12d04fe2c9c027861b0c621f143b487070f9a1e6c31681df06062ed45ba912d0b1628c45ed89d903e60f2416e832f10ee0732181c61b0c621f3c3c581c11baa2ae45b1851f16d9077e30d86310f9e1e2c4cc89a7131a133487384fd134504b6593804f04fe04b430d86310f9e1e2c2d789ad17ae2ee40e084cd0a3e2f2a096c61b0c621f2437489a30c3618c43e386fd021e3da43e486e9114e01143e28707054a41343e8872b0f9e1e2c3c88baf1e5a2f2c48d84cd025a07048758f8702b2077c29183330a060e8422e427f84fe013c59389810c3618b41529175021a044c19a8b2c84ff2c9c30d86310f9e1e2c3e6879b167a09fc59984cd0b162c844fd8b4721ce0b740f984fb0b7636bc319427f964e2d0c2d7861b1d9a45e2027c61b0c621f1c0278b270ebe0cac20d85a7140e16bc2d3826313c20c0c13f8bca8837013c4f983c18c3618c43e38b270ebe1f2449286e907822e4a027c04f146e186c31887c70ebe2c9c20d864509a62ed42a28b7489a716e430d86310f8e1d7c26988c9175e11a44a190c2883728dc593841b176a132479692548837186c31887c70ebe134c1e0d2550bda0e8c386404f8c3618c43e3875f146e2c9c02783c11772134c8618a590836166c4c4404f976a013c5eb4a598c360f045dc88c51a3528de30d86310f8e1dd45938a3701822e645c68eef172641d42cd84111a3528de593833f17322e344f08eef1a3528763e3875f0a8a2c82464c4d308d623244a1ccdf1285284e29b855c941316dc9504a078c222902502c1f31791280e8d58767224e032a245c6530ca2122a500c62d0669226e6bb8d7f0b32356219ac2fd14010c1644d8304825b0cd409682cc9403137c0a849ff8c7e14ec88d46f78c7e1bda4f9c9f3064a016a4fac01b027927ce27a811f09be063c91d814893df186c718497f9aaa1f1a02ec05d13b207844bf405d939601744f549e18b5e2e7a4efcb9f03ca285a4ecc61b1bfe083c7744123897241042f0411d824604743ef49bd8972082c8208a96935713dc90f49098426242214ec5b7016a0a742b7824e93172ae4548497992f226b24c4cbc500822f2a402c5b3074617b237bc5ad0f550d4e2d98a5485770d4c15d442f86922012020c4d30081037e06f842e810f033c04346d5835e1bda2d8c4f50b611ace03786b28acf0c4436a42e385c6159a4c2c63f1fe5260e028910e822b031408a44b1864e12c23e5c0db1819001e0cf80068233007408c4509886e142215bc2b70f9525fe1988a54858b180c16249798a1626424bbc8310de23bba49bc13f10611e4e3069133092a22222abc7bd22f21e4c2f286190c36155c562492d89ea3d7c07d90f281ff193c30680ff210524360a7890d1885247e30d89d0923b1104221865e922b186430d8ac4921b054407c814e8e2f0d8c38b490984ba40ea085c6070c12180408581b3836a06cc33148ff8c36185c56e48f98b562f5a47ace4b1bbe37cc77a48f18c8618fc4f548ef9c2a343a476c50f0cc9148632e852091bb0dc47d0835106ed231e30b88c691b72b5c2698abc91af16ac4ad48d588d62132469cb0f15fe39a458248cf8b6a184486748cd9d4e29dc2d68b9e918f186430d8ac691830a6c33c48bf822639b2459c5b30b5629b2319d2891dd117b631984878bda121a3b7c94102261dbc381489b899e13545c44897955e135455d489586b618a427987fd09be028a447c6430c7e2952446c32b04f50bae31482f505d50a4e149832706e5221e4a789df02aa27d2441c5b30b56297a1adc35b0b9648da43fc4f5219d1cbe05a8ed08d431a84397436b86d61952434cf0309a63d3a428c1c1157120f62a4853c8ffb18a41ae87fc8d7713cc309811f09be016c35d8535064a392464c8194907716ec91b48339f0e140487545f18c8617c23f1cdd516e91eb6309860c8ef3052416c81508e7b0554553472f941e1334509470b84f2089a33fc35b019519be67887aa8c9b06dc065434390fa113c25d40b1868602c22f8c63f161d15de2358e4522d90c163bc8b5284371c347bb41fd8e5e260a0f3c1e70436441c0fe42c186923aec1c181b1203a08ca15dc2af036a06c405282f2847733ac17941fd847607f40f281e9137907f611d81e703fa0aec39d870d163a29a4503898916e22dec14381c10b5a20f215dc21b03ce13840fe862309e60ff446981e5107508ee10d81e703fa16dc19f832304c60c0c15d82c1064616dc2c7870d0be20c146f187bf065e439444087e70b76175c27d8e1d122a0a8c5bf823b16d90c160f28a0485772da45b88b7b1d062d7a0fec1fd0576079441989bc857707f40f3821b163a)))) (q (q (ReplayFast.packedGroup 6 0x1f1438382cd024e12fc0a4405f809e087c0c6810f053616e4193822f024218d43e3899506e6017c0dd8d55159209d455941bb9aaa2b6202fc32f0c6a1f143838ee90cf618d43e28707065e3ba40f982790b16231c3e3804f06c206ec0ea821b00be0e6c1a486df045907562d58411177a166c5e741bb9aaa226a02fc6350f9e1e2c3e687410f8e1d340ea845b21ce0fe4212819f00be16241b7413188b6166a087c3790b161b5c31887c70262135c08789d308b6166c4e841319aaa282a087c1310b161b5c31887c9021e1ba44ab410f8262162c36b86310f8e013c10f83791aaa043c53f4131809e087c1bc85ab1416235c087c58b0dae18c43e386fd021e229c02282a50f9e1e2c3e28707045e153c22d8ab9037640741978ee91cbe072c0f586d30d5628ac2cd81308b13186c31887cf0f161f1c37e88a714fe05dc55c43798242275430d86310f8e3554518421f843e04841bc858909ae22cc4f14589843e0de40908f0313c50de64e783790c6a1f1c6aa8a4a86f3273c1bc88d11ed10de64e7864506f2048478188b30b1612e430d862f0f8e1bf4453823f08b607542d58a9b12d207cc0bb8588939f0784322c58b0dae18bc3e386451aaa272a322c1210b6619144e745898bbe38221bcc121043e0de42c489e383c2278a2c4c3790b122344418458983c2087a1bcc12106f216cc2c4812109ae3c0a1bcc8b30b6616ac5258635043e1f343a0804f0b6627942d587c50e0e162c30d92e5021a2a6c0f98ee9065e0dcc5418379091527960908f0293c7278c26b870d1ed228fa4f1ca471ed21904543421f8b161b5c10f91790c8b190431f8a2a843f162c36b86310f8e087c2d589ca843f191410f49cf90623da44ea84d7139d0486279804f004604842ef8cf28243162c02785b50c2213cc473807f212a048408d87df11920e6c6798265021a137c1e3845309f6231c4f189e521ea27cc0f08a4e93e7133c57a80a715d9279695489f314aa293c0538a5093c743d44f589e3014e2792548c70d181233241f48cd09517194c12b4a7f8e1a20c253bc1c103a9121e24387aa94eb08f471d4a6d8552488c05a822c847708ec949472f8e5e08b2535c5b31e9e092c2d58a8a94d322cc26a8f4e94cf16bc53343538b560d4a533c5b3138d29961ff91c094c717540544a5f87463bea52dc0750d6a384c415440188023d024b1c5d712c5123630681db091919fe1ae867e854342e428882a1017a088252cc6d1106128de4ae8085139925960f78d4d041e35a24b1c5d501ce1eea4b0c96312ca15144b04a1d979a0ffc5f1465b8b6e196c32e830e942728bc68d8a1e940716dc501486790ce20c248fc5ab2019173e1a785ce90cf219c8bc44a98c32247a167c4a9059d17ee0e085fa94032804565861d15c9280630f8621177d1bc6321863f0de22be24f9c6b520ca384a413c82706e521560f981551e1511766d0885508b927865d89235178d277e5c78ba507922d62390c9790e41087610e8be29073390441c90e4904b252441288b110f6396449140039bd2394400149d9826e14d24c5cd3d0a61262684391150cc1236e0b481af0362198a239d13308e5219e30b861b11b50a26433906f07de0a224c0cb8307fe2dba482c989130224124c4d0371b020fac81c43cd94fe0f324c0c3f107c6360a10ecb11043a2a620c7c18f13020652486cd37121a3d4a4c0d1570166442a19acba7066a2bea154c2a9049d25e61d283a31741250e43d821d116124361f28f54920b36241f2903c91eb19043218b08919316d42ae407b80f601d4403489b97b628c40f98ad890170e8c5cb457d8afa202a2e9c5d30c6d225e1d08a3c8f6b1ed473f4877a58e3a2c1f28e9090ab0fbc1f48fec8f134b0468246df8b6a3a5213bc7c104ed174e10888f487830f0436f43818702351a20dc5d3083630cc68c476989e642d237acd4d07c6352a36fd023120a35ea1c0cf9107d23e5218bcd9307023672114c29706da08a418b46b59f7a1b7c7c54633876602a22f6c34f044115f62be8213113515f67e086b51fcd155e2ab8d5107ce35322abc3eb07e63eb2281c5031aa5148e6a98faf07d23ee2269c92517822e9c2638b82894b12942694371921a0dc228fc57d037d140e7d383e51f5d134e6a88d4b07c23532252c4a507de0fa47d144a58dea3eb222ecd6707c235a220dc3ef07ca3baa199c4c3042a3992156c2ad06664b6c6bc43c1878235e41f38d7487830fac42a43a79f8a497472043a187fe28b219ac21d14f50cce7dd83e11ae50c0e55f8a1703e62e8a14ec3a307e909fe1d183c907e9075626b8ab90f1241fa027c1d5009e17cc0ea804f15922acc56c827588b6166c56841df853a024c22641d583aa18fc2d591790b16231a0eac04f03be16ac31f91791062225c30c90b103aa2ada0efc1df09be16ac279863f19b60434252839b0aad077e02785ab0c7e2b0c418405d94f22a0c2a28a6c809f2c9c02781e10c360a948ba805d03be256c0898a1683bf0a9430d9175021a280413f404f964e0a9430d804f22ea043402e827f0c5a25a4089833514f10176593804f0c360c0c31887c70f8a1f4438787070e5601740ef827f13e6184413a83c0860709fc593861b166627cc59684c9143a18ba16eca1303fd09fe13f8b27009e186c31887c70fa21cac3e287070e1e017452f81e113f5) (ReplayFast.packedGroup 6 0x18b42c94297869208cc95d8297053e1fac2eb86648543190c529422b92b2287c3b78a14843f130c3f241eb85ea02c20ddc327053644ba0b0c11f2129052e28589be82630e9440540ad805a059a02fd1a31c5101762c5805f026202b431685b500ba0cfc4468f590296157430386090a8e46ac1958f19089a023c0c2818923de00ca0a5c33f1eb2223419585b50c52184478c84eb089a093c047818908ae340c2eb82d1246d047685c801680bb16d409880ad002a01744d5813f02961574245811d021a1b4466d414b80ba0ec409880ad002a017c09f835b04560b342da861102c2130c10f8fd70c0e182c0dd814a82c30174056811f075e0ec4098801500be18a409f835b04560b342da86110c6a1f1c38781eb0f66052c30385490fbe3f5c10391ef1c5a054c19788311f8e0d4a0a5c11f06b618a4246860d092229f41508d8702c20b5c0a541eb8da207aa02ec131015a0054316886f0c6a0174316886f0b5624da1b4c59f00b504c609886bb01590c0e27a83ad0eb214d2098c0ad0c2216d4773805f0c521ff409f8f5906b613d444682cd02621574103898b0c120c0c2618a690376028a181c13f0c6a1f1c1818a590c523e841ad87fd0196028c716832f0cba07d414186988607220c3d5405d8f8e1d7c09f805d0b6645da098c0ad09ea18442da8ee700be18a43fe813f06b622341cd90c122163dec1da802b0146130c31a87c70ebe29ac3d541218c8218fc69a8f2c815b048409880ad00be120c1b7813f0fae45e486f85e70c32185c1818997109a2eb2090c05f0ffa04842798131098602b4314835b0146348c36581bba2f2186430b89068263017c0988483015a24da098c05f024202b444a8d23126d02b605681310b560dba098c0ad024204c444a805e826316ac48584cf11b102b602f812106d2120c1ad86350fa21cac3e7878b0b4e18a416685b30b5606ec1bc83d3077a1b7c2ae822d040e151c29e899511b604c424580ad049e105420885df1ec63a2c0b88f28877b0ec41d7849107790f4e49888bd11b229dc40f43bd8c5218443d985590c190de6166805f0c6a1f4439583690b5604841ad85a702620f4c1de837887a700a449888bd10a6081c0e08400877b048402f86290b4e0d6c1b48483059a18d43e7878b0fa21cac2d981bb07a6194c4ca8419075e0ec42d5813111b61ecc2438607092a29f41de4131934e268c4c6813113310ef61b4805f0c52048430883bd091a0b5c91b8d8721721eea1dec2cd00be18a431a87cf0f161f4439583690b6606ec12283bc890f1844306883d093d0f4e1d88611243e0aa42498c468377220c1e981ba890718a41aa84599b4e48dc15d8f1686d30da40904419a05610642088e27096640ba1b4c2cd00be137c44a807900ea348c368824d050616ac03a80770c6a1f4439588ad117a207c3f6845906d10fe60248a6c87a720cc78143798aba1b7c30385470d510dbe69087e286072bf426b8aea83f307e43e3862f0bc63c320fcc75f090d04860fc805f06063d641ad820709060f4c1b7837902410f4e321863f15f10de62d5892486df017c1818f5906b6081c241836f0242190c31f85710de10dbe0fc86350f8e0fe43e6874100be0c0c7ac835b040e120c11686290b72265446d85ab06de1054056436f8b562e8c056841120e62d5a0fcc05f06063d641ad8207090607e4264836f0242190c31f8b0086df13241bc836f0df61c1486f87d10c62185c0828bbd11aa265a1b7c5ab128226620fcc05f06063d641ad8207090607e41b786190c5e1f1c3af84891062190c31f857086df15ec1b741f980be0c0c7ac835b040e120c2dc81f90c6a1f1c3e2875f07a6186423490c30736157429b8676890718a4157835504750fe66aa8b8c87a716ac6f3899886f316ac58041f986de07e42d5857086df379c4ba4121a2f2186430b899702422e2a181c62d060629a4269863f22f2186430b8b6109aa2e2a181c30312ee20c4320863f18fe3bba181cf4f116618d46f387c703761d7c40242dd8792259208ec607023a128a166c05f04f312ec1a685d7206109de886839708a1087e78184d7116507ae3658830831f13d449687ee824f0ca40c7405f80be049c13b804e824f049c02f804f1eb2087c14d81eb0319087e10f8ecb0b16049c7b38866843f017c10f832b135609e4027821f1eb212c213cc05f043e2304027421f80be013c10f8277865226aa13ac3d30455087e2c585b5024e017c00a813f0c3618c443392e50f8e3d3c1a988690ebe29ac1cd848305b9049e02f81270652013a0f5c3d30cf208b2093c5b5140d017e02f858b024e3bb40f587b7157d07ae02781eb00be086e7ac815c83d7049c02f8f4f03d627bc50b41eb83d6017c0f0897a83d7013c0f5858b00be049c776862f0f8a1c1c370830306023ba20f5c58b00be049c776862f0f8e07ac0f086f7142d07ae6aa8a78824f07ac26484d5024e2aa20f5c05f1eb2013c0ae81ea83fb0d2480e41eb824e162c0f5884502260e8c4b641eb83d61f1c31785e90c2e22fc4b841eb8ebe481c4a681e112bd07562308276837716ac4b4412780be013c093861b0c5e1f1c37e8fcb0ebe3d640dd81e102ba25820ddc9550a8a2542093c62d09aa07f430d8dac8243044c66d410f822639147e5405f843e013c19381210536017c1b9832f1586130c30d82a50c62)) (q (ReplayFast.packedGroup 6 0x184c279914b162626cc2e786fb22da04345df925d09be0e145e8846708f605540b58fc71e423c9438984ab11d5173e8ad8fc7075b05545e8437997020c044d9830f1626044c5e8846b0746043c7ad8ae50eba4a5486f88df17c90c3e089847f12821c0c3b28bbf075a38aa180c32b09ea487c2c9412b8cca143c2c985b70256178403e8611017e26cc5f28b1317a2471c0b48a64825703d414a807d16260aac5a48945017e26cc09587670ffa143c572865f0c062f440aa862b021a0e14185412b818e1434095407d8b6e0aac1918263174a01f405b84610bc203d45208bd1136611ac7d0850d17ca18a411c830b07fe2b9417e810f20523a041cd9223104101f64a2807d0ece0d64476407d8b6e0c8c1318ba50bc2114c5c083a30bca0de43b1874f084a01f412b42ab85562c4c1a4901d0b990aae2f785cd061e26cc2dc832705562e941318bdd17a2055418087130ef617da180c3011f8d0aae5e885ef1366178c5728fcb0e061b1437d915b02260aac0aa85ce8bef1b945df45ef8b9a0c3c2dc8307174a0c9c3088a4117ba17a65e88b81073e2f92187c30f17c1179e31f8be48bcb16ac5f245e3837617362e68a9c8b9f1cd42e745dd97a239a45df45cf82fa021480e8a9c8b9b078451d45c781aa48222d9c8cf0b25167e31981e68b37110432640598b6e01620c9c4710325155e0388f9e8a47155c2914589963628e40f08a9885ef002444b40b185ee02c22bdcb630b122d7c2bd8b610e1a16445b2861712f916262a781e68af7162c0f3406981aa01a22b8cd791f2a408481982111ac9156e51184cb146515562b284392535152602b80730862454a2a1c25d041e1baa0e9c6a52392078452e41a783a6069a295c11f067e153c67883030c7e087e0ac821f106114865e88ad303e628b2244c32315460c9c17e86730656122485f8e5b07ba44341ed80b7018e2b4c00f816902aa024c4108f1a89132b2c5728ab50792277419382fd065619442c9852123163e4424484b3024514865658ae507920c9c17e865111320f7c2ae90130a8e0e8c560853d09150fde1fb90b28a1715e492e44d58b22079a189c313248d10de3558731096e10dc8e882c2899f00f4032914d01aa3cfa25fcd631fb20f947e941a7a1ca069c720433386662594258c3e31acd12a67b28f6f07ca3502251d0b92349122683284b90499121e05a8f3c890702a431c8134889b0f9c6b64419879e410487241758c6e05d41f48e52882b3f1492e865e88173e4421b8f988803250c4a443f99cb60f7492e8ed684ff116c13f40038006394c1f0817582ea3c040ba8def1cad0c5e2ad831707d20fbc82443df8b723a521e9c7430fb10eb65c084c71749064e27e8192823316d48298119040d0de65c08bbf0a8a2e921bbc53f03250d4e29f89848683081c3bf8196863b0c8c654430f83ca28ea185cba5022626ca181c1e503d2272a177c8770f110bae714840a85bf0d0c288887c84830ea412042cd874a0d0417042c988d2131c3ee4241879218748618efb0ec613ec3cd82410cbd0a36314828c852f0ac43149109024d09062dd8240852717fc520428d86aa14aa13cc0790b99086691d814683f7079435040ff81fe331a0f5d16d051a3f1a082c19503f607ac34b810483f706fc02e88c4820b07ac0df805d177218fc3eb91790f3e179408241eb80ba00240df819503d616ac5a189ad177223e431481c1099a177417741eb80ba06fc2d58195177224ec4d68927112a2e7a0eac3f91ea107460898555108106fe2d7800900ba18b40ac83a5043104162f38629020a0ffc2a1908e832b0024027415982b217942f1927c831f336c2f185ef22e905862db830e81471c7c051414b815e0a4a096c32b0fe5049e1a682ea81ff0f946604089832a03ec75b400982960b7c02e814b0c5a02242db829b04a60f7c0048351069e08843138592811301740a58089002a33c409381e5095203fa093c015025903fe47891788113052c6e88089069a0d0c3fe81fa811301740a58dd109ea0ca431681eb19e2075418e8593037e0cbc1a8834f0692189c0e888cb0952063c06583770cce0c0c27d87590112178426181451fba05840d186490c5e049c0a992470f8e03fc164827883ab3744194852103a906fe19484f51ba20c741a8834f0692164c31381d11196237418186670eb23f742f0816103ce0ecc923830d0c9206fc891845d041e129213cc9150c5e1f1c38787751f8e234a0eacdd10652221423181d48297052c0dd862d02960174102862d00ba07ac0c6906507b207f42fb80e324360b34041870b0fe107ae0f582058b8e164a0f5c253053616dc2fb869908c21f0418e414b80ba08140a5830b19e207ac0f288f103d21c9c4e4414b8296081402e8cf103ca07a44e289c1139618fc68d414b852e01fc102827906a6173c0e880831196171c21784a906a21d6414f86990c9e14d467984c303d2052a13cc1e5040b0174102827903d60c2c67885f1142633c42f891790c2e0a860f08a9484f3017413c812d8542299c4f4812d13ad0a8602e82a10c362922150c05d19e245e40f082a084f30d240418cf111fe23148bc422b8a7e11c40c9420584f2017414b807f06a6173c0e880831196171c1a8842f0cce1d6434c865103ce33cc1d988270132007400f820521661174252820f045627a21a9c05d059b) (q (ReplayFast.packedGroup 6 0x20624c8f8f000e3e54000811f00d3488c0dc4007800e3e3c8e38f930002047c9118037882e3802003c00124363e4424c8f970936013463c8933090e46943f08f991f2612ac90c86dd1c02351c1f5917d0a0900060008e011a8e03840028f991e6e00dc7ca813b14e21a540344005810204ec01b80cd1e6e014c0028f8f1a8e133c34386cf020e00147c7813b006e351c267868b0eb61a1c36780811e6e014c7ca80cd000e38040708f832172144c06f81c71f360d8c1bc40079e6e02cc0034107837a0712002c0051a8d039620983891f25014e0ce819b1f1a0b8c761400782ee0392002cf37000e3b0c0cd8051010200dc7ca80cd1e9a3e44215838f01c23e0c029915f04b63df40eb82f100e601bc7c98f07020e0012178c0811e6e3d347c8838f01c23e0c02880071d86066c01b8f9508560334029915f04b63df417885671f19014e01b80531f290bc679b8f4d1f220e3c0708f83006e3e5421580510f961a04029400780a23cdc040813b006e3e5406680b305c6040c09e8f8d0562001c73580391e9a01947c8868108560e3c07080051f063e4c03987ca800f02040598103027a0ac41718f8d1e6e04ec01b8f95015e01340a090270f663e5c7c980730852001c0b7837d075e079a003c19d006e3e5483382f10d9a3e0c00380e11c010de632e8f8c85e301443e582f080030de400040e581ca39aa040c00101020e3e7008379806e3e5420e8f8f0633104c8288f92837b144c85c408181023e4401b8f9501c2014c01b8f95000202047c883191f1e10ac09d80cd0d021a2434586f90eb6117c79b80e11f0600dc7ca842b00ae04ec06683791f1a19747cd81bd1f260f5402e85911c7d06f613080571e6606f453887f486f30cbc1b187cb06ea22d218ccd471f2204ec066803d00ca1a04345915f0eb600dc7ca8f3701c23e0c215805702760334207845f1f26144c0558f0700de06643e5800b1f1a19747cd4081800202dc63c851f1f89000600080371f2a3e6428c8f36800300dc7ca80011c020de401b8f95016e10749408f8e800f04ec8af8504800300047c88f9901c200dc7ca800700a7351c5388052800f1a2c3ad813b006e3e5421680cd08bd00067cc8001000e3e4c1c780811c02038418c40819f3202046a343199f0609844328f9a810300dc7ca842d02760334697813b0a09001e01b8f95085a04ec003875522be02047c180e106170c647004081806e3e541308f9b004a0202003c13b006e3e542098e0101c22fc47c14001806e3e547cc842d061638040708f83075a351c79b80371f2a04ec06680510eaa1d4c8af8007000201921d6c13b006e2fc47ca437988263e4a185c0371f2a0a2e209828a827704ec05b830b242a3e3a185c0371f2a0fbc6a341b9883a38020b9c40f1f2504ee01b838081cb05bc0b9813b1e0d00de01b85d51f35034e21b81411d8500de6a380e31c0200dc06681b906f2204403283791f2210e40698f9901ca3e0c1308d4700a2038c700806d1e6e0334340830b0f1a0664783437983723e3c07183791c01034e79b819f01c638046a3843b01ca3e0c0dc8f8f00a2034c8af831910220de685f831d882e3e4a18cc5051a8d0c2e341868f0d0203947c182611a8e01440718e0100da3cdc066830b0f961e347c6819b1d863fd40b6816f010e0c3e18a8f7c861710e421a8f91051742fc7c941b981ca3e0c1308d4700a2038c700803700da3cdc06683d71f2210e41858f9707d6304c34086830d121e3434786f923ee08f40dc8a7105150c2e1eb8f91087203947c1826101c63804066830b00da351c01b8a7113050c2e79b80b3033e28847cc43018c463904914866085e31d4c17842b583ca279a155cf3907bd0a4e26392d082f32e3c04f8b02802f1e5400b866082570ad42b7407d85562d240958b1300fa26cc2e68293174a05ac5ee81c1061617940bc8153063a2b942f38900852704ac58985cd06462f44320829309e6098c13d85a7177e2f945f086e90fae11c429d879f0f5e1a74572429397ba2f443208be50b560ffc3eb90df1a2907ae27990d880fb01f45ee812b16261cec2f48ba480fb07ac5f0807d098107ae27a812b1d4a2c4a095c1eb05562d242e6812b15ca0cc42f2805883d70aac5a4812b15ca26cc0b58bdd075a17ea0b5c07d0b9904ae5f285ab025626cc2e682ab1692190c03e8bdd0382378c1978d8709f61c8c22d8b8082572f942d585cd05562d2432187d721be01641978d8709f6177202cc6430c8e1c5484890010506085c02c407d80fa2b945f2816b0b6e0c8c1318ba502560cbc0f586630c0a17e418c80bf02a626cc5e88f3b183e3f2a0f5cbbf0b6e05ac1918263174a11a45f284fb211e2f4203ec07d17ca05ac19185bb02560cbc94a8d8718da2f440a984fb042e16820b5c07d02560aac5a4894516260cc457285cb0b921ff45e88be5177e1ec4238873d136501f6095832f05562d2403e8b13066248dc572412b82d62e94095807d16260c3c18089b2825705ac5d28293136607ac095865d1b4e2f9457281130c7e376a149c1eb064616dc09589450526197440b847683d72c4c3218379065613d44468be10b5e1f5c323915b0e0a07aa1bcc16b174a26cc58989410b9e1bea0b5c5b70c2613cc8a58b13017e26cc5df8bd102aa11c47e387130ef642145f2412b8b6e04ac1808379174a) (ReplayFast.packedGroup 6 0x3e3c0008ed10096455c19580691f260e1c02683b709ee09ea003c00f0702457c0078f9501ba001c7358d171a8d00de0348f93019e003e007804300d23e4c01c8f8f000e39ac023800b033e105c70080371f2203ec2a4915f074601946a34037800231e435f801f0fb6486c04986dd1481003e0038e6b00723e3c023800b00d23e4c0078f0701da05c42738053022d003e07d800f006e3b0c289804300d23e4c0058433033e01cc6a380510b8e05bc6754037801e144c02180071cd600e47c7804700d23e4c0058433033e01cc00080eb1d7a105c8a0816f1c0212dc7c88dd70d7d003e4998039001e3e3c0348f930002059c00d8093006d003e03b816f007200046a381d7001d014e41a84e88087177c2ea817e8073001c0a380691f26002c219819f00e6001c7358d47007203540218f07035a05b402980811305014e03b800104b2032c2218f9b04da099c1878f8c8087351c06a80071cd6014402180691f26002c219819f00e6139c34684e9226a47e434d86c903860a14069400f80d23e4c0058433033e001c735800100a200e406a80650d021a1c398872d001e1b3c12c81c50196110c21f8f9b1f220dfc7fd90d509fa16f42024043800e39ac0b7817709663802005c00b000e0542005cf9901ca002c1c08f9900023fba005cf9900023fbc0038e6b1f32351c01c80d500ca1a048fc86ab22be010c0348f9301ca3e44218805700e6021c700804b00a63b0c075819b025e1e3400581b1036e3c1c7c683370d09014e7cc8043010e380402580750af603947c880691f2610c41bf80071cd6351c01c80d500ca1a0439883d10c3a457c02b84c300e6000463c8c7b036a002c0cc8053033a3c1c7c6810124761d1c1738f9b2266158401981c90cd203bc07891a108e9002e03a80691f2610c402b807300021e3412c800b01963e0c2278f9b0aae49847be40fb81aa351a021c001008611042328f8f00d23e4c29480ce80873e3c034804281cb01a47c980011e9a3e3c067844b0a521192034cf3701ca3e3c0348f9522b211142238f911f320f8408340f980de06640b885c681cb03ec07c8e0080d3039485f806881f7012c00080931bb20e241da80c107a9039607284091f3103961fd91c71f2a351c06c80e481f3471c04340e59f2e3e4c0038e6b1a8e00e407287571f29039621e8d4725023e5c0038e6b00723e3c1f880650d021cc427680e481e713cc1d940e5a17e3e42043cf951a8e10747c780870a0a1a2c209875b1f2603948288f9881cb1f5479b40879f2a0a2c1c040699e6e351c21e80071cd6000406a80690d0e1b3c043816f02ee3fa47004087887a000423285130a5207140cf8f9880d303540038e6b007201942038810809b104c1da804b1c0101261f7914d01b234ba021c1731f29001e021804d1f1e01a40438f91087e42cc0438f91009a012402180070722034691785c480d301a47ca40cf881e3e52043c0010086488c70083bf00923e5c0038513019e3b0c257808708163cdc06891291e0d03462ca80d0819f01247cb804d1f1e0f8c0218d470a0a1a0439884ed1f323fd40a74087808601247cb804d1f1e0f8c0038513095e0f2c39b8771020a136a026c0871f2201247cb8d4707d601240678f951a8e010c2598e01010e3e440268f970a0a1a0434386ab0d9e1dc4072847f024a03e407d8ec31e0e12bc0d040e580923e5c02180070a26435c26c8ec3095603e47cc86f301c9033e0438f9100923e5c021800107ce033c3aa915f24460c2a072c13b1e0d033e0438f9100923e5c0f68f36810f021c1eb8f94810f021c1458e00809301240678e7d1f1d033e0438e01019e0c72069c5df1f05033e85f8048810f000402192228093021c7ca80491f1e12640248f8f00860004768888901ca3802043c043010e3e3c24c8586810f001c79b85291f32351c06a8f9107ca00f403280d30d010126034804398f2001c0438e01000201240214087800e05bc28981291f1e351c79b80871f2a06e4067850506321a1c7cc86cf091d021e0798f0703023cdc6a381291f1e001c27a80871f2e12640c3408780ee033c0b7851300020f5c7c883eb0a0a1a0c343868f0d9e071428b819d1f323e3422082030e3a3df40438f8281e73cdc6a381291f1e0134003851301a21b348af91430a0a06e40798f9707d63e4484b858b078503ce00384990a5222247cc8141070e3b0c7c880f3058506e64428f4d0701061e90f83b282ff3e6c1308f82829f3c1c003851307e2141434386cf0277034479b4129883a105c7ca91c71f25041e6a387d501ba1d548af90fe80170004005825f1f361d1c7c64069800201a2003c129000204ec08380070b8a0504761814f0d7e3e44408857b096e46947cc414f8252000408392231f1e06e47ca4129829e041c7c781bd1f2a06e4000818702fe04a20dec14f0002071c0de818702530624094920a837b041c0de8f8e83af486c40841c7820e3e3c0bf81bd9c02000420b8933090e1f847c9414f8276001c2724107820e04ee0038f97213621ba083c00709ca037e2c883b28103177c53840078102053c0408f97000e3e5406f83f31a8d037e0408f97000e3e5406f8f91216e3e6428a811f217e3e4c7cc8b6719d6404206fc0811f2e001c7ca83e7021a15ec25584af094e3e64761811f036a452479b851b130e2d9c14685c315dd))))) (q (q (q (ReplayFast.packedGroup 6 0x162c0b583c9000a107c229888500a2092c5c74051972a481c4d2404987ce0f8c20f403b8b1600ec00280490bbe16d428580f107b90126285858b0b6a396c2f0403b800a00ec2139159020217542c28aa10852418a01dc5910b1601740b580bd000a00ec2eb85d5024a14cc02480731302225c028845d00c20c5c15684a501da050c0a2821304ba07cc68c814d1a0101862c58f5916a1014679c8b5112c9012601d85d7024a16d473c805d0b1616440028ff71b2e417407681511f56084c12e8857012900ee02e80bd0b16164400285b50a2603dc2f0812900a20184024803b013a03b482e9063072e033482440499f5a3eac06c80cd072e3e8a01dc09100920e5c7b582110076035442b89828093144c0328f6d00923d82048c26b132a417a032c0d50a260194066899520b101964ca904280c301442da89951b2d01462da80f70bc2001444280511b32104c2078ce91b16038476840518b22017444b80bd0b1616d407b85e10252001402882111f61014607b80bd0b1616d42f081290b22017444b8061000a221428980ed00a101861088fb280a3164444b898100c201942c585b50bc204a4028826b04da099c2528f9d1efe156486080910daa1a7c2e9405180a201cc09d40f78b22162c02e80bd08a6471c2ef813901ee3fdc4c08897025e49ec0f7412f9ffe3f0c2cc812e81ef04e48e3805d0b22001407b814b20b903de09c80510bbe04948e38453017a164402e858b0a2603b40a5905f04c205447d582131432215c50683a307ea03dc34d415180a249ec7ea825b22be0f120a5c215112d04ee8b8869b0f061e0428383ff0b8104e62ef91c708a6017405e858b0b22367c6cb8981025e0e842cc8d5d24f62592097cba707460fd47574125824a34ec06d8d68824b035c06a8f4a82030404219843b20bd040682e843520d503b62da8611033e06940d581a91dfa3d7475c81011d6e3b9c67540cda29a0fbc69740bd800a0992053c5310baa262c3328629079d01964da83ff1349008e14f80e68023198c171860c800b143c2c58591017a019401185b50c2214343b380cd0bc2172c3dd86570cba052c00280110ca614d467984c3064604fc7e284fb0c220d0471682a30c1201742ae816b03ba19cc1cd80a702f20f2495989650a7e28f2008c6110b6a008c05e85910b161784002865d0cae172c05f8fc500ca13ec32a82630a4a0d040088119027e03b42bd812505e604e4073808b0fbe1834233812f0c3204ec2d5908f102a3dda09dc92516ae379c4c6412f814e05aa092c60905660b5434f814882330abc11d40ed8b6a095c308808b14c6115c79c81de814f2e0c1bb8b6e8023149430880bf0b6a004422a869f02a1001632e84fb009e0bf4820816b000a029c29080ed0caa098c29281dd14e60ddc26940ed82d6280432984890a6a07cc2618a3d1446033c1ca40cd80ca02f42c886110a52149c0928fdb027502f62c8805d004613ec0a7858b02d602ec2388377028102ee51180af83c22a12053cb4b167608ac59a40978cba1782032c07900ee019404b818d097608cc3fc40978b22162c0538ed3012d029e2c8858b09f602bc19180a6815f184405f801900f216d415440658172164405784fb01d9008e2c88023017600a42c582070b7601e403b80bd00ca348c1a482fd009e2264000894503e6216205ec023017a162c03a80790b7613ec2da80cd014e0952066d06d1da5029e02e80a6817b008c2c58591012d029e01580bd216601d403b8945124624444708673116211c41e48deb0b85025e05d8029040e00ac05e90b300ba2514488885905ba2382011c097004601742c885b5014e162c0b584091f8a14342878767025e14d406685650002414c0918271077a0462066c5b50c22408480f80cd1dce3b247e48599028328f40f08a9e819b08fc066412f8b163f140b584f509e608fc09480010aca408480f80cd8826388204bc0a7012e16ec011805d0b220bf415f85b50b1618447e28141036e09cc16c82db02c20d548c980fb0a1a032c0668cf30a26059c0b78299028a062c88580e921820a2420d819b025e460c0fb416799e60cb432a85250292161c05441418b76025c2c8923705f904a6138811881df0f242638a5e814f177c0114097804614342878666804701742da85bb0bc2162c0948527004603bc34c85910b66025c229850f0eb2029c1a786610736459a053c4fb028226d44cd80a7134905060a0814f945a07845464141881213ec0a08a9f014e2a120a0c1e1010a033c17b8e36825316ec2da85e10a521644094813b85fa0f32094c5bb0b6a1784092c50f06b61d62083c4ad214503ee53781e1141903be128909701dd03c64ca845104ee0b942ae40ef87261572076c58b0b761eec02e816b1292248c115891081cb151c2ae40dd8ba6033c72940d394de263c0428b590b6a034c392404d92ba01344b240d3803600bc22440cf80fa288c1e48a0c810f29244db81e913ad01a64d781e512b90196237831e80af070478e8635065e17d43e7405383e60002026c99b0792263a025ce711afd010e8bf8b970b222e6431f8b9b1de645e430c8b868073163c20c403794660784549400f8416189c916400ba50a468c6574007862a39fa000cf370002002c0cf800f1f2a021c06e85191c0200dc7c78ed102de07143668007001e3e540438e01006e) (ReplayFast.packedGroup 6 0x2860be805f821a017a04dc0051035019e3ff880f0ec211a426287af218614dc2a8839b00ce206a02fc4f319e6137c0f583850966101c29786bd0d65001e003805b80de01cc03889470b561a9c4904007812e016c003801500bd01ae2c888ba80bf001c307862301363b6c05080ab1102276c4c4806b00be1032035c35d00d6032c15f806f00e212d478880e105b20b5c2ba40ab8142026c00386230c1e01bc03880ab01820be478840c180be428a055c6231311028631180071312026c05080ab1102276c0d780c106bd026e003862300de01cc038809b13123c4a04dc007013602863078183030a1a4432a409b8c4601cc036807113123842003c07300da01c404d80070142049470886b31102276c75b802d0459049676d80a10136183c0b184b50c462204092842082c7028400391bb1c810286003809b00de01b403880a1036206dc3598de123764392050c007013611b4311860f0d66442c923830d005a1834288806d00e601c470880c9089e112c11380a11231001e04d806d00e605ac0388e11044a1acc00381630fcd0306036807105f23832050ce3d040e381a04dc09b03be01bc0398071014203046af82471dba3c4a060c06f00e203040b68309114505b603780730c82259c7ab40c180de01c4184889e8143026c03780730142229448b8fb50d221c4c6af877b1eae23ca050c09b03be0304155862300de01cc0388edd09d63c4a04dc1df05fe188c046832b045e026c050806b00de01cc03885b7233e05b476e8f131dfe090c78a822106b21c5c79141df830a485a02dc4f5242e016c3488a4480b70c9402d81df00de01cc431885d1f6a1c4c3bd8f5710d5077e0f481e1000a212a04bc1df012e138c0d241e3800a23ca04bc1df03da1a444a381df1f021e9c0f18879012e04bc47d41e383c6215a101cf570ee6401a04bc097104601bc036903e812f251c10b820303be13d4194821f127a3e043d487151f6a22bc1a383451fb616dc14d85ff0902025c442421f800a077a10bc87903be07a40f6c0051279077e0f681df124201cc10b9075121d085e0f681df0efa1c547da88af0692080e42b81e1203a21e20fdd1b11f69077e0d282fb09c2077c47e88c311d23b644518fb50e221d842a241df85f6069427081f70efa1c547da8ed903ee1ddc3b68761113e228444e846b09fa3a3414981df114907de03780731eae41d447241ed926a244c481847100de01cc278877d0e2a3ed438c806483bf163448c41d786a20a6c2db85ec8393148c10782110d6a11344b241c790b2014c44c41c585fa201a0e1c64f0552193c3978f50808f24347a98d371cba3d1c0238908837b035c12e90bd0a8506e64fe895d038228ca0d6c6df040d06ae16b83c08353419425c824e834b0bec84d41a1a0463f1481a419fa0c241c42b28fb88323140c37a83f107d63e8a0acc15920d2415c1f28db082b3056482583eb1b2905661f183f11b3d0486090815903171aec082415982b21324777818b0b5e1a5a0c5c15909923bbc0c58b9f0b561a5a0acc18b02b216ac182913d03ca063c2428a0e82b3062c5dc8b8d0b5e0564242818e83170014090c12103160174477418b83f60486090810d06de063c2d4805d03210486090819f00ba0dbc0c585a9043e04120cfc4d7099a15ea0cec5af11f106460f384d703150476314832319520d546368da703620474330418b9d52079a0c3c5791c3239020c0c2111af105fe53882ad01a505e6311819082ef175c8728273060105ce1d382ac82db16dc05a89db052a172c2f08527234905ae204823882cf39943714161a122191c14187151dbe093a0a8c4c7048105360da81488277044c09d414b8ce2229a09dc4d110a20e8c87741398bfa0b12095c079025504be30987688253231c5004125835e0c4a080c07914b503de287865a81e316a44ff40ed8656280a01fc5ab007d0366089846b02aa170c28083ba81ab1754251865e81a7135450680cd80ba079a05eca4315b502e602e85910b162b6c519807d0c3e0a940f9901d065e0b2c384870f031a085c800909c814f14fc357409d8a82063204ac4970765024631f8d4e80cb0194048805d161902462c88065856a2c2a030c0b905be1fe2028ce770f8d01265308eac8077116c212886d05c1001602e85910b1605ac01d8049042e01441e48bc10b22162c0b5803b0092085c02883c9000a0184067899b122213d444285b30e66029c8e385d50bbe0bf42be4061807616442c5816b0092085c02883c9017a00142da80910bae01942ea898b00c2194c1274061800a16442c580bd007602440b783bf00c2369c3fe83350802258c089915110be0bba030c16b07920182048c16b0792197c032c62900c3277c0ee8acb0746043a028c5910b1605ac76a80bd000a16d45b78b8316b214fc028898f0226018426185330a5e17542ef86530cbe093c30083c701a5018623592970b061d7457b8e550e9101462c880611419012605e85910b1605ac01d80050a2601245b78b8316b22604506853f0b5611ac2d187a30f4e1d843a8877b09e213fc0d280510a124a5c089898f00c313d444681e114dd01462d5803f0496114c74240498b22162c0b5803b07922f042c8858b02d600ec1e48eaf0b5616442c5816b0a7e00ec1e480bd0b461e8c3d387610ea201241d18b8e809300ec05e85910092)) (q (ReplayFast.packedGroup 6 0x1862c5859100fa175c32c80fb12ca0f240bc40238b6a0c1c00585910ab2162c02e86110936239c1d78495104a001413a83b101320e5c062807d221a14f401185d50976003c0ed86050cc20dac040800105ee28dc71e4023823616d4183800b0b2215642c5805d0c22126c47383af104a00141d880990932008c06385c90686178409e90fa8047125413a80c50932043403e8eb1221a14f401187c1052e003c0ed82a30c0a0af433087d30e021bec2dd85d709f61e9486f80fb00e2072429f83a10b39002e03f85d5000a031403f85c91d8216d46a2810700c2078c1a8866703be162c308834d0016048c2c8858b025207b42da80050aba1b7c02e86070d5203ec26184a508ba083c0ba41ed88f20e620f1c07f0b16497402e85910bae03ec1ba837314c6051424541df8c022322083c6930c0a0b0203fc5b5000a03146a2807f06921ce203fc8c90c02197c083866106a212ec03f8005018a16d418390b90442166c1b6874b100d05de4cd8eaf02ed05d65168a3d1446033c2a58a328193075c0ba80fa818b0314064834f0b960ce20ebc96b03c225720dbcf2f1e560f946994007800e15520d7c007225506a600381f08327001c33641839cca35a20bec92b040d05ee286801682ab472c332412f800a047208cc06d00f9029e54285b90b1600140538b03213e01f40bd811d05fa06a403640a7800a2edc542858b00fa2ec40bd80a706362cd2087c58b02fa01f2053c113171e043c54281831776162c03e857b02f6029c59a410f950a16dc488800517762ec42d7810f025e098c2798b35213e055467c810d112a137c1c28acb08ce0cc42df852e821f2ec40028bbb150a05bc5c781dd02260eac2bb810f1606427c565835518da18a408c808324f5060e0f28a2282fb288c70280050c522ec408e8b0301b215ec0538b8e82f72ec4511901d065e0d341a48acb1606055419d8ef91f8d05e651181e1203a2a120bbc16f1762157c511834d06a20d241e78acb02d2215458140a78b6e357c4cd8bb708b62f040e086410b56378c3df8723065e1e9427d8875014d05b61ef8e7e8007000c4e1416b834a18ec1ba412586a24072055c63b0559000e0a680030a9e183c05584e31c92163c27983a70b3d0446287863b0a6502ae1768003029a16dc31184e30ff605dc2f085cb03ca030450d88431456028c16484f31421000e06080030156079450d8a25059a28a2001c11100060794421411185f20442001c0c10b1e0e9c3f3814d0c46153c307816b019202dc2e481d706020444724863b0b3e0cfc0b6812500063b440544125893602a2001c00320fa0492001c0030d6e12820b6c99313420b344ce416b8182163c1d3814d0a9e05ac31d811082d71f9c30781a5213605e472480a90b3e41f424d8c43002505360a689330a1e058a0a6c14d0946058e2ea8e40829b188c3078fa109c6200441680bf08c61fec2ef85d521ca39043ca8527049a276404989f50025049662181488223426c08885d521ca39040db8a2082233f94060854f0766163c0b941099f96044c67240e18c760002060c0cd013502ae08488ca81432f1c8da8b3a813713545b7409780fa26945d88b09172a077430e81130cee1d744f040538832014a039c1e517c501c65e989b5162a21845e0406f80fa148405e84fd00db2b2c0298a2280d719842eb837480cf3aec1c183211c3900ee2d7803a80b72dbc5c1819316ed001e02d806b00ce1f1c3a68007015623da003c05b0b5e01cc036874d000e0e6c21140078eea01bc373800680df01ac037807308ce13c448d400780d6001c49780710c6a1f1c3ba85da80d7016c003806b1f0101c6090800680d71e8c3e4805e80b7001c02d8361009e01cc03880670f8e1c3c3d080a11232025c1aa806b0a7e16ac2d140978142246403387c70f421c3c003805b06c2013c04d806b1076025a04dc09b000e016c1b0804f0c52001422c409780e601c404b409b8142246403387c70f421c3c003805b06c2013c03980711272026c29f835510761692050c0670f8e1c3c003805b06c2013c04183550b16026a02dc0a100b502ae039806d0b5e47d2050c009000d026e7da88a4812f14fc2d2406b9f6a22aa02dc06b00b622ea035c05d000d019e003805f824218d202dc1e5106d001e003805f1052001c02f805b03ca1644439405f80b616440f481e11095001e003805f00ce204c40c880f09fa11c4847881c80cf016c033805f012e01ac48988b902f6070436186c10d8a434c8ad87291f6a228c08e888b114e0d9c086832f09c222040a687e680d7025c02d809b106e0794035409b80be016c04d884703ca1644494409b80de01cc0bd81c10d821b1486f8729022213ba033c06700be025c050811d0156044c04d81fb11450286033805f012e0284055c8e9008622dc0fb877302f50286037806d200e026c361888b21a63f2a04dc06f00e601b4101406780be001c03780731026206440486411eae1ddc3be877b0e2a1f647da8803023a019a02fc05b0c1e001c03780730d22026c27984dd229614bc27d80a10efa13bc451805f03f50286348809b00b6183c279914b000e1b1c38a8fb500de01b40508802813701bc039809b0d861b0486990df0182016c003881311d2044c45387fb1115026e00380ab0fee079404d40c19eae13c423888e48157475c41f81e503c5) (q (ReplayFast.packedGroup 6 0x48dc2dd800f001a2c8c4c78af717060704153853f0b56355442d90890f32129c2b4400d8b220174011802708b60032013c00f1336043c59a400d8002008c91b85d704f21754314858b082a0d6c2c8805d00fa003c00283c90996418427283bd035a016a000c033065e003c2c8805d004600143148355000223d400680270ce62c8c5bb8de51705009e000855900460d54314858b0b7200cc01383db000a1844006803509321e4c06a82d1078100d62c5859100ba01f41178673014e0f2432980010b7200cc01383db004600d40258077008d012e1d883bd109d011e03a8e52806b162c2c8805d00fa08bc33980a7079200042ac802306ba0d5431485b90066009c1ed8005005200b415883bd02ca035401a81ab03b500d61228e52801b0ec42dc8611243e070c154849303b10006011835d06b60d54314858b0b7200cc01383db08fe0cbc02e80050b220afc007854f045e0f7c464816d035a181c06a8169008e01e4245824f0552175c01a80010286441402584a508360a2417781cb0db203ac0dc86ad0d46064c08b839d02e20032025c8f516462e0c57b85ab02c1000603e804b000101e629e814500f5011e24e84a10ca60752019c0230b16164402e800f000a3d64026886f09ca380c3148415006623242a386b50bae177c32f80a921462c8c5bb898f038220ba019c023000a164427285870ef1008e2c8800f05fa16e4002858b137a01742c8858b000a000405e803300460cac4d5804c8047001402e85910b16008c00080bd0066003c0dc910d019e3d52019c00100fa07cc0408ab508b60602011c58b0b22017403e800f000a153c11783df119208242a382fd000201e4019804700fe008c913804b855a012c0ab85708047162c1ef82091192151c2c8800f05fa01e4117800500ba00cc023807f0045011e00085df04a204dc53881b9008d01fe2eb824902fd008e2c8858b00ba003c46482fd0c0218243088135004500ce03c858b0b22017403e83df0412003c464854705fa071c30086090c220cac046921f011e0bac0c281890066042c3dd865f2196008a03cc5b9000a0f7c03c807f0bbe16440078995038901fe126825706461784243822c80f3175c1114067803a024c12b400fa03a0d2400785b904360c1c082400f8b72086c183858b053600143088fdb0b2240740338129013a02e403e80790bc216ec92e8e99001e05dc265817500fe125c0e4407f87be057203cc21b0b720c1c80e818d07b212cc0b640718c52015a037c33f001501b6089814a80cf06ec00c406180da019c5958061165e27c40f2805d165101b64f8800503ca2ca2033c58b165207944f84061808616445948b17059a2c9201bc2fd023100662c88067000a002c2c5861100c218a40368019000a0d6c005886f0b1601c42da803700dd01c60148207024e3b4c08040198b6a01b4002800b10de182c30486110b1618a41ad8197003201bc02e8037009a0a7c35a401980160064015844880df0d6c31480cb04420d0c762406d8c5200142c58415001621bc1ad861106ba48dc2eb85d50682001435a80d300ba01c2033c00500161392030c35b0c5221f425d82f506820ba416f4037816a002c00285910b1610547ac805d040e01f40268eb110de139435a8aa50bbe175c17e8a910cc2067c16c80370292043422d8b591b4615ea026c0d31432288c69880cf0539009e1d780e4801716d42c5800b07f2009c0308591009a001402e855d0dbe01f4303866b01aa178403385bb001d019e2f08b5100b711742528289041e06e2013c00b0b6a162c1fc859100c2013400283b1075e017403e802700ce01bc8b58dd900da178485c90410b76016c0d5866280df162c2da83f9000a01ba038ca231466033c69884cb20c101be02e807d073601b493d80fb00e2384c037855a80e33ac45428a93153e18fc1e98b3080df384c67087c307d60a1c70b82371f8501b602e839b01f602ec1e48965147a27345198b310c7e1cfc770402780fa00a403c802700ea238442c887b122205f41e481ef19c1019e02686110922164400284c30b1601740058061077a04a417e900b14e205d2030c04d001600142eb8ec51d8e144432f405b8af61c344598697001e01f2026c00b12de16d431383f90c52188c17e804f000a0134313862300fa18a42dd86572082003c0368001079201bc812404d8b6a0fe417e804f004701f4011901f205a35dc0678565042a000425c8fe2804701f47578981112e0f246ba8211042a000425c8fe0801f15ec5c1853f00b5002e00583b10b6a0c1c00286110b1616442ac805d001e180c3058067018a09d4412848d041612ec16f85d70695003e011858b0b22002c2ac805d0b6a0c1c1d88099075e001430880c5001e18340cb812b00c2236c03e910d060e01c4329807f0cc2175c06e804c80ff0dac171814680e3195424b807105c60522038cfcd0cc101861908349056d003e011800b0b6a1844314800f0466239c91d84970291003e0058023000a03143088629001e162c2c8805d221a16d418383b1013220940308653092e01c42e485d70baa209a038c07d00e201342f0893302d20372038c62903ae0dc41b6815501b901862da8307001616441d880990b1601740028023018a1844314800f0c2a443424f84c302ea018403885df0d720864064407194e217841b584a30cc9) (ReplayFast.packedGroup 6 0x24027c5630002053a011c023000a04140278bcd144e1fec27180770b1e0a945e481f30c3e030431184191f420f7403683c9118a2f2c7d7853f0ada1e643ce87b90cfa0b3a027c10503ca000c5164043801a3922011c04300461644027899f1786070402b8acf054a1644513858f1792187c0f98201065e43942dd8bcb0bb235543cc40578b222f0c3128a27172201b40898fdf03c2019408e8a88809f000c0114043804616440218003166d008e02180231676010c0278b388047008c5e38bc5009f25fc02f402380ae008c4d280431daa2f4c0008a8d0b5a013a02bc0231daa2f345e989a50b52378c1978083018209bc03e404f9cde0282011c043009e015c02f87c7004601ac09f8b071a9e2c12035c04300d5008e082856305fe162c03e8bd30a7e008c04b40438086002403f4043800601e405881a5098602048838069008601ec03680651fbe044c03940658b222c12021c99d008601942c88573178502063fd807880ff053c0dd8079820a01fc03c856280ff002403c800f029d01e60d284e30b2201e4001807b17562b3c2b5899e80f7441c2c88b9080f3441c034899d159a010c0848ba880ef164456740738b22267a036c591175501ae020804f06aa361c91b8629057617242888d231129009615f804e801b01cc308860f00d2003403c83f100ee112c012806b036a3d3485986ed00da00bc63e8121027a084c51c82bf03d206f203bc00d00d201e41f8807680d70034034807907e201cc3088613004a0ecc2ea806d1892330c63580d703363f1485f86ed0abe32ec63e84350351009603586490bc200948bd4079801a01a4308860f0c2647745fe812112f1003603c8c0700e6184c307800d17fe01a48ee8bfd07c201ec602407980e601e403f800d1e9a3302006c07300d619241478529001901fe30986110c1e01a4020897880f301a403984fb0c22183c30983b300f201dc1f783e512f2331429490c7026101de03486110c260ecc03c80730c1e01dc03dc52909c901e607f83f107d632e2039c5f91a7a01cc03586490bc2192c30786130a1601e46168c0680f301a4325860f0c2630b40ad4077997232f41f48bfc80e7192c261852d230901b60358bf707e2325a035c6110c1e184c07a80410b1101a60f38591019a079c00080fa80c301440208ba109c6011c0208ba103ce2e442c78b9d171210541e48d0d07663b745cf83ff20b6410c1f6814d20b1014602181e711262e240288abb142a01045d080470072163c5ce841503e60f2402dc0e11f5d01465cf804300822e842c782f9008e10545ce84d517120f2465188930b56116c856902109f6058a025c04b00a2153c0f3805b034a130c1d4804700c226642c781511361018604f81e513d607f4181405b8a9e0104029c073147901460258041174e0bec0288abf0b1e285c0298ba280a301045d382fb008e0d34035404b8082012c0218ba709aa163c5c682cd1745012e2a781e703ca256c518813b13f5010602f87c70dfa1d7c020804b00a2044c0e8818e80a300d402080510c7e0732028c0510081012e020805f0f8e00d402580911321010602e804080af000400c404180be1f1c01a8041009604846f3404b8012012c023804300c2048402b40419aaa26b201ac195006a000402d403580b6017c3e7878b0f8e1dd4025811d024200d41ae8d8709f604fc034851d00a21eac20885ab173e13fc5e5403580b60cac5048009009604742db835b00be1f1c02380ed016e00d4110832f05060104034c065033a37d2020c05f0f8e1f44395813f00d204840fa804100c101a63d583650b562d0a028c05100bd016e025805f0f8e005400c866f111e07a42f8404b820a065402f87c700960d6c3fe80471f4203b2025c04b000a048467887ab03f20eac462404b800a1e4446687ab0c8217ac5c888710181011e03c8077008e17e405f86230c520654313807d00da012c76a81dd00b6395437d8fcb00d101e63118629032a01b42c440778c4618a40ca804700da016c2f98acb15c20b2455a406d800a011a02dc047000a188c02d8daa808f011c02dc6290329012e29c853f17c5011e02580470c46286400081e114f5011e02586230c4e01f43148615008e000402d804d015e01b40f08a5680db11a40f981e114de2a7c1e4853f03fe1e642b6405b93ba00040f08a4c808f012c31486230002011c52681e113b9011e0258001002a011c31180770c46189c03e804703ba016c4cd806d176101de4d4806d178d016e152856b134a263c32084fd256614fc4da404b8c46012c5d08623177611a45ec8bcd09fa2f348478be2809707943118a191446011c311862700fa14e438d40478c4621ba019c0e3006500d6331844f0cc100ce194808921e5009e1b082fd004e00140378a2d1a8628cc51184e5019e13f40d0402781a60014519895d004604ec50c40238002002a006c50b0bc100062c8858b001e001402e807d0046000419589ab1eb2013443784e50c520d6c097841501aa081c35a85d7246e067c32f832f001a13ec591857b15ee2d6404d820d00b1003630880a90782156486082d108e50006011858b0b22017403e80050c220004314835b246e04bc20a85bb0bae23d4013861d001a28cc5bb806517be0f24153853f23b2119c0cb8964801b162c2c8805d00fa008c00080270c3a04bc47a8d8709f6)))) (q (q (ReplayFast.packedGroup 6 0x3c2c883b300d2001c31181a5000a18ec06a8172805f1384007402b81560072012c0ab14c500464e089c513920b344e3400f801e000403480050016008400881e1006200cc1cf80028023001c007800100160014024400f801216bc01e81e5001e0014017802b005a15fc19880590089001e00188cb0b1601a427d80050b1e0024010800711221e3c3cb90df0ea2004422d803e800f00940044005800e0084002800900d20e9489e4029804218fc0348001001200a429d8268801f407400785b70536013401c8057064e094c14d85b708c2118c12780670f6900e614d800f0b6e00e4026c2050bc100e600784a31196164a008ce69007100260048010806f002401b404980120132013c009004d011600481b88083002403e403d8012162201dc00911e900e60048bb68067002453d403180122a4a017c00913d900b600489fc805700244ee40218012008400480528053002448f4023810a01a41d2803a804300040a040098082002402e8105067e238c0c580408013017402080210242017c3e3833f1aaa06fc0048195135a01c45a1402180be1f2402080030dd2002c678401f8c460f24265841500b500460088bd90006008c5dd40178996305c6be4011803e26bc010800300522c445d0846b0226011c3208be3123e005c480801080432f8c0108b1100062eec23884f309be190449f889507fa0dec57086150c4e043403e853f19d9008600f89af00062eec238873c803f05bc00f802106d1007e49f8ba1003e2874192804709ea000c1fe8fa109861c841d99159190e1bbc80a401f803e2c42014cba1008e0362011c4fd17c647a45dd4021867e26ba00fcba1008e190c17f801f168a01842d387bd0fb21d843bd805700c2169c001802309f60082011c4f5110a198c48e8033085d008619484f500420a440a984c321e6057c3f4401f86c2008c02b801e8047015c54c8d0b17c5007e2a98b4506622b84314832f05fe19842dd808317c608741a9807c802f020c331866100fa13ec2dd837680230d54570400789c6188c0d2909b000e43dc00b802f07160e3400f802309ea13cc293837d0022004a011c00721ee005c015862307fa013a00fc01f000d005e003801f0baa001c00b80de803f164403940178b22001c7568e410a1e0b1c0a44007804625cc00386230b1e1052003c023002e143c286800708c61e5200bc1630045001e03480232136177c01486230a4e028c034865d02b2008c27d909b0bbe00a400b81670ff6001c001835704fa064403c89b9136e270415384710c42007c2c889c7004a362c6ad80f10aca1b6a012c3a500d1007e31080d7003e0fc41f2803d097e12f4031876b0d0207fc8b285972479007e06b804500620f1200bc16721360694311802501c6005c297801f005a00e411880459f9e0fac25f4039805a0fc411884be805b00b41188d6307c63572016c2311ab500960b38025005a08f4673402d847a33bc1f18ce8804b00941f883e514e9009671a83eb004900a60b3802900ea44dc08080791056338c1f583f1004b08f47174023a136044429985b1003a3864285802f00920b4c0a44007800e188c271909b0bbe04442c8858f1f421d9c6ab8415003b02a403440078c46001c1268077003a1bfc00fc50f02f5007623180e7000f138c84d81a5000e193c329824f04f2005c088801f003a1434299401f89c6069484d8279000e005c088864f0ca6093c27a80b50046007c67582d3005a040c615401f84f2001c27a84f309c6163c0d2909b002e022c00f8148804703dc299401fa136188c3a280fd00d200e4036401d81961e54454401789ea188c07181370a4e198c7208443067a19fc009400789c6015c13c86230a5e143c2868017008a001c26a401b803a006c00f8023057211f401240458646045200bc0cb01c614d2003c007096614d2003c7fb04f2188c297850d00d606940d388db0a1e02a40c88feb01c6005c065807913b2096428981eb029204f4074800700f601141f883eb1ec23a247938171109101160228d3b1a0234b46c5848502e2254a022c05507c6356c6c68d3919fe34ac0e7837f0862036c0228199035d01ee0c18e650961001e00181b7095212fc4438675039e066412c80550c82036c1b18905050205640038e931b36416c11a840301f101e60c886b5041e0cca03bc64f151501ce07985348093390428683a7030e160490a813901a10036006804880230034008406f801a1742036c00d090501ae00683f680cb00340cb4061801a21fa02bc00d017d013e0068a608073003422b4035801a44ca012c00d0c19008e00e801f0a99000e01180030049008e02b8a27004600d408f802509c204b40274035806a009401180c10b222e4401c8bc32466163c03684fb179218840774039804a164451380c1006a00e4027c1e1151100e601285911722289c15f814d076600e42c783a308b628147d24035806a01dc0124035806a1fec0124035806a0094011804f00ae2a24060806d067e163c030827f1791015e2c88024809f00942c88bc2806b00942c881e1144d0096011804f006a01bc19f802500be1f2409988c50f790096060804f004a185c31887c70f220b82012c023009e00d429580250046013c01a833f00de015c59b8acf15122f2402f80830f8e1f4419783550e1e1cac1b28ee316090096027802500af) (ReplayFast.packedGroup 4 0x3e0048ed9001900260008007003200242eb800f069a05ac2c9400f801e002403780010032001c19685931b4e0abc1aa800100320d6c3148007002618ec14680a50d7a0192004c069000200640038005246e0d54004801b000a000400c9237097633c4197863f11c6074c6f180c280130104004803b04dd003e00380010032003c2c940138c5243b42c9400f800a189427c40018002188c0144001803a0034021800509f200740068005000204941c14001800a0074006802901aa01a400383a70086000400785d70cc20d64015907d012a126c09e8012801f00142db801d001a0c8c01480d500d2001c1d380430002178400780b30fce009488e80210622093a010c493006a15343d6400f800a16dc00680d50bc21724000804300d2001c1d38787001e032c0d98025012a126c009c0130c7900760148001000e001403484150c4a0be484d83b301aa02aa00dc01b0c4a012a00dc021161e2f5c4d68625173e1e145dc400f86462822006c00f0c4600140188839000e1644006801b00d20e9c2ea8033004900360078fe5001e13840078623000a00bc3f381b3000e0e9c0188591001a001400e402f801e188c0178007074e001401c801d81aa007201cc00f0c4600c42c8907d1886003600680128063003c0d284e1006100ce02783b88063)) (q (ReplayFast.packedGroup 3 0x40028014801300040028015001900060088069001200340078001000e0014020859305fa002c0238787041600dc20a84e510de3e12008c01300d200440008009000e00142c88419010e0a840f981e1151e007c540401383ca00460088013001e000400280170b2227e44dd894f004627da00bc00f0059004600480070022009c000803d0023004c0008007000a16441d3806914ce00444e38959145e0704042845b0036287c1e4801709960f1c830401b898618ec270880d0766068c64f401183d20042009c001000e01042c889c903d228d2007c009001a00041a48233001e4aec2eb86610cca18140d880ad0451) (q (ReplayFast.packedGroup 2 0xc006800b0b22001439d83b3000e01a4007c3a70055000e00580690b2200040038003067e0ecc17c814d02e5000e001800b0b220014007862500a1003e0f2800b000607a431289be800701a400784d11e92000a007c00500161644001847f00d204c44a584c70d61002e005800d0052006401e400b8052) (ReplayFast.packedGroup 1 0x2000c005859119e1000600580690b220004003833f0766053400740038006002c004814d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33909 : (runProg 6 (evenMask 217) (s33909,get4 s33909 0) p33909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h64 h68 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33909 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,Z7718,(R u1 Z4 1)⟩,⟨Z943,(R (R (R Z5129 u84 84) u100 100) u107 107),Z943,Z943⟩,⟨Z1883,(R Z6006 u68 68),Z1883,Z1883⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4322 u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u71 Z1175 71),(R Z5279 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z6426,Z2140,Z2140⟩,⟨Z3351,(R Z7131 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R Z4594 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5555 u107 107) u117 117),Z1461,Z1461⟩,⟨Z2405,(R Z6741 u68 68),Z2405,Z2405⟩,⟨Z3568,(R Z7302 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z684,(R Z4987 u117 117),Z684,Z684⟩,⟨(R u1 Z1674 1),(R Z5700 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2649 116),(R Z6848 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3754,Z7572,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4114,(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨Z1046,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1046,Z1046⟩,⟨(R (R u38 Z1948 38) u46 46),Z6082,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u57 Z3034 57),(R Z6994 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4387 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R Z5427 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,(R Z6542 u28 28),Z2186,Z2186⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z481 76),(R Z4643 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1530 126),(R (R Z5594 u100 100) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6761 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3613,Z7363,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R Z5031 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1718 38),Z5777,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2743,(R Z6869 u68 68),Z2743,Z2743⟩,⟨Z3803,Z7601,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4154 u84 84) u107 107),Z7787,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1104,Z5212,Z1104,Z1104⟩,⟨(R u71 Z2012 71),Z6186,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7030,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4478 u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1352,Z5471,Z1352,Z1352⟩,⟨Z2213,Z6614,Z2213,Z2213⟩,⟨Z3451,(R Z7199 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z576 76),(R Z4695 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1579 u63 63),Z5638,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2521 57),(R (R Z6789 u68 68) u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R Z7419 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z774,(R (R Z5064 u84 84) u107 107),Z774,Z774⟩,⟨Z1767,(R (R Z5812 u107 107) u117 117),Z1767,Z1767⟩,⟨(R (R Z2849 u56 56) u63 63),Z6892,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3841,(R Z7633 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z160,(R Z4206 u100 100),Z7823,Z160⟩,⟨(R u7 Z1139 7),(R Z5248 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2064 120),Z6278,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7074 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4508 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,Z5497,Z1377,Z1377⟩,⟨(R u76 Z2284 76),(R Z6719 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,(R Z7250 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4925 u100 100),Z625,Z625⟩,⟨Z1606,(R (R Z5675 u100 100) u107 107),Z1606,Z1606⟩,⟨Z2625,(R Z6824 u68 68),Z2625,Z2625⟩,⟨Z3710,(R Z7461 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R (R Z5103 u84 84) u100 100),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,⟨(R (R u120 Z2928 120) u128 128),Z6920,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3878,(R Z7690 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4083,Z7723,(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z5133 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6015 u68 68),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6966,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,(R Z4336 u107 107),Z284,Z284⟩,⟨Z1199,(R Z5286 u109 109),Z1199,Z1199⟩,⟨(R (R Z2159 u46 46) u58 58),Z6446,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,Z7145,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4607 u107 107) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5564 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2426 u63 63),(R Z6745 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3574,Z7324,Z3574,Z3574⟩⟩,⟨⟨Z696,(R Z4996 u100 100),Z696,Z696⟩,⟨(R u65 Z1692 65),(R Z5755 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z6852 u68 68),Z2665,Z2665⟩,⟨Z3760,Z7583,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4123 u84 84),(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R (R Z5167 u84 84) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z6118,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7002,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4404,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5445 u100 100) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2193,(R Z6554 u28 28),Z2193,Z2193⟩,⟨Z3418,Z7183,Z3418,Z3418⟩⟩,⟨⟨Z506,Z4651,Z506,Z506⟩,⟨(R u126 Z1542 126),Z5611,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2485,(R Z6768 u68 68),Z2485,Z2485⟩,⟨Z3618,Z7372,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R Z5789 u107 107) u109 109),Z1726,Z1726⟩,⟨(R u62 Z2777 62),(R Z6874 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,Z7609,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u84 84),Z7800,(R u65 Z66 65)⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6202,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7048,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4487 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R (R Z5477 u107 107) u117 117),Z1361,Z1361⟩,⟨Z2245,Z6639,Z2245,Z2245⟩,⟨Z3469,Z7223,Z3469,Z3469⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4716 u117 117),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u127 Z1583 127),Z5645,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2542 121),(R Z6809 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,(R Z7436 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z811,(R Z5068 u84 84),Z811,Z811⟩,⟨Z1773,(R Z5823 u109 109),Z1773,Z1773⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6896,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,⟨Z3860,(R Z7645 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4220 u107 107),Z7829,(R Z166 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5252 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z6314 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z7078 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z387,(R Z4559 u109 109),Z387,Z387⟩,⟨Z1388,(R Z5522 u100 100),Z1388,Z1388⟩,⟨Z2313,(R Z6724 u68 68),Z2313,Z2313⟩,⟨Z3521,Z7268,Z3521,Z3521⟩⟩,⟨⟨(R Z649 u109 109),(R Z4933 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5681 u100 100) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z6832 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,(R Z7467 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5109 u84 84),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1825,(R Z5954 u68 68),Z1825,Z1825⟩,⟨(R u57 Z2941 57),Z6924,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3903 u84 84),Z7698,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u107 107),(R Z7737 u28 28),(R u1 Z16 1)⟩,⟨(R u18 Z973 18),(R (R Z5149 u84 84) u109 109),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z1927 38),Z6031,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6976,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,Z4344,Z294,Z294⟩,⟨(R Z1207 u56 56),(R Z5294 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z6474,Z2164,Z2164⟩,⟨Z3375,Z7153,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z450 26),(R Z4616 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1484,Z5575,Z1484,Z1484⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6751 u68 68),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3593,(R Z7333 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z702 u80 80),(R Z5017 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5762 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6859 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3776,(R Z7590 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4134 u84 84),(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨(R u18 Z1077 18),(R (R Z5174 u84 84) u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u7 Z1990 7),Z6138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7010,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4416,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5449 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z6579,Z2200,Z2200⟩,⟨Z3427,(R Z7191 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z515 u12 12),(R Z4660 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1554,(R Z5618 u107 107),Z1554,Z1554⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6774 u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3642,Z7383,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z746 71),(R Z5047 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5794 u107 107) u109 109),Z1758,Z1758⟩,⟨(R u62 Z2790 62),(R Z6880 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3824,Z7615,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4174 u84 84) u117 117),Z7809,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u82 82),(R Z5227 u109 109),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2024,Z6230,Z2024,Z2024⟩,⟨(R u126 Z3208 126),Z7060,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4491 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,(R (R Z5484 u109 109) u117 117),Z1368,Z1368⟩,⟨Z2253,Z6675,Z2253,Z2253⟩,⟨Z3473,Z7232,Z3473,Z3473⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z4909 u84 84) u100 100),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R u127 Z1589 127),(R Z5665 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u18 Z2567 18),(R Z6813 u68 68),(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3677,(R Z7440 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5093 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5830 u109 109),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6901,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3864,Z7662,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4228,Z7845,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5268 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z6330 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z7101,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z396 1),Z4566,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,(R Z5526 u100 100),Z1392,Z1392⟩,⟨(R Z2320 u46 46),(R Z6730 u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3545,Z7278,Z3545,Z3545⟩⟩,⟨⟨Z653,Z4961,Z653,Z653⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5687 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2640 116),(R Z6838 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,(R Z7474 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z924,(R Z5117 u84 84),Z924,Z924⟩,⟨Z1833,(R (R Z5970 u68 68) u80 80),Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z6928,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3939 u107 107),Z7707,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4095,(R Z7744 u28 28),(R u65 Z20 65)⟩,⟨Z1025,(R Z5155 u84 84),Z1025,Z1025⟩,⟨(R u38 Z1934 38),Z6050,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z3021 57),Z6986,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4364,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨Z2177,Z6506,Z2177,Z2177⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z467 76),(R Z4631 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1496 u125 125),(R (R Z5589 u100 100) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2463,(R Z6757 u68 68),Z2463,Z2463⟩,⟨Z3608,(R Z7356 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5025 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5770 u117 117),Z1706,Z1706⟩,⟨Z2735,(R Z6864 u68 68),Z2735,Z2735⟩,⟨Z3786,(R Z7594 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4142 u84 84) u100 100),Z7772,(R u1 Z37 1)⟩,⟨(R u18 Z1083 18),(R Z5181 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u7 Z1996 7),Z6166,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3106 116),Z7017,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4439 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),Z5466,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2208,Z6602,Z2208,Z2208⟩,⟨Z3443,(R Z7195 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z522 76),(R Z4679 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1565,(R (R Z5628 u109 109) u117 117),Z1565,Z1565⟩,⟨(R u57 Z2509 57),(R (R Z6785 u68 68) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7415 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z761,(R Z5059 u84 84),Z761,Z761⟩,⟨(R Z1762 u100 100),(R (R Z5803 u107 107) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,Z7623,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),Z7818,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5235 u100 100),Z1129,Z1129⟩,⟨Z2035,(R Z6254 u28 28),Z2035,Z2035⟩,⟨(R u127 Z3255 127),Z7064,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4500 u100 100) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5490 u117 117),Z1373,Z1373⟩,⟨(R Z2264 u12 12),(R Z6714 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3498,Z7243,Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4915 u84 84),Z615,Z615⟩,⟨(R u127 Z1595 127),(R Z5670 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u116 Z2589 116),(R (R Z6819 u28 28) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3694,(R (R Z7449 u28 28) u80 80),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z856 65),(R Z5097 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z5841,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2914 120),Z6911,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3874,Z7669,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5273 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z415 65),Z4581,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1430 76),(R Z5547 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6735 u68 68),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3550,(R Z7298 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4977,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R Z5693 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2645 116),(R (R Z6843 u28 28) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,(R Z7479 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z938,(R Z5121 u84 84),Z938,Z938⟩,⟨(R Z1844 u52 52),(R (R Z5990 u28 28) u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2949 121),(R Z6939 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4052 u84 84),Z7713,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4067,Z7719,(R u1 Z5 1)⟩,⟨Z958,(R (R (R Z5130 u84 84) u100 100) u109 109),Z958,Z958⟩,⟨Z1885,(R Z6007 u68 68),Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6963,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4323 u100 100),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1182,(R (R Z5281 u107 107) u117 117),Z1182,Z1182⟩,⟨Z2145,Z6430,Z2145,Z2145⟩,⟨Z3352,(R Z7132 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z5557 u107 107),Z1464,Z1464⟩,⟨Z2406,(R Z6742 u68 68),Z2406,Z2406⟩,⟨Z3569,(R Z7303 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z686,(R Z4992 u100 100),Z686,Z686⟩,⟨(R u1 Z1675 1),(R (R Z5703 u100 100) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,(R Z6849 u68 68),Z2651,Z2651⟩,⟨Z3756,(R Z7578 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,(R Z7750 u28 28),(R u65 Z26 65)⟩,⟨Z1049,(R (R Z5163 u84 84) u107 107),Z1049,Z1049⟩,⟨(R (R u38 Z1949 38) u46 46),Z6086,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6995 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4391 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨Z2187,(R Z6543 u28 28),Z2187,Z2187⟩,⟨Z3413,(R Z7178 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z484,(R Z4644 u109 109),Z484,Z484⟩,⟨(R u126 Z1535 126),(R Z5596 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6763 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3614,Z7364,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5032 u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1723 38),(R Z5779 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2744,(R Z6870 u68 68),Z2744,Z2744⟩,⟨Z3805,Z7605,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4160 u84 84) u109 109),Z7797,(R u1 Z42 1)⟩,⟨Z1105,(R Z5213 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6190,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7037,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4483 u100 100) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R Z5474 u107 107),Z1355,Z1355⟩,⟨Z2242,Z6626,Z2242,Z2242⟩,⟨Z3454,(R Z7217 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z582 76),Z4702,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1580,(R Z5639 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2524 57),(R (R Z6792 u68 68) u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3658,(R Z7427 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5065 u84 84) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1768,(R Z5817 u109 109),Z1768,Z1768⟩,⟨(R (R Z2850 u56 56) u63 63),Z6893,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3854,Z7636,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4215,Z7824,(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5249 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),(R Z6298 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7075 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4554 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R Z5499 u117 117),Z1379,Z1379⟩,⟨(R u76 Z2287 76),(R Z6720 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3506,Z7262,Z3506,Z3506⟩⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨Z1614,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1614,Z1614⟩,⟨Z2629,(R Z6825 u68 68),Z2629,Z2629⟩,⟨Z3712,(R Z7463 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u18 Z877 18),(R (R Z5106 u84 84) u107 107),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1820,(R Z5858 u117 117),Z1820,Z1820⟩,⟨(R u57 Z2938 57),Z6921,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3879,(R Z7691 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4084,Z7724,(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6018 u68 68),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6967,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z285,(R Z4339 u109 109),Z285,Z285⟩,⟨Z1203,(R (R Z5288 u109 109) u117 117),Z1203,Z1203⟩,⟨(R Z2160 u58 58),(R Z6454 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩,⟨⟨Z436,(R (R Z4608 u107 107) u117 117),Z436,Z436⟩,⟨Z1475,Z5566,Z1475,Z1475⟩,⟨(R Z2427 u63 63),(R Z6747 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3579,Z7326,Z3579,Z3579⟩⟩,⟨⟨(R Z699 u80 80),(R Z4997 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5756 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6856 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3762,Z7584,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),(R Z7755 u28 28),(R u65 Z30 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),Z6122,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7003,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4407 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5446 u100 100) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z6558 u28 28),Z2194,Z2194⟩,⟨Z3422,Z7184,Z3422,Z3422⟩⟩,⟨⟨Z509,Z4654,Z509,Z509⟩,⟨(R u126 Z1546 126),Z5612,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2491,(R Z6771 u68 68),Z2491,Z2491⟩,⟨Z3619,Z7373,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),Z5042,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1729 38),(R (R Z5790 u107 107) u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6875 u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3818,Z7612,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4167 u84 84),Z7802,(R u65 Z68 65)⟩,⟨Z1118,(R Z5218 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6206,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),Z7055,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4488 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5479 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,Z6650,Z2247,Z2247⟩,⟨Z3470,Z7224,Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4904 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1585,(R Z5648 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2548 121),(R Z6810 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7437 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R Z5069 u84 84) u117 117),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1777,(R (R Z5824 u109 109) u117 117),Z1777,Z1777⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6897,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,⟨Z3861,(R Z7646 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R Z4223 u109 109),Z7831,Z194⟩,⟨(R u7 Z1148 7),(R Z5253 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z6318 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R Z4560 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5523 u100 100) u107 107),Z1389,Z1389⟩,⟨(R Z2316 u46 46),(R Z6725 u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3522,Z7273,Z3522,Z3522⟩⟩,⟨⟨(R Z650 u109 109),Z4935,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1633,(R (R Z5682 u100 100) u109 109),Z1633,Z1633⟩,⟨(R Z2635 u52 52),(R Z6833 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3718,(R Z7468 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u18 Z887 18),(R (R Z5111 u84 84) u117 117),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1827,(R Z5958 u68 68),Z1827,Z1827⟩,⟨(R u57 Z2942 57),Z6925,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3923,Z7699,Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4091 u109 109),(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨Z976,(R Z5150 u84 84),Z976,Z976⟩,⟨(R u38 Z1928 38),Z6034,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4346,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1210,Z5296,Z1210,Z1210⟩,⟨Z2167,Z6478,Z2167,Z2167⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨(R u26 Z459 26),(R Z4623 u109 109),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1485,Z5579,Z1485,Z1485⟩,⟨Z2454,(R Z6753 u68 68),Z2454,Z2454⟩,⟨Z3595,Z7337,Z3595,Z3595⟩⟩,⟨⟨Z703,(R (R Z5021 u107 107) u109 109),Z703,Z703⟩,⟨(R u65 Z1701 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6860 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3778,(R Z7591 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u84 84),(R Z7762 u28 28),(R u65 Z34 65)⟩,⟨Z1079,(R Z5176 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6142,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7011,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4422 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5450 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6582,Z2204,Z2204⟩,⟨Z3428,(R (R Z7192 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1558,(R (R Z5621 u107 107) u117 117),Z1558,Z1558⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6775 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3644,Z7385,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),Z5049,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5796 u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6884,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3825,Z7617,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4176 u84 84) u117 117),Z7811,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,Z5229,Z1126,Z1126⟩,⟨Z2030,(R Z6234 u80 80),Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z7061,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4492 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5486 u109 109),Z1369,Z1369⟩,⟨Z2254,Z6678,Z2254,Z2254⟩,⟨Z3488,Z7240,Z3488,Z3488⟩⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨Z1591,(R Z5666 u100 100),Z1591,Z1591⟩,⟨(R u18 Z2570 18),(R Z6814 u68 68),(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3689,(R (R Z7445 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5094 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5833 u109 109) u117 117),Z1790,Z1790⟩,⟨(R u120 Z2907 120),(R Z6902 u80 80),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3866,Z7663,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5269 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R Z6334 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3324,Z7102,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z398 1),Z4567,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5527 u100 100),Z1393,Z1393⟩,⟨(R u126 Z2386 126),(R Z6731 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z7283,Z3546,Z3546⟩⟩,⟨⟨Z654,(R Z4962 u117 117),Z654,Z654⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5688 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2642 116),(R (R Z6840 u28 28) u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,(R Z7475 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z926,(R (R Z5118 u84 84) u107 107),Z926,Z926⟩,⟨Z1836,(R Z5978 u68 68),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z6933 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3947,Z7708,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R Z7745 u28 28),(R u65 Z21 65)⟩,⟨Z1028,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1028,Z1028⟩,⟨(R u38 Z1936 38),(R Z6062 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3022 57),Z6987,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4374 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),(R Z5303 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,(R Z6534 u28 28),Z2180,Z2180⟩,⟨Z3386,Z7163,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4635 u109 109) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1497 u125 125),(R Z5591 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,(R Z6758 u68 68),Z2472,Z2472⟩,⟨Z3609,(R Z7357 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),(R Z5027 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5772,Z1712,Z1712⟩,⟨Z2738,(R Z6865 u68 68),Z2738,Z2738⟩,⟨Z3789,(R Z7596 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4144 u84 84) u100 100),Z7777,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1086,(R Z5185 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z6170,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3117 116),Z7018,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4447,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5467,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2209,Z6606,Z2209,Z2209⟩,⟨Z3445,(R Z7196 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z525 76),(R Z4680 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1574,(R Z5630 u109 109),Z1574,Z1574⟩,⟨(R u57 Z2512 57),(R (R Z6786 u68 68) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7416 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z762,(R Z5060 u84 84),Z762,Z762⟩,⟨(R Z1763 u102 102),(R Z5805 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2825,Z6889,Z2825,Z2825⟩,⟨Z3837,Z7624,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4196,Z7819,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5238 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2041 38),Z6258,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3256 127),(R Z7069 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4505 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,Z5492,Z1374,Z1374⟩,⟨(R Z2267 u12 12),(R Z6715 u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩,⟨⟨Z620,(R (R Z4917 u84 84) u117 117),Z620,Z620⟩,⟨(R u127 Z1597 127),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2598 116),(R Z6821 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3696,(R Z7453 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5098 u84 84) u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5843 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6912,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3875,Z7672,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6411 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z7121,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),Z4583,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),Z5549,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,(R Z6737 u68 68),Z2401,Z2401⟩,⟨Z3563,(R Z7299 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4982 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5694 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2646 116),(R (R Z6844 u28 28) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,(R Z7485 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z940,(R (R Z5123 u84 84) u117 117),Z940,Z940⟩,⟨Z1871,(R Z5994 u68 68),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z6940 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4054,Z7714,Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4074 u100 100),Z7720,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z5131 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z6010 u68 68),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6964,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u38 Z267 38),Z4332,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1187,(R Z5283 u107 107),Z1187,Z1187⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨Z3353,Z7138,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R Z4602 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5560 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2408,(R Z6743 u68 68),Z2408,Z2408⟩,⟨Z3570,Z7320,Z3570,Z3570⟩⟩,⟨⟨Z687,(R (R Z4993 u100 100) u107 107),Z687,Z687⟩,⟨Z1680,(R (R Z5753 u107 107) u109 109),Z1680,Z1680⟩,⟨Z2656,(R Z6850 u68 68),Z2656,Z2656⟩,⟨Z3757,Z7581,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4116,(R Z7751 u28 28),(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5165 u84 84) u109 109),Z1054,Z1054⟩,⟨(R (R u38 Z1950 38) u46 46),Z6098,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u121 Z3048 121),(R Z6996 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4399,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5433,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2188,(R Z6546 u28 28),Z2188,Z2188⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩,⟨⟨(R Z491 u90 90),Z4649,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),(R Z5608 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2481,(R (R Z6764 u68 68) u80 80),Z2481,Z2481⟩,⟨Z3615,Z7366,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R Z5034 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1724 38),Z5781,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2745,(R Z6871 u68 68),Z2745,Z2745⟩,⟨Z3806,Z7607,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4162 u84 84),Z7798,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1110,(R Z5214 u109 109),Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z6194 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),Z7045,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4485 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5475 u107 107),Z1358,Z1358⟩,⟨Z2243,Z6634,Z2243,Z2243⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z588 76),Z4704,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1581,Z5641,Z1581,Z1581⟩,⟨(R u57 Z2525 57),(R Z6807 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3661,(R Z7428 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R Z780 u12 12),(R Z5066 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1770,(R (R Z5819 u109 109) u117 117),Z1770,Z1770⟩,⟨(R Z2851 u63 63),Z6894,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3858,Z7637,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4216,Z7826,(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5250 u100 100) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6302 u80 80),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7076 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4555 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6721 u28 28) u68 68),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩,⟨⟨Z646,(R Z4928 u107 107),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5678 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R (R Z6829 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3713,(R Z7464 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R (R Z5107 u84 84) u109 109),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1822,(R Z5864 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,(R Z7693 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4086 u107 107),Z7727,(R u1 Z14 1)⟩,⟨Z969,(R (R Z5136 u84 84) u100 100),Z969,Z969⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6026 u68 68),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6972 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z287,(R Z4340 u109 109),Z287,Z287⟩,⟨(R Z1205 u56 56),(R Z5290 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6466,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4614 u107 107),Z440,Z440⟩,⟨Z1476,Z5570,Z1476,Z1476⟩,⟨(R u127 Z2435 127),(R Z6748 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3589,Z7328,Z3589,Z3589⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4998 u100 100) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5757 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),(R Z6857 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3763,(R Z7588 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4130 u84 84),(R Z7758 u28 28),(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),(R (R Z5170 u84 84) u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7004,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4408 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R Z5447 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,(R Z6566 u28 28),Z2196,Z2196⟩,⟨Z3424,Z7185,Z3424,Z3424⟩⟩,⟨⟨Z512,(R Z4658 u117 117),Z512,Z512⟩,⟨(R Z1547 u90 90),(R Z5613 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2501 u128 128),(R Z6772 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3620,Z7378,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R Z5043 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1730 38),(R (R Z5791 u107 107) u109 109),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u62 Z2781 62),(R Z6877 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3821,Z7613,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u84 84),Z7803,(R u65 Z70 65)⟩,⟨(R Z1123 u82 82),Z5220,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u71 Z2022 71),Z6214,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),(R Z7058 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,(R Z4489 u100 100),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5481 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,⟨Z3471,(R Z7228 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4906 u84 84),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u127 Z1586 127),(R (R Z5663 u100 100) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2556 u117 117),(R Z6811 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3672,(R Z7438 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5071 u84 84),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1779,(R Z5826 u109 109),Z1779,Z1779⟩,⟨(R u127 Z2868 127),Z6898,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3862,Z7654,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4224 u109 109),Z7834,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z6322 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,Z7099,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R (R Z5524 u100 100) u109 109),Z1390,Z1390⟩,⟨(R Z2318 u46 46),(R Z6726 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3524,Z7274,Z3524,Z3524⟩⟩,⟨⟨(R Z651 u109 109),(R Z4954 u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1637,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1637,Z1637⟩,⟨(R Z2637 u52 52),(R Z6834 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3719,(R Z7469 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z919,(R Z5113 u84 84),Z919,Z919⟩,⟨Z1829,(R Z5962 u68 68),Z1829,Z1829⟩,⟨(R u57 Z2943 57),Z6926,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3927 u100 100),Z7705,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u109 109),(R Z7742 u28 28),(R u1 Z18 1)⟩,⟨(R u18 Z982 18),(R Z5151 u84 84),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u38 Z1930 38),(R Z6042 u80 80),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3018,Z6984,Z3018,Z3018⟩⟩,⟨⟨(R Z296 u102 102),Z4350,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1212 120),Z5298,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,Z6490,Z2171,Z2171⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩,⟨⟨(R u26 Z460 26),(R Z4625 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1487,(R Z5582 u117 117),Z1487,Z1487⟩,⟨Z2459,(R (R Z6754 u28 28) u68 68),Z2459,Z2459⟩,⟨Z3596,Z7347,Z3596,Z3596⟩⟩,⟨⟨(R Z704 u80 80),(R Z5023 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5766 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,(R Z6862 u68 68),Z2729,Z2729⟩,⟨Z3780,(R Z7592 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4138 u84 84),(R Z7763 u28 28),Z35⟩,⟨Z1080,(R Z5178 u84 84),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z6146,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7012,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4423 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5452 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z6586,Z2206,Z2206⟩,⟨Z3430,(R Z7193 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z519,Z4667,Z519,Z519⟩,⟨Z1559,(R Z5623 u107 107),Z1559,Z1559⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6780 u68 68) u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3645,Z7387,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R Z5052 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5798 u107 107) u117 117),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6885,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3830,Z7618,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4182 u84 84),Z7812,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u82 82),(R Z5231 u117 117),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u38 Z2031 38),Z6242,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7062,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4494 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,Z5488,Z1370,Z1370⟩,⟨Z2256,Z6686,Z2256,Z2256⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩,⟨⟨Z609,(R (R Z4912 u84 84) u107 107),Z609,Z609⟩,⟨(R u127 Z1592 127),(R Z5667 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u18 Z2579 18),(R Z6817 u68 68),(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3691,(R (R Z7446 u28 28) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R Z5095 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5838,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6909,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3868,Z7667,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4236,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5270,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R Z6346 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),Z4570,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u76 Z1426 76),(R (R Z5528 u100 100) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),(R Z6732 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z7294 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z4970 u107 107),Z657,Z657⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5689 u100 100) u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2643 116),(R (R Z6841 u28 28) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,(R Z7476 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z928,(R (R Z5119 u84 84) u109 109),Z928,Z928⟩,⟨(R Z1839 u52 52),(R Z5982 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2947 57),(R Z6937 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4050 u84 84),Z7709,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u117 117),(R Z7747 u28 28),(R u65 Z22 65)⟩,⟨Z1032,(R (R Z5158 u84 84) u107 107),Z1032,Z1032⟩,⟨(R u38 Z1937 38),Z6074,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3032 57),Z6988,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4375 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1224 120),Z5305,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,(R Z6538 u28 28),Z2183,Z2183⟩,⟨Z3388,Z7167,Z3388,Z3388⟩⟩,⟨⟨Z473,(R (R Z4636 u109 109) u117 117),Z473,Z473⟩,⟨(R Z1498 u125 125),(R Z5592 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6759 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,(R Z7359 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),(R Z5029 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 Z1713 38),Z5774,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2740,(R Z6866 u68 68),Z2740,Z2740⟩,⟨Z3792,Z7598,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u84 84),Z7778,(R u1 Z39 1)⟩,⟨(R u18 Z1088 18),(R (R Z5188 u84 84) u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u71 Z2007 71),(R Z6174 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u128 128),Z7026,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4456 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5468,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6610,Z2210,Z2210⟩,⟨Z3446,(R Z7197 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z545 u107 107),Z4687,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1577 u63 63),(R Z5634 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2515 57),(R (R Z6787 u68 68) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3653,(R Z7417 u80 80),Z3653,Z3653⟩⟩,⟨⟨Z768,(R (R Z5061 u84 84) u100 100),Z768,Z768⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5807 u107 107) u117 117),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2838,Z6890,Z2838,Z2838⟩,⟨Z3839,Z7627,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4199,Z7820,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2045 38),Z6262,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3257 127),(R (R Z7072 u28 28) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4506 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2280,(R (R Z6716 u68 68) u80 80),Z2280,Z2280⟩,⟨Z3501,Z7245,Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4919 u84 84),Z621,Z621⟩,⟨(R u127 Z1598 127),(R (R Z5673 u100 100) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2611 u82 82),(R Z6822 u68 68),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3707,(R Z7454 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u26 (R u18 Z869 18) 26),(R Z5100 u84 84),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5845,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6913,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3876,Z7675,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,Z4316,Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5277 u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6418,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4591 u107 107) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5552 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,(R Z6739 u68 68),Z2402,Z2402⟩,⟨Z3564,(R Z7300 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4983 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5696 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2647 116),(R (R Z6845 u28 28) u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3741,(R Z7568 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z941,(R Z5125 u84 84),Z941,Z941⟩,⟨(R u38 Z1874 38),(R Z5998 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2952 121),(R Z6941 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4056,Z7715,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4082,Z7722,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5132 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6014 u68 68),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4334 u107 107),Z268,Z268⟩,⟨Z1193,(R Z5285 u109 109),Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),Z6438,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,Z7139,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R Z4604 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R Z5562 u109 109) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2425 u63 63),(R Z6744 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z695,(R Z4995 u100 100),Z695,Z695⟩,⟨(R u65 Z1689 65),(R Z5754 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6851 u68 68),Z2658,Z2658⟩,⟨Z3759,Z7582,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4122 u84 84),(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨Z1070,(R (R Z5166 u84 84) u109 109),Z1070,Z1070⟩,⟨Z1977,(R Z6110 u80 80),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6997 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4400,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5444 u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2191,(R Z6550 u28 28),Z2191,Z2191⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩,⟨⟨Z493,Z4650,Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5609 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2482,(R Z6767 u68 68),Z2482,Z2482⟩,⟨Z3616,Z7370,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),(R Z5038 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1725 38),(R Z5784 u117 117),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2772,(R Z6873 u68 68),Z2772,Z2772⟩,⟨Z3808,Z7608,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4163 u84 84),Z7799,(R u1 Z44 1)⟩,⟨Z1112,Z5215,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6198,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7046,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4486 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R Z5476 u107 107),Z1359,Z1359⟩,⟨Z2244,Z6638,Z2244,Z2244⟩,⟨Z3458,Z7222,Z3458,Z3458⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4715 u117 117),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1582,(R Z5643 u117 117),Z1582,Z1582⟩,⟨(R u121 Z2541 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R Z7434 u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R Z783 u12 12),(R Z5067 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1771,(R Z5821 u109 109),Z1771,Z1771⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6895,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,⟨Z3859,Z7639,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z164,(R Z4218 u107 107),Z7827,Z164⟩,⟨(R u7 Z1145 7),(R Z5251 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R Z6310 u28 28) u80 80),Z2083,Z2083⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7077 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4556 u107 107),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1386,(R Z5504 u117 117),Z1386,Z1386⟩,⟨Z2310,(R Z6723 u68 68),Z2310,Z2310⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩,⟨⟨(R Z647 u109 109),Z4931,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5680 u100 100) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R Z6831 u68 68),Z2633,Z2633⟩,⟨Z3715,(R Z7465 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u26 (R u18 Z881 18) 26),(R Z5108 u84 84),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨Z1823,(R Z5915 u28 28),Z1823,Z1823⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3899,(R Z7696 u28 28),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u107 107),(R Z7735 u28 28),(R u1 Z15 1)⟩,⟨(R u18 Z971 18),(R (R Z5148 u84 84) u107 107),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u38 Z1925 38),Z6030,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6975,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,Z4342,Z290,Z290⟩,⟨(R Z1206 u56 56),Z5292,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6471,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z7149,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z446 26),(R Z4615 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1481,(R Z5573 u117 117),Z1481,Z1481⟩,⟨(R u127 Z2437 127),(R (R Z6749 u68 68) u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3591,Z7332,Z3591,Z3591⟩⟩,⟨⟨(R Z701 u80 80),(R Z5000 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5759 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6858 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3775,(R Z7589 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R Z7759 u28 28),(R u65 Z32 65)⟩,⟨Z1076,(R Z5172 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6134,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7009,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4415,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5448 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6574,Z2198,Z2198⟩,⟨Z3425,(R Z7189 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z514 u12 12),(R Z4659 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6773 u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3627,Z7379,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1746,Z1746⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6878 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3823,Z7614,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4172 u84 84),Z7808,Z88⟩,⟨(R Z1124 u82 82),(R Z5226 u107 107),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u71 Z2023 71),Z6218,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z7059,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4490 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5482 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z6674,Z2250,Z2250⟩,⟨Z3472,Z7231,Z3472,Z3472⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z4908 u84 84),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u127 Z1588 127),(R (R Z5664 u100 100) u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2560,(R Z6812 u68 68),Z2560,Z2560⟩,⟨Z3675,(R Z7439 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5090 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R (R Z5828 u109 109) u117 117),Z1787,Z1787⟩,⟨(R u127 Z2869 127),Z6900,(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z3863,Z7660,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4226,Z7843,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5256 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),(R Z6326 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z395 1),Z4565,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1391,(R Z5525 u100 100),Z1391,Z1391⟩,⟨(R Z2319 u46 46),(R Z6727 u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3525,Z7275,Z3525,Z3525⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨Z1643,(R (R Z5685 u100 100) u109 109),Z1643,Z1643⟩,⟨(R Z2638 u52 52),(R Z6835 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3722,(R Z7470 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z922,(R (R Z5115 u84 84) u100 100),Z922,Z922⟩,⟨Z1831,(R Z5966 u68 68),Z1831,Z1831⟩,⟨(R u57 Z2944 57),Z6927,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3935,Z7706,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R Z7743 u28 28),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5153 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u38 Z1931 38),(R Z6043 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3020 57),Z6985,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4356 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1217 120),(R Z5299 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2173,Z6502,Z2173,Z2173⟩,⟨Z3384,Z7157,Z3384,Z3384⟩⟩,⟨⟨(R Z462 u12 12),(R Z4627 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1495 u125 125),(R Z5588 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2461,(R Z6756 u68 68),Z2461,Z2461⟩,⟨Z3606,Z7349,Z3606,Z3606⟩⟩,⟨⟨Z705,(R Z5024 u107 107),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5768,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,(R Z6863 u68 68),Z2732,Z2732⟩,⟨Z3782,(R Z7593 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4139 u84 84),Z7769,(R u1 Z36 1)⟩,⟨(R u18 Z1082 18),(R (R Z5179 u84 84) u117 117),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u7 Z1995 7),Z6150,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3105 116),Z7016,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4431,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5464 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6598,Z2207,Z2207⟩,⟨Z3441,(R Z7194 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z520 76),Z4674,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1564,(R Z5626 u109 109),Z1564,Z1564⟩,⟨Z2507,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2507,Z2507⟩,⟨Z3647,(R (R Z7413 u28 28) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R Z5058 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5800 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6886 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3833,Z7622,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4183 u84 84),Z7814,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u82 82),Z5233,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u38 Z2032 38),Z6246,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3254 127),Z7063,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4498 u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z5489,Z1372,Z1372⟩,⟨Z2259,(R Z6713 u68 68),Z2259,Z2259⟩,⟨Z3495,Z7242,Z3495,Z3495⟩⟩,⟨⟨Z612,(R (R Z4913 u84 84) u109 109),Z612,Z612⟩,⟨(R u127 Z1594 127),(R (R Z5668 u100 100) u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6818 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3692,(R (R Z7447 u28 28) u80 80),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R Z5096 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5839 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6910,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3873,Z7668,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z6402,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3327,Z7113,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z405 1),(R Z4575 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1427,(R Z5530 u100 100),Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R (R Z6733 u68 68) u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,(R Z7295 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z663,(R Z4975 u117 117),Z663,Z663⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5691 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2644 116),(R (R Z6842 u28 28) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3737,(R Z7478 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z935,(R Z5120 u84 84),Z935,Z935⟩,⟨(R Z1842 u52 52),(R Z5986 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6938 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4051 u84 84),Z7712,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),(R Z7748 u28 28),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z5159 u84 84) u107 107),Z1044,Z1044⟩,⟨(R (R u38 Z1945 38) u46 46),Z6075,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u57 Z3033 57),(R Z6993 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4383,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),(R Z5308 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,(R Z6539 u28 28),Z2185,Z2185⟩,⟨Z3390,(R Z7173 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z479 76),(R Z4641 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1499 u125 125),(R Z5593 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6760 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,(R Z7361 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z714 7),(R Z5030 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1717 38),(R Z5775 u117 117),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2741,(R Z6868 u68 68),Z2741,Z2741⟩,⟨Z3801,Z7599,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4151 u84 84),Z7782,(R u1 Z40 1)⟩,⟨(R u18 Z1095 18),(R Z5210 u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u71 Z2010 71),Z6182,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7028,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4474 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z5469 u117 117),Z1341,Z1341⟩,⟨Z2212,Z6611,Z2212,Z2212⟩,⟨Z3447,(R Z7198 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z575 76),Z4688,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1578 u63 63),Z5636,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2518 57),(R (R Z6788 u68 68) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,(R Z7418 u80 80),Z3654,Z3654⟩⟩,⟨⟨Z773,(R Z5063 u84 84),Z773,Z773⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨(R Z2848 u56 56),(R Z6891 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3840,Z7629,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z157,Z4200,Z7822,Z157⟩,⟨(R u7 Z1137 7),(R Z5243 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6274,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7073 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4507 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z5495 u117 117),Z1376,Z1376⟩,⟨(R u76 Z2281 76),(R Z6718 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3503,(R Z7249 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z623,Z4922,Z623,Z623⟩,⟨Z1600,(R (R Z5674 u100 100) u107 107),Z1600,Z1600⟩,⟨Z2613,(R Z6823 u68 68),Z2613,Z2613⟩,⟨Z3708,(R Z7455 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R Z5102 u84 84),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R Z1817 u107 107),(R Z5848 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6919,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3877,(R Z7689 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z261,(R Z4321 u100 100),Z261,Z261⟩,⟨(R u71 Z1174 71),(R Z5278 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4592 u107 107) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5553 u107 107),Z1447,Z1447⟩,⟨Z2403,(R Z6740 u68 68),Z2403,Z2403⟩,⟨Z3566,(R Z7301 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5698 u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2648 116),(R (R Z6847 u28 28) u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3753,Z7571,Z3753,Z3753⟩⟩,⟨⟨Z942,(R (R Z5128 u84 84) u100 100),Z942,Z942⟩,⟨(R u38 Z1879 38),(R Z6002 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2953 121),(R Z6942 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4063,Z7717,Z4063,Z4063⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33909 ok33909)
