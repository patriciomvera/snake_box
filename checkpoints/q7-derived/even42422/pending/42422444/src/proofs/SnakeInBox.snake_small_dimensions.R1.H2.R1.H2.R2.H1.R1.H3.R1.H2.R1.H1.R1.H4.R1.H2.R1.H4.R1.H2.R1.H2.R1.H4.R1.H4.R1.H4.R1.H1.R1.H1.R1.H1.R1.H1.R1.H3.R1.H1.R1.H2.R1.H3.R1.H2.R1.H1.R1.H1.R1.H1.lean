import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517818) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 12214599734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400518164) (lf 101165136265224) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1148555360443678910) (lf 909828290939273254) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1400971) (lf 704536) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 139653278580836) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 7305577262904345001996) (lf 6241869853) (lf 6241869853)) (lf 3244337)) (node (node (lf 46731190542357) (lf 9371810766343270563868) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356162593) (lf 105558888218688) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 7305658332095684329492) (lf 127008828350631) (lf 127008828350631)) (lf 3539301)) (node (node (lf 6936696433977169445004) (lf 136347495694376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12101460469257547055112) (lf 1035953265466703958) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023603) (lf 891813891624452122) (lf 2023603) (lf 2023603)) (lf 85770967253020))) (node (node (node (lf 1204359) (lf 139647037456456) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 17046683706) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12618104419557713788998) (lf 101166075904008) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195149) (lf 972878685991010346) (lf 3195149) (lf 3195149))) (node (node (lf 385055) (lf 116554004594712) (lf 385055) (lf 385055)) (node (lf 135802102669463) (lf 981884780365283382) (lf 135802102669463) (lf 135802102669463)) (node (lf 17047437518) (lf 7231844329804901122060) (lf 17047437518) (lf 17047437518)) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 1116978477548699676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 981901273039798344) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 828747003898052630) (lf 131407411765419) (lf 131407411765419)) (lf 3424627)) (node (node (lf 53330676293657) (lf 819749694074175532) (lf 53330676293657) (lf 53330676293657)) (node (lf 7315480645) (lf 9372063008604333998182) (lf 7315480645) (lf 7315480645)) (node (lf 8121147495) (lf 936849888300892192) (lf 8121147495) (lf 8121147495)) (lf 9328607272))) (node (node (node (lf 2483134469) (lf 125353386082400) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 15435874376) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287332377) (lf 108856349163528) (lf 53332287332377) (lf 53332287332377)) (node (lf 3424537) (lf 891817192172601406) (lf 3424537) (lf 3424537))) (node (node (lf 2214731789) (lf 1116978477548240924) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 9150566945342316298294) (lf 16644513974) (lf 16644513974)) (node (lf 15772475619) (lf 972854491231944716) (lf 15772475619) (lf 15772475619)) (lf 3195211)) (node (node (lf 10330573015638421438472) (lf 12885426216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 6778691653) (lf 1053962166686400584) (lf 6778691653) (lf 6778691653)) (node (lf 13503584176538449985582) (lf 828753600967917590) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473789)) (node (node (lf 11476983971) (lf 8486367059599694495788) (lf 11476983971) (lf 11476983971)) (node (lf 14027448523) (lf 101165808181280) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7305676355290286866468) (lf 2039929) (lf 2039929)) (lf 1026915282369413164))) (node (node (node (lf 1630343) (lf 1026906483658555416) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 16643981398) (lf 7449468967) (lf 7449468967)) (node (lf 12765696388745191374922) (lf 972886377069330440) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227943) (lf 1071975470918910040) (lf 3227943) (lf 3227943))) (node (node (lf 3422724115) (lf 139648446742556) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956063) (lf 136347495497786) (lf 69823350956063) (lf 69823350956063)) (node (lf 56631493189671) (lf 7674521155976508391444) (lf 56631493189671) (lf 56631493189671)) (lf 3539287)) (node (node (lf 15944730714125) (lf 105557411708968) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263053914246) (lf 116554675699796) (lf 113263053914246) (lf 113263053914246)) (node (lf 1949904) (lf 7674737329858134196246) (lf 1949904) (lf 1949904)) (lf 9060024344)) (node (node (lf 1026915284114751620) (lf 1116987273641721900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027440272) (lf 720652908340805640) (lf 14027440272) (lf 14027440272)) (node (lf 893021) (lf 1071957877390688292) (lf 893021) (lf 893021)) (lf 1138784)))) (node (node (node (node (lf 155659) (lf 136348770959418) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 136351656640566) (lf 26940786647049) (lf 26940786647049)) (node (lf 117112149942421) (lf 972859988789870600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7305766428382346068006) (lf 3227907) (lf 3227907))) (node (node (lf 3020136461) (lf 15704342552) (lf 3020136461) (lf 3020136461)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 761941) (lf 8781316788803793485836) (lf 761941) (lf 761941)) (lf 3408183)) (node (node (lf 117108525670533) (lf 1035913683047874588) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421881) (lf 9371900858127027437632) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892581) (lf 891794094777827348) (lf 1892581) (lf 1892581)) (lf 3359083)) (node (node (lf 8117414155484147122316) (lf 11543199788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7181393995) (lf 1026940568519573594) (lf 7181393995) (lf 7181393995)) (node (lf 1859795) (lf 7231862355198526914592) (lf 1859795) (lf 1859795)) (lf 85770967449628))) (node (node (node (lf 1335435) (lf 1026937272601968724) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 119859653066816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348821) (lf 909817289648668680) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 108863999754288) (lf 3211535) (lf 3211535))) (node (node (lf 1187979) (lf 6443155480) (lf 1187979) (lf 1187979)) (node (lf 135802505322663) (lf 1053942375476953142) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401323032608) (lf 7305649320498383061004) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3547567)) (node (node (lf 18143619768341) (lf 11543085096) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1053958868151468104) (lf 13624729795) (lf 13624729795)) (node (lf 1126030764498567338) (lf 828750302432985110) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408249)) (node (node (lf 10805805200) (lf 94562832302124) (lf 10805805200) (lf 10805805200)) (node (lf 6241787917) (lf 114357464334344) (lf 6241787917) (lf 6241787917)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663)) (lf 119855827861544))) (node (node (node (lf 11074117765) (lf 128652189450336) (lf 11074117765) (lf 11074117765)) (node (lf 103365704237196) (lf 119860995244116) (lf 103365704237196) (lf 103365704237196)) (node (lf 53332287234073) (lf 107764488110088) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 891820490707484740) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 32439015923739) (lf 9150620988537844842550) (lf 32439015923739) (lf 32439015923739)) (node (lf 8634112179769926238370) (lf 909828289194442764) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490125)) (node (node (lf 85231410240267290920763402) (lf 14630469672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 116561454579844) (lf 128649974775880) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114718443) (lf 828755799991205910) (lf 17114718443) (lf 17114718443)) (lf 3383707)) (node (node (lf 15235113123) (lf 954857684640268332) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 101166210834470) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 101166076002340) (lf 206716307144792) (lf 206716307144792)) (lf 12214951990))) (node (node (node (lf 40134926082057) (lf 327704) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (node (lf 14832853147) (lf 972891874627551240) (lf 14832853147) (lf 14832853147)) (node (lf 3408169) (lf 7674737355146901635140) (lf 3408169) (lf 3408169))) (node (node (lf 5570224147) (lf 7822239228152575868956) (lf 5570224147) (lf 5570224147)) (node (lf 96111964126363120197550110) (lf 1117009263874179130) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219110) (lf 7231817312605183361044) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755)) (node (node (lf 103914654638235) (lf 105559559241768) (lf 103914654638235) (lf 103914654638235)) (node (lf 1035941177349128326) (lf 9371927890719907987540) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 6051252716781923729434) (lf 974899) (lf 974899)) (lf 100064618266648)) (node (node (lf 30239724216359) (lf 9371972904725949218860) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 675621309442588680) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 7969885242734605287460) (lf 2007261) (lf 2007261)) (lf 16644137080)))) (node (node (node (node (lf 548883) (lf 1035933476472012864) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 14227767354) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 972862187813158920) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 7969885243834116915238) (lf 3547567) (lf 3547567))) (node (node (lf 6346382602072256233604) (lf 4832313368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 954863182198292534) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (lf 3440955)) (node (node (lf 116558232961156) (lf 9150539909450900865052) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118368) (lf 1053947873035288640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16644882660) (lf 891813891221798932) (lf 16644882660) (lf 16644882660)) (lf 3162479)) (node (node (lf 4228128799) (lf 11543429164) (lf 4228128799) (lf 4228128799)) (node (lf 129207314768067) (lf 9371999951612480929882) (lf 129207314768067) (lf 129207314768067)) (node (lf 991349) (lf 7674593220167616217120) (lf 991349) (lf 991349)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 9060483158) (lf 1597603) (lf 1597603)) (node (lf 59926672416811) (lf 128655746220096) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348809) (lf 101166210138120) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 130854232637488) (lf 3326223) (lf 3326223))) (node (node (lf 1433739) (lf 128649974775832) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 8486457137089800208438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 7969741114352389636108) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 48930482233367) (lf 94564442800168) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 6443155528) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 6272631657866327261206) (lf 893035) (lf 893035)) (lf 3506553)) (node (node (lf 1335331) (lf 1035922479140782124) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802430476) (lf 666609718919331852) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986667575) (lf 6272640672762163413028) (lf 7986667575) (lf 7986667575)) (lf 136348502523944))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 128657088397396) (lf 3288719403) (lf 3288719403)) (node (lf 1777876) (lf 118759604551688) (lf 1777876) (lf 1777876)) (node (lf 3211553) (lf 1071964475802632260) (lf 3211553) (lf 3211553))) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 105558888153146) (lf 12953559213) (lf 12953559213)) (node (lf 13134604253569890156580) (lf 7969849200743446724620) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391829)) (node (node (lf 85772310036618) (lf 15704342568) (lf 85772310036618) (lf 85772310036618)) (node (lf 125358554259588) (lf 1053967664244621384) (lf 125358554259588) (lf 125358554259588)) (node (lf 17114718415) (lf 891813891356016662) (lf 17114718415) (lf 17114718415)) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 1116987273641525292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 108864000188486) (lf 16040714439) (lf 16040714439)) (node (lf 1040507) (lf 936838887815643172) (lf 1040507) (lf 1040507)) (lf 14228185172))) (node (node (node (lf 79791760605869320014209030) (lf 136347495235608) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 15301640288) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 5903624713299868942348) (lf 14698569883) (lf 14698569883)) (node (lf 3195179) (lf 8781623064364780814404) (lf 3195179) (lf 3195179))) (node (node (lf 14161191059) (lf 85766739279900) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 125351037239354) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007335) (lf 828750302298767380) (lf 15504007335) (lf 15504007335)) (lf 3440993)) (node (node (lf 103914386186381) (lf 125351037042728) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852103) (lf 9150611997831264501844) (lf 48933703852103) (lf 48933703852103)) (node (lf 679987) (lf 7305631313796454940698) (lf 679987) (lf 679987)) (lf 9328836632)) (node (node (lf 88859811084653856798556166) (lf 9371999926323713490988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 891794094777597960) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 7231889380094826070054) (lf 2089087) (lf 2089087)) (lf 100064618528822)))) (node (node (node (node (lf 1138821) (lf 9060483144) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 15301640250) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002017000365523092) (lf 909815090625380360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 909820588183650346) (lf 3227913) (lf 3227913))) (node (node (lf 774704907278172292) (lf 5771952152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 1786062) (lf 7305604284502109274124) (lf 1786062) (lf 1786062)) (lf 3277119)) (node (node (lf 47830836387863) (lf 981870487116922908) (lf 47830836387863) (lf 47830836387863)) (node (lf 1597507) (lf 9371981922920320254016) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 7969876226739257507860) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342703)) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1144040757645852768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007269) (lf 891800691847594016) (lf 2007269) (lf 2007269)) (lf 327691))) (node (node (node (lf 1409359877) (lf 128652189450326) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 704584) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106505241) (lf 972868784883023880) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 936857579513495600) (lf 3162391) (lf 3162391))) (node (node (lf 1695919) (lf 864776894657396764) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 1026920777310191670) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 7674611223571009454092) (lf 15504023779) (lf 15504023779)) (lf 3424585)) (node (node (lf 48929945329673) (lf 1116987273641295912) (lf 48929945329673) (lf 48929945329673)) (node (lf 5704851525) (lf 136347495612488) (lf 5704851525) (lf 5704851525)) (node (lf 892973) (lf 7305649325995941199894) (lf 892973) (lf 892973)) (lf 3375485)) (node (node (lf 11208532131) (lf 864785691287486508) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 972858891627593748) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 7305658340891777351716) (lf 17114783975) (lf 17114783975)) (lf 954857688331354156))) (node (node (node (lf 319495) (lf 819740897712504856) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 786518) (lf 3154468903) (lf 3154468903)) (node (lf 16644776148) (lf 936856480001851400) (lf 16644776148) (lf 16644776148)) (node (lf 3227941) (lf 1071965575314260038) (lf 3227941) (lf 3227941))) (node (node (lf 114359947894924) (lf 125354795368476) (lf 114359947894924) (lf 114359947894924)) (node (lf 1564735) (lf 119852807815226) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 7674737324360576057356) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 119857170497674) (lf 864791188308672552) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687883331) (lf 1144040757645852744) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773485231) (lf 7969849206241004863510) (lf 140203773485231) (lf 140203773485231)) (lf 9060024331)) (node (node (lf 94569074278532) (lf 1116987273641639980) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 936857581996605510) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089211) (lf 891813892295540772) (lf 2089211) (lf 2089211)) (lf 14630871130))) (node (node (node (lf 352267) (lf 12214255640) (lf 352267) (lf 352267)) (node (lf 11215908654132681310224) (lf 17046683744) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810525) (lf 666609713886167052) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 8781623070961850581072) (lf 3391789) (lf 3391789))) (node (node (lf 12013756563) (lf 864776896133988380) (lf 12013756563) (lf 12013756563)) (node (lf 139650863194286) (lf 1053967664244621370) (lf 139650863194286) (lf 139650863194286)) (node (lf 16577781959) (lf 7969714097152671875092) (lf 16577781959) (lf 16577781959)) (lf 3391845)) (node (node (lf 103914654638221) (lf 1117009263874179112) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120437257) (lf 9372062998708729348180) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 828753601236353050) (lf 2007251) (lf 2007251)) (lf 136348502523928)) (node (node (lf 819750800901554310) (lf 12214403126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981901281160872082) (lf 720658405899026440) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884832075838) (lf 972868784883105830) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 155653) (lf 126452897726522) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510599237843) (lf 882787994900283400) (lf 121510599237843) (lf 121510599237843)) (node (lf 3162371) (lf 936849888703545382) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 786456) (lf 1663115) (lf 1663115)) (node (lf 100067571941522) (lf 128658296356966) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510321749) (lf 7453151215494289850380) (lf 6510321749) (lf 6510321749)) (lf 3260721)) (node (node (lf 10182728842672787832836) (lf 85767678918684) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926223028272) (lf 105559559307328) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 7674593213570546450452) (lf 135805726941383) (lf 135805726941383)) (lf 3359079)) (node (node (lf 8117288054694580748428) (lf 1117019159478976552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12101460473106039095304) (lf 1117019159478976598) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056419) (lf 936849887898239002) (lf 2056419) (lf 2056419)) (lf 954848892238331932))) (node (node (node (lf 1335431) (lf 116557561380948) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 12885491776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104419557713788950) (lf 855774093314916360) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244301) (lf 7674737340853250474026) (lf 3244301) (lf 3244301))) (node (node (lf 647199) (lf 116554675683352) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 100062001168438) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287299617) (lf 7305631306099873546252) (lf 53332287299617) (lf 53332287299617)) (lf 3440961)) (node (node (lf 100065692762246) (lf 1144000075715575836) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624713411) (lf 116554675683400) (lf 13624713411) (lf 13624713411)) (node (lf 129207851638955) (lf 7305604289999667413014) (lf 129207851638955) (lf 129207851638955)) (lf 3506547)) (node (node (lf 87045020344130017658339344) (lf 7084369473998944649260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730061) (lf 9372063010803357253738) (lf 5033730061) (lf 5033730061)) (node (lf 8121147479) (lf 972878685319921696) (lf 8121147479) (lf 8121147479)) (lf 105562176487464))) (node (node (node (lf 4630683653) (lf 125353654517856) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 15704342600) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426865737) (lf 114354578391048) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522841) (lf 936853188446388286) (lf 3522841) (lf 3522841))) (node (node (lf 3288473613) (lf 1144000075715117084) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 1035927976699232310) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 855785093665898508) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 1269787) (lf 589864) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1117012562409111624) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538181550126) (lf 7305658333195195957270) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506557)) (node (node (lf 12013854883) (lf 8633941012189639344172) (lf 12013854883) (lf 12013854883)) (node (lf 14027448519) (lf 891800695001890848) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 7453250307880231714852) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1035922481624170540))) (node (node (node (lf 22541666164741) (lf 1035913683047514136) (lf 22541666164741) (lf 22541666164741)) (node (lf 7449600047) (lf 17046683734) (lf 7449600047) (lf 7449600047)) (node (lf 12765696388745191374874) (lf 1071965570347876360) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260711) (lf 7674737351848366751806) (lf 3260711) (lf 3260711))) (node (node (lf 5570207763) (lf 819740897981153308) (lf 5570207763) (lf 5570207763)) (node (lf 34638576148527) (lf 139646433034298) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808136231) (lf 7969669061156398088212) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 18143888187405) (lf 4832313384) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 1053958868151484500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007735) (lf 7969885235038023893014) (lf 1007735) (lf 1007735)) (lf 94567328481304)) (node (node (lf 125355869642884) (lf 1144008871808598060) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 101164465094664) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 7305793448880598712356) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 15301959780)))) (node (node (node (node (lf 286731) (lf 105562176553024) (lf 286731) (lf 286731)) (node (lf 1333088032240467976) (lf 139650191573046) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510599237829) (lf 720660604922314760) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675))) (node (node (lf 80999653353768227677749252) (lf 16643981336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65425170161703) (lf 139653681234026) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241820701) (lf 828744804203675660) (lf 6241820701) (lf 6241820701)) (lf 3522871)) (node (node (lf 85771907383428) (lf 1053928081825792028) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421857) (lf 105559559422016) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711999717) (lf 936830091722620948) (lf 16711999717) (lf 16711999717)) (lf 3391851)) (node (node (lf 8117414157133615890572) (lf 105564659515436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 1144034160576036954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 7969732118148251156512) (lf 1859763) (lf 1859763)) (lf 85771235885084))) (node (node (node (lf 1597579) (lf 1035944471588290644) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 12885688384) (lf 1417261) (lf 1417261)) (node (lf 48934106603593) (lf 936838887815544840) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 111063023042608) (lf 3244303) (lf 3244303))) (node (node (lf 1187975) (lf 136347495612440) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 1116992771199664182) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401054597152) (lf 7969732107153134878732) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162439)) (node (node (lf 13745439023113) (lf 94562832187432) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1117009263874179144) (lf 14161600707) (lf 14161600707)) (node (lf 1126029114627145898) (lf 7305631311597431685142) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3424633)) (node (node (lf 12886220956) (lf 954857684640153644) (lf 12886220956) (lf 12886220956)) (node (lf 7315529741) (lf 134704670638088) (lf 7315529741) (lf 7315529741)) (node (lf 8523800631) (lf 7969885240535582031904) (lf 8523800631) (lf 8523800631)) (lf 9060483112))) (node (node (node (lf 13221601413) (lf 136348502524000) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 14227865684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769369) (lf 108863999754248) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 909834889216999492) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 10469457948) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909034) (lf 9371981917422762115126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 936849886958714892) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 85232590831888008332066826) (lf 786472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125357547602052) (lf 136347495694408) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 7305676347593705472022) (lf 16040943823) (lf 16040943823)) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 94563771940908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695947) (lf 138001058676774) (lf 1695947) (lf 1695947)) (node (lf 16712130745) (lf 855774093315014692) (lf 16712130745) (lf 16712130745)) (lf 1138746))) (node (node (node (lf 79790579942186610048679940) (lf 105557411561496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (node (lf 121510733439179) (lf 1071975465952673800) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457321) (lf 7969885260326791331908) (lf 3457321) (lf 3457321))) (node (node (lf 10134659219) (lf 819740900531290140) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608588390430) (lf 1144030862041055290) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400238163494748198) (lf 7305604288900155785236) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490139)) (node (node (lf 121506840682651) (lf 1116998268757737512) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120453701) (lf 1026937269984690260) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007715) (lf 6125039693076896153626) (lf 1007715) (lf 1007715)) (lf 9060286488)) (node (node (lf 56628003282983) (lf 9150620983040286703660) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839151123) (lf 693635708220506120) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 7969930278730879074340) (lf 2007229) (lf 2007229)) (lf 100064886734902)))) (node (node (node (node (lf 548899) (lf 116557561364552) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 704570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406084) (lf 101165807435784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 7969903258232626429990) (lf 3383707) (lf 3383707))) (node (node (lf 702640716170477700) (lf 1053947873035026456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 100061329965110) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 6125012663782550487052) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 116558702747780) (lf 9371900838335818137628) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115624304800) (lf 1116998268757999680) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925227) (lf 972878684514615316) (lf 1925227) (lf 1925227)) (lf 3244399)) (node (node (lf 2080595991) (lf 119858310889516) (lf 2080595991) (lf 2080595991)) (node (lf 981897982089117834) (lf 9372063002007264231514) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 7969741125347505913888) (lf 958565) (lf 958565)) (lf 94567328481320))) (node (node (node (lf 7158066364012550996100) (lf 9328918614) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769431) (lf 882796790993436680) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 891817184522125360) (lf 3195157) (lf 3195157))) (node (node (lf 1695883) (lf 136347495694360) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 48929945346057) (lf 1026915279751708712) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 125351037157448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742765) (lf 738672805482364950) (lf 7315742765) (lf 7315742765)) (lf 3539321)) (node (node (lf 2617548835) (lf 1053936877918699564) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 1130484879725854732) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 828753601907441700) (lf 17114800375) (lf 17114800375)) (lf 11543863340))) (node (node (node (lf 1105927) (lf 1117021359777448042) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 16644776148) (lf 130854232637448) (lf 16644776148) (lf 16644776148)) (node (lf 3244321) (lf 909835988728627270) (lf 3244321) (lf 3244321))) (node (node (lf 10805715085) (lf 10469687324) (lf 10805715085) (lf 10805715085)) (node (lf 12953559197) (lf 1035933474257109050) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382180388) (lf 7305793435686459179020) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424597)) (node (node (lf 981870491076804746) (lf 16643981352) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1630279) (lf 1117018059967332424) (lf 1630279) (lf 1630279)) (node (lf 17114718383) (lf 936849887629803542) (lf 17114718383) (lf 17114718383)) (lf 3539327)) (node (node (lf 10773348923200854310916) (lf 1144008871808401452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1958095) (lf 118759604838488) (lf 1958095) (lf 1958095)) (node (lf 1007723) (lf 972867685371478052) (lf 1007723) (lf 1007723)) (lf 14228217940))) (node (node (node (lf 1138699) (lf 139646432772120) (lf 1138699) (lf 1138699)) (node (lf 91880723694654925561987088) (lf 15435874400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698504347) (lf 6051198665889813790732) (lf 14698504347) (lf 14698504347)) (node (lf 3260715) (lf 7969903275824812474438) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 1144000075715264540) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 126450683084858) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577847527) (lf 7231844334202947633172) (lf 16577847527) (lf 16577847527)) (lf 3490145)) (node (node (lf 121506572230797) (lf 128649974579240) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453641) (lf 9150621005030519259220) (lf 44535120453641) (lf 44535120453641)) (node (lf 111830139851395718072385586) (lf 6272631660065350516762) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060483096)) (node (node (lf 88859811120685952419553286) (lf 9372062976718496792620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14295916691) (lf 936830091722391560) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832141422) (lf 7969759143044550311974) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 100064886964278)))) (node (node (node (node (lf 1204357) (lf 9328918600) (lf 1204357) (lf 1204357)) (node (lf 96218878664867) (lf 15435874362) (lf 96218878664867) (lf 96218878664867)) (node (lf 9003002018649834291348) (lf 936836688792256520) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 972870983906361386) (lf 3260681) (lf 3260681))) (node (node (lf 647185) (lf 6443040792) (lf 647185) (lf 647185)) (node (lf 135802505339063) (lf 864791189785149494) (lf 135802505339063) (lf 135802505339063)) (node (lf 2080986) (lf 6051252709085342334988) (lf 2080986) (lf 2080986)) (lf 3309887)) (node (node (lf 47832447000599) (lf 9150566931048665137180) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 9371999937318829768768) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 7674737328758622568468) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3482023)) (node (node (lf 35736342732825) (lf 128654404042796) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436432453) (lf 1144042956669141088) (lf 5436432453) (lf 5436432453)) (node (lf 2007253) (lf 855785095008075808) (lf 2007253) (lf 2007253)) (lf 1138728))) (node (node (node (lf 2483101701) (lf 136348502523990) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 14630469704) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426882073) (lf 972870983906312200) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 972886377069330480) (lf 3227927) (lf 3227927))) (node (node (lf 927837190414745734) (lf 85766739132444) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12886417590) (lf 1035927976699150390) (lf 12886417590) (lf 12886417590)) (node (lf 15772459235) (lf 7969759128750899150860) (lf 15772459235) (lf 15772459235)) (lf 3457353)) (node (node (lf 48930482233353) (lf 1144008871808172072) (lf 48930482233353) (lf 48930482233353)) (node (lf 6778593349) (lf 139646433149000) (lf 6778593349) (lf 6778593349)) (node (lf 1957999) (lf 7453223278585886048278) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 11476967587) (lf 864785692227010604) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 101165137092630) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 7969741127546529169444) (lf 17114783927) (lf 17114783927)) (lf 94567328825388))) (node (node (node (lf 581639) (lf 85766739034136) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 15301640278) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 972885277557686280) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 936859785516154954) (lf 3309861) (lf 3309861))) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 6443040826) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 7969885229540465754124) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424599)) (node (node (lf 1286173) (lf 1035927976698888232) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 1117021358502264904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773452463) (lf 7305793441184017317910) (lf 140203773452463) (lf 140203773452463)) (lf 9328607239)) (node (node (lf 125355869642914) (lf 1144008871808516140) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510223433) (lf 1103500669249847366) (lf 6510223433) (lf 6510223433)) (node (lf 2056427) (lf 909828290805055524) (lf 2056427) (lf 2056427)) (lf 786439))) (node (node (node (lf 614411) (lf 475160) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 828743704692031500) (lf 6510321755) (lf 6510321755)) (lf 3522861)) (node (node (lf 14161240211) (lf 8486367050803601473564) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656622) (lf 1117019159478976570) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16577781927) (lf 7674584206371291693076) (lf 16577781927) (lf 16577781927)) (lf 3424613)) (node (node (lf 121506840682637) (lf 1144030862041055272) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166948361) (lf 1117012562409111638) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 828755800259641370) (lf 2007219) (lf 2007219)) (lf 85770966990876)) (node (node (lf 1035923583015338118) (lf 116560447045686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 738672804676943880) (lf 1744981) (lf 1744981)) (node (lf 17114783983) (lf 855785095410728998) (lf 17114783983) (lf 17114783983)) (lf 1053942377691824182))))) (node (node (node (node (node (lf 286725) (lf 126453166161978) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530437) (lf 909809593067159560) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 972878685722574886) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 15301640216) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 7674512144379207122956) (lf 794717) (lf 794717)) (lf 3309873)) (node (node (lf 83418980732527781374738436) (lf 981870486714122268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028256) (lf 1116998268757803072) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 7969741118750436147220) (lf 135805189808295) (lf 135805189808295)) (lf 3424615)) (node (node (lf 8117414157133615939732) (lf 1117021358502264872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101460473106039078920) (lf 1144040757645852758) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2056403) (lf 972878684917268506) (lf 2056403) (lf 2056403)) (lf 85771235803164))) (node (node (node (lf 1597575) (lf 981901276328181844) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438154) (lf 116561118134336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12618104419557713690646) (lf 882795691481792520) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3293453) (lf 7969903260431649685546) (lf 3293453) (lf 3293453))) (node (node (lf 647215) (lf 1026937269984591896) (lf 647215) (lf 647215)) (node (lf 105015642841239) (lf 1026920777310076982) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401323098192) (lf 7969714092754625363980) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506497)) (node (node (lf 10134634630) (lf 9371999917527620468764) (lf 10134634630) (lf 10134634630)) (node (lf 14161584323) (lf 1026937269984591944) (lf 14161584323) (lf 14161584323)) (node (lf 1126030764498763978) (lf 6051252714582900473878) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3252619)) (node (node (lf 87046200935750735069642768) (lf 9371765739143089799212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7315529797) (lf 114357061681160) (lf 7315529797) (lf 7315529797)) (node (lf 8121147447) (lf 7305793446681575456800) (lf 8121147447) (lf 8121147447)) (lf 9060286504))) (node (node (node (lf 4630814725) (lf 126452897726560) (lf 4630814725) (lf 4630814725)) (node (lf 103365704237220) (lf 16643981384) (lf 103365704237220) (lf 103365704237220)) (node (lf 66526426865689) (lf 118753161773064) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 972881985465417790) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 1116992771199860790) (lf 16644571321) (lf 16644571321)) (node (lf 15772442819) (lf 882806691430170636) (lf 15772442819) (lf 15772442819)) (lf 3391821)) (node (node (lf 50029859676187) (lf 14227767336) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182341) (lf 125351037239368) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361574202983892762670) (lf 7453232285785140805654) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3539325)) (node (node (lf 15235080355) (lf 9150449846254446313516) (lf 15235080355) (lf 15235080355)) (node (lf 1712335) (lf 101166210785318) (lf 1712335) (lf 1712335)) (node (lf 206716307161204) (lf 7674611236765148987428) (lf 206716307161204) (lf 206716307161204)) (lf 1053936880133685292))) (node (node (node (lf 40133852209157) (lf 1053928081825431576) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745452199) (lf 14630518874) (lf 11745452199) (lf 11745452199)) (node (lf 14832853203) (lf 936859778536783880) (lf 14832853203) (lf 14832853203)) (node (lf 3309863) (lf 7969885257028256448574) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 7084369465202851627036) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148511) (lf 1026937269984591930) (lf 34638576148511) (lf 34638576148511)) (node (lf 65427854647335) (lf 6051225691885624573972) (lf 65427854647335) (lf 65427854647335)) (lf 3391835)) (node (node (lf 88521223397525) (lf 128649974464552) (lf 88521223397525) (lf 88521223397525)) (node (lf 126457193447558) (lf 1117009263874195540) (lf 126457193447558) (lf 126457193447558)) (node (lf 974947) (lf 7969903249436533407766) (lf 974947) (lf 974947)) (lf 1105944)) (node (node (lf 1368103) (lf 8634103141776224976940) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 936825693675814920) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 7969876235535350530084) (lf 2056413) (lf 2056413)) (lf 15435874315)))) (node (node (node (node (lf 548875) (lf 105557948629003) (lf 548875) (lf 548875)) (node (lf 1333091880732491784) (lf 12885426234) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510599237781) (lf 101165404733448) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 7969876236634862157862) (lf 3318163) (lf 3318163))) (node (node (lf 95118293082253) (lf 17046683672) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578662) (lf 139654620758136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761885) (lf 7305586270103599759372) (lf 761885) (lf 761885)) (lf 3359035)) (node (node (lf 954848892909928580) (lf 1116978477548503068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 1116998268757917760) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040039) (lf 972858889278455828) (lf 2040039) (lf 2040039)) (lf 3441003)) (node (node (lf 2214846491) (lf 11543314476) (lf 2214846491) (lf 2214846491)) (node (lf 129206509461699) (lf 9150621008329054142554) (lf 129206509461699) (lf 129206509461699)) (node (lf 1728691) (lf 828753601639006240) (lf 1728691) (lf 1728691)) (lf 1026906486276390940))) (node (node (node (lf 1335443) (lf 1053958870366240852) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 125357211287616) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882133) (lf 972867685371379720) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 114361557975088) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 125351037239320) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 1144014369366540342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944727638820388896) (lf 828753600296828940) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211591)) (node (node (lf 48929945346069) (lf 954857684640038952) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 1144030862041055304) (lf 15235342531) (lf 15235342531)) (node (lf 9224444022773874507946) (lf 7969714098252183502870) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3449251)) (node (node (lf 105563922071696) (lf 94563771826220) (lf 105563922071696) (lf 105563922071696)) (node (lf 12249124504285802479684) (lf 666609718516678668) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7986798679) (lf 7969903254934091546656) (lf 7986798679) (lf 7986798679)) (lf 128651921014824))) (node (node (node (lf 11074183301) (lf 1053967666459263076) (lf 11074183301) (lf 11074183301)) (node (lf 103365704188044) (lf 125358553464916) (lf 103365704188044) (lf 103365704188044)) (node (lf 66526426767385) (lf 111063023042568) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293467) (lf 936856486981271620) (lf 3293467) (lf 3293467))) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 105557948629050) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604257418382426180) (lf 972878683977744396) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 15301640232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276495052932) (lf 139646433230920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943791) (lf 891795194289455126) (lf 16040943791) (lf 16040943791)) (lf 3441023)) (node (node (lf 1351717) (lf 94564443029548) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 134703329247300) (lf 16040714443) (lf 16040714443)) (node (lf 16711884985) (lf 882795691481890852) (lf 16711884985) (lf 16711884985)) (lf 1105992))) (node (node (node (lf 79791760533807327459983364) (lf 5771690008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 5534689831825006821388) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522857) (lf 8781541999571487998020) (lf 3522857) (lf 3522857))) (node (node (lf 10403094675) (lf 9371765730346996776988) (lf 10403094675) (lf 10403094675)) (node (lf 96114251522628260181950494) (lf 139646433148986) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911075) (lf 6051252713483388846100) (lf 16040911075) (lf 16040911075)) (lf 3318163)) (node (node (lf 86322065875085) (lf 1144019866924613672) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 1117009263874277460) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007699) (lf 828750302701420570) (lf 1007699) (lf 1007699)) (lf 116557561364504)) (node (node (lf 56628540153895) (lf 9371981911925203976236) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107586627) (lf 720657306387382280) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 8781587017975575740452) (lf 1810621) (lf 1810621)) (lf 100064618414134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 14630469690) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 882793492458504200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 7969930279830390702118) (lf 3178761) (lf 3178761))) (node (node (lf 774698310208405636) (lf 1116998268757737496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957911) (lf 1035927976698921014) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510666338460) (lf 6272586616372495335436) (lf 121510666338460) (lf 121510666338460)) (lf 3522875)) (node (node (lf 30238247673875) (lf 1116978477548617756) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115624272032) (lf 8634103152771341254720) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076604459) (lf 7674701299961603538964) (lf 61030076604459) (lf 61030076604459)) (lf 3285391)) (node (node (lf 4228112411) (lf 11543511084) (lf 4228112411) (lf 4228112411)) (node (lf 1053955576127045770) (lf 1053967664244621408) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 958549) (lf 828755800662294560) (lf 958549) (lf 958549)) (lf 327687))) (node (node (node (lf 1089541) (lf 125353654517846) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348761) (lf 891803990382395400) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227925) (lf 891820483057057840) (lf 3227925) (lf 3227925))) (node (node (lf 1433735) (lf 1035953265466703896) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 9371900852629469298742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 7231889365801174908940) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 18143619751945) (lf 1035922479140667432) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 126450683002952) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 828752501456273430) (lf 893029) (lf 893029)) (lf 3187075)) (node (node (lf 2885984291) (lf 1116987273641410604) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 765688910319009804) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7010510435711887654948) (lf 16712130791) (lf 16712130791)) (lf 94567328596012))) (node (node (node (lf 73735) (lf 85764591550488) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 139652204838996) (lf 4228259887) (lf 4228259887)) (node (lf 16644776148) (lf 972881979022753800) (lf 16644776148) (lf 16644776148)) (node (lf 3277089) (lf 936857586492899398) (lf 3277089) (lf 3277089))) (node (node (lf 14026940557) (lf 119857237147676) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 116553870278714) (lf 12684992669) (lf 12684992669)) (node (lf 15369789637) (lf 7674728317161321299980) (lf 15369789637) (lf 15369789637)) (lf 3473749)) (node (node (lf 119857237680266) (lf 17046683688) (lf 119857237680266) (lf 119857237680266)) (node (lf 56630151028807) (lf 1053968763756265544) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203773485287) (lf 972878684648833046) (lf 140203773485287) (lf 140203773485287)) (lf 9059893259)) (node (node (lf 125905692565667) (lf 954857684774584364) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 1103490773510832196) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 855785095276511268) (lf 1007707) (lf 1007707)) (lf 1138774))) (node (node (node (lf 106507) (lf 11543085080) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 15704342624) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120410684874907) (lf 6124985642184786214924) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 7969930297422576746566) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 864776895194464284) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550638) (lf 128649974775866) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911047) (lf 7305631310497920057364) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 88521223348365) (lf 136347495497768) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964745) (lf 9150639019429028773972) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 738675004505620506) (lf 2023669) (lf 2023669)) (lf 9328918552)) (node (node (lf 88859811120685952352403462) (lf 12214288438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569923) (lf 972858889278226440) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 101166210220070) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 981884783653765174)))) (node (node (node (node (lf 1335429) (lf 126452897726536) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 15704342586) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106488855) (lf 972865486348091400) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 882806693443436586) (lf 3293449) (lf 3293449))) (node (node (lf 253963) (lf 125351037042712) (lf 253963) (lf 253963)) (node (lf 101717107859607) (lf 8486367065097252634678) (lf 101717107859607) (lf 101717107859607)) (node (lf 17047437518) (lf 6125039685380314759180) (lf 17047437518) (lf 17047437518)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 1035913683048071196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 9372062987713613070400) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 7969885233938512265236) (lf 131407411962059) (lf 131407411962059)) (lf 3359091)) (node (node (lf 53328528777241) (lf 136350985551916) (lf 53328528777241) (lf 53328528777241)) (node (lf 7315529803) (lf 1144050653250650208) (lf 7315529803) (lf 7315529803)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543)) (lf 100064618266664))) (node (node (node (lf 4630585349) (lf 119856096346202) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 786504) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287332425) (lf 12348424200) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 972888576092618800) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 954848888546983964) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 101164465389580) (lf 15369789635) (lf 15369789635)) (lf 3490121)) (node (node (lf 10330573015638421454868) (lf 12214255656) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042054213) (lf 119853210615880) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324327) (lf 7969732112650693017622) (lf 69826438324327) (lf 69826438324327)) (lf 3416479)) (node (node (lf 12013838499) (lf 864785692898099244) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 138001058545686) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 828755800930730020) (lf 16577781943) (lf 16577781943)) (lf 94567060471852))) (node (node (node (lf 1237127) (lf 954848888546885656) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 15435874390) (lf 7449468971) (lf 7449468971)) (node (lf 51133398212635) (lf 1071964470836232200) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 972888582535184458) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 125351037042746) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455)) (lf 3473751)) (node (node (lf 18143888236565) (lf 1116992771199516712) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1144042956669141064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9372022478413690945710) (lf 7969876227838769135638) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 126452897726475)) (node (node (lf 1026915284114751620) (lf 1026915279752134700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750363153) (lf 666609712007053320) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056411) (lf 936849888569327652) (lf 2056411) (lf 2056411)) (lf 1106016))) (node (node (node (lf 1155211) (lf 12885426200) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 128658162139236) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 7010429357724455305228) (lf 6241869909) (lf 6241869909)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 8633941003393546321948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796011694) (lf 1144040757645852730) (lf 139650796011694) (lf 139650796011694)) (node (lf 15503777959) (lf 7969732111551181389844) (lf 15503777959) (lf 15503777959)) (lf 3457381)) (node (node (lf 103914386137229) (lf 136347495612456) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852041) (lf 136347495694422) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023651) (lf 855785094605422618) (lf 2023651) (lf 2023651)) (lf 774704907143184412)) (node (node (lf 1035927981061849222) (lf 12214517814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400632900) (lf 747680004065902600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783935) (lf 882806693175001126) (lf 17114783935) (lf 17114783935)) (lf 1144014370239397942))))) (node (node (node (node (node (lf 548869) (lf 128652189450298) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 128655075131446) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785989) (lf 936831191234035720) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 24740957921293) (lf 15435874328) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680295) (lf 139653412798566) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321693) (lf 7969660049559096819724) (lf 6510321693) (lf 6510321693)) (lf 3359031)) (node (node (lf 117108525670547) (lf 85768350007324) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926222913568) (lf 1144019866924679232) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 7969759133148945661972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 8117414157133615939724) (lf 100067101294636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 1117021358502264918) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7674737332057157451802) (lf 2056371) (lf 2056371)) (lf 981870490002604060))) (node (node (node (lf 1204363) (lf 116557561462868) (lf 1204363) (lf 1204363)) (node (lf 1053936882281627786) (lf 12885606464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1777753) (lf 891802890870751240) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 107764488110128) (lf 3162383) (lf 3162383))) (node (node (lf 81605370723245044590002182) (lf 1117009263874179096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1035927976699035702) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323098144) (lf 828752500785184780) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522881)) (node (node (lf 12215050374) (lf 9372062967922403770396) (lf 12215050374) (lf 12215050374)) (node (lf 15235326147) (lf 1035944469373550664) (lf 15235326147) (lf 15235326147)) (node (lf 1126030764498763946) (lf 720658406972850198) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3375481)) (node (node (lf 106113677893777) (lf 864785690750566444) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436383245) (lf 134704133701640) (lf 5436383245) (lf 5436383245)) (node (lf 8523800679) (lf 7969876233336327274528) (lf 8523800679) (lf 8523800679)) (lf 9060401192))) (node (node (node (lf 10000375941) (lf 128651921014880) (lf 10000375941) (lf 10000375941)) (node (lf 95119165653132) (lf 17046683720) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769417) (lf 104465953177608) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 1071961177267748926) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 8043555121041219354652) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 891813890684928012) (lf 15772442787) (lf 15772442787)) (lf 3457357)) (node (node (lf 50031738724379) (lf 704552) (lf 50031738724379) (lf 50031738724379)) (node (lf 125358554259650) (lf 126450683084872) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943847) (lf 7969741119849947774998) (lf 16040943847) (lf 16040943847)) (lf 3359103)) (node (node (lf 12013887651) (lf 9371810775139363586092) (lf 12013887651) (lf 12013887651)) (node (lf 16040730831) (lf 134702523793446) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 7969759141945038684196) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116987274916986924))) (node (node (node (lf 40133852274697) (lf 1116978477548142616) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (node (lf 14832853195) (lf 972888576092618760) (lf 14832853195) (lf 14832853195)) (node (lf 3326247) (lf 7969930293024530235454) (lf 3326247) (lf 3326247))) (node (node (lf 3422740499) (lf 819740898920677404) (lf 3422740499) (lf 3422740499)) (node (lf 69823216705591) (lf 1035944469373550650) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219142) (lf 6125012668180596998164) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987)) (node (node (lf 88521223397517) (lf 139646432919592) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457663250566) (lf 981901273442500692) (lf 126457663250566) (lf 126457663250566)) (node (lf 974931) (lf 7969930271034297679894) (lf 974931) (lf 974931)) (lf 1138712)) (node (node (lf 56627600613411) (lf 9150611975841031946284) (lf 56627600613411) (lf 56627600613411)) (node (lf 6107603027) (lf 972854491231649800) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 7674737337554715590692) (lf 2056381) (lf 2056381)) (lf 15704612970)))) (node (node (node (node (lf 286739) (lf 105562176667712) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 589882) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 936833390257324040) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 95118293049477) (lf 100061329932312) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 100060390441014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 7969669056758351577100) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 116558702747794) (lf 954848889352650780) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115624304824) (lf 1144019866924793920) (lf 106115624304824) (lf 106115624304824)) (node (lf 2040037) (lf 882806691967041556) (lf 2040037) (lf 2040037)) (lf 3457387)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056518695862450) (lf 7305658338692754096160) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1053928084040663068))) (node (node (node (lf 1597587) (lf 119856096297046) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 126456722931776) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603545) (lf 1071946878649925640) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 118759604551728) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 126450683084824) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 954863183003811894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 18143619768329) (lf 94563771711528) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 119852807929928) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 6125057705276382412822) (lf 7315742821) (lf 7315742821)) (lf 3473785)) (node (node (lf 12886220944) (lf 94564442914860) (lf 12886220944) (lf 12886220944)) (node (lf 12249124504285399777292) (lf 1103463281961631756) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7986798647) (lf 7969930276531855818784) (lf 7986798647) (lf 7986798647)) (lf 128652189450280))) (node (node (node (lf 13221666949) (lf 1144039659006836836) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 16644776148) (lf 114361557975048) (lf 16644776148) (lf 16644776148)) (node (lf 3178785) (lf 972885284000301124) (lf 3178785) (lf 3178785))) (node (node (lf 5436088337) (lf 10469572636) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957843482) (lf 954868679756480570) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134604257418382426148) (lf 1071957875780075532) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375445)) (node (node (lf 120407060603027) (lf 15435874344) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276495052932) (lf 1035953265466703944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 972859988790083606) (lf 17114718439) (lf 17114718439)) (lf 3473791)) (node (node (lf 55528357437477) (lf 1053936877918814252) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695943) (lf 108864000139334) (lf 1695943) (lf 1695943)) (node (lf 1121531563521802424) (lf 891802890870849572) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1138760))) (node (node (node (lf 79791760605864921497911300) (lf 6442778648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (node (lf 14698569931) (lf 5682263784414951669772) (lf 14698569931) (lf 14698569931)) (node (lf 3162411) (lf 7969930296323065118788) (lf 3162411) (lf 3162411))) (node (node (lf 12013707411) (lf 864776894657544220) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 1117012562409111610) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007367) (lf 6125039689778361270292) (lf 15504007367) (lf 15504007367)) (lf 3408225)) (node (node (lf 103914386186389) (lf 116553870278696) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 1144030862041153620) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 7231844337501482516506) (lf 811091) (lf 811091)) (lf 9060401176)) (node (node (lf 88858040197222780681601030) (lf 9150638997438796218412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698586323) (lf 101165002031112) (lf 14698586323) (lf 14698586323)) (node (lf 137455329837244) (lf 828755801064947750) (lf 137455329837244) (lf 137455329837244)) (lf 954863185889493046)))) (node (node (node (node (lf 1106053) (lf 9328836680) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 786490) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9002984002601856041108) (lf 891800691847462920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 101166478655530) (lf 3211529) (lf 3211529))) (node (node (lf 774704907479523466) (lf 116553870278680) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015777091751) (lf 864791188845625398) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114554575) (lf 7231817308207136849932) (lf 17114554575) (lf 17114554575)) (lf 3244351)) (node (node (lf 30238650343447) (lf 1144000075715493916) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115490054304) (lf 9150620994035402981440) (lf 106115490054304) (lf 106115490054304)) (node (lf 109412288176133265261609034) (lf 7674728321559367811092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309935)) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 1053962173398212746) (lf 1117019159478976608) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2040053) (lf 101165807566880) (lf 2040053) (lf 2040053)) (lf 1105960))) (node (node (node (lf 872488965) (lf 126452897726550) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 14227767368) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426882121) (lf 936839987327189000) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 972885277557686320) (lf 3277077) (lf 3277077))) (node (node (lf 1695879) (lf 10469310492) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 100062001283126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913024067) (lf 7453250294686092181516) (lf 6913024067) (lf 6913024067)) (lf 3408201)) (node (node (lf 48930482233365) (lf 1053936877918584872) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734143692867) (lf 128649974693960) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315693613) (lf 7231862349700968775702) (lf 7315693613) (lf 7315693613)) (lf 3219847)) (node (node (lf 2886000675) (lf 1144008871808286764) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 7231871364596804927524) (lf 16712130743) (lf 16712130743)) (lf 94567328710700))) (node (node (node (lf 188423) (lf 10469212184) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 14630469718) (lf 7449485359) (lf 7449485359)) (node (lf 2031833) (lf 891820483057057800) (lf 2031833) (lf 2031833)) (node (lf 3195173) (lf 972886383511928902) (lf 3195173) (lf 3195173))) (node (node (lf 14027071633) (lf 10469769244) (lf 14027071633) (lf 14027071633)) (node (lf 105565801250972) (lf 5771952186) (lf 105565801250972) (lf 105565801250972)) (node (lf 15369789605) (lf 7969876222341210996748) (lf 15369789605) (lf 15369789605)) (lf 3490133)) (node (node (lf 981870491076804746) (lf 100059450884136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630687899719) (lf 1117019159478976584) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485263) (lf 7305766419586253045782) (lf 140203773485263) (lf 140203773485263)) (lf 85770966892555)) (node (node (lf 125905692565637) (lf 9371900847131911159852) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465225) (lf 1103500669115629636) (lf 5436465225) (lf 5436465225)) (node (lf 1007675) (lf 882806693040783396) (lf 1007675) (lf 1007675)) (lf 14630838362))) (node (node (node (lf 221195) (lf 1144008871808172056) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 16643981408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224362949183415074970) (lf 6272559594774731063308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 8781623065464292442182) (lf 3326251) (lf 3326251))) (node (node (lf 14161207443) (lf 7822284264148849655836) (lf 14161207443) (lf 14161207443)) (node (lf 139650863194294) (lf 139646433230906) (lf 139650863194294) (lf 139650863194294)) (node (lf 16040911015) (lf 7674566191972782178324) (lf 16040911015) (lf 16040911015)) (lf 3375461)) (node (node (lf 103914654638229) (lf 1026937269984591912) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933703852101) (lf 9371999948313946046548) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007267) (lf 828752501724708890) (lf 2007267) (lf 2007267)) (lf 126452897726488)) (node (node (lf 127005338427555) (lf 105565330604086) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698569875) (lf 693636807732150280) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884832141374) (lf 891803990382477350) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 1026920779927552054)))) (node (node (node (node (lf 1597573) (lf 136348502523976) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 16643981370) (lf 129204227498147) (lf 129204227498147)) (node (lf 65426780905495) (lf 765702099425329160) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 909828291207708714) (lf 3326217) (lf 3326217))) (node (node (lf 647179) (lf 136347495497752) (lf 647179) (lf 647179)) (node (lf 135802102669479) (lf 954863182198407222) (lf 135802102669479) (lf 135802102669479)) (node (lf 2080974) (lf 828750301761896460) (lf 2080974) (lf 2080974)) (lf 3375425)) (node (node (lf 84023517438318590189256710) (lf 1053928081825988636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 116554004594760) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 8781587009179482718228) (lf 131407411962027) (lf 131407411962027)) (lf 3391859)) (node (node (lf 53330676293661) (lf 139649520484396) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436432397) (lf 9371999958209550696550) (lf 5436432397) (lf 5436432397)) (node (lf 8523817079) (lf 891813892027105312) (lf 8523817079) (lf 8523817079)) (lf 100059182333963))) (node (node (node (lf 1409392645) (lf 1117012563684425818) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 15301640264) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 107756703318024) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 972891874627551280) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 85768349745180) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1144014369366655030) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 891789696731316236) (lf 15369789603) (lf 15369789603)) (lf 3162443)) (node (node (lf 10330573015638421454856) (lf 475176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 46734143692805) (lf 1026940568519524424) (lf 46734143692805) (lf 46734143692805)) (node (lf 13503516619794991923246) (lf 747680004737122326) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441021)) (node (node (lf 15235063971) (lf 8412580083304722071596) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 1130522263792844822) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 7010528450110397169700) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 94567328907308))) (node (node (node (lf 1368199) (lf 85767678558232) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 15704342614) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 936857579513495560) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 972891881070067792) (lf 3211559) (lf 3211559))) (node (node (lf 1812111379) (lf 136349911810076) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 128649974579258) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808365639) (lf 828744804740546580) (lf 61029808365639) (lf 61029808365639)) (lf 3490135)) (node (node (lf 18143888236557) (lf 1144014369366392872) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 1144050653250650184) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958097) (lf 7453376400973216923670) (lf 1958097) (lf 1958097)) (lf 85771235328024)) (node (node (lf 125355399856260) (lf 1053936877919010860) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502259728) (lf 693631310173929480) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007725) (lf 972878685588357156) (lf 1007725) (lf 1007725)) (lf 786443))) (node (node (node (lf 1269899) (lf 589848) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (node (lf 761947) (lf 7231790286609372577804) (lf 761947) (lf 761947)) (lf 3211569)) (node (node (lf 1220629) (lf 9150449837458353291292) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1117021358502264890) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 828753600833699860) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)) (node (node (lf 121506572181645) (lf 1117012562409111592) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101460473106039095364) (lf 139646433230934) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023635) (lf 882806692369694746) (lf 2023635) (lf 2023635)) (lf 10470121500)) (node (node (lf 1035927981531652230) (lf 119858981978166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974726248130400632852) (lf 82466593488904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718399) (lf 891813892429758502) (lf 17114718399) (lf 17114718399)) (lf 9060286522))))))
set_option maxRecDepth 524288 in
private def p25423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3efe02f8fbe9f8706e40ef4e99815e1282338c6710431117e0408e9888bb117c22e8e9a8c5b0f142b040a78c5a029a7c2c0591f0923be1e280ba91c7238c16f88ee8c6f1c5431b4fc1845609d27dfc4f703f53ef603c8f669f771aac30a460d80aa01ec3068fa69f43017c7d04fb9863e3e627a6cf4d014d3ede12c8f1e8d5b1ab4360c7370d813ed6028834a9eab029c7aa811e9f6717742ec8fb309410e6604183989f670f147d8c3d30ac13eb60ca80771f593ebe144863e9f5b03947d5c2891ecd3e967d283988c5f029c31786ed0e2e150a7d3c3b500aa0c7c7d34fa980aa3e9e1b9835c8c5718ac0534fa5804a02ea793cf27014d3e8e06a824c8c5718ac7b5806e9f4313f41b346318c62029a7cfc50d05893e7620784589f370154097811e9f3314541c546278c4e029a790cf2103e13e5e2e682be8e3f1cf438f857292af0b744ab4f95809a042a7c9c055040a00ec0354f5d9ed61a02799c12f018e081c129863e8ccb0c0413c463f80aa18fc376866503de003c0028f328c7f015430e863f1eb93d367a681f28d331c5434c4f8581ca064c03c82c7051205247c2863b0c913ce600a80a71e72181a33ac6ed0ce93cf60408f3c824b017407581249f2306ec1244f8f80ba049235ac69d0d693e360dd81d88c5318a40534f3b858e029c79d81489eeb00e402a80c702ba01b47ba81029f173db40d14f4783723d1a091c05d02453e2602a80bf011601b47c3cf6b0c453e16072811c84270b1c1094f8388f60fa42314f798b223de2183c271060d1a3e39e868e9f0319d4376862494a31cac35148dd9112294408088dc9eff17147bec5e30e521cf439d466b8e3619aa331c05d0cc53dee76a84a69ef3167c2e246e58e7a1b92395c72d0e553dde31780a68da31cf436845f78b5217da785c07f0bb6089c0168f0a859b09f417382cc9e2f034c78b47478e921d1c77f4f758c661cdc30b4f73878e02ea338c0a71e7219c27b8c7350cdd198639286609edf0a640934f6d8ca63dae3928618824f01740934f6580b2081c7b24f69825e068a7b3c057014e3d54090468d8e921a321cbc083072d3d6603e80948c4318847ac82749ecb00e40354f638e6e188278dcf1b04e93a6e2b985e31d361c72309c6130bed3cae2b98f2b0ded3d4e39b86709e9b3d4c330460f80b23d7a306c6b5014e183c31846058cba1994302860d0c2a1acc7a64f618c56029a7a6cf4d00dd1abe39286ae9ebf06dc0f84f5d80d6000c08e4f5b811609cc3108f598e6e19fa7abc083078202ea7a8cf51014d18ee392863a9eab18ec7a9c7250c553d463168ebf02393d3e053862f04ee1a1630686849e9b001c1ae4f1780fa05d478b46398e6a18e27a5c0570076031c0978f4980d63c660538f190c293d1e135805f052e07e2325c7150c95024e03e80929e5f3cbc32e4f45832604727a1c7350cb9191e39b86469e83179c2ed8f3f8492093404082671e7b06ec11446ab8e6a1aaa79dc6471e731cdc3144f378c9e0692793cf270c5d3cd62ee815580fe0552331c0eb024518f631e87150cc53cce08e806b1e6318e4797c7350c293cb639b86329e571d2438e4f298bb6078e04081e29d6b020c75a4f2783de3c9630686649e471d2c385c73d0e153c8633280a70c1a18ba0f1c2670449076e0ed801d03c5056603f81589e3f06dc0f7415981e6056278ec2731e37029c33e8f198e6a189a78bc04701213c5605682fc9e27017c13581b903f13a3e74785c29e23018419083649e1f007c786c03103b1184e3a386130e731ce42f14f0b8bba3c2603f81589d23167c7484f0784de0be2345c54f0c011846308868a8387070c0e2858e9e0b166c2f74f03890e06742534f018b42170a77fc59f1de13b9e773868c9dfb035c0d64efb8b5a0d5c2104ef987aa15822dbc5b70b2e0ae42e74ef79d7200ca77ac1bb009207722d5c5ab0bed1a1e3a486869de71294368873d0ddd3bc62e885f69ddf046c14747218e4215ca369c72d0da53bb62ec85b30c013bae034843918113ba61ab806918951a4e37586f50d251b8e3a486e29dcf1d243934ee58d9e1b663a486d89dc7163c016802f09913b862d884350236108a76fc2d30bdd3b7613382209db709941114ed98b863b5e2528ed58e561cb43784ed38b2a10ac1f283fc9da3006c01783489d9f06ec11e82209d9b0f3c24c4ecb81de042a755c3291d553b2604183c906520e62763c10b005a077a762c0af09313b0e2ec82d10bdd3b0605781a886c301841b04ebf8e2a18f21b1c36309df13bc27c858e9d7b02cc05b80329d77178c37d872d0e7d3ae60de81bf0b1d3ade03083c906c13ad61e583989d6716cc24d4eb187a602ea757c3c509313ab62cb85b30b9d3aae04183c907253a9604183231d493aa61e18ea780c20c841b14ea587820e4a751c3c306c1171e2d2844b0b8d3a8616a85ee9d3f11fc2ea83890a623a7623085e30dc63a6e3a487389d3309a41124e978382088274ac5910b8a133c749c7290df31cf437c4e918b8a17d4747c7271d1b1d243a34e8b8b22168c21d85c682a703ec0a94e898b22111c2e44e878b2216942e34e8587e20fcc0194e838bae09f416d82ca9d03070413282009cff11ec2ea83e908c12c2e21883db1cf52c0e5858433086e2c0a585cb01088e2c2a73ecb0d162610c458245c38b22170a73dc35706fd) (q (ReplayFast.packedGroup 6 0xd22825c6d70e7d412624783ef0829411e36886f9099a15bc1fe504587de1062821c2dd059d410625d8524a07f3b542e1503d8b3e170a81dc4bf097a00ca81cc553017540de5288304a06b152430050339efa170a818d0310dcd0c460cc8310a0631cac2e1451b8966146a817c0590d661abc7928f61001607c2816c07d01a602ea815c01b03b140a6025809285db0b1c1765027809a077a7ddc35d1f7601ba812c3cf08e21262477c0d711dd408e0b1808aa0431304292501f84aa0c047bb869b05d1407671b8e3b06f638d271bc36f06ea38da80dc0f302a1054e23881528ca3022c32881a4a033065c144811ca02f012c7ac4fd9898e3f6280ac45b0931140e1e2849e89ff13fc281858e899317c4250432d8992163a150c4930bdd0a5614a82a106570cb4195858e9e7701e412d8f3a8ce301e412d82c70ce13cbe79781f0a02705ec049501187860da2807c1110926061a388c7110dce1182806c1b31f26402e79781eea01300b40855007850a049a802c37d00da187c36683dea0071524294500184ba3d827ffc0b907c13ff600b80929ff7011c0494ff9858e06540a44ff785aa092a7fac4c10a553fce2a580ba9fe31a743334fef805e0d82328cf630ca13fb615582a50b1d3ac61378eb09fd70f3c1b34fe9897614aa7f3cf6d03493f961908fe3879e0d827f0c28505e93f7e1e183e08487090c2f74fdd8a1e076a7edc32106c13ee6018834a9f6f189c31886150d6a01bc7d6c00706b53cde2cb85ee8c6f189c79b4015820a18dc00a4fa9804607627d0c15b03553e6e024809283c33ae40f04f9987a23a9a7c5c31b06b93e2618682ba9f0705e404842fb8bfe09bc17d4f7589b20d327b2c0d51ebf0f141f0472581aa0f8236fc6df0ae5197602480d50125172e392865d0216135c078858f0536172c1604f5b85fe0bd27a6c6e308c13d2e06a8f589e8b1364190834c9e67035c0d44f218bc63c7e35383049dbb05e40bd85ee864f0c9c192858e9d8f01ac7988eb69d231cfc37984a49607030c0208235160539f606b83e08c43188404542b5825e3ada156c2ad0b020ad2581c0751eb51d2602c8f208e8b01647a646138ba2184a1b1c06106c518361dd860c8c0b016c3024743831e3d2a109c07904251d0603d8f988e7b01ec7dc473b84be3eb239bc0df1ee91cd603a8f888e5b17447484725809a3b1a390cb031cf91c6e0c78f9a8e33063c7994717876e3ea2166c5d705991c5602681d88b5717442d5406f80aa01ba035c05500d501b602a806c80e30154038451b8ba6146a28cc5d30a31145e2e9851688c3175423044d18b2613420a4c077029107be02c81ee842b01e410a414b80ee052a0a6c07702990d7602d835c811701d4045435b80b60d6a1afc05b06bd07d602c81f483e301640f841f380b207ca090c0570241047e02b811e823b015c08e44018b2a10021ffc59507fd086603c8218871701ec1c545c58b2217122f9c5d10be50b2e2eb82ca88c7175423142cf8bae0b3a2e4c5910b910ff62ca83fc8beb17442fa45f98ba217e210bc079042d134e2c984d2899b164c26644cf8b26133a388c72d0e411c1639687048db71cb436d46b98e5a1ae2320c72d0c811bee39686fa8deb1cf439d46c58e7a1b1233cc73d0cf1182639286088cb31c9432c46358e4a18d2313c7350c4d180e39a86028d7f1cd438846a98e6a1afa353c6a90d4d1a5635486948cf71aa433d466d8d5219b2321c6a90c851bce37a86f28dd71bd437546df8dea1b7a36bc6f50dad1b2637a86c88d7b1bd435e470f8e361c3a383c71b0e0d1b1e38d86c68d771c6c35d46fd8e361bf2305c7490c151c263a487088e071d24381469d8d3a1c62366c69d0d991bb637687168cb71bb432d46558e2a1952303c7370c0d195e39b86568bc71d142f1473f8e86178a39dc73b0bc51c8e3a085e28e3b1cfc2f145738e4615ca305c71d0ae5005630580148c13182400a46078c0e0052301c60300293b6e06380551f153b3e163819504b60ba2765c0591f6d3ade07280571e893a8e1e18fa09d2f17547c145f78ba217da345c5d90d153a060408eda8cdf020476e465d809a3b2a322c0811d9d18ce0308ea28727020c1c9409980fa02620fcc05f03f10e5604183948a4f176c293420180be08020fec05f03f907ee02f81fa83ff017c0ff4229810208a2110c0810441088e0408222844b0204112461981023a5a113c081044d18062ec8600882b166c20a452b8bb614aa23bc5dd08ed024603e8090812f01f404b44db8b32136a20dc59b0835105e2cd84168827166c20944198b361062294c5db0a5114b62ed852c8a4b176c29245cf8b2e173a0a9c07f02a5054603f815082af01fc0ab436580c20d921b3c06106cd12de1948eb687db017c74042c98ca6068a118c207019a06340db807704a6016406f813502ba00e47b286150c2e186439a87370e4a180c322865d0cde18cc32980151fb6052c7af8f1f042a04140d284b707da0b242d7823109063a6a7c5cf8b00d53f6e03b80df02ba05227ecc4c50065199610386649faf03247b2418385a209120c0c1830bda06027eac20304e93f4e33e82749fa313641a5409580fa08ac04a436980c20da27e7c5cd08ad3f36760849e8d371bb434d4fcb8bda0c3a361c69d0d853f2639a86449f8f01d406182350082022a7e2c1b904da) (ReplayFast.packedGroup 6 0xdbc72c475b986237f41b78dfe83d31f9c03940879e5e01ba039c767010e1ed43f590ab016201f400c802903f21e843b681e903da2014284880103ba073c6108ca7017e34d403f8d770106376c402875b0fd602c403982891baa0bf40c985f10a9e1f8c6f0476d8f6a01f40408def195a08bc6fa468b85b20b962dc868a810f0b9404387e88ec708d465942e58ec61db417282d30bae1eec41988230a721dc4241859500fa01fc3ba878f07ce06644178491030d1dd6241859500fa01fc3c7873f03321b5c0c080ff07fd1db617287630f0a1d8c3b3807d005600643dd8823102e022419c834919891d8e3b180b309320b4c088c07d004e006403f90af092204423b1c0b309321f24041807f215e1d8c23b83e30eda02cc054808300fa00ac00c808107c20d243ba8783104e204c04483db19723354108833b0fa91dd629c85d70eea120c3e947758eea1e2a3b1c7670fe6173c21390af0f9216c413e85d700fa00ac00c808108f20d243b1881b0f7e1e2c4138339011216541f28787196a0844424476d816602c4015801900521ee4287850d0f820d3c0fc87930f860da43db834103da0d5c705476388f242bc3e485d70eda1df43dc85950f8a1cfc36b905b02021d8a3b6c4790ece1fcc85785b104fa175c041807d010214e43b685890a561f4c3c1882d0112084465947d38b2a412c3e9476d810614e423c87670b9e42bc2eb807d01021fdc3c180890eda164c5da882904223fa4416476d884e1e3c0ce876c8fef14e423c85971f66009c014859507ca3a6c25787f58506163a3f9c0b30fdf16cc24f47d38fa6416a3c7d075094d1e3639485c2810f021c3f04787810602047f4852b108612bc1a085738ae61d7e36b83fc895301f4013801900fe04460888188810f1ecc7d980870f9212a485785910bae020c040877f0f0e1d7c23d85c70e521bd429985370f1e3fa43c6477f89260b4c78244a98f921644041807f095211e4241847b0eda20942e384770e4e208c1f186d91dc112a62eb877f087e12a23bfc08301021dfc29985370fab20b47f48828895316442eb8e870e5214e437a40878f6616442eb84870faa021c85087ef0e7242bc37187f5028e3a5c3f940878faa121c3d985910bae1d9c85580870a6e1bd439482e51d0e10cc41142e5a15e02cc24c40878b4a121c2c885d7010601f4039808100fe14e439f86f50de61ca42e385c30866021c41c8fe91069021e13e8487042235f46bd8d491966387c17282e3010e057c84783b509511f5624387b30b22175c0418081087e1fdc3fd85a50b861ca439386f51d1a14cc29b884d213614a442787d50a7617d23fdc43f090e164485086f50e52170c2d187f28fef10fc243808301023fa42c885d70fee42843fd87390dea084438487290b8615942ce85690b3e14646be87fd0a760b6430047f7810602047f485910bae3a1c39490a30de91f1604180810a6a14c43e08fe90f89092e03e8019010200a40ef824a8fcf0b4403e808104911f8e1de862e8fb333b40af8c728fab1fdc173884e8f371e6c0e787e28f9712cc26747678ece0b023bfc5910eda1fbc4138f7d0b8d1d9e85580b1010601f400c80810052165c0fc876705a635d41868fb30f921f2c3cd87d503b21ecc3bf81cf0fc63fa43f382110bde12443ec8389196e08d470c477f81021dfa3eac2d30102417a3e7c3890a2d1dfe6b9877f058e36d461182071b951dfe6df8d31051236c23b3d0ab1dde1dfc3e48767215e1f2c3cd87d9028e1f3c08d87d48f9f01fc5fb80690f9d42be041807f091e42ba777ceef0fa71dfc3b381010fa53bbe3e990b10efd3b962d88eee8ee311043b847758eea3b9441950b1804e006408580a903521f843b38441033a173467c4ee5891616c408d842f0202108c77283fea01f121438e4dc38712370a6bac07d004e006403f900f030135ce03e808100fe32446b9822f1ae942be1f78476a15b006401481d8a157009c09144ed89da163a854c7230dfa1332853c0190052077a852c5d70de9428e3d985330fcd426e0418081200535f62eb909a9987330c6be46118b4a428a147c611051d428e14785c30c23184439950a18106020429985370ff63fa43fb509fa0960ff26cdc5490ac1330e661815f1b353cc613281c103f525de798811c92df25dc19d896ea13b15942b78420a13714cc10887390d1a0b2a84cc1c70392163a84bc07904a23dda84ac1b903f5424e7a582d501251ab61dd831f06be1ab41c55091877a0c7c271835ea11f03947aa42238a26088a846c5a70be9422e72783791cbd42261e88366a10f06ec1104e33861a38ca3a3c7470e4d42162c88f7d1d0d420e643813318d942061c9852c85770aec2e7507f81ae034c642507d86fa0de46ae507b809a044283cc19301ca052283bc22f1fae3e1c04550758de61cfa839c5150a8141c6040826701753d5602b8f54a0df0144836c4d903bd41ae0288032a0d316f42c7506784a206d41168214a0cb03cc091505187924142831c26705e9418624184a50dde1bc4368872b07fe159c2e1505f848a09240bd8fb304850c4616c8310a0bb12c4267505b87ca10a41ff50598e061bda82bc6f30ea1044e0768150821f044c00d810ea0ab0fbc209505384d21912828c32906d11c3637d870ca09f17742f743518b2e3a821a3c347003e0d42826c04b0646))) (q (q (ReplayFast.packedGroup 6 0x39d217dc3db016e02ac03082fb07c2346a17dc3db06de0dd44138d1710760bec4178cfa85f7342c02f8d03040a00ec02e8ce10ec20bec17f87b10b921cc437984ab094a32cc0c784871db50bee02f8d0304a603240d9820500ba33844248cf71966063c38c8f931f5e0a1430a8d151e860bec0f884e31a3d212605581ae9077017c681876109b233ec10287b10b92121476b483586de3932419c025002e3dd2416c8431091025604a827490571364417481d81563ff2408c8111ae20584651481182c6057464c48038b3217ba3fcc06100ba34ac0958cf48f2f167c2f943d98ec20f643aec447086220ea1ecc06107b21da4630473b861a06ba349c761089d18be16e8efe87bb101422743d986d60dcc1b883d90ed2316a1ecc7610d26113c01280170d260d3426c850906e60dc41ec83dd0ec230b43cb805f1872017460485f10e7617fc41a882b0eba214431785c9031e1cc4379882c8e77017c61c81b300ba30240298c55032e0a2412f8c4504061d64793469386e60dc41ec83dd0fe202dc05a805f00ba008c2cd8769181230e43cb85f10932412424785ef0d26304403b81930c5e15242a785ff0452315461d873b058e0d5c401462f80be30e40298c6b106a0984317479d80be30e402e8c090b7617ec2dc85fd106a1e7462a47f1816e17642ee849c8eef1ddc5f68bdd02be2faa3bbc77717c20584605477782c605745ef476988ae1d8605587770ed220742e687cd0fe206bc3b0837306d6312420787ed10211d862e6806100be37fc42787610a1e20bc41947f180c2009400b87f10ff2312a3f8c025002e0dcc1b587f0909b203c625482d8906129a414c013000a3eea40ec7810ec920661f28efa902b0b4418b47f986e60de4287834d1c911fc66c58c488fdb017469a47818ed217343c088290f2d1e063b485cd0eee20743f8878106e60de4030805d1aa23924095840f1a211e067d98769103a17342cb80b70fda205408d8499091e3b7c40c80ab00ba06a43c0819d1a511fc63b485cd00be30c43f887ed105a20523f8c7690b9a01843f8882d0a1a1fe41ab8c4a905b046c3b485cd00ba300240ec4510ed1045608b81151e71203e1b983791c911e7614487f88ed3143c3b4879d0ed6017c00b802303be1fbe3f78dbb041237e23f7c2050f4b081c6e947698ed21e923cec7690ed602ac3ce81af196a30723cec05d181216dc42685b700be30e400b8023103a1e723b4c76b0eee017c02e801700461fbc40785b70ed230244168c388f3b077c6bb8c2c8ed316dc030805f00ba0dcc6dc8d631c220c343b48e6500d20a243ce480f8156018402f8017004606bc40783731b6a38446c98760901f0184630880f102314345da480f815606bc60e806118c2203c1ab88110a1a2112408c1a10a1a20426dcc06100be0dcc6da8e110ed314343b44db580c201741b98d63025e36aa6d0c3e507f9364e287820503be37a26c5c50f069934be20e8d2e9afb018402f8c351af736e41048df69ae7018402f837106fa30d240ec50b103920de1018205188920d60308c6b09c631823d1c06100ba359c73a828909c6399c17d8e788eef1ddc3b24797816e127a3bbc50f0eee02ac0d78835002e008c0ef88370ed635cc3cb8c1d0f4635de1018c448f2f08143cb4d7380ba34f4616812f1b1520de41b805f00ba30e46a3812f1b251dde6b9883500be017400b802305721ddc3b58c391a8e143c0ef8dbb1bf2082442647778eee1dae3b58837906e20c42248814906f10d421c88188ed71dcc3b584310edd1dde6b982b9106a017400b80230eee3024416c84d188a080c4168c2c8eef35cc41a882700ba359c15c884d040e38fa3b4c7610eee1da23f8c7a70fe207b428688369ae720d43f7c0b70fde173a41ac0b7106a127a69ac63d1a6a2fbc02e8d498252300269ac05d182618f631e812f026a337a31eccf1025634a2090c1f50c7a04823d1c7ab03421e8a66ac30319731a9c3a94cb590321dac0d0880a996704bc09a8ce0901f20c40d0880e906b173441a477783da1dda611c5ef09260d225fbc4910bdd20d605b80ab0a1a0f8441a484f80c201746a88c4b025e367a41ac0ab00c2395442781af106a2ed63bb876b06ae1dba427cc4f00be380c02e8d53105221341038e2c909b1d843d3811b0f39212602f8c311bea08246d94843840e08146e4481d8fda07b440e4839840e1d8241ac05d1aa6313c0978da09067018462582051bb120be00b802303bd1b7635d86dc905b143c0ef482980be017417782ac904f02dc05583e0904b10dc3d2482384a61d22302c60503e1206e13081f0902f007c012802b00623a1420b48139d7a0da21e8c3d106d12016260852c900313f484a47fd815e02b42ff855c8ff70c8c1c947f78b7618023f9c4711e111fae0e181f88fc70cc42c747d588e63aaa3e9c1f10f93199c34e853e8f870d1402684da8e1f068481b85c88d2705bc089451d879a147419883948ad313042b485672042149c1c3820f08c21a4c16546e98e1e1ba23e0cf8f056d1efe44288d9020229323ddc05f03f600a405d47b98e521be426647b78a720eb23d0c5350f411ed625984cc8f430cec266478b8a2e3c8c2f9478789763fa482985248f0b12c429a84cd075a1b2437f478389760874293477d8e461b1c1d84775809602623b8c08301023fd23b6ce5118a6) (ReplayFast.packedGroup 6 0x6a204ac1b304a62c0c32982ff0c4619840f78285057d014e02e806100be350c12988271ac202ac00b881d00a61934342809480a70174030805f1a86094c05b80b500a6008c0ad81671a4601dc0ca8ff90296352c22d87fb0442357c11583b51e3a0bfc4244653846a022a1ebc845008a024403080e71056107c01c805d0ca6032c03586150c720f5c41c8d4d01ba4064719884887af0184415803900be37dc02e806100be350c065875500a6107c03586150d26382412a819707ae189a349c30d1091194e4228061104e017c70788391c71039e4228061104e3f3c0734651850a3e5a073c0e706fa0dec73440e79cd60de473a409180c219446cc804500c21944422802101ce056c5d38045108a194403080e702b603fc3fc805f1b1e3f5c30e868504a6081c06480ab002e3f0404840e780c2017469580dd01fe1fe402f8d8f1fae185c7968039020a0fec07383391b49194602288450072018402f805d026a209c32886530142063c0c88d511a8635846a6837906fa3f5c1038d5b1ac6185430b85cd1e863cb407383fb020a003c07081ef0c221de2329c845008a04d4030805f00ba194c7078d611c7203747eb86150c721c6c3b086931ce9194e4228045026a031c01c806100be01741bc83db034a194c7b5863500d6107c3f88fd71a861ef470547f180c2017471a8d4d0f7b20cc06e87ab87f604123c4c4911e111a4e06e81350072185c796810507f61a4a328c827008a0184010815b02ba19440a88d868ca301140ad884506f20df40b1865100c23ecc40e8cd3176e336c3f885ee8ef70b741aa4651904e21140228135007203fc41d8789010a058c3de81810ca20f6c02f80611c1e1dec1038e388f13209c41d804501fe01843d58181102233641ed87888f5720ec2f685eb108a3ecc022884717520f6c20f87aa975304d40638039016a018402f805d1c1e35846c38de7031e05741028edb1d8e0bfc142828905ea398a41dc84500c2017c5f0883b19b232bc1ed84e5197d20ee022816317c21ef442281350072008432883db02a2017c0308e0f016a008c16a82211c4638e40b18135018e00e483b4651831e031c328883b04562ea420f47bd808a018402e8d61191a0f6c3de4be1804205c40a847bd816a018402e802302c61e2416a82210f7a352c117823300c22ea46e7441f883e01846be8bdf840a373a5d4c0171f512e9e0a88810974b119c2f7484f807e0584082484b804205a40a84847802e008c12181d8908b01844228c4a8ec310c421b876110952116030876b1f9e3182420c2890e3120ee0978fe700d520c60b38092905f084474147f1804a005c20583488fdf1fbc625837b1c911fbe1ba836d18911f5e2d185c28fa3067c25647a38192081c12986271eaa1854001806a8f3b0dcc72f476f86fa39523b4c1b70e911d760e884cb06951d5e7d985ee84b3096430744ab840a403220fc2071af90d563a38f78869b009400b859b0b320d3208fd09d09cd039e0128017069101163b484ab008a0d5407383750eba1dba073c4ab008a1d8442580b700ba1d5c60480e70f462114418849f083e1e742e1806100be1ca437c811f0a9e141a3d1c3571061039e05b80ab18b60dac073476f86de017c70684e51c6d12ae3b4806109561d5c63044ab895602dc05580610eae39ac1bc882e895701143b0884b09560d523aec05f00462fac3f787aa8eaf01143b08757109512ae2558757886e20c2255c0b701560f8401280170692103c3588061004631845f584ab0c151ac6030805f1c2235cc707460b9bd20df46f344e1a12617ba1aac04506aa01845f8805f1a021394684435586aa011441384e089cb081c3d544e186de0dcc68b84e1105633ea270c05f1a0612ae10287aa86ab1d843b5845717e90bee23987fa828310743b7411f866a12bc26a84c11082211c29784cc808b02dc05583db05f601141f08bf2822b1ac43578ebf1ec2002408f404585f60f6c0308045104e317a022c7610eba0f6c17d80450fe2008400b8023104e2e9c6158c6920f610340858ea10e29039e1f08c68813f12cc29784ce808b0bec1ed8761008a1d7425586f10e5619040a08e890ef1011605b80ab05f60f841ed8761008a1d74634404587b61d842138f9d18b20c6c022811518860174603818f00be30dc0d98ba51752080c066809f01cd045603a80770eaa2f94607819d02da1d5a073c25300a618a47bb88230c0e3c9427284e101ce03a40f7860b022a1c9c2e18778813f017c61b825300ba301c0298021013e0d541dd81f118ca197c30380e5181e11cc78442fb8ed20bec1ed802310760dd442790610b921cc439986f30d4e12ac252847908f6121c3d18beb0fae41543e847a3816e02ac02f87ef07c21e8a5dac4b109991e8e063805f00ba359c70a8deb025e063c01d81b300d63b6c30a82ff1e861e8c181885184be3eba3d1c05f1c2a01746b382530e3207c414287a2909f20ec1ba836f05f60f6c3b0805f00462f7c428884f17c22ed45f5c4d9204d2f86737855f1ce12f7e02f80230a12409c5dac7ef0f61213e1ba80b70156017c27183e11c2920ee3b0875d07b61d84030805f1cea38442af8e771c76098410387b100c2017c7088e3b040e032402e8d63016a172439787310d761bcc1bf84ab094a00f4097818f0e32121c7d782851db63d6c732482f87c2)) (q (ReplayFast.packedGroup 6 0xfa47704e23915229dc5308435111529ae2ea85d314d5387e2d285a313f9387622b84129c330f2c24f4e099c1221fc21a8a389c13112421888809153372c4544df78b2220726e5c44b0866111c44c4d75815206bc6ba48a9915210ec2268b309153226c21b88a8831306140c480d3035d36fe05c84989b730c8c1ca49f18a6214e44f847b787b61eda68ac4491a2936d6298853913dd36960d3831299ab33542fa4d999d7207625c8c5d10baa2e42694c5d51a51365e37386db1dc110862108d938db61b9a6c7c5a11af5362e23f8a649b0f361c46b848114c9361e23d848711a9360e1ed84a49afb16842d18b849af716448194d77891e0fbc20990491ae70c8c6b8c04f069526fe29789be9ac3123424289209abf123445f4923890a12344914d5b890a123446b4d57891a23626a9c48f07de014402684189a9b3b5c81e4d4b8a6e1bd23afc75f0dfd350e0fc85069a730d046844d35887a0cf41fe46a38df61a8a695c53d0b4e17ca694c3e71a11348e1a090469a3f073c74a4cf7868233dc36a83fc9a37213c1cb4b8b88fa120c5c549bf8a6626fa68bc4b10b423a52273c4b50a7a139a68ac1a10445342e35383069a13165484f4d03951a14f45424c6598ca28d2680c19f0336220a67dccaf18a933de37e87b499c316842e24cd987aa14ec2b04cd3809202623f1c32f0fc532fe2978cbe995f00c400f8cae997f0d0465ac4b30ba642a2659c341083d279629a853913c90ebe39f86c9075d32be19883230209328e1a484da921f12242468485121d23de24688f69933067c7904c8d885a2962632c53d145d31561ca884f8782213a3c2c3db0f0931161e0839498770ca41e483948ea73c7c3a94c118a5e1bd2607c5d3096614bc267cebb099d302e0418e8508261054191810700651ea6041803302161ea25a2cc0b168a11344564c0b888e112c44e4865833e21925f9d03f094d2fc61688f3697d703b40854be58b22164c53f4be18046208240fc023103d1fc62d187f08a3714bc28d4bdf8dae1bfa5dbc5b90a0d2116422874c9073174441c4ba9885a297a5d3c7290b912e862e68c129607046c7754af788562962579d08b18a1287600f81de909f0f342b04401887e1002424ced50b911d1e3a385c289cf0d5c273484783ae136a422c72b1ef120ee2c8859514a520e637a87291ef11f3601187cc9067167c74a482d887a10a451c482b8342215a414c1c104ca08a2413caf30a7a2bda412c5d10b3e40ca40ecf7d0b91206e2cf85a514151fe62eb85d314391fce2e885d315151fc62199032888310fc220888a8fdb067c111470f88961c3a3eec0511fa11ef60ca8f3a8ce30654338469381961a4a3c2c33b0f090bb612d82ec8c1b032c30647b1807e408a109c25b04251d061de87408e7b0eec39e4737826a1cda39ac0370e691cb62c8872c8f5b03cc7c745ab85be16aa2e3c5910b8d191613386448c33099430c47ab872e0e541f787a986461062302c4e30c091e9e1e9826901751e0639585c48ef306e40fc477385de1fda3b5c1cf0a6e4172334c1cf0a6e082c82e86f90cd11d96016801b03bd1d860698f828ebb06e40fe475581aa025a302c8290c0912761e985ff09391c6e2d685a30b522e82358c0fb0fe51a4e1be84a307bd0d362cf834c8caf13d41e8465383823a02311cd7b040e2f7a307c3cb08e61272305c8b7118a073c46c44e58cae197a270c42f086a10ec5b6441f8a6a13321ecc5a109621ee42e240538a6a3a52022c4e31035008e05b80ab00ba014c022802307b20dd41b983e11acd0f6602e876b18110f5e23e83e707f90246394847d07ce02421a6ce8f0be5011602280239f9e008a111d0750959059e23981568283063c0668f54820b076426d40e78b3602d62cb844e812b0a1483140918da20ff2022c045012204ac3b24091808a0244029812d028102464138c6907b21f72011c0450046024404a812b025a314204ac09100a6017460083751aa9024602280ff00461fb405581af0f02115a011c023104e313c1ed87728047008c06380c9017e014c1b9836f1f6638b47138cbd012a365a011c0450046014c1b7805f012237f47eb8e268123011401c802300d620ac41640238c2e008c413804500a60dcc02e8d5301ba3cb401c80250042005c1a483d707f6332c082884f02b605446c1402380a60dbc02f8dfd06e6393430e86850c2a1afc7a180b500c2008c2af876d1c4e0efc2718257040e09d4307853f0456088c70e405380a602440308e28812321140308053104e39541ed805f09ca37fa029c845016e02ac0308053012238ec1be83e11c71024602980e70122011442280391f66059c09580dd069a02543588fd70c2e3cb41ebc0ab004a005c049834902b61eaa1a6c167025600e4030834d0d62081c7eb86170cae20ac30583d719b20df466d43d78366009400b82350eb90d3607f8061004a005c1a4834b0abe143c82484d909aa3a9420f85250f4e1ec43d487ad104a0e247394167819200e40308fb300be01746a18d63040e0df409c8d6100d618743428095191a0174030805f1a86094c01280170696136413a82351a7102561a680ab002e404c270405381ce0114422809100c201742e6882b083e0f5c09580671a9a34e43498d57012a323440e805302ce037c691409580ba018402f812b1a8600e4055809502b6) (ReplayFast.packedGroup 6 0x26c423b4b9396d2024405b84bb09b62a3c1c7849e96f33f5c4e9ca55148e0ce44e94b6f96ce3e0a5b4cb671f4a2c5e7b2856093c32cb44f08b9113e237dc5464adf85ba0c12567c99d0606254a547c4bb208214ac0dd8876820b024405b810493df0e44820477d96c614cc41c4091812212ec25f877d011e01f424d89eb02e712444f74091888202dc26d823f02e60b542848599012227ce2ee8bf693df0fdc0a789ed98aa11da4f5c7cd006502467f38b67010a27b45b380908efb11042cc80b70a1212f426d823f02e61df416a904f13d51b1e5238b9316f22e743638ba293d702144f5477d810a11e4248877c93db202c7c149eb88822d9c3bec0911f063dd44058d031511024653c8fa901221df2147c59f051e40f24f1c97507b6260205bc509016d25662de89610b1d255e16e8a8e9087121468a47a38f46255c4ac47ff8ffe30844218db2816f02dc1158e63202d27865b48b6e93b70acc4ecc0f70b1d274e52a8a79148e298c2418ed293a32bec2b049c59c5e377c1168e20936b287c1088a88927721144058ade90ef14ac2a68220816f02dc4f09051202e02b417c878b0ac214ec1628877108a27644e289d113d626d41ab82dd1c8121de4e9893b13da21dc77489da936305c42f749af935226c44d78b0b1359258613f896093c302dc3c58acf0ac11e2e0258f4a873b278c1ce878b101627bc29e89ea8f173b5c4e1439d8ba20d344f789eb0be627846da84b50b4e0e743c549e3936e278c4f989ed13e2175c2428d8e959f02dc567804b1eb22bee05680af0ab92b3e820854b093d27264e488a68fff1ffc56740b789b202da0b9c1730a4d258614080328f470b7c17389608bf309b40fd45f38be617e42d38afb05ba2c5a3a8c0590f450e763a886f31d1a121425283db073a2cac2ca87388efb2e8c5af8e590efa2de205bc0b709260b5480cc5990ead404e24983ef08ee05b4824500d8342319624283db095902de05b804b069200c416a82451e6208a4133808d035e116476884411f1e0b1471a4c238922126a5f0ce051bbe0814628482795be2114519480b9ef20d341aa873105ba1bcc41384851016129257ac3e10ac12b7e6328a30904f209c57a480b8ba2167c1aa82dd1af60f6c2988ade8f072bfc29e8afa8efb14c42ca83db0ef91dee2e487310de6121425283db148d1b1e29886c6816f012c61184bb2082149c3c1904d043e124c3bd80b708ae302a3ffc209040630c23bdc08d00fa02ec5f08023103e202c3bd87fe98470b5480682450b3209a411480311f66308a806c2d50b32176c5fb8fd18a1e3f427fec3e101ae3c2483d81809df70fa477d4fd18bb6166416a82a11fa13fd62498e850066041c20a4fe796ce1b5453b4fd78dae1cc453c8e89148d3f4616a85990bb617bc23c8fa588822d3629d8f74965b3e945a68b2c9f5f2ba419c8ae09f53295419c8a4681231724537809114a92a4e16e82df15253e965af8b79087a2e725a6c443087e2d3257bc2dd059520b64168af6959f37d44218c3c95330a0c19342af959e0b9c54c40f181de03c42c7423185020aba0bfcf09030105ce16a82450a12075416a85990bb615340fd850f0bde0924249817302f605fc1184f759f4a3dd442286d5948a294c36a8a6c9eeb291c7ba8a6e9f4b29dc1a68a788463144c2278441058a20ec1184f9d8b7e163a7cbc1b70ce13e0e5158a2314521b545124f758daa29525cbc98103da2e5a7a6c08d030d3cee16282ac9afb16845c24bd38b8a3de46be42319c5e31445e98da31c0a38846c282311a25211642287969e730b545d4c08d04912756523843714c52286221844d114127264e48443085a272a4e4c9d5086e27225b1cba9165210dc5b14f2f867a32d2793c7cd01753c8e25987a09e4336f46f085151bb5145e25985169e3f046c6aa46e38dc61ce23f8c5910fe1347e259852f1a3d1d1e2cf874688c70fa423146a18cf21a823e5c7cb0b913c3606882571e353a4e71c86008f973a4c3e544638b62046c2314d938aa6369405d44639b26118a5c5cf4d0ded2dbe5c58b6e9e0b020c7d244e1868210a42704b69890611ec5b44ef38a1a29a2777c6bd0dfd3bae37d86f09dc309c411b4edb8256353a3a9c7530bed3b5e29e89c09d8f12cc28c4ebf8b4e184a75ec47b1a153a861348eec9d2f07b42744e9187a63bb26c9cd9308451ba637485169d030f6c74849e58a6227926cbc3e91b2e3a5a607c593181d2bde7408b1f086a225a44dcaf7166210bc44d4e9b8b222092685c1a11a16178a371c6e308c53a3e0d0878e9d0310c422488a09cf310f47798ed28dab0ce41ed843d0da934561ed8d149ce70ce46844e6780a23c341a44e199c3211da732c02d00620fe2731c0af093d39662e885d317453946242883896cf12245b346d59de60f5a363c3e7071210f419c83db07fa0eb436386d4933714c429c899a9c93007401883489c73154424c4b67890a11fc5b34e378ace342225cc599097241a26e5c48516452e462e98b9093bf14c429c89de991b10fc6464b2d96de111c596430384e20c0a453ca4514ee10f452944e187ca3422200c4830801110671b84411b96229c2708b649c6f38e46468e369c732d845b68437164538de5a5842b16f938d66aa8e0518a238bc6d188411c890ab67c782ac820b00c400f84bd020938ce2198a389c5b)))) (q (q (ReplayFast.packedGroup 6 0x70413281f89ccf003400987489cbf0c8c62a4e5984da07fa728c4870f1d386e2c4847706623152611c5dd1845385e427854b0a491d3e383874e9b97164424688389b8f0b441894d8b80a226820b6c16d02ad18ae02a862a9afb070c0fe4793810201f412387929aeb13f47534d4b8102099405d4d4987760c7c1ad4d2981be06340a541c9844a08840e4852486170c2c2f74cbb8976149a65cc5490a4d1ade36886b699570bbc1604c2389223cda5c9c0c900dd2de665c8ade96df121437a43eb81ba0fac2114b6d8a420e525b3cef9094903a607480dd07fd2c5e2eb87f08347031c0d18f6d00d92bbe241843f17e52ba661884e318950a3613e82db05192b3e2a4904085db065417645178a5e145a547c52f1d8d27c62ec88028f6b14bc3da47b181821ec24f0c48f20a911762ea845c93bf015c7a849d38322407a08ac057022927161bc803d00d927062c98d4a9377129482b8ef0937311fc38e410d809e3b44086455b8b72156c3004349809e0d224dac39b1b5d26be06b8f72927740dc2e248278aa240e240ec2f10175129e0cf8487094d1ede6898c51025635523c1c08d0499186629386190a0d1dee2418e788ec70a6c2c7474b890a362a38dc47d1a511b1e16e8a0e8d3f191c30b40b78912372a024c3c107c1009624287f0802f1f3400b804905aa1b1c12681d5004a1a7c6ba81d7092602da363c01705aa012426c824c8d3f005c16a85990eae005c16a80490e96075436384910e961c6c34f8fd1071a00bc7fe85608e970b541264747897e3dd2363c249045202b4363471b89222d3434f46d58e3635f234fcfd120811a362a6856082ff084411b4017802e05fc4ea8a8c82ff00940bf88a9002d18f631e8c131a922fba2f9c06907010f8e244898e873b121453c4017802e2a343bd8a78802f142400b43558a8e149a00bc02502fe005c012893a802f005c012817f9466287c16e8acf0d3e3a342fb8a60802f05fc25d84db002e308c1aa417f804a308c00b817f073a40f439986a70be60b7418183e3129517ce50b83e38b2214e4728439d866a0094611801702fe40f4394839d070e3b5c820439d94561b1451184850f6d05fe25d817f09b60d565c98a8e82ff40f439786bb066a05fc3a382dd135d05fe4dc89c1137a2c2c4dd4017802e2a3436a801702fe39640128db50ec614246118355073a0f8c5298d09067229121cec39d1cb236d441d87630e721a3437a874b08ee050c2f988270f0626d48214763891212145b646d582fe33ea256ce170ec636f20bfc4bb004a012436a8e6702fe12b42af844f058a397a36ac5090976005c01289f10daa00740bf881d0a4217e422782c5138a1ffc49c49a18106277a410c3e5165d1b5636a8ca29017202c70d8cc10466374a405c80b045a08d465d480b995608bc6e341d985be0b744d0401796f2005c284880b004a14244138017802e00c400f8caf03b227c200bcc230b32005c3ab878713e1005e2e487290da2274c42780250976012441080171dae12b640e81bb0a4d005e2cf80830b921c9c74685090976136c6518ed1003a005c027881d0bf214ec2af854d0a4217d416c84ad089e056c1628f8f1d3512b60b484ac9043308c80c481f995e0e521aacb670a120d5240ec5610a4e0f8405682208efb0b0c722435593c22dbc1aa82dd101636d45748faf1a522bba256c0d90175009658b82d30b3200943ab434d8376089a012c81d05a6012401281a7095a075412486c7069a08a2363c0b904d22bd21a6c7e7043a05fc1f080bb0ac2207c011853b08820d3441044ad903a00940cc849108f22a3c41d877d172220ec36384ad1b6a1e3c53b44ada07a1cc437984ad1daf14ec1a64a8f951e05fc76b4e9b98a236147028e211a2639146aa812b1f0905fe2a5884f2081009624885e5103a0b4c024859902fe075440a82490626099c11484bb05820a6c148858f1d36152c2af80d920e2008401283f89d37158482083c117ed397e6668e5f074e393a71ec0ad01722bd20bfc81d170e41ec40e8b87092201240bf4b87805a40aa5bdcb7b07122e1a709ce1318ce081c71e481d85a6166440e875693bf0c8c01944ad8ac20f5425689df1d35363e1918b4d87960e4a363cb9110761b1a412ceb5097a1b5619184da86ab20ec1aa89df104a29da1aac3550da927c67c19040903b110402482d3049a12447b2883b08f22d344f88f83103927c6169824d09223d9441d8479208220765c886c793e220743634b4d892211e45a6804905a609342488f6508f241046c78a7713be20ec4124d8f9076363c36a4f83897621dc7bac01d0062328a7b2cd1b195e12ec7b28ca30726007405c82209c3b387467c8bf5025e338a7b2c4bb0a4e14ac2a58ed7995e0e4a70ecd03181204d46964d03825204ac60e4b2d8582205258bc59905a612762498756809301241698d03092205ec24e49c9848a0c4c453c26704511276189849d162d1df659689c90efa229a6c7c99b104934564da899c842b145410a4d0385a640625fbc32f07252e8e7c782b296d3124c70e40b79d0a3872024c599016e01245b484570926104c5cec5850bdd2e4e1f78e1c96d3012424980b702fa115c20d410598a238bc1038e04812309ac0fd40498122012408249b184de1572024c0491cc63d62082c0b717262da4082859909b6162424885dd18aa) (q (ReplayFast.packedGroup 6 0x320464184ff20a1199628280f318de065403b8fbf075e31d402c83c7014e009c01083b301761a0c83f8c7118f219945ee43c78042009c05e90bb01760f1c64245058042009c2828673817a42ec05d83c51909141664485050ce600bc1b28c81024e0ebc63a84e301e631bc03b8fbf032a0a14834c7451d932ec463c4673877e0ef483445058a0a16f40934505991203cc6378195075e31d402c807701ee03d47df80db005e00b45d98baf0b1e13041148c77036e0b1c28282190a2a320c33980a70c96053422d8eb48ce700bc1d983948a0b01dc7df80db0ce63d4c3258629029a0efc1de845b19023b2464143af875e425a280c5010a0a163a858c02d03f5425e01681f89f7f425c127802d03f2425c7df8c8904c642c27dfd097049e00b47df509798ea094c63c4ed787a6322234bc03106c9150e2f8854285d717c4638818f050a02f463c826d025e31ec14b8c7d212e0c04175869709ee3dac84a8ed69f4f065c63681951f4d2e4e1038b9284bb031c09d806c842b097410a435b9e6231d208ac11506b542ee0658bdca173157c64440c9819231e285bcfdb18fd42d684c8228a16703245ee50b19cde31f2855c4fd03f5428e1df83bd190212dc6414ed79dae31ca850ce7900f231da84fc0cb0c55425e12a8c78a127157c642508f817217c424f4f67858e0532090c19700ae0a240908f611ece198400781f4824300240058120a0ef09ac5b58c74a0eb091c1168209125541ce128822d04e941ae153812313b303d44ec5069990641446405061825e3b9a7adc251045a3d6c77c505f98f63d1c639505b82b6054282bc19104aa189a82ac5ff093d401683f83b7076a0ee46408c8319123fde27a90509faf0c9c8354fd5832e31ec14e8c6c9f873e3c6364fa78f5a31ba7a8c24f04a2094c12b8c7718ea3d446444f6998f2082406882571e6209d47aac22d18ed3c6e83f8bdd0e26082401d886e9dcf048c636486f819601ba389c37317b919fe1168fd48cef2dac63a81b901a21c4c35786ed077e016c18c84dd1e62425463b826b212e31f40cb8c6d03fa0ebe14e8c7a86330dcc38b8fa7075e0c6464142e18a2a094403c9067045a19dc7a9869d0cfe18a443782e104ed3a0e1e58fd69cdf0a5c63d476980f21da266ed06318ed2ec61038bdc96d72f74565c0d104c2081c1b986048fa7094c02c87491e3606c40db822b0cde31da307c19508e631ba043c0010016021a18cc3b70c1e1c4c357835d0632004c18d87d318fd183e12b83b70a7e150c28985f118aa183c0178c6f032a064c63e8c6d054e048a3e9c257076e363c62a84730a2631bc3ee8195032631cc63e8c6d159631d427182030fa52b2e1538126875f0c6c63f800d0632095c06883b700b618c47bb86cd0d3a19d41ef83af0a7e13742718c750fba31cc8338f3118ed0ebe242831f06362eb45d88531075d2a76271831b077e0d7a279c2d50cdd13b627984ec952b0b54046818a8c5b02ec413862c938f271c62d83731cdd271e1b5836f18d1269e222844b16d5269654e8afd05b62b2a4d1ca9d05be0b7454a41d983b2268c4d382e7138d07660ec89a505b626da5e6c133027204ec66e4b09818e3da2462c875118a04044c74aed8b323f0a4b4c597058a2f3245fc0cb200922e62168b3290df097483940119eaa0454008835a90d711a40aa485590aa21ac0d0819d117121ae4b4819b117d2156437886b033e2152575c0f902a1255e16f8956956b2ad457582db16112afe5768abf05b62c3a6b4c11b13f133b62428a3c99d7119c6c748078bae174c40343ff87ca10b41ff4cb79d0e3b9c7414c958422020c03e808100fe022465b8c950712051c403483d88fe121441e4ce580fa02047fb47c58a721f12374c3890a621ba423048058106020440243b181120ec264cc48719311f663ec8ce49937326c6b4816119d932760b08c9c9023204467547ed890e1fb2058c0b100e60bd2829c2e70c2506960af81a4a09f00c40178282a09b174c298848d0de9412e04080831fd1211e1a28846a08f0d043da4f5d88e6126213ccf5d04f1410e4a58a71039e265281ccf7d19c13cae79584cca06f18540355033896242a2815c0cb1389408e0dd8d8a996b14bc65a493b8b4a24ea74bc5af1d2d407e0768166a033166c7fec2d505413f9e0e7809e9faf0cbc237839893b70acc4ed8f8e9fa3411c3c64de78b1e141c0e18fd0985730ac1ba8de69f7300747dc4fd184d60a8c0fc4faf8aaa1dca7d4c3d30796408277cced704123be27d2c59b0bba123c2f74f858b463b625c5c5ed049111f623e83e709660d0420f838917153d2e02784129adf0b9c13e82ca86ab13041aa4c93808e3d2a58cc493083117a62a39020830b17ac2f4818495a7058c0ae8c92953b2c6456982e7153918161df860499df09a4114428d8b5e07b41464ca187860d9a64bcc9702c205746504c97992e058c6b74ceb99d63202673cce718e933ae67a815f19d5339e673815f19dd3e0e0e78a7e9eeb280c0e789869daf00ec76b4f7386ea373a7b6c0370115061e16981869ecb426411042fb87960bea7a8c1c11f7d3c3684c866e9df33d741394ef1869600bc0854ed7841201aa768cd7708ed3b1e01b806c9b730f046dc4e9b803600bc1a54a99806200bc54c4e41877208d4786491d9bfe0a247204863923a218c0d088fa9cf3) (ReplayFast.packedGroup 6 0x3224271812118fa099c63c8c77176241dc12c8c850cce1ad48488a9d19063a9463f414980c603ec63a805918da3efc06d826f04d231f463b819705123ef2037c06301f631d40098c6f00b231b47df80db08e6320c03d80c900de32241378c7d032e3eaa037c0c9002631bc2398c8308b6018c07d8c75050e320402c8c6d1f7e138c09086ad18fa14541338c7680c703241438c8100b231b407d8c75002631bc010802700c6063c0cb8c7118fa07d45ee8c8900de23bc6428acb18f101be05680b9093e1264178814f0359018e07d8c75050e32040318c7d00de099c1378c7918ee322403c81b709c62ec4411406f80de03f41cc8c8880df016463680fb18ea01bc08d828500c631f41438c8100ae3efc7b08f6b02923b2407d8c7500b231b402b8fbf005a1da463b866f20c608ac17f8f1d18f105260f6835700e22f72037c06318fa117410c4063850e320402c8c6d01f631d402b8fbf01b60a241e3845d191203f47b0862913be3dac330814906ae0d64031806f17b9018e07d8c7500b231b402b80db03ce181c0318bdc829301646368fbf01b6277c02b8f610cc21abc07d8c75050e0524640445d878e03ec63a828719023efc271906907330a1c64080fb18ea138c29d801318de00bc010802700f201ec3f28c7719060f2c239839901763a642918bb6878f03ec63a801318de0a1c640802f01720f1c03c807b18ee320c134847307323224250852309c62edc3f243c798f203ec63a805918da015c7df8f610cc20f1c644826918ee2ec476543c7850e32047df84e3176207ca07dc0fb04ca31dc03c8fbf18f242cc02c8c6d00ae09ac63e81970c621b0c1368c890172004c637828719020e2c24c8c8308b61cf207dc01318de03ec017801b0042009c0168bb3175e07e40fd84f112b10e2e1e58f5c86bf0f2c176c47307250ba626e81fa81fb00b403c807b18ee03f4641414d89c62ec405340fd8a4208a2053d02f1cce0d7a009cc7900b231b407e8c75029a0a2463e8285014e004c64485ff05f9053663c814d18fa004c10ccc8903eb0f4c82a414d814e42cc0098c8901fa31d402c8c6d032601dc1438c8100ae3efc016814d0c5213243608c7707a608a4289852119060c7c80a838a829b0a1c640805918da008401383b3076e02ec83f8bdd108231c2053d0b30026322407e8c7500b231b40c9828719023efc06d802f017209bc1348c7d18ee0a2416380a7099205341dd845b19060e642ac84a0802703f463a805918da064c1438c811f7e138c1df801318f242cc0fa8bdd05120f1c63e401382860a1c64083bf01fa31d4271805918da064c03b80571f7e3ddc3188f250d6a07d463c8bb1008a2f74009800506be046c7a441f5850e32041df805918da064c7df807700ae18c435a8f771e4a03f463a84e301b6277c0a4c74503ea004c1ae806917b9050e01080270ce503f60648143029203f401682e904ca09ac63b8c7d18f2086426442e9829242c207ec287190201646368021004e00b41d983bf076e3224642826d135e080405d828101fa2f741fb82eb1d310526016814904d639bc0fc4149819231e402c8c6d09ba31f427b8c8909e2117402b828719020efc0c98fbf00ee3ddc34d82ed0dda00b42648c7702920884414822b0a2615141438c81077e0164636819300ee015c7df82dd1e9d052602c8c6d00ee064c06d8fbf00ae3ddc34d86290c8e274c174814918e20bfc7d044c980b231b403b819301b63efc02b8f770d3618a43238ff9058e3b3c0ad89d305fe06ac63842ed84ca31dc84782ec88bb0a1c6408c89077e0164636819300ee015c7df80db005e00b41428c79216607e473c86291eee02e463b86470dda0b1c0a6845b21020e646418515099215121e3c26718f231dc85982070ed10ebe1cd87d519050a1e1e78fee80df0a1c0374363840e2e4c143c00503dd086614281fc814f193434d86750c9219840db8289042607bc1388ece80b300bc1438c89078e19940538287191209b463a805904d231dc63c8bb1200e3b2a02cc0a7050e32241368c7500b203cc637826f18fa09a463b82c7036e31e48598363017201dc7df80db005e197c3308f530c8e3d8410c814d0776144c1d743c7850e322407b80f517662ebc2764287850e31e21d7c45b0732320a143c28718ea31ec14e8126850f2ec4017828707720efc642863319010a1e859836301e631bc03b8fbf014e02e401783611902138c1434363814e02e405680f318de03dc07a802f0042009c0ca8c7d1d6209ac6448bdd18f231d41b18c8115963d7c642436397662ebc1b1428b990613748284287a00e1d12064c0c917b9029e0538c7d1ede31ea053c50507a6141407b80f517662ebc27680a70c9614141e380f318de06541d78c7501b600bc01684ff050e320c7cb82291d6a31dc22d8f66850f00bc28283d119020f1c0798c6f00ee3efc0ca83af18ea016407a80f709fe18c43618f770cea029c34c864b01b600b45d98bad175e0c7c28f82290aba31dc2f885fb036e0b1c17682130b1e19c40a6828b050e12bc299845c8a3f01645d98baf0a260e2c22d90970b1e147c34150978bf612827cbc0590a261484341cf9718ed19961e88c8089ff0f4464084ff0776320a27fcc550a92127a053c505078e03cc6378195075e31d402c807701ee03d47df8bb3175e029c33283b7076a))) (q (q (ReplayFast.packedGroup 6 0xa4c14f805d18e6018678d8d75190101760dc8fd6804700846368c7d032e001c05e8bdd0046032442840599d4e3202011c285004231b463e8197000e02f40578bdd025e31c483f8c79040e008c63f8fdb19020dcc0a080010016402c5c94023807a04641bc862b0c2a002c7a181ee800f008c64083cf004632045ee8c79000e31d41038059004231b40cb8c7d00c241c463b82532166017430a861d1e861a1412c82750cfe13741158c731e1e0da202ec0a3190a008c6408bdd18f2001c63a8207023242da02cc0a3190a01740118c8118f2001c63a825317ba081c859805918fe00f41bc862b010e01ec145405980463204190802319020d8402e802319022f7463c800718ea081c85983c9190601ec1b284dd00b21f4c63e4119807a0de443740a38abe008c64081190145045e0c78c708147028c6418c89004632041e18061022e41c463b8515000e31d402e8c7904a62f7410387c904b1046626e8ca080b3017463c800718ea094c5ee82072166004c02c8744822f0f0c7f582e5093d028e011809b896e320202ed0a31912008c640802b89ea4222011c0130056028c011402b802601741428ee7013601740158c7d031e31c439d8c7a814b0a1400981171dcd017e00981191f8501760038c7500ba321402f8bdd18f2081c12981f30cce1a742af8c89078a150c24f409b8026008e7c7802280bf138c85c402380ba321485c805f09ba2f7463c800718ea01746428253040e42cc30283bf00461da463b83c5093e41c4172405f98da31e40038c7504a62f7410390b300aa017c64484e3077e05343f287490e8a189c002811b206d017e849805d86a631e40038c7504a62f7410390b3159602941b983b71912017c63b808104d202ec02e8c6d01361d640a0c0550c4e3d843158fb70c2a19840028071023607ba04dc197028231f202fc00718ea2f7463c8acb19120d4c052801300be31f404d8fc3028309bc0098bb3175e064c0c78c6f18e201fc05d884b0bde05ac23481568137001c63a81b700f20edc5ee837318f2094c10390b300aa004c3138f611f6e1854330807103de046c7e1405f800e31d40db8079076e2f7463c8253040e42cc02a80131f4e3d8433081ef00b30a247e1402b832e0502003c00704da15840158ea3190100ae003826518ee01e41358c7d04da32241278c7921662f7402a83bf005601646418db906463a942898cbb0696183c0288f7718e619d48334059800e099463b826d191200ac1df826b18fa31e48598bdd00aa01641708c7280b306e4837402b97ba31fc1b7802b000e099463b8c7900b21d7483a8c7280b32f7463f836f007a00ac003826d19120efc1328c7700f209ac63e824f18f2017c1048c7318f63f3c02c405fa1662f747ea862a8057001c1368c89077e099463b807904d631f41278c7921662f7426e84f103ee017c641809b18fe00f418d836f00563eea04dc3551b71017e6448c7700f22f741c38515063e14b4015897306de31fc8378c73048e08b449b402b89ba0efc8598bdd00aa004c1048c7320de31fc1b7835d0d5e3e3c7b0819718d9001e02f8c7921662f7402a8bb3175e001c6428f57190601ec0158c8101360eec18f82090abe31cc63d8c89212a3d1c3bc829d05260a7c12b84dd09e231f4636858f032e3d84357835d06ea0dbc6438c7f0b9a0f72015c007190a017c1e180bb005613f4808409b800e321402f8387078a352c05d8c770abe322428a855f0a521eba003cc7917ba2ecc5d7809b19020edc0a184dd09ee13ec2788c8904ae0524003820918e631ec33b8f470ef20a7429f8c7d052631b4289858f032e183464183cb08de3c12003d0b317ba048401a8007007a00ec38b8c7f18e61acc26c81b90d0a3f040ee414997ba185435583188287026c6408c7917ba4254639803b0412048430e86851ed23b5c3dd409b89fa026a0a0c285024e31b2090c37310dd04568308c7081fb08140d9803b10de074432d861c81f7070c0fd401184ae3d82006c3b7031e04c41b8841d01f6003400840fb82620dc40c7841d0229029e1db836b1f1502966408c7507a62dac644409b8d2e42aa037cb0920b631ba02cc3bf190e095c859837500b231dc03c806f18ea2ec4302406f990e0dd47a3875d18fa0a746369083083a065c008405984ae42cc02c8f31176231d2031c4bb09b501661ba860506b5015e0a88c6e804f0c8432b402180263e3a00ccc7117ba00640138c78803300840098029003200ac0418c830776320427a8812804f017c02c8c74804331c45ee8c7900420ecc05d805918ea015c03182eb004d018e63e830117ba0084097809b014a1de463984f71df20fb47aa4059908231f402bc5ff004f0ecc24f402184da09bc63a884118f9004e01782871902004c637802107660eec0a4402180b231b47df80db0042009c031806f014e322407e83d30176015c83f8c7118f22f74097814080af048403780a7191203f40a1806301f631d41438c8100b231b402b8fbf0e262f7463c8fb7029e1acc35a8f250c3e0d8c08b8070829f0a1c6408713014e322403183d3002631bc0178d4902930bb4641412181f63b2463a40c9840e31e2053cc79050e320407d8c7509c601bc0a1806300b231b47df8021004e2ec4053818f18e223bc5ee8acb190901be03180fb18ea0a1c640805918da3efc03780c90292) (ReplayFast.packedGroup 6 0x3c7a176c5cd10290bae2c984b10a6a3aec3d042e989621e82170c6430dc10ad60cd8e8b14a22b7a154c29d151210ec444429f933635ea14eca43053a143c53e429d94be1434541835709620cec3d086ff0d7a2544444828f887217ca02ec05d1ce907866a981e085170b4418741bf837e135c81342878a5e14dc4e142798b762e8a13ac5930b2a2c92137c4c1098608a212cc25904cb10dc450425984b210ec2228b1e84b3225c216889884a720b444d8b23114610e45b04219a09e0caa0fbcd8d1a8204bc61841f3896232ca0f8c5a503df16447bf41df8bae09f438f41c388661f5a010c4290041070616e85f68373076c7c881de836f12146c141ad8a5e3cba0cbc4f71cb1047e2d686d90e06047a0b6c5ad213a13aa0b5c085045e12b20abc32b06c1053e51f8341146d05364b7814d067225c20a6c34112dd052611a822f1b61050e0698096828315243b9411d84d60bd208cc2db05ce2c1a08bc3c10725045605481ac81931c742b584cc81770b447d240ab86560d92053c48f093502965498a9a8147175c6bd409d94ce25244c9876b14d1026e16d819b127502562ed85ee810f15347f940718ad63a52037c02f003e042a032c083079602ea030c7b700c2337c09c8c0080c304cc0968bee80bf17e4293405d938e0de4630405985ce09f408d843b051d015e21680208047115c20a402187ca0d0424483fc803309bc05d401381da05b2008c0cd0021002e690815f191500261698312800f012c4d040058882344a001c0031ea231e2001c0070006401400180051906002404d4005804231b41de8004801300846368007076e0efc83f800580323222001c023000a31d40018e6f17ba3c4c639820918f1000e0028c75004600846368bdd000604bc63d8c71052e3e22001c02118da000c08b800300de187434286150d560084636819318de008c0028c7518f2004c00482a30552002c640805718e6016463b81c102a219bc279824c80b3001c05e907280af001c83f80ad015602a40098bb3175e06e402e8c7f05d2029a005c02118da064c6378bb3175e3fac81285008013001c001802118da064c6378023000a31d463c80bd015a2f74009800918ee3d6c82f400982a2069c83140038046001463a8009004231b400380bd17ba01547a480030076277c6398285022900260108c6d000e02f40568bdd00262ecc5d7807900f601dc04e8001001231dc6418c6f00d607040a886150cde3c2431c846d023a2a541858fe0800b008c0108c6d17ba004c764800518e6016430d865518f6002c17f830d18e2063c584874302b601dc02b400b97ba001463981b3000e02f405680231d92016430a8f4303de0a140058c791eb63372005c02118da001463981b31d92016430a8f4303de31ec0118007017a2f7402a812f014a31c4313830d001501660028c7317ba00ec764802118da001c05e80af00d604bc638907f0232048402c8c7e800b3b240108c6d000e02ac5ee801300c204bc638907f00ca185408c8c7f000a199c33086b500be01e403d8c772046320a02fcbdd000e0084636812f18e241fc08c8c7f017a01547b0805f1fca32041b98fad024100167648007004231b45ee8061025e31c483f80650c2a046463f8051000a008c63d830d210619440f7400597ba046463f8007015602a400981b1000a00cc0908321190101960118bdd004231b40308c7b025e31c41868ec9000e02f402a801317662ebc7a1800b0c4e02940c98ecb18de31dc0a8864502d617ba005c079001631dc04a81ee80c33b2400380bd18f2018417f82791d92001c05e8bdd00d601bc000806480c331e47648023004231b400380ad17ba0184032818f18e241fc03786151e8601c46408acb191217fc17c4071800e0084636818f18e241fc0c98c6f1d9202bc05580a9002601c41d78c7e80e301441908033036207c426e8ea680df001c0108c6d031e31c483f80bd17ba27140388c7f0e263f94640406598f23b240108c6d000e02f40578bdd00aa189c7b08f490ea21854330800500e207c41ab84dd06ce3202030c02118da001c05e8bdd00f2027463b80950c7d01667ed8c80804731e40118bdd00b2082410380c918e606e463a4059800e02f45ee8055004231b463e8197010e3d84330863b0c4e193c30a8023015e028c63f806118ea0a24428874506c601bc26e806502420162030c02317ba018401d8c73022b06e400380ad03f10186011802118da31f40cb8bdd00aa001c05e80870c4e18540518c7f015a004c7a4906118e21de40308c7281472f7401e80a2810f008c63e802118da001c05680ab002601e403d8001001631dc641808718e606ec6c58c7f0192028c30a8f43022a1de463a4115851207ba064c007015a2f7410381f918e9028e00380bd17ba004c08c806b20fe0452043c023004231b463e8bdd0412021c63a82890f3d021e850802398fa008c0438c7480c3001c0578060810f021c03b8c6f00f6320c03c8c77000e02bc5d98baf1e6231ec27885bd0526163c23a8bf6810f0a140108c6d032e001c05e80ad17ba01543138f610c2a193c357863b00de021c63c8c7f023208246398801212a320426e80a680df00846368197000e2f74009907f18e231e415a830100dd021e0108c6d032e2f7402a8007017a189c30a80af015602a40098bb3175e0f5463c80d918f6)) (q (ReplayFast.packedGroup 6 0x5fe0bf809e88fb12d423e45718ed6073c138817f82fe1c022b4c2670bb207242378f0c80af015c51b447d84fa16bc388405780ae09d451f856914760d0429a848908fa1d642868b548ad30d040ef85710ad228ea2b8c3410a6a2ed452045698dfe1b5c12983d688c3400c3268cb883bf1f34172854f0b72176426085e906aa3ea4755846f072641c45db86191bce007c57685eb1f46158202bc2750d3a015c0ef85110b72153c172877305e20e842308b4116422d0c1a08aa1096609f42d285350e76208479544618a9e1dcc39d847f0ad22ca45958a9f071212cc13e85a508c21c422b4c5690a9e1dcc23e8aa90b4a0f1c5a443a1898217a47d48eab07420e4a2b4c47d16b511861f48b1e885b12c413e85af1e55077e13a8b3f164a2d4c23f83e7085a2d441c481df169e153c3b986e5154a1184373872b1d0d077e1f38b53096a1684255853b0ee61b9455281df0f1912ae23f86e8885b15240a085110b7213042f482e5169a3aac17883a18062350a02bc2750e760e8459f8b21168614d4244871d0da6015c59743a184ea1cec23f83a10a6a10b42558b2916560e2439f86eb08c2159c0f744ab868214d423e8b5b16c61c6a216c3a10a6a11fc34e82750e7610b459585e30d2a15a459385e905ca0d541c382d9041e12ac2b882ca8ad31cec81c442d8a920e841a385d9068210b42dc84c10bd20b94755846f12d2379a216c3a104ea0d0429a847f0e761c7438d86fb176a10b21d0c69d04ea2c941f383a11d3e2d421d0cb5307ce11fc2a486e507422d3c2f482e5070e0b64230856920610e8623f85a107421c7a372c8b916a50e861f3847f1e021ca436886e507ae0e84230471f8e761bd439488b90b851a7656e8ae115b22b541a085350e3e1c6a0b6c7cd02da1a723b1c32b174d10b65ab842d16691d6639d90328ea316840f74749868a1f0c20c474596560d045a94743897632e239ec7cd1fb119362628b4c8c971934325473b8bae283a38fcad7085a2b52255c5d51d39028605f84ab1f2602844bb4213808208cc0da808b1f02084a2dac4c10bb616d42cb85ff204211bc25b8de68e2f27647c747138a6a1b02386c5310f9d1bb61f281de8dc7123c82246e19db6343236ac2051a7d1b0e29881ee8d8317544dc41b9886606e21e3c535078d1ade29a81ee8d6b16d42e746b38a6237da240c48121491abe2aa8bb68d5b082461c469f834e3d3234ec81d061d1a6e2d085a512b51a66292852b04d23d922bdc2670af51a5e6e485cd1ba51a0e249841a8a2f1c3428b467f972a084457846778fb2326c0b1815d192105fe33d817e845b08b465346758b1e11be23783cb17ed0fde742841880670fdc1fa80328ce701e403d8e2487bf0ee41ef4671890a357a333c3571021140622b8d7680d7140434f806a8ccb131c10f85268cc30f345b6460d81021e9a302c60d0c0a23ca32fc31914ed196e0e7899e8a5b13141c8852c8ca325843b1418b83021e240c5406b8072031c09a806a8c9f01e41288f608c9b22a45a58435113d192e45488ab167211245be46498a6a14e44f3442b80de1eaa1bfc42b1da61adc1bf464785aa237a322cb4d0bd1190e0ab85068c7f164c65a463b92ae2b8a31ac6f3094d18ce2aa902086c714d41b14631879a0e4a315c13117d1188610783548c3b01447a2460d91c61816302860d1201183e0da81b31be5183617388e48c0f222c46f810114a5181616e82db11d917de0cf8ade8b0f3a34846415195d63b8c0a843c98bda136c0318e1a84bf29c446c819f1459096e12f825b1bdd0dde1e48b11123e066c458426d82be0dda100c3ed040209b465d457b8b0215ec2c3858d216917ce07a81228b97054423b41a5831a0692195c53506550036067800c8ae7120c69a454d85a636920bfc53302fd150e16987828a3f176c5f842a7854e047211fc23f1de9141605f8ec68a03057469444c98b82132227fc0d5205113ee2ca8572809b01342e544f38a5e33da275c493181504b60968d028993167c36a44c385a20932250c4850f0911d6069902888db1644536446981a620c222ec04d1ded069606081a4884708bc7b643778186188202ec05d138e0dd41b8836d18b1017602e842306f60ddc62f44239cd20df462b405d80ba39aa1eec84d1ca909ae13581fe87930f240ce81a111f90f264328892878f12141a0843f1fa10f0e22588491e050d8e2c8871d1af61bec2b287a0823f0d8c14e8a8914be168c53a8433023e2fca1ccc6f90b2212143d085350ad61bd208fc11f14620e6453a43af9dde2c2a1ccc1a111110b2616d8358855316c41ab84b103da13aa0b6c1a7062d047e53a8a4307b6047c54582c914fa143c5448a751486111c1b18d4c823f0b2453e8a750a122a0c08f850f0ee62a2450389510b4207b42e2872f0e4e1c1c36c8a43088e297c1ab816c823f0b2453e85091506297c154853b14860d5c14e8a891e02047c39342c994be0e6454487f90a6a0b221ccc50d15061fe41b182eb14850de62a78772859329d41b187f083733dec3eb412983720932021c3e50b4610fc24185c315de1ca439387310da21b6437983ff1b42108c1f584a50086063c0948103019e18d416443679af6170c2b587b886c7121453a435b8ed61a8c183435984fa3b921a9c481028e1b8a195c4891a450c6e2448e728633164441c42f98876) (ReplayFast.packedGroup 6 0x15b41fe45f58f4617d2450c2fd0625226e2428a2a9133175c2e989b291270b5440148918b46168452e455799763fa42ab839291133cc412247c18b761f02436c2f30aa61fda432c48d11792146056902886130c242f7484d942e0b74515405f9e62017a425c53913212126298811e9073218c0cd819f115d20c60cf8c64905b14e44c648279f360922411c8ad087e2292410c53516dd0776018801f03b918ee2eb863a903b0f2c40941c9839214a2409c3ef091e03b62e580ed08ed20062cd85dd07de163a137c26704dd1f9621b844d10d91f66298853516a1062e00d808f03151f5e7a584148fa7279437a447b8b3e11ec76c41e187de07823e7c3d30ee51f362eb89c083c3166c2ee81e08c77174c57c45718ace163a23ec48d11e9118e16880948857049c6aa43f78a6a0c6214ec3910a4909e60108a46823309e454b827902322b3213cc63b05b6255c556412f8aea4082010c5d90042166c2b485b304f204bc0a082b905de3a44172877f1f9612641f7815108ee10ac62a412f804215a42d9829d08c6250c1f783f7025e076c2cd85d908fa14346be87fe88fb16cc2ec848f07de166c28685cd02a23b42231c12f07ee346c51f81db0ae10fde097856904f2076c01085b30b3640d42f582f103fe11847d283090ffe250a097c569004209e405d85d9053a1f3468d859b1d8616cc1fb84c3030636fc11490b5003a00b47dc84030126048c06980d5025d0fde010856904f20a7428680bb147e283c2c987cd08fa346c2cd8ec308f21d743b2812307ee27e451c8a3b10fe382423147cd81761f2e2a4864d9d5e158214ec0210b36124c13c82d3012a17642b485b32032076c32683ef024e26343e487cd1286073c4fc829d141e28e43e5887e8f9b1764010859b0ad216cc80c849304f20b4c04a864d07de1f240ed898d024e2b744b88aa5113a2d4459981310f97046c1088d308f934264113464d8bb2008480c827903b6166c24982d3012a193451f412f825e250a326cd1b0bb240642b8c127131a250c4fc8a39147621fc08f81cf02360e2469d43f78f92241213cc0210ad21f342b887cb147e09e428687cf144509e62ec85b307de166c24790af206a17ac04a82f31e1a0b5c65c90030b16131c6bb81fb0b9a09e400d81071d360fda2b8c5690f9a28fc3e587d30a1a288c32685930fae19344a185710fb211ec51d47d98b261cec4c68d0b10fd1f5e39d8adb12c626a456c8ebd11211f4e2d9909b206a0bcc38f47cd944628fc2b485b30a1a1f2c3e687cf941e250c43f8571131a06840e7827106b605fc5aa4571939a2d1c2b88b488f9b152481a8e3d05e911862a4846088fb1cec5a38b3d15462cc45a4847f07120fa423e47cb8bb2008480c8a3f119e288c51e819f0b261cec70485351ca11f2648488e71216240c42d88bb0712046c0f68d448f8717643bf45eb8a9216e426085eb0bd1077e0ef85108ad321fc67685688f77084454745698ad214d451f456997ca1cec37a8729148a3a2c51c4461a06a15a42304463828e118a3dcc6f70e122a3a3dbc0b708291eae24687aa8f5f36fc17a47ab890a241a3d4cae1160a0b6c5554131839e28fa097c87f0f5204bc0998131183230541cd8c1a825f1eac0978c5b18d20e6c63347ab9b4e26d46d647a98f521eac6018c07073630123d5c13b1a4e082469247a99ace35741cd8d648f4f1e9c3d4839f073633123d4ce4b074e33223d3cccb1cb60e8c726432d95320a0c196479f80121e3665583168f130cd4341478588f63e123b4ce3314791d8e3e5811e831341940c4475fa09e055a321c5890b1a190a3acc23512551cfe2d181ee8e3f126438dc0af0c590fde3e683f68c1b1f3430640338f9a00ca22ec7cd08b919463e6865080cb1f3403240878f9a021a003c7cd000d1c463e68d8a80331f3400c462d8f9a18b237dc7cd12b11ba63e6903a8da71f3440e469f8f9a209a2dac7cd1fe9159e3e6896089f71f346c944eb8f9a13aa279c7cd0f5113863e6907089171f34816442d8f9a23ba13ac7cd1d6102de3e68e8480af040443f4021946e02dc2868a3907ca159c01080b700ae122c51f8a0f04ea1cec270842909e610b45aa8aa709660d0413e85b109f513ce22885b6885b28fc29a842c89c314d45a484e10b6e109c2794567816e015c51f85b3028240d42da8535148228e4216c3e5141e09d439d814f085a27e2270c73b16620d045518b4707ca10b202bc057146d120e0e68c0e80af09d40108a3f0906122c3888057197e2cda02bc53500ad120e51f8021016e16cc13a873b206a0b6451e84831602240c29a8c98890714d424580568043008451b405788520f9439d8d38804309d402b80b7092228fc51e84830bb20d4439d850d0a6a138438e86fb0da600843b5814d1769138629a84830e7613844e540b78ace2c9429a80b716462cac39d87f1163d15de3aa85608aeb12dc28341878a7200920c2c7cd05a612442a4909b012a15d42bb8497206a149440e8473034e061434f8187192615822b3c275147e1224220814f0a6a1cec38e8d090da6159c6bd86e880432d1c0108b348917122c24189068e230d0465a8b488dd734242b38d7a8dd32d2c0108b38878f12241a083c70aca159c3af841e8dcf0cac3c646e5888a1d8a34ec22919de099c300464d8a6e14bc4e74619898218622f5c4b70c31))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4319485386ae227a41fcc5501d920265b28b7306ae2caa3a2c9b50e890f261e484db00fe1ba23e3c2f520690cce19989ea898b1624262834b0831156629585250ab2421a158c5bb1f1e0ac23c8c8530f2220243e38c95107d271e2ab83231fd127162eb85d315fd078e22f81e30c01270e22c84411c3926fe22b9048908332946608be71962323c4208cd0824300ec09049059b1e149245ac5a11169021e0438526866700cc19948ff8a6a23fa14ec52901021cf414e89ea8b47168c2d08b8091d342bc47446118aca133a274c4b109d104762aa85b9023a180216dc5a10b4a241213ec27d05b618424d9c1a1033624824d7c9b3112a068449048ff8a7227a2476c593206523a639e8800912b22544d988fe91672d6c1c48b42913b23b44d788e890ef41447cc852490cf22cc433455d8aba15821b4d05106d200c443b4897912e0d0444e49b9824601821b3c56306cd26a660989a91b3921de2628876814b2afc05282e715262b42199c391066526d619d833916e10abe55a82af05ba0b7c54849b3833a066c58948b39166067c44a49af85be238a4d4c36f1b3d133e2c984ce86d30da41e890510172072243bc8770a492616017848f0722172a3bbc4d90a2119de33b8776920324044c249a790221ddc1b78c970006269c0af8ce8934f33cc1b78cf4934b359c83e8c089347124c1a346198a8e1862484c4bf09b519de33b820512111e763b7879c934312dc844904092ef39e40cb8cba8f4b1e9461848f992160c523f2c7e5101d04ce70281331a811fbe3f788f8906f30d41b68c328f3b395c3ce8c508f4b37fc1b98e0289eb12dc27a90408a53149c29480830e791ab635688370f4a30b2356cdf90d5a36ea4b9cc2d1bd60dcc6f446e192e6081c37049739a0a04ac6a349719bb20dcc6ee496f85e218b24b4c969186e0dc461a496986ea0df47074919923230e24b2cc391c220dcc70a49639c52389c1b78c3c89f322f46bd415789f2055a4b0d01d040e2466706836f1c21242e05681a890e330a46178515183d145e28b809e906b109c1bd8375203a08246f1480f90e210e44be43dd87ba203c41a8c4e8edf1dbc627837118951dbe1ba876e92030e244bf48f991f2393a367c7030d9d18fe1b5863e915722ac5be819d1229203e407836b189123ee05c82fc835b164c0d648f998a20dbc72b47238b2a1c8c37e833d099a15bc684437f86720dfa479cba11839231e19c835706fd22e62ee84911005226e1a281090dc511f6480847d091a23e427388fa88ff123423f88c68b570fbc2d5832308ed21f62238c651daa3a22064c5c50e521cac37c80c883e3175c0f848798bae07ba43ac5331bed217e25a853d1d2d1e0e67287831e4d216e2c08cef0af6180241ed0af1079215e2428918905f23d40f747698ba6164460845ab87de27b211cc5d303dd016611c805910fe10fe21b88808703217c21b885a84730164226876883130b6c1814059823e016443c818900b214c421f89f70b921cbc35d87290cf224f44c389f504e2084411c850913fa28144fc835700d20e041d38382887f172439486f9127a3dd404f8a02831301640c485c90e52164482688c8831314c42e08059031210fc479895a831301640c48a030b921ca419589fa831301640c4882b1402282c0d0859f090a2fca0c4c9f700b301640c442c99cb2158202cc5a50b861ca434780590b5620bc2d285c30e521a3c2e0890b08ae0b223dac109020e1ba2343c1ff1cb238f22d5c5d30a62226c6fb443f85aa0d6624988b880b3170402c814f08f2174c2989084829f0b5445c4059829e01642d285c30e4e1a1c42b8a5a829f053c0c442f990d2073c43a41898b4a170c39487270d0e1644826843e829f16940c485c30e521be43da8f23029d0b262e082c305f1062602c85a50b861ca437c809f0e661a9c39386870d1e06244859043105e0b240d08989060e24fa0c4c52f0ba637dc2d285c30926170416182d5105606242d583590d17121444145ab8e4e3a342d58a6286b3046c5de901880b328b42d285c3144e1c9c343872f0e0e288c4a0887d141a0aa402c8359145e1a2c51a495b8ba637da4acc941039e262a472c2110a7a2a3a426c84d14f10be609382f8903b340440e4857910a0b2450c482b8bb240623c2c82b11c910fe46988cd10ae0b2446543c7887e0f1a1efc0d107bd108e05f842280e3158c038443388661e122f9c0d7035d05ce0178172854b0a942f940c98b260322062c0c51fa5255e02a8f4889f70b4c27d495185a22722038c5df00e123ae066905690b33ca478641898cc60622417c875105e21ea415c8eb0342216240ec82b11ad204e2bf8642872b204c40e83949277013c1a743498b1e0c9c2048348926f20f46fb4901891a2402473c48d11cd0d4e1f483529257168c2d28ab8923f16942d08ac6904f0b4441381829227268c4d2490b823e289c5098991105e27f2484cce715a632746b549078bae174c4b248bd8b4222f2482cac3087e2ac2411c9a7104523de2cc8ede91eb12142448a4a91e712142448aae91df0b0418748ed891a122448948e9891223da143c287137e2c52473c485123d238e244848d11d121962448864917b168c2d28aba9177209c12248b993e2005a458c0d3049122be4099048915b14e429889ce914b11fc51d48a381aa0922375c6eb0f47) (q (ReplayFast.packedGroup 6 0x242c11440038b82011422c805f05fe1d1c1138041000621b43b987750eaa02640fd801f0d5a195c02e89428083017c17f80970007043c265880b118a000c67e8d071a1a01040da8251018609dc340865903a5017e45480450282126c2e0806301fa0d0c8258045068a159c2ed83ef09720abc05d84bb1002167422b89bf021600b402f86ad014503f612c80450b8203f4157818681fb142403180450b82116472484bb00be05042e0838f00c60cd435680fc831312341c0844d0876240a0c3c4bb00c6176c2cc84c308ea012c40a8dc719460a4414d832681fb21942e480fd0e521b4442a414f85a60d62086c485063101160868045031217041ac82d513ea261c50089fd0bae061a086c045021a016416985990e8e27cc0a784330305053e167810d829e17040868044829f01142e08491029e17041c78044831301142e082bf05aa0d64022818900b20afc2cc84f51d86130c3a3817b12a10436031810d002d0afe022818900b20afc169845489f336fc11244558b820d6215fc1890b4a266c3fc882e831313e415f81890e86083c454845489f3011427ac5c1002d11564a08cb7127d10ce6df8228871f018c00b82f7871e04320c4c0450312016416985c106b201140c480590b3217043a382f70986005c2ec83b19dba254217bc189059f142447a899b023e174c16d41898b820afc15e85db0b4a011428482f7203222a42e287310e661bcc35382cf031206dc242873b09f1062651589950312285a167c2cf10590bde2e0825908a90afe02285c1055f0b4c25d80630b32005c4f985491209051e2e986c2808b051c15f89fb008a051c12c42398472047a120c5c1048101160228147121e047c29881b2808b14240a382bf0e8e07f402285c100c60abc3ba8945149e23444c781ed01120b0465642bf857e0bdc22189f885ef0afc17b811f0a62051c47181b285ef142415f8a050b4223240a388e3008a018c19a82af13f2261c22185390b861ca436283b107b62802167c539036e265215fc5a5057e171439486d1028e243c02282cf00c60cd4157882d1da6212a167c849057f051c48785a504b2170c39486d1057e018c19a86ea857f051c12c890f03650abe16884c30306087427f84751b362282130ce1f03dd06ce4ad811e828f051c02285c10366060c73c824185821ffa0d9c147008a252c4a183db017625242198946828f09040a38509014a16846ad859119c207bc394873b088e06ca120c1470d3216440a385c90e5206cc100c7310de606da0d9cd5b214a285a0a3c1b30a72051a0d9c5c90e5e1aec284899b00c60cd429c898d132a26645858990828f26342238994814719c44a587851286111c051893e823301bc1ca40fd863237dc2eb8966814b29042238a7281371cac36087290ba6413442b86f4810f051c16740458136096404d8427008a016404382f7045612ec2ed8599099617044ef82bd12ee029482488af096e14242df880101e20a0c332855f01f9029602c89770b820af4022809b00c6021c4ef82f7045612ec26585090efa21dc07e409b8b820164022806305ee0cd440d809b0b861ca436886e7113a0abc6d080a48137011404d85c100b2018c25d82bd0a1221dc08c840f137d046617b8e451cae029408c83571225026e02c8063008a206c2e082bf0b861c9c746877d12ee1ffc2b0853b013504762f6824c808b01141208258808b016425d804509ea0474357404580b209040318e49040212ec43b85f10a2617042a482bd089e377c7028e571cc2257c0d983bf008a09842718ff10a890906454805904820474350424180b2021c25d85f50c0a123c03185990b8221dc15e89771972152404a824107161ee234cc73b0f5637da302c48f07de12ec302847715d620022fac05900c60d0c2a48b4d2081021e2848086813717d404d40879152021a086c54912d9021e2e0805900c60af4043810d0d3124b60cf887c90ab178442a8da1128d115622a895e90ab14e449647858a7224a234cc77512ee113c3c2408793d2021a0eccda312be2152043c05900c60d0c25d904b0b3207642ed858d0b021a641c980b9015e3d9404341d98b8201644fb8063057a12ec2ed859913ce07624fbc05900c615244b689e985ae3e923dcc4570f711e8e3d186f48c0b17ec82041d985ee01640318775199a39140ec80890c09279e2028f9c90a309147fd80ad04511dbe428822881fb311c6fd8e431baa1dbc07e4097812e2bec2bb496d8efa15824afcc511bbe0824717477d8abe3a9482043d788860f5a373c45508821df2222c4450dcd21ce29a8872918710d478148738a7224ca04dc873118625b44af809b12cd277e0528437023127662af805c8f2701f4356880b0f25274e2c781cb016d273e32e8b8a939b119c80149399182022449c49cb8c4630d41018c4090c715242dc812f898204ba3dcc1ab1c0a368c6668e611cae36140af84e310c50a762a4829c8d4312ec2dc8555025d08de11b86a106051a263dc809e851b1bd4344828c85b70b6c6fb49c98bb2426434e455b85e2156a16dc2db03dd227e0568267117516c60e784ce8b5f16bc55e85ad159116be2d785b1170507160fe8e79038a32e21c7c5491976410444f838f015a0f84346489fa10e1d1c1104785835633347028d131b4621540b1878503da218a33acdbf210d18ce2dc85d90982) (ReplayFast.packedGroup 6 0x1694577443390a209321ffc4c10df50fde6ad853500061704064833b0ad10f8e1aa8e7910c503262c880c90aca158c85443c98baa0baa1b1c44706c50f1e310811e8787251c4c8876b14b90d9e2eb84ce86c714d41b1833b06cd0ec63258437089a22021d2c33b112d0e8620a87d71de2104a1cbc3ef13090e3e0e3885a8703123c2d541519e6a05421bbc547074105b6168816c85bb16a482942cf9e163d9215ac55109f509be17f883884c30bbc3e0418b85aa062a120c5a9137507c61b78bd683bf0b4c1204043808607c416981df0f9e21b43c18003008607c40ef87cf0ee6050429d837905de117c130839704de13ec3d9811f0f360b3a137ca6b0006279415a84851bee07bc22588b484c30b4c24884fb215e12a20efc04303e217040ef87e70a8625bc05c41df8006077c1378a6b13ca1d2c13042b5a08627745c48b950cfe370a137c04303e209bc03982d30b82125c3698241834e0902137c5c10171077e001804303e217040c2c18503bd0906160831683e307c402184c304820bbc3e7886d0916371a120c04303e2060c2618003048219c415a826f0a92153c483869b0d6d09be2e08e790ac203547ef826f0a210ad60018241129909be172826f176d09060f881831cf209020f8c04300060ad40f8814106f2279416e8671120e1d444a742dd828227941bc8d5b0ff20b743a88998859f1a2428b8211071228520f8c0031ab60b3c439893f03e224f2167cd5b056a14d416782dd839e053a167c9870b4a07bc0a785d7039e262215ac04300060ad40a083791aae27942d18238856b000c6ab89971406286429c81f083a30fa42554147884e1e22021c043028e000c54081d114f20f1c1538a5483a3010c0018a8111c229e424685351442175c3f88a628087051c0218f790e521be40e8811f056a3c8c8238a36857f1e5c66c847a83a3051c02181d10bb640647bc87310de6167c15f83c7018628da15fca4b088a220a15acf790e521c2c37c81830176083c28d8f23071228ea0e8cd5b07ed010e0a3804303a20a9e7d9901883a3000c0b9c8d914e20f0c442404380060bfc526817302b629c40218a5a82e7000c52684891ef21ca436887bf07fe296a0a3c003054e051c47f89550cb629e4242814f80e218440f7414782e60a9c15a85371ef21ca42e88591029e074424982d3028d07467bc87290ba207420a3c59b1ef21ca437c8fe7028d0ad67bc872b0ba2164429a900f132905ce1538173055f3de439488f50ba22702153c0031502000c4cb8539054d0ab625b8618854f043453842278f9a28820e8cd5b138106d652a83c714f106ce610836f1bb105ce29a817283130d04269417387c60c620a7cb6f1295051e04a811e8187111c0db40b985a623ba052c5c10a21028e82787e281370b4c4f9404585aa22e200ac48908860ce40e940038a12051c02280b90136000c2e080150bb2406422085d920321d1c16a822b0b760a14265888908b20b146288be11bbe381401d869d0c1e38840e884e51d9500560a38045017216ec04d85c1029e0d640b98a6b002a136c061883d0f8a02940514015828e011404d80b90b76053c2e0835902e6209443682251152170400182c5068a0d0c05c8f1107f6051c04d80450b7617640ad85990146159c22b86731bbe314472e8e211cae16d426a8055007606d418f802d0396163c1a482b1054e1ac468980611b0a037c00a40a38f8a028a0b9c173215e226c37483c910020d0c2b3414f828e170422088f5133606ca0a3c0450172026c03184bb0b7617642cc886d0e8615242928ceb08de224c7b240b989ea026e4548189028e053c00185c10136115c05c41d986ae336a0c4c849028f01140a385bb0bb2053c2cc904b00c612ec1a283430ace163c40080b7138e087c23040a583de1684052409b8b22172404d81ab0b82239c1bb8df7058a2f020a3c14713aa07640a3884903120c620a3c14f03b2000c2e084c90b861cc437982ad1246051c19a82af044e07ba157c2311721089e29883a5163624943e88b9a828f13242e187310de6089c491872f0d76051c5cf8b5d16162e6a156c1d90006212418c84c90b861cbc383848d09920ab408f88d311b614f4273872d05ba23c2156c47d11f908c622b89e0844f2dfc5878b3b1062245a0ecc0630b82000c16284bb10ee07644468a47150e25547748a6283b3170400182c503b2089c65d853b1089089e79887fe83b3251c45b894110d20ad449f41d38b22074c39485c30ac638da0e9c6d10f45053e00185c1029d061e08785d311ba2ee20a7c1ab058a110422c81d8823311bc29240fd8c46272c61340c38b121ed458c40039152000a05cc8af2092278419183948007142400140a3a15e201c49b405f82321b8a00fc5bd0ca6089422f87c90172190a001c5c10006053c02f8045003e0b44122824d01460bbc3b987cf062609a424540a385a209340518951003a242404984ff13a1025e24f85031f61007e022800300be170467d801f0f9e030c24c401f80be03f467d80030b82025c061801e81fb089422f8e3c8187115c45740a392163b0473e855c803f115c264880b0fe611fc4cd81ee8007017c00182d3003e09342cc87471f660ec200fc05f000601142e084590e8e005c113886d05de07ec2a687930c59000e02f800305a2007c122404184620ab200fc74712a2))) (q (q (ReplayFast.packedGroup 6 0x144314875b069604d4036434b8c5237fc1df8df504ae30c402a80d5195a01d406b8d8d017a18541a58627031a35e2314c0511bfa035465684b70746380209ac1f7026a07721a5c61500a237f46fa82571862015406a8cad00ea035c6c680bd0696189c0c78d4107463804239815886970efc1de8dff0faa3802066d01f1af101466fa82571862015406a8cad006e01d406b8d8d017a3f946ff83bf00a238141ba825d0c2a190c31340519fca37fc1df8df504ae30c402a80d5195a01d406b8d8d017a19143148f6300a203320eec12519fd014602884d90696077411587b10c9733fc2078500819b01d461880550c4e19f43148f63006e37d43ff8db3019a255a322c0d71b1a190e0c6818f1af21eb46a0462b8b660bd430046238d961a4a1fccf0f170e0fe2310c6a30ed5186616a80948c2321b43e7869d03c606ec6e3848b0985179e4568f7c8a0f385471f820718d1015e4678057146d140626c8346826f04dc35644fb807222fa275c3c51e4d048e7888365194200bc09189a4893b164c27d4425803a402203cc07920010dce212837318360dc460e437386e60dd46d744259b52305c1be8daa876325a44b2400588b20012198cde11c6208d466740098012069c793432f92a63e0c4ce42c996f20702144c1cd00850a0e285802084e7164c51f421392e630ac1be8371184d051e005850f002e291452388cf091a0c644168531023e084c6e381470487213c73e42138016291c2878a45141e3de43938e8d0c5e288a0bec5c51ef205f20a3c1470a4215820cdc845148d05f62d08b5882df1b1c511400b80161d0c0b784d9206a16cc1e585bb1b3605f415e85b11cfa371c843417d9b3640d42d9874305ca16ec1f684991cfa08c42278441024e38d20b7c00b09761d0c17283cb20a2136c00187fb08e60cd481a85b305ca16ec1f6859d1b360f542d88e7d07c203540be816f057905f63ff898312ea25744be819b06ae39ec48e86dd084905be1f680b91b8e08840168e49024605f4207816f033604dc530419b901e25d20bec17d130625d4460866712f905f633b88de82df1ab449c884080170b942ec859918763154018802f06460cc419784db0a1e0f2c68d881f08e6119c4f882431d86002c43690951e75002e17285d90eba0a0c0918059057a163c16486470bf6158473e8cc30f521d6c4d482890015051e6e382d10a89033606682351f8e066c139412f92b228b200fc01f066a051c2ee812e828f1d2c29a80c8825f166c7fe812e803f04bc16a801f0926166c5ce8418825f04bc26589e5003e05bc265811f0ba6051c2429042828f03240a38df682df04bc26589e5003e17040b7833509a61bf439783b10b9105be34184270ec5007e09784cb02b612742f382d505a605bc0be817713ca007c2e08e230ec5007e2cd82ad0b820b1400f84cb12b20be482181a10e1e327c6098d6d1b2a02fc109449d8b361272156c01900b104be09785db203216f4156412f8982151c2f483550996170473c84eb0a02103c2a383551cf204bc5b445018a8e0d5473c812f099617a42498419064619142f485c10a0104be2bf812e89d7124c6bb8eab0a0e15fc3eb84131f7213aa2dfcb8d158207b44bf434d869a3f740ed80171b363d7c056908685933fac55e8ac915560d5c4ae82d1057a0b5428886110c42376430c8dff0b7e13fc1644621957a2b241ab82d1057a25743088dd9097e07f46ff8619840a312a308c75d1c5237fc1038c4a86c31d7c1b0460f815a0bd2302c03d00da40ac0638d908b47399475c41378b4604dc3028203139610745fe4605984e10745fd41378c4608241038d2e825b38745e68605025a04dc5fc4605979a18ac5f645a38b46107469986d517fd08de13882368beb20d42d1836d187d17c63f18c448b7f39e412345b58fc60e4a2d8c0ad1ffd16ae66d8de9046a38ea2d4c3711885168e4e58dce8b0f09ac72c8eec8ae3331c5f1836f198915b66888bef06de343a137ce2308ae09bc03783651cad09be71184570356368c44a88ab1366214c13741b38366375a2b4c5bb05de01022b2c4911c3104262bf810883b325d44c1897d12721f940ec456387b6231a048c0910bf23bb225fc4bf03aa136a05bc589108e02da2aec06f102d151645888ba8a0716ec2ec859909aa140a2a1c1cd00c5139e2d48d2b0e9e139a28dc3ef0bba166c6a98d988a2b28b40d08884872f0fbc24784bb10020e5c3a485668a070d1420283430ae113ee2ca8a4c89eb164c41044e58ba2175c4db44cd85aa308a188c5a90ba21e3c1888612839f25240e78992899314546e242b1805a09fc15844b98f9e1262199c7ad1c3104262c4858d13b5041e3718109020e1cf419943af86760ebc17444ab8916092223fc4cd0ada11fc37f44a987b61dea244c5bb08c10ab615685e887ff176c1ff447f8dae15ca0f8c18508b9077e0f88bda830b00c450e4019888617042658019008611ec85380b905e206140ef85b90a21077e3168f3903761a7200cc4430b82132c02190a70172077c47d801915e911f6265847b83b6010a22fc5370b611156160828a87af0cf41eb4445a0ba161c37b44438886123429a81b9039a053a221c8c90b4a14d40dc81cd00e20fde6ad81ee8373110c001804307ee355c538825f0371110e00183f714b504662c48118886f29c45268a0304be) (ReplayFast.packedGroup 6 0x93c79383cd1c0e095c6fa40eb876e00340728dfd186240ac7b580cb00aa00041c580651af2093c03b81931ec103960728cad018a02a2072c001178e405c6758e5f0c3240a206fc47302ce00bc5a640d3896e37fa054ce03001a30c41d38dfd01a614141cf8e010716363c6bc845b0151034e70187a5096e034a054c02719fe058406f86150c2e3f247b1814b004e33fc0b08001032a37ec1e580a8818b0f0400083e0817f3f9425b80bd9bfa1484701403d807a0972054c4e11bde022e2118df4808f064c00686391f92189c75b9079049e0b8c14282f51bf50046000801104aa381c13a8dfa804f011c01382531c09011e0138450806f194c2884027806e37fc7f28027006e37fc4f08ecc806f009c70280131c060dc40928a38804f103c6fe840d0026380c0008bcb08ae0e9c65680471ff60d447ac401380023d7a006c00d1b1a00040d4815b002632b46188037017e009c701800d1b1a157c7038df504ae02a404586250d0a09dc17f85f2815308ac11782351bde0d346d940759fca37fa009c00d1b1a004c0bc817b178e2f2c2f740278026009c0068d8d000205d40bd8cff186204ac6a081af1f1e049c07b85690666126a028cc31019601dc5e38bcb061637ec6fa87bd04aa37bc84f87ff09b208fa013cc31004e04e201dd0a703e1009e0758dfd07aa2f1c5e580271a8201443d2832100760d94093810909dd0146009815b195a30c401b8df500a236cc3ff8fc71f0e21ba028c0eb1bfa014470083230fb901461cf8cac804f004c0758dfd186200346c6812b19fe05940bb8d790326103c65683d5004e1e940288346804f30c402a8df500ea009c30e8e071b661ffc72040519bea32b426c8db30ffe09343ac4013801a363400081a8801b066409a4001800213b4028800d1b1a03340548dfd1862004c302803d0c2a3f2407a8d79017a03940d140bd818a32b40068d8d01ea35e40ae8cff008e000407780bd021503d60548dfd00a202f40008e0301f2059c29040c5815237f4028800d1b1a380c0628520817b02f46bc815b015237f4000800d1b1a033427680511862004c302803d0c2a068c7e480e59bea0c047628dfb08b60a940a580e51a8102f60548dfd000200346c680cd0b02163427680511c0602f40568bc71862004c02a8605074e3dac65683bf011a37d416787d51bde38041da864e81d70e9c65640a9815230c2069c39f1c0103360c8818f1bf60a946a040c582c60332054c00d1b1a02a46a0818f00aa00040288e03017a3f946ff83b70c8a012c6fa80d31ed6193c6f781c7018a01ec03b8e011af203e400340c5801a36347f28dff0c8a37d402a80a91a82063c0288e03076e012c0698f6b018a37ec00881f51c0d034e00080511c0604840de906c818b00346c68fe51bfe37d40288e03076e015427688eb0c2a048426c80211cc502a6000803b81ea3e3a009c00d0002162c2c08bc717961c5c0fb400d8002162c2c08bc7179630c40068dfd00261c5c6a08133025633fc2078450802700346fe80a9015e02b46fa848b195a30c400085810b1a13b40288e03178e2f2c28286151ee20e7c700832306be31546bc851300261cd40b08cff01de013c4f5845d038e36cc8338dee80270004056822b046a08bc6d98def037a0882006c0af015a122c32b4001834a37f43218e051862031465680d31b1a04ec0288e03094637d402a84ed017a02a45e38bcb02ae37fc1db81dd1c0e095c1ef800d117e1b2c6a08001007200ec4758627024e33fc6d98dfb031a03ac1558d79064e1174238801283bb014470181571bfe0edc0628cad0c86381461880d31b1a37d427680af03ba0974000821720aa37ea10bc05511d6188a0eec0511c06055c6ff83b7018a32b43218e051862034c6c6861f0d9a1a4a0d2c6431c0a30c40628cad01a6363409d80511c06128c6fa84ed077e181430f86cd07be0e6c7038ff71c0103166fa8c3100ea015427680511c0602f45e2839f07520eac1d38e011bfa0c8c72f835f0a2635e40628e070772095c0d285050c2a1afc31385410a7e065475f41a59862190c09cce05026604e40ee40c580a2380c1cf8e01074e37f4191835f1af2397c289846f19d606946c68df5178e2f2c314851d1bde163c128822f0bf60b1c10b8f71018a1f743ff42c7978e2f2c1638dfb06163c1a0d2cc31006e190c70284ed00a2380c251825d0276186c32a81a51af2192c6fe839f05f503360668cfe824b10740924657995a192e02883a71c05190e3218cad00a2380c1cf8e01074e37f472f80af1b36127a322c0510332036217dc2fb1c01190e0ab8dff09da014470180bd01a630c409a83bf1bfa190c090806d0072192a321c1571bfe18540698d8d1bea014470183b700b613b43218dfb0c8a1582329c4d90ffd19162ff8e628c870b6418088eb062a20321dfcc311bfe13b405e803d00da18547b580511c06034c6c68df5076e016c05e8bc717960e6c700838b1af201dc0c688eb0022193c6fd8e07077e37ba09acd8d026a30c20abc0af178e2f2c0ab8fea8c530e9c33083231bf9048661887ff024236ca276c0511c0613b47f284b71bfa14861cd8e0089db01443d243bf8a4215ec74184ed0ff9057e1bd83751bfa009c6ff40cd82b6057c066405180a2157c703434b8056381a092c1251a81014661880d5195a00dc06b8d8d017a)) (q (ReplayFast.packedGroup 6 0xb943e386330546218a066c07714e623d4525850914e214d41a0850d019e29da00ac11f147a034c53b8531019a005452540cd80ee29cc07180d314ee047c03b8a73003e0332069c0770a1a29ca03bc4dd010e01dc53b8bd30e4e3a3453c884d1dfd01de03b80878a1e28f44a58a7114b212c43d086ff0d7a0cec1ab828f011501de53b85910b42021c47a8a4b0b8a1ca437c868f03e629c406980e5023e174c03b40e58b7616642ec84bb0a921d0c81a9041041e285c16c846f059609ec2c740d394ee137402c81c501a5021e53b85a1017a20ac0438a71096206e4029c1cd00a5021e05e882b11ae29dc2c88ce10e521a3c001904d023e15243a19041041e08f450b800b1f4a0b640438a6481c325c461040bd817a29dc2878a7101c229cc4ca894b0ed61c043369043147a0394515827101d5039607080bd14ee143c4a58a3d14e229cc4ca80ef01ca19a2077c0e1017a29dc28781db129629cc0f281ed14020ae43ff40eb841a0396034888281c7142453840e1817a143453b40dd8ed6416442f40d39402252c15e8038817b02f40698a730b42265450b85d71ab614e40f740bd932a14e40698a7301ba02f407180e108f202f42ec80d314e616844ca811f096a171450b87290e66084438586a70a3214ec47b8a2b00b21fdc16c8303129503860698a730b42038411c80bd01c71d0c1a6800281c329c4821814e817b29e42e880d314e616844ca80e1017a29c429b83f681c326542e0853901a629cc00b80dd81ba29c2069c591132a1424538853701a6280422180190b4a28ac0708a7905be007c47a861281c3142453880d307c60ab2069c50914e226544a5904301a614dc1bc82e514560b641388237142e05fc1e340d38a12410c4a5899514e214dc2e08a790b3e3de468f8729023e19e41aa80d3041e3b8451540cf8882074a05ec99514f2167c2e885c10b22005c46b878100a9017e53b87e101c2047c05e82ef0ee60de429d8a73019e0cd41a08a4b056a06e40e685170712017c53240bd81c2047c259853514ee02f453c40e18a6a132c53b85db0282034c53c8a731b96033c46b83410efe292a06ed0431a2d034e53b8faf14f23de43948a710a6a11ec53b8a170bb628f40698a650176292c220832a81a71b442c8848107ae235c80c8a4a819f14d41ec8a76819b356c24181b88197166476140c7839a06e2062c4b903d1030627a87288117030444280a91116220c2868887011621fa060c5091106221c242850f111621fc2d0843f07b63b6205fcbdf05d1020e441888d1c1221fc0418885017e143c44540bf90fe167c81f81b68107121426585d101062214054850d111502f614488328153220c34588810a6a2c5c43d408b875e2202041c2eb110d01ee3dd811e80f3143c00b40778a621bd203ac5091f8a1d1c2fc401180221582036c35712c23182032c9d91489016e25e84da80ab123429c871c80a329140be87271d1a1e5c523404b950a25f41ab8974808f0be4442403f85a623e201ec5c90c6a1cc201cc1ed0001009e5748c5280270b4417787cf0b7621b40a08dc70c2212aa007c37b06fa37347548dd0801b07fc2dc87ea800301dc0078d8d000206a40068f8f0f5a03dc093800f1b1a00040d785690aca126a008c3d30bfe26c2006cd41001a004c701400d80ca38040078d8d073e0e6c6568dfd009611d4234815b02f635e400680cb186100360c983d5004e33fc06e80651c0237fc1dd805b001e363403d800d18621e9401c806d00a2011c30a400f80ca380400783bb1bfe0ef41a5400f807a381c0088e05001e057c618400f807a381c0078dfb0322004470280651c0201ec0138cff000230c401c80c700aa183412d403d801e37ec0c880111c0a0194700807b004e33fc1318079195a00fc060803d1862015602a8082807b00f46fe80111c0a01d461840839e32097203cc03d1bfa003c6fd8263002238140008fe51bfe016c03c8f5f1c0501e60c880651c0201ec0068001019e128c31b815b205100f60328e0100f60044702800f1bf606441318c3100aa0dec0638f190079003e0088e0500ca38040008083078a13846f7800f1bfa0c74618805506f6031c01e86151ed61aa41d18cad00fa09d470380790e8206340c7845b1af205646a0400f98620044702800f00eb0dd403a400f804e33fc01c800101060f142708def0022381412e86171ec6003c65681630115003e30b8f2d0c2a3dc40138cff007200041e284e11bde0194700800d00fa1e2c27f82750456056c7038215001e040a041c0111c0a009c67f800d1c06128c27d8c30802301dc00880130f4900460008f5f001a009c67f8c310072031c03686151ed601dc6ff80a9195a020c6a0818f0021020e04180a9195a012c03e8a3900ee37fc0328e0107760c7c006802719fe30c401c80c700da1854355835d0b5a3dac02d842700f600045e38bc517922f2c008818d019a06446bc8dfb01e6419413a82ab1c0e0c9c26f89eb0362180c07080e30dbe0faa008c07d00ca38041dd805b00f6189c0088df4810700047af8065017901de0008fdf017d019661880c51c0601dc0328d8d004e33fc1c587371af101de0728dfd06d6034a032c2431c06034c00680e51bfa30c48158f6b0196015400080eb1a821eb40938d7900ee020c0ca8dfb07960194179849e81070edc04180011ec2) (ReplayFast.packedGroup 6 0x22c40e819d119903764b588c1033e2602055c60719e102264d7886680cf07ec84a8908809b0a5c3ce40478962117a006c50d0a1e00341a3800d0b6e011c093804d0eca41ec04580f3025901362db80dd008e049c65085b103fe048a023c5b7024e0374006825300ce16dc04580470eba1d940c2907b06ca1b8402e8d691811011e04580dd001a094c03385b7027202ac69e8c2d023601a44fc400d801a3ecc3bf403fa086011c0ce860a801b16dc2cb80ff0bca123c24d8dbf007e02242c384fd001a0a0c2038eaf00b900fe07f848f1d8a00fc2cb85e5035217b42db812706260134096808a811300fc07f848f1d8a06a424d85ed0b6e049c3b3808881ff03fc1f78dbf09360fc42db81010ef207e408584250835040607f83f107e616140988bf1020104c606e8fe30b6e049c091c13700cd042e06e85b7024e019c7f181370b0e142c2ad8fb903f104060ed8f9509b2106a07fc0ff01ba16dc093806708261f5c20a810b02020e0423b851f07962e1c1d08fdb12ee04da080c4150826165c759849b0bb2013a07fc1530fae2fac20a40ab9eea2c0c098898c8113019c06e8313026e0f3c369406f8b2e17642d980aa80cf0374045814b00ce022403780dd0b6e03fc0a6808b127a046c4a480cd033a38b4170813c80cf05640809049011208ac0a68123007e022c06e82ff02ae046c0968ce3061a35646a787950f32252412a89431812019c0a18161028a323c78e8475076639f44d241439b2e021a044c5b7127a16dc06e8123029a0594093808b023624a409680890286323a0b2c9290b6e037404586630246109438a8157023634f40b2814d011634b40ce808682cb3c5c64782351a9d01be091806f0202165c24783ef08c620fa0a6c123116d040604581230202043c06e85b7029a24f408d812719c505662db8126829b022c06e842f1289048e04580dd0246052e21c89428247143c0a68347029616dc0938bbf0926048a0a6c14b0b6e049c5df82d30b2e3574150814c82af16dc49e414b8b6e0374045811b1279037606e89468277138c73540dd81ba143452e412385a63cda06ec5b713fa07b404584dd0a1e28e452d80690cd226440678c391c12033201fc5b70d6a055c01f89fd128e03741698159007103760ab850f007e296c25889470b6e27f47568a630b9e15f435a816503b626441e180dd0dee047c3818e970a76149c1f687fe807f055c0a586b50b6e00fc49e89430246022a01fc0cd0d6a16dc01f81570b6e00e409d412382360d5c21c81231ac6198c68e403f82b209ac01f81fe82cb0b44145889f05f9058e48c883706f60dd4705415f82be39dc738836f18d5057e0af8e6d06ea31720afc36d06f6318a0abc6b502ae143c53d41578d6a057c2db8a051d5a2a1c0b185350b26055c04341638a6a164c043848505a6022c21a831082af236c24382dd1435052e35a814b1482055c527816301ee021a0b1c14b02bf1ad452e41578a1e173c07f857f0b6e055c20b414b8b9e03fc2bf85b70296105c28781579d3626e4045414b82ae052c35a8ead0b6e057c4bd81ed0002065c1f6826b0eba07f40ac801d005a0c541688a210ec214a44eb84ad04222dda0afc15702961ad42db815f000207b44a2415f832e0fb4135875d03fa056400e802d062a0b443b08529023e14f4723833105ce26aa0acc26b061d055e0ab814b1d5a298c043895507ca143c5238a8105521b3c2b9415787f623d40ab850f1472296c19e8a5b0ba214d44764157829616dc04384290116046c215414b8d6a16dc4fe8a05010e04ee28789f9075e280a09cc5b70a1a033c35641358b262532099c485019904ae34f856081af035c096412584063092090c0ad0aa63d7c2b041098b9a1ffa081c621060504064a28101116d013e027806f021635c426a80f081f3176c80c40e58af2039207bc339095103d6224900c81e7035c7af40ef917a16ba040c0810f2503ae25d84c481d317541a940e58b0a204a071c2d50f05034e5cb8ac481a3136481484c2819b02f400a808714ee252c02f8a0100320b04538850914e607b4066405f810e005402f808714ee034c53985a11106252c00a8a3d089a01a42e1872f0cd61aec068853b0ac21dcc1ea8a79070a0e0c29e833509c6047c2a1820a81a302f400a8883010e29dc0698a730b4228f422685c30e521c2c07180d10ac21dcc53c80170e5a0b647998dc681c7176c2ee811f01c62992068c08714ee000c05e801505a2200c23c80871106252c53b80d3147a1134034855f14e616842e1872f0cd61ca438586d10b320bfc11587db0fbe073426c8fc5041a082c0f581e701ca292c22c850713b22bcc62d80d107a20a5419f833704ee269434080e90c1103960698a73010e29dc05e801501762994071811f0282211453c40e3896a1c32069c509010e005402fc05f14e1033e3ae83ed03050336145826b0001021e286808714e5005603b8a7301c602f403b8a73002a03342cd80cf14f2285c2eb8355041e164c29a80d3140235bc34a85e31ab61d2c16a8c23003e29da069c535017a01dc5398015019a166c0678a7901a61d2c286865e81a701dc53985bd0a6a164c3f080bd002a03342cd80cf14f2285c2eb8355041e17a42608a2b091e0fbc400839107fe09ec3eb8af7084e1a4434a872b0bc640f46ad84cd14ed033e1aa821d0b72)))) (q (q (ReplayFast.packedGroup 6 0x60c09e882701de075c0ea84d70a1227440198fe905fa0e443284005810201b42af80450176143c22c810f000901b602280cf01760c3403682b90532043c4e1808a8103034c40a80810ac201142cc82d10bba17bc067889f00221f9c25d89ef20820bf404e846b03ae1942040c2d101760114067889f0101034e2b080451e65033e0228dc700223f32036c50f0581004603280110a1e1152008c0d30a12143c032801100da1584160845721121e74522406d8a1201b42cc8ec30bb21dfc2878a8502ce055403280cf1b7e03340778ca1013a3cf432e84bb159e385c3be83871cfa291408289a714c210340a285bf02c5041648d81451229027626184ff013901b609180111b7e1f9c032806d0ac2366c287855101721b4c0408f3880db36fc3f3806d078a0022036cdbf00ca04142848065019e32840c187430a1e136468d8441089e2a140278e13116601b45bd41238b32125476140d380ca0bc42cc8ec30176011406980ef020b020425d8e170a1e39f459640ef939e060a069c04501760bc403282d11b36143c04082c1027902064538f3d0e8d004628480650b82033407788a90b861cc437985991d8611e425283d50a12366c2e0801102cd01ce08f89990a6617040398075823e174c4548df680e702f447a848711b6005400b406790560052032c01300b501865ba883b209a244202dc50f01a621b400a84410a120194039812100b642545c38261015e018202dc86d002a110428480650b763fac2ec859900b60bbc3b9855f00ce135438b8075056d016e436801508821424039805b0241019e033805d0d5a250a039c029215a07ec04040658b7614247f5812309b2049c4a185990b1a005422085d910da03ec08282910fee01cc03241278b7627643f782910c01048e00a84410b1a17642cc85090b7621b407d80030d5a013a090c86d0c59034e00a845280c30184062c3e10255018600a850f089e016c5c3808b20f63e3c162806080e700542878441001623d444887f9053d016e05680150a1e14243a3800303f6013c220844f058a2f82027c8f5128625e44be89e300960dfa016c34300b500562878039001614247f58015009e146c75785610a7601cc3a5802c809f142401180150a1e000c26d84570b122da420b82c504dd0056005802319f6143c02780150eea405c8098ec4802b14247f5877700062914542899d002a29841ab84310b5502664be89810096278c2188e74809f143c22b402d94721cec456873f005a2a1201cc5b900463fac00585bb00b216cc2bf8db519f6013c247847720ca17f434382bd150a00e400080d30132012c1ab81ed155502665e88bcf1aa224745558121090a3a02027c00b004633ec2dc85bb0b6615fc7f582bd00b2013c26c8b6919a63abc091404f809e376c7298c4d00960824715404f950a2dec459890106ae376462582091c5100b651c8b5b096a053a011c02d068a1f0c00585d90b32142428784d50eee000c011857f0b1a0fbc6df84f90f22274c25c81fe8047013c28789bf0a1e00b426a808b009e0d0c1a285d90b32008c20580990b76163c062856681330b0409380608047143c011804f805a1424287877700063c443e1834501320d0c00585d90b321044204840f107e36fc212804f03f616ec71181d905822f82016c7c3001600b424783ef0dc603b46578394805b38e4016407388ae2762016c77300e636fc38f400b89761d0c0bb800b09b63e348438d531b7d002e0bb8acf0e860d14005866f005a071c6c785fd11d105de567874309760bdc26d81bb0cde002a0bac14d0e52164437a83190baa29ba048c1db0371015e21e80910e450016220800518a2181c02b81b90a02422a0b6cd811afe0dbc606416780261152090cac5157a10c4555409d897e018c453400f82ce048451d84cb0a1a28a44c981db039e02744a4870104e219b41068697001e3dca0b3c1670a1a12e42c381210996076c3ff894882d717341ee4121824228ec2868a57002a0ebc53441218b6617642cb800d1d860b443f381210c5a02bc0b3816d102a04f424a8f330806366c85a41678b9a00320b2c00d0575058615c82ef0081024619e856b0bbe11fa020c5b305620244020415b895a05ac1198dc882b32e94820415783da282201ccabd007225f2074c3e7063502ae29a80e881130b1408781ab011202aa0a9c99b1bed053e5a181d116b5053645485c8828b39fc1f485ad06ae10c421040c987821c92012c0c9055a176c221810d004a051480c89ac828b00942eb8145156e13d44478729089617220a2c5d70a6a16940a740258a6a05142eb80250199052e21d811b04f905164fa8a17090a14d400c8a170b820b0c045812702362eec3f840c991ea14d406483411c3e21e4508410d821a052c0a288e1021a052c0a98157029a12140ac87290f9a2bf20acc1c31709053600f814c82af054c0a6810d0296007c5cc4153821a052c0a98ce1044e1ca20a9c10d02960e720a7c13303dd043629b810d019905360a582af0369052e06688a90b921ca42658399004105160a281cd02b606e20a2c537029e121c06640f581ea3bac174414384260ec410182050d5a16a407e413d8a8a205209ccf910499048e15e87a6806300c4263821f024504de122876f049904c640a82911b8d048e29386310a55042e0cd8a44820318f404540ff80be) (q (ReplayFast.packedGroup 6 0x2c0a687310de623d402c8a4b1b360f5401b84a480b33234026814d0e621bcc47a8d9b07aa013e25280cc809b013c016804c80a318ec37a404f809a0b54125886d009e1c6c071404f809a0b54125886d1e7a0b545d4862c809b164447a814d0e52016c3e9804b9132043431d404980060162022c5bb0092009402285bb000601642be8cb90016083c5018a2d196e2862024c8f50b66294c2d98a61019a16e454285631489002e016800a808b16cc22040398b1a2bac82789ec8067143c286800d000a3fac079802102d616cc00685970bb23ee41a38e9b080a0584196402389ee1dca002c0050aaa20142ad8022805f12b40ad822d1979001601780050a2100be2a487731dda07a41788023885a366a002c0110015000e01980110066000c01780050cea3c3c2ab80230a1201945358d8713360b6a011c023006500be01980650066000c26b87c3000a00cc0018b87005e16642ec85a307f21fd2017c0330016167445485c30e5200cc01c88f50b7616e40028a6b005e0b6a01bc447004100ce01980051d5d00ce0248037006601140d382d3061e1d9c0954049808a00cc01b81a7009207a43694049806e01140d380b30255011601b85c1008900de052803305ca07a42a7855b0b7200140dc837708f63cf41688561114625ba019c379014900160028037006602ec02485fb03c206e2024c0050ee600645a280cd000a1dcc00c80371aae00143b980191256170c39886f316cd00ce00288f50066004c00c892b104603345f985c303321cc46e386f30bfe2d9a022c2d30f3d00de16985c1006e069c3c6854c806f0b4c08884970b821b4c793886d017100ce002847a805f22f42c8811f00e614cc25a898713122644376898e800b166404d802f0b82114c002802f04b200cc022800308ce135c2ac8036806700bc12c80050065011601785c10196110402280338016061c0194045805e170422080cb001600de0878bb911ea054a019c8f5118a21d446e402f891e032c011402d805e00a6014802d006322a408f87f90062019c47a86b28063356c359402f805a00a428789c5005e019c0228a45023e11045298a6d0a6203a2017c0110a12143c0148feb1ac2271454280cd11be291408f8a3314c2067c1ed8357086214c41118bc31dfa2f62014c0290bb616640168acf0a92213c6cd83e102b23b12016c0790a1e00b400880cd11be28cc50f8a8d033e0b24530402d802201e40668509005a2f4c39986a70e621bcc3938e8d005e030c511402f805e291c2fb88ce805f111c41888e10382234a016ca0d119624b450740298a1200a4287801109b2135c3c3823d13421d0c293855f005a08c4783844f00ba051a016c02909ae08f4293855f0a761d0c28489a11c2e1e1c16a85ed03aa143c26c81d707262fdc028802f09e6113c02e40298a1e1424001803100520b541ac80170e8e013c220844f10da07ec35640298a12143c0018a85002201dc2878003148a143c0018a6107b600a4018802d0fee157c2848feb0a1e000c54283570862115c73a402d8a1e000c54680110a1e000c2848a8500ee143c0018033005a2912019c0030a1e2982016c50f0a12000c542843101ee139c0db86ef0de21ae436d8b0b1df60cd4031806104622e3a014c0110a1e000c6b082d9005200b40198927124224541ed8431048100ce008850f0006358416c8029005a00dc2848a850066067c03b403796262c743908b0d07b60902019c0110a1e000c16c8029005a1424542830500ee298435286f308623192016cb05169624345af8a39033e1d4a014c0330a1e000c0188037005a00a4522402d8b76412c56783971b1d00a601b84d5006216ec2ec8509006600b41b28599009200a41ca840f06923abc148879c805314242878003150a191c53083570bda00dc019802d06ca00c40088029009a01fc025404d868a140c3db404b80fa045440840298a12143c001803709aa00c42dd8033005a0d94014827f0a0620047578099009601340e5404b9e62050a024c5d90b3227c409b8245080e426201bc0330a1e12fc03184db0b12115c20984170bda10ca019c50f0006004404440318a1e004415e85090d0e00c4001850f0a1200dc01982d506b2013a019c0030a1e1424018803713c6004406e8f1100663bf40258d9e8067012c72a40318a1212fc0fe850f00220af40018001150a00ae0ab8952802316641688011000a143c2848079009215840158757092a034422b855d06ca00ca015c0490ac20044287802b006200ce29d845713b2042a018c509002201242b08afb097601e4002859905a2025424a88470fce00c405b85db015a01b401984d90686130c2b3848b0b1e371c14d881480db01242b0801100f20b44057854b117633bc00e809302710126008807905a2157c04084bf0b620124057884f1176410411440499cfa20542af8033000a0b442cc8e7d07c2371c06a8f4105360a4479f85b5208100ce7d9850f08aa01b42b080110066410478a8048806700cc002801100f2166416885ef00da158404e84d7010212fc284850f0fce15ec24a80b71f39027603685610102004403c800505a2166426d85830bde029c24a4081802201e426c84ff098501b628782c1002200cc13482fd051500ce002801105a2060c12480791d323e6a002c0450b320b442ee85ef019e227c00887e7000a) (ReplayFast.packedGroup 6 0xb4400c844108b23ecc030808b008e00444d1805318b601a400b401981760a9c00780110006164c00c8025015600c2001c00314fd00ae001802a80eb000c542407180060cba033c00313c5017e0018d1480ab000c404405380061d12028c0031369013600186488097000c303403d8006358201bc0030fd100c60018a608053000c51940258006287a010c0031411007e0018ab28033000c46f40178006254a003c979000700642e08003002e170400385108007001c2e080030a21006600f801902e5000e0058002803300a404880bd008e111c001800b000e08045e94007800e142400c4007804a09fc001800706aa08842d8868c800f1424012800300620d5401085e90a8e00f401b807d0096001c0c281170ac1012e24881aa806f000c2f48547004a16f426082930ae9001e0018355004217a43b88025050209fc0dc824d011a023c003856706520e341f08036807b009400185090b7a00c400f803d05260d5401085e90a8e0a0413f8561109e13f41f080d5008e0934388805f0a2a26a201ec5e90a8e13042ba40318bd2151c2b0884f1cfa04c2012c0030b7a13042ed805908de17a2010c23d05aa06e2001c021000600b44cd40038b82000c01080250062053439485910fe61bd2018c06711e900966ad80748043006402f814d0e52007c2c888490095000e0668031004200944548003003e20ac01e4025804a0534394801f0b222794025c48500a1009600a8020803f007c0a687290df2014c08f401f809606e4012801e8097053439486f90a6a073402a401f829a1ca437c801f039a02dc0a68729003e0734025401f803e053439585910e26003a00fc01f03720b54043404b80e213d4525402581f2007e23e80b90186007c2eb804c803f007c06184cb0096026200fc0252136007a012c10d01861394012809989ea285a012c0c1029a1c9c746810d0c5e267a00fc5db004a030c37c80210a9216ec4368099003e0fbc0e4806d20a232e425784c7020e0cd420f40c38e520532060c10d137a053427280c080ab015426940b98996024205bc5350311028e2e680a2816b102449d40ad9bc60dd46f2405d80ba011a054cf2709c23a82051c1630d5a03f42fa883506da0492033c067002d012602480a2814f012410c40a580920d8204ec0490be1026e02480fa81330124244403b809200ea04ac0490135024e02489c8811301242304087809227ca041c049061102060248fec80ff01240a8407d8092025203cc04920d501de0248de680e7012442c406d80923d92032c04901e1018e0248ec280c301242f740598092163a00cc025003228b45018a5b0116052c50c4019808e0064501800315023de43938e8d0e521b4434780cd088e016446c847b057e003c05d8a4d10fa0ce4200815d059a286202cc0cd088e000c540804905a60afc4f9800e806f0f74023400f801e143c0238a67006e03341d78a568087017c47a843d07f900de779800f801e29b40218a6f006e019c5338a3b14da01642d085c50e521be41744059801e010c5378a6d006e0164007804314de29b401b806714cd016600f8a6880a73c8c0234043808628a4536814d0e4e3a343178a148087016403084b114da000c537859f00a6010a030ca6d00b2003c534801f14921b94054405994ce29b40018017001d015619d8046809f0cf41a38d18801f01542878a67001e020c023804f035601544a488d500b203340cf844900d223ca02cc04f145101560278a29019a2354536892d1475013e02c804f14da05340018a6f0ba21cac23688d500aa264a02cc01114ce013c53680031b0e14d40ba4023857215a40118160809f013c28681610935013e0278a6d0886299c23689ff019a00444c9800314de174446a80550e56171c045404f94ae011c0068427010e23544ff808b033a230c08d86f10c8204fc03489488093012402780e71755013e027805901ce3f945eb40598b3616642cb8047136a008402783cf093d013e02385990b360d1c05a81df06f60dd45ea40498b2e166c220404780921434520804f00c2250c02c804709ba288c024800d03063cc408440598092143c1398a3f05fe169c02c816f0a6a184a030c0490a1e28fc25880590092143c51f81cd0e7614d426740478092143c02c873b147e250c023898c80b3013c02c8479009226340308bf10bba2292030c059131a250c23c80490b2e288c2878a3f02de018429e811f0c321eaa030c5a70bc242342228cd50e9a080c38284e880b3250c024850f147e016417f816f02050166024850f147e250c3b586f70e1201242878a3f08f2165c5078a2311ca047c04a82d30f55013e024850f04f101266768a450092013c2c8873b0bce0532027c04f005a28fa027ca450092053439484cb0b221cec3ec8ced0de901265228049147e0534394873b009b13d40664049809200b44c64049948a002c00b822b0016291c3d5882d06310086010811f0092053439488f50ed101260108031009100862e0800b0a221424010403d91b200f451640218042099401b88f5029a1ca437c86d10092013c19e804d07f9013e47a8363149501362b780c709a10126024814d0e621bcc0108265006e000c02f88d9094e28b2024c003006e110c21b4037800600dc01280490016011481a87c704ce0d5448f85c50e621bcc6cd83d511ea208c0274037809a))) (q (q (ReplayFast.packedGroup 6 0x3e2c980070016175c023800d9086022a005c0070012000c28780310016022c50c81a11312286c1ad893e8017000c023850f000200c42ec82d506a220ac611847915ca2b9c1e4800e8013000c023850f07f623d4066843d00ae16540188a1914f6175c39c86d91032296a001c005002a016c02680030bae0092001c005002a016c0188075000612c40388133099d001e00380290002001443682ef0f9e00dc0044007800e002c00080071056011c006833b05aa021c0078a2507ce00c40028a2f017e010a006c50f1459001e2878005004628b4018850f000a21b40118007001a00442a481c9070e011c25080cc802304bc0ed8225050e28b482e86f70e021c2433d8a0d1316047c10887bb02fe36f411d8297010a05247f584e30095003600280230a1e28b400280230a1e16cc81a82870fee14ec003812f20ba1bdc3848a0d00f6262a003c031145d000600280010062016c00380230a21001e00385d900c2000416b4007800e000402d886d0b7600c42ec8047001a076c28885cd03c6004c00b84650aee026c008401789323b14059812080270004006803100b614442e685ff008100360188feb0002016c00b855f008e144400681ab03b6004c1b9401788f2001c000805b0fee1dcc16c8017091e193200bc047093a094c00c8017023d006608781ab04be1efc67c40178ba614bc0d68a2514963264747885c802700fc1094007800221b42dd85490282072416b807d08ce0222000c0310026366c65080130a92005c00285d9000e366c08c90351d5e000400c80ed0036148c15180588037004c00280170032044c2ec800700c2000411e8d9b213640d4757804710da13ac06a83c51cfa1524332802d045603b46b9852300ca016414e8291006a1ffc0b6876d135215c44b1825704d900662ec8013002e40d40028d9b078a39f42a480190a4a11bc02c80810522040200cc5d9000e0184000823d002600146cd909b002e3abc1e28e7d10da13ac01680310b12162c29185cb08ee006c80d80eb01363a6c06d80d5050a0acc00e844100a6113c00c89c31c1a316c66b80a11ab900762e680d7011500060098005000e366c84d8017206a3abc22d804710da13ac06a83c51cfa152401680311972091c801852d0b1242547da80df037e10644d380010a21001e0098005002e21ac2f6886d206a426c2a4802d0062176400e845b092e3e9400384650ac239f406a8ca1008e0d1c12690950a221d9401d89a70003236c1a380470002173414c8163025a057c1298861074a04ea000c00102da009c4d489630ada081c035401d8f96004a00bc5bb0009004e0098004802b00b400a4013805a004c00ac0310a21004e08f808b00623fac00981ab008e174c01680cd089203fc00a801d06ae289c52d801711a500762e98a2f14f6236c00bc5930a5e121c31f87ec802b367c2e68daa800f125c4368f26800b005400280070b661ebc7494015800e07a40028499015e25bc7484005800e16cc0b284510062001c2e68015003a3bb405885b3000a005c24b850f07de123c23b807f003e183c062401f85a600cc18b401d800e001400b85b3092e143c01885d90aa611441f7848f215e11dc793807f0abe01840b4817101b1005e2d985d90092315200ac0070b6600c42ec8017002a029c8084015802e007c00a80070a1e011c7af83470b6203545c580630c5611444ec4017803e001c2d980310bb2158400e8016803f001400385b30a1e00c441583ef091e01fc70d80391001007605383d0802f001c2878347008e05ac02e4015800a001c2d9850f0062024c1c7869d07ea0fbc037801d002a3bb41a7855f008e05ac4ec4015800a001c2d981e30d3a086c00581f50c55002e006803305d9001600385b3092e17642a4909b206a001465c85250152099c233846f0c1e018c0364005800e16cc81a909b092e162400580a900e6183c00282ed0019002e00385b3206a27346cd800b1ebe018c307400b800e143c0ed85b3139a400c0239035001600c42ec8d9b1ebe0324307808300231ffc017892f126224d41d78932801700c40e2400780621a1c00b8011001600b40238015008a078c0188075000e0ce4015805f1be213646d8400780ea001c00f81ed1fd6015422784411c21005e01880750022002c0168015039a1d1c0fe804503c600ac02f8441089e37ca008c03100ea000c5f28535009e01c4008803d002e008401280290bae0a32027c0030a6a00c403a84b1019a0094242836680630b9401882ef0b72176402783c5014a0142027c50d009e153c2848071000617ac08f809f0dfe1b242dc81e303b6013402380cd067612141ed83ad099237b2028c04f0b720b9401885eb03c614342a78509023e01c40ed82ef0bb23abc04a8051010600e404e8f2080a3011c2478467068e014c22780ad10e1013e018850d002100c62a785b905ca176401885e9098211bc25b80768063153c28480310a1a00f42b08f5f01aa000c1e285b9023e303c0e68247012620a4072403d8bb223d480c803c80973704654822f1b9d00c67cf850d00e2076c172854f006203cc02385b90bb2005c3ff84f109fa01dc0d98325016a01e40804031808e14346ee80e100ce13f43ff4019808e0d1c0288d371b9a36dc61287191b11004600c80470022000c0458459088200c4025810f17ea01a402780068063) (ReplayFast.packedGroup 2 0xd1c01880071fd6114402e4007800220ac00185d906a20b54287800705fe3d7c2f980d5023a04a43b2907b0315002606680090006143c00380010062002c4158a4d008e022c07a8a4e8017001c00585d70006011c287800f026a0032007c0030a1e003c003804705fe265c045851508920c1c35286f318c9)) (q (ReplayFast.packedGroup 1 0xc41b485b32136143c0ed80470002176421680c910e6022408c839108e6026c0c087ff1ae2028a005c0070012000c28789e4800f000c000882b0a1e) (ReplayFast.packedGroup 0 0x4b800b1b36001c004800b0a92001443681c90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25423 : (runProg 6 (evenMask 217) (s25423,get4 s25423 0) p25423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h79 h84 h88 h90 h93 h100 h102 h107 h111 h112 h116 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4400 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R (R Z5320 u26 26) u90 90) u112 112),Z969,Z969⟩,⟨Z2162,(R (R Z6754 u28 28) u68 68),Z2162,Z2162⟩,⟨(R Z3259 u128 128),(R Z7591 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5407 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),Z6894,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3547⟩,⟨⟨Z453,Z4990,Z453,Z453⟩,⟨Z1614,(R (R Z5589 u100 100) u107 107),Z1614,Z1614⟩,⟨Z2655,Z7100,Z2655,Z2655⟩,Z3783⟩,⟨⟨Z699,(R (R Z5176 u84 84) u112 112),Z699,Z699⟩,⟨(R Z1842 u52 52),(R Z5802 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2957 121),(R Z7355 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4510 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5339 u26 26) u90 90) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2210 u47 47),(R (R Z6796 u28 28) u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3373,(R Z7648 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4859 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1377,(R Z5446 u100 100),Z1377,Z1377⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),Z6938,(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,Z3615⟩,⟨⟨Z519,(R Z5040 u112 112),Z519,Z519⟩,⟨(R u65 Z1689 65),(R Z5664 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,(R Z7178 u28 28),Z2761,Z2761⟩,Z3837⟩,⟨⟨Z777,(R Z5208 u93 93),Z777,Z777⟩,⟨(R u38 Z1930 38),Z5868,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z3020 57),(R Z7448 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4650 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1110,Z1110⟩,⟨Z2255,(R (R Z6832 u68 68) u88 88),Z2255,Z2255⟩,⟨Z3434,(R Z7734 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z336 7),(R Z4919 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5486,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),(R Z6988 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u38 Z1729 38),(R Z5683 u100 100),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2849 u56 56),(R Z7217 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3877⟩,⟨⟨(R u65 Z849 65),Z5242,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2007 71),(R Z6311 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7505,Z3071,Z3071⟩,Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u47 47),(R Z6865 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3501,(R Z7765 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4951 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1563,(R (R Z5530 u93 93) u100 100),Z1563,Z1563⟩,⟨Z2629,Z7048,Z2629,Z2629⟩,Z3724⟩,⟨⟨Z657,(R (R Z5102 u84 84) u93 93),Z657,Z657⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5754 u107 107) u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),Z7273,(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5296 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6716 u68 68),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u62 Z3191 62),(R Z7530 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4288 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4416 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R (R Z5325 u26 26) u90 90),Z982,Z982⟩,⟨Z2171,(R Z6760 u68 68),Z2171,Z2171⟩,⟨Z3321,Z7598,Z3321,Z3321⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1358,(R (R Z5413 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6900,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3574⟩,⟨⟨Z484,(R Z4997 u100 100),Z484,Z484⟩,⟨Z1633,Z5616,Z1633,Z1633⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7121 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3801⟩,⟨⟨Z703,(R (R (R Z5194 u26 26) u90 90) u93 93),Z703,Z703⟩,⟨(R u38 Z1879 38),(R Z5817 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2961 121),Z7403,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u93 93),(R (R Z5344 u26 26) u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2243,(R Z6800 u68 68),Z2243,Z2243⟩,⟨Z3384,(R (R Z7690 u28 28) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1385,(R Z5450 u100 100),Z1385,Z1385⟩,⟨(R (R Z2478 u47 47) u64 64),Z6952,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3620⟩,⟨⟨Z547,(R (R (R Z5057 u26 26) u84 84) u90 90),Z547,Z547⟩,⟨(R u65 Z1698 65),(R Z5668 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2769 u118 118),(R Z7192 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3859⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z5223 u93 93) u100 100),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u38 Z1939 38),(R Z6011 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z3030 57),Z7469,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4660 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5374 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2260,(R (R Z6840 u28 28) u68 68),Z2260,Z2260⟩,⟨Z3445,(R Z7741 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4937 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1464,Z5501,Z1464,Z1464⟩,⟨Z2556,(R Z6995 u28 28),Z2556,Z2556⟩,Z3677⟩,⟨⟨Z620,(R (R (R Z5080 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5689 u100 100) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2853 120),(R Z7228 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R Z5248 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R Z6411 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7512 u28 28) u88 88),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z161,Z161⟩,⟨(R u71 Z1171 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2325 111),(R Z6874 u68 68),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3509,Z7798,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z402 1),Z4956,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1574,(R Z5549 u93 93),Z1574,Z1574⟩,⟨(R Z2635 u52 52),Z7060,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩,⟨⟨Z681,(R (R Z5120 u84 84) u112 112),Z681,Z681⟩,⟨(R Z1817 u107 107),Z5767,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),Z7293,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3990 u76 76)⟩,⟨⟨Z922,Z5302,Z922,Z922⟩,⟨(R u57 Z2095 57),(R Z6731 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z7548,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4450,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1032,Z1032⟩,⟨Z2180,(R Z6775 u68 68),Z2180,Z2180⟩,⟨Z3339,Z7614,Z3339,Z3339⟩⟩,⟨⟨Z294,(R (R (R Z4814 u76 76) u93 93) u100 100),Z294,Z294⟩,⟨Z1368,(R Z5421 u93 93),Z1368,Z1368⟩,⟨(R u126 Z2384 126),Z6918,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3593⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5019,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1655 u128 128),(R Z5634 u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7130 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3818⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1914,Z5834,Z1914,Z1914⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7418,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4594 u107 107) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1080,(R (R Z5348 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2247,(R (R Z6808 u28 28) u68 68),Z2247,Z2247⟩,⟨Z3390,(R (R Z7696 u28 28) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4885 u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨(R u57 Z2509 57),Z6967,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z553,(R (R Z5066 u84 84) u112 112),Z553,Z553⟩,⟨(R u65 Z1704 65),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7203,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3863⟩,⟨⟨Z811,(R Z5230 u93 93),Z811,Z811⟩,⟨(R u38 Z1950 38),Z6031,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3034 57),Z7489,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z5378 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R Z6844 u28 28) u68 68),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3470,(R Z7747 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4942 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),(R (R Z5512 u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2584 u52 52),Z7005,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3708⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z5084 u26 26) u84 84) u90 90),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5694 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 Z2859 120),(R Z7250 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3885⟩,⟨⟨Z887,(R Z5256 u100 100),Z887,Z887⟩,⟨(R u71 Z2022 71),(R Z6543 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7517 u88 88),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4766 u76 76) u84 84),Z166,Z166⟩,⟨Z1193,(R (R (R Z5397 u26 26) u90 90) u112 112),Z1193,Z1193⟩,⟨(R u111 Z2334 111),Z6886,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3519,Z7814,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4967 u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,(R (R Z5566 u93 93) u112 112),Z1588,Z1588⟩,⟨(R u116 Z2643 116),(R Z7072 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3760⟩,⟨⟨Z686,(R (R Z5132 u84 84) u100 100),Z686,Z686⟩,⟨Z1823,Z5777,Z1823,Z1823⟩,⟨(R u57 Z2947 57),Z7300,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z940,Z5309,Z940,Z940⟩,⟨(R u121 Z2117 121),(R Z6741 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,Z7570,Z3211,Z3211⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4486 u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1049,Z1049⟩,⟨Z2187,(R Z6787 u68 68),Z2187,Z2187⟩,⟨Z3353,(R Z7637 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112),Z6925,(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112),(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112)⟩,Z3610⟩,⟨⟨Z500,(R Z5029 u112 112),Z500,Z500⟩,⟨Z1659,Z5646,Z1659,Z1659⟩,⟨Z2741,Z7148,Z2741,Z2741⟩,Z3825⟩,⟨⟨Z758,(R (R Z5203 u26 26) u90 90),Z758,Z758⟩,⟨Z1923,(R Z5846 u112 112),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7437 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4608 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2251,(R Z6814 u68 68),Z2251,Z2251⟩,⟨Z3422,(R Z7713 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z332 71),(R Z4908 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R Z5475 u107 107),Z1427,Z1427⟩,⟨(R u121 Z2535 121),Z6977,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3654⟩,⟨⟨Z561,(R Z5071 u84 84),Z561,Z561⟩,⟨(R u38 Z1723 38),(R (R Z5678 u100 100) u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7208,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3873⟩,⟨⟨(R u65 Z840 65),(R Z5235 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z6155,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),Z7494,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6858 u68 68),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3491,(R Z7753 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4946 u26 26) u90 90),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1553,(R (R Z5524 u93 93) u100 100),Z1553,Z1553⟩,⟨(R u116 Z2602 116),Z7017,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3716⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5089 u84 84),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1779,(R Z5701 u100 100),Z1779,Z1779⟩,⟨Z2866,Z7261,Z2866,Z2866⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5283 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2035,Z6633,Z2035,Z2035⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5402 u26 26) u90 90) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2348,(R Z6890 u88 88),Z2348,Z2348⟩,⟨Z3528,Z7845,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z430 65),(R Z4982 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5573 u93 93),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u116 Z2647 116),Z7078,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3776⟩,⟨⟨Z692,(R Z5155 u84 84),Z692,Z692⟩,⟨Z1831,Z5788,Z1831,Z1831⟩,⟨(R u121 Z2952 121),(R Z7322 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5315 u26 26) u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2131 u107 107),(R Z6749 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7584 u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4402 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R (R Z5321 u26 26) u90 90),Z971,Z971⟩,⟨Z2163,(R Z6756 u68 68),Z2163,Z2163⟩,⟨Z3317,(R Z7592 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5408 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2360 62),Z6895,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3548⟩,⟨⟨(R Z461 u26 26),(R (R Z4993 u100 100) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5591 u100 100) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z7102,Z2656,Z2656⟩,Z3784⟩,⟨⟨Z700,(R Z5185 u84 84),Z700,Z700⟩,⟨(R Z1843 u52 52),(R Z5809 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2958 121),(R Z7357 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4556 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1072,Z1072⟩,⟨(R Z2212 u47 47),(R Z6797 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3375,Z7668,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4861 u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1378,(R (R Z5447 u100 100) u112 112),Z1378,Z1378⟩,⟨Z2472,Z6939,Z2472,Z2472⟩,Z3616⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5041 u112 112),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5665 u100 100) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2764,Z7181,Z2764,Z2764⟩,Z3840⟩,⟨⟨Z779,Z5209,Z779,Z779⟩,⟨(R u38 Z1931 38),Z5871,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3021 57),(R Z7449 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4652 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,(R (R (R Z5359 u26 26) u90 90) u100 100),Z1119,Z1119⟩,⟨Z2256,(R (R Z6834 u68 68) u88 88),Z2256,Z2256⟩,⟨Z3439,(R Z7736 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z337 7),(R Z4920 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5489 u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),(R Z6992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨Z599,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z599,Z599⟩,⟨Z1746,(R Z5685 u100 100),Z1746,Z1746⟩,⟨(R Z2850 u56 56),Z7220,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3878⟩,⟨⟨(R u65 Z851 65),Z5243,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2010 71),Z6321,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7506,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨Z155,(R Z4746 u76 76),Z155,Z155⟩,⟨(R u7 Z1149 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2318 u47 47),(R Z6868 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3503,Z7777,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z396 1),(R Z4952 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1564,(R (R Z5531 u93 93) u100 100),Z1564,Z1564⟩,⟨Z2632,Z7049,Z2632,Z2632⟩,Z3733⟩,⟨⟨Z663,(R (R (R Z5103 u84 84) u93 93) u100 100),Z663,Z663⟩,⟨(R Z1814 u100 100),(R Z5757 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2938 57),Z7274,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3984 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5297 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R (R Z6721 u28 28) u68 68),Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7539,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4422 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5326 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2173,(R Z6764 u68 68),Z2173,Z2173⟩,⟨Z3323,Z7605,Z3323,Z3323⟩⟩,⟨⟨Z268,(R (R (R Z4797 u26 26) u76 76) u90 90),Z268,Z268⟩,⟨Z1359,(R (R Z5414 u26 26) u90 90),Z1359,Z1359⟩,⟨(R u62 Z2367 62),(R Z6907 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3579⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4998 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1635,(R (R Z5618 u107 107) u112 112),Z1635,Z1635⟩,⟨(R u116 Z2694 116),(R Z7123 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3803⟩,⟨⟨Z704,(R (R Z5195 u26 26) u90 90),Z704,Z704⟩,⟨Z1897,(R Z5822 u112 112),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z7407,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R (R Z5345 u26 26) u90 90) u112 112),Z1076,Z1076⟩,⟨Z2244,(R Z6801 u68 68),Z2244,Z2244⟩,⟨Z3385,(R (R Z7691 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4874 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,(R Z5452 u100 100),Z1386,Z1386⟩,⟨(R (R Z2479 u47 47) u64 64),Z6955,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3642⟩,⟨⟨Z548,(R (R Z5061 u84 84) u100 100),Z548,Z548⟩,⟨(R u65 Z1700 65),(R Z5670 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2770 u118 118),Z7195,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3860⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z5225 u93 93),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨(R u38 Z1940 38),(R Z6014 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z3031 57),Z7470,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4666 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5375 u26 26) u90 90) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2261,(R (R Z6841 u28 28) u68 68),Z2261,Z2261⟩,⟨Z3446,(R Z7742 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1469 u30 30),Z5502,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,(R Z6996 u28 28),Z2560,Z2560⟩,Z3689⟩,⟨⟨Z621,(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),Z621,Z621⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5691 u100 100) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2854 120),Z7231,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3882⟩,⟨⟨Z859,(R (R Z5249 u100 100) u107 107),Z859,Z859⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6412 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u116 Z3106 116),(R Z7513 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z4755 u76 76) u84 84),Z162,Z162⟩,⟨(R u71 Z1172 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2326,(R Z6880 u68 68),Z2326,Z2326⟩,⟨Z3512,Z7799,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z415 65),(R Z4959 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1578,(R Z5550 u93 93),Z1578,Z1578⟩,⟨(R Z2637 u52 52),Z7061,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3739⟩,⟨⟨Z682,(R Z5125 u84 84),Z682,Z682⟩,⟨Z1819,(R Z5768 u112 112),Z1819,Z1819⟩,⟨(R u57 Z2942 57),Z7294,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z924,Z5305,Z924,Z924⟩,⟨(R u57 Z2099 57),(R Z6732 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z7557,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4476 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),Z1044,Z1044⟩,⟨Z2183,(R (R Z6783 u28 28) u68 68),Z2183,Z2183⟩,⟨Z3341,Z7619,Z3341,Z3341⟩⟩,⟨⟨(R Z295 u102 102),(R Z4834 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1369,(R (R Z5422 u93 93) u107 107),Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z6919,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5020,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5636 u112 112),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2719,(R Z7133 u28 28),Z2719,Z2719⟩,Z3821⟩,⟨⟨(R u7 Z716 7),(R (R Z5200 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1919 u102 102),Z5837,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7419,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4596 u107 107) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5350 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2248,(R Z6810 u68 68),Z2248,Z2248⟩,⟨Z3413,(R Z7698 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4887 u76 76) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨Z555,(R Z5067 u84 84),Z555,Z555⟩,⟨Z1706,(R (R Z5674 u100 100) u107 107),Z1706,Z1706⟩,⟨(R u62 Z2781 62),(R Z7204 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩,⟨⟨(R u1 Z814 1),(R Z5231 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z7491 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z4716,Z88,Z88⟩,⟨(R u7 Z1135 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z6847 u28 28) u68 68),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3471,(R Z7748 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1542 126),(R Z5516 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2586 u52 52),Z7009,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3710⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1765,(R Z5696 u100 100),Z1765,Z1765⟩,⟨(R u120 Z2860 120),(R Z7252 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3886⟩,⟨⟨(R Z889 u26 26),(R Z5257 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6555 u28 28),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7518 u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4767 u76 76) u84 84),Z194,Z194⟩,⟨Z1203,(R (R (R Z5398 u26 26) u90 90) u112 112),Z1203,Z1203⟩,⟨(R u111 Z2336 111),Z6887,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3522,Z7819,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R Z4978 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,(R (R Z5567 u93 93) u112 112),Z1597,Z1597⟩,⟨(R u116 Z2644 116),Z7074,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3762⟩,⟨⟨Z687,(R (R Z5134 u84 84) u100 100),Z687,Z687⟩,⟨Z1825,Z5781,Z1825,Z1825⟩,⟨(R u57 Z2948 57),Z7308,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z942,Z5312,Z942,Z942⟩,⟨(R u121 Z2119 121),(R Z6743 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7574,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4488 u100 100) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1050,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1050,Z1050⟩,⟨Z2188,(R Z6788 u68 68),Z2188,Z2188⟩,⟨Z3355,(R Z7639 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1374,(R Z5434 u107 107),Z1374,Z1374⟩,⟨(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u112 112),Z6932,(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u112 112),(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u112 112)⟩,Z3611⟩,⟨⟨Z503,Z5034,Z503,Z503⟩,⟨(R u1 Z1663 1),Z5649,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,Z7153,Z2744,Z2744⟩,Z3830⟩,⟨⟨Z770,(R (R Z5204 u26 26) u90 90),Z770,Z770⟩,⟨(R u38 Z1925 38),(R Z5849 u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7444 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4614 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5355 u26 26) u90 90) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2252,(R Z6825 u68 68),Z2252,Z2252⟩,⟨Z3425,(R Z7714 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4909 u84 84) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5476 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),Z6978,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656⟩,⟨⟨Z564,(R Z5072 u84 84),Z564,Z564⟩,⟨(R u38 Z1724 38),(R (R Z5679 u100 100) u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2825,Z7209,Z2825,Z2825⟩,Z3874⟩,⟨⟨(R u65 Z843 65),(R Z5238 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z6195 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),Z7497,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4739 u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R Z6859 u68 68),Z2295,Z2295⟩,⟨Z3495,(R Z7754 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z387,(R (R Z4947 u26 26) u90 90),Z387,Z387⟩,⟨Z1554,(R (R (R Z5525 u93 93) u100 100) u112 112),Z1554,Z1554⟩,⟨(R Z2611 u118 118),Z7018,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3719⟩,⟨⟨Z652,(R Z5097 u84 84),Z652,Z652⟩,⟨Z1787,(R Z5703 u100 100),Z1787,Z1787⟩,⟨Z2869,Z7265,Z2869,Z2869⟩,(R Z3918 u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5284 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z2041 38),Z6638,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7525 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R (R Z4285 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z5403 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u62 Z2351 62),(R Z6891 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3534⟩,⟨⟨(R u65 Z431 65),Z4986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u79 79),(R Z5579 u93 93),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u116 Z2648 116),Z7090,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3778⟩,⟨⟨Z693,(R Z5156 u84 84),Z693,Z693⟩,⟨Z1833,(R Z5794 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2953 121),(R Z7333 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4050 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5317 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2136,(R Z6750 u68 68),Z2136,Z2136⟩,⟨(R u111 Z3254 111),(R Z7588 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4404 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z5322 u26 26) u90 90),Z973,Z973⟩,⟨Z2164,(R Z6758 u68 68),Z2164,Z2164⟩,⟨Z3318,(R Z7593 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z247,(R (R (R Z4793 u26 26) u76 76) u90 90),Z247,Z247⟩,⟨Z1341,(R (R Z5410 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6896,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3550⟩,⟨⟨Z462,(R Z4994 u100 100),Z462,Z462⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5596 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z7103,Z2659,Z2659⟩,Z3787⟩,⟨⟨Z701,(R Z5188 u84 84),Z701,Z701⟩,⟨(R Z1844 u52 52),(R Z5810 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2959 121),(R Z7358 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4560,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u93 93),(R (R Z5342 u26 26) u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2214 u47 47),(R Z6798 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3378,Z7674,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z316 7),(R Z4862 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1379,(R Z5448 u100 100),Z1379,Z1379⟩,⟨(R (R Z2475 u47 47) u64 64),Z6942,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3618⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5053,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1694 65),(R Z5666 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2766 u118 118),Z7188,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3854⟩,⟨⟨Z780,Z5221,Z780,Z780⟩,⟨(R u38 Z1936 38),(R Z6009 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3022 57),Z7461,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4654 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z5361 u26 26) u90 90) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2258,(R (R Z6835 u68 68) u88 88),Z2258,Z2258⟩,⟨Z3441,(R Z7737 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4921 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5492 u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2550 121),(R Z6993 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩,⟨⟨Z603,(R (R (R Z5078 u26 26) u84 84) u90 90),Z603,Z603⟩,⟨Z1758,(R (R Z5687 u100 100) u112 112),Z1758,Z1758⟩,⟨Z2851,Z7221,Z2851,Z2851⟩,Z3879⟩,⟨⟨(R u65 Z853 65),Z5245,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6409 u28 28),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7507,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4240⟩⟩,⟨⟨⟨Z156,(R Z4747 u76 76),Z156,Z156⟩,⟨(R u71 Z1167 71),(R (R (R Z5390 u26 26) u90 90) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2322 111),(R Z6869 u68 68),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3505,Z7778,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),Z4953,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1565,(R Z5545 u93 93),Z1565,Z1565⟩,⟨Z2633,Z7054,Z2633,Z2633⟩,Z3735⟩,⟨⟨Z679,(R (R Z5111 u84 84) u93 93),Z679,Z679⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5759 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),Z7279,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨Z917,Z5299,Z917,Z917⟩,⟨(R u57 Z2086 57),(R Z6726 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),Z7542,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4423 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5327 u26 26) u90 90) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2175,(R (R Z6769 u28 28) u68 68),Z2175,Z2175⟩,⟨Z3326,Z7608,Z3326,Z3326⟩⟩,⟨⟨Z287,(R (R (R Z4798 u26 26) u76 76) u90 90),Z287,Z287⟩,⟨(R Z1363 u28 28),(R (R Z5417 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6910,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3589⟩,⟨⟨(R Z488 u76 76),(R Z5000 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1638,(R Z5623 u107 107),Z1638,Z1638⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7124 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3805⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1909,Z5830,Z1909,Z1909⟩,⟨(R u121 Z2963 121),(R Z7413 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4576,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5346 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2245,(R Z6802 u68 68),Z2245,Z2245⟩,⟨Z3386,(R (R Z7692 u28 28) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4883 u76 76) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,(R Z5453 u100 100),Z1388,Z1388⟩,⟨(R Z2480 u64 64),(R Z6961 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3644⟩,⟨⟨Z550,(R Z5063 u84 84),Z550,Z550⟩,⟨(R u65 Z1701 65),(R Z5671 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2771,Z7198,Z2771,Z2771⟩,Z3861⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z5226 u93 93) u107 107),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R u38 Z1945 38),Z6029,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3032 57),Z7475,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5376 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2262,(R (R Z6842 u28 28) u68 68),Z2262,Z2262⟩,⟨Z3447,(R Z7743 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4939 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),(R (R Z5509 u93 93) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2581 u52 52),(R Z6997 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3696⟩,⟨⟨Z625,(R (R (R Z5082 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R Z1762 u100 100),(R (R Z5692 u100 100) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2855 120),(R Z7241 u88 88),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3883⟩,⟨⟨Z864,(R (R Z5251 u100 100) u112 112),Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z6538 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3117 116),(R Z7514 u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4759 u76 76) u84 84) u107 107),Z163,Z163⟩,⟨(R u71 Z1174 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2330,Z6884,Z2330,Z2330⟩,⟨Z3515,Z7802,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z418 65),Z4965,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1579,(R (R Z5558 u93 93) u107 107),Z1579,Z1579⟩,⟨(R u116 Z2640 116),Z7068,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩,⟨⟨Z683,(R Z5126 u84 84),Z683,Z683⟩,⟨Z1820,(R Z5772 u112 112),Z1820,Z1820⟩,⟨(R u57 Z2943 57),(R Z7297 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4012 u76 76)⟩,⟨⟨Z926,Z5306,Z926,Z926⟩,⟨(R u57 Z2100 57),(R Z6733 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),Z7560,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4478 u100 100) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1046,Z1046⟩,⟨Z2185,(R Z6785 u68 68),Z2185,Z2185⟩,⟨Z3351,Z7623,Z3351,Z3351⟩⟩,⟨⟨(R Z296 u102 102),(R Z4836 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1370,(R Z5426 u93 93),Z1370,Z1370⟩,⟨(R (R Z2396 u102 102) u112 112),Z6920,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3596⟩,⟨⟨Z496,(R Z5027 u107 107),Z496,Z496⟩,⟨(R (R Z1657 u88 88) u128 128),Z5639,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2735,Z7140,Z2735,Z2735⟩,Z3823⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5201 u26 26) u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1920 u102 102),(R Z5839 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4600 u107 107),Z35,Z35⟩,⟨Z1088,(R (R Z5351 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2249,(R Z6811 u68 68),Z2249,Z2249⟩,⟨Z3415,(R Z7705 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z328 71),(R Z4889 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,Z5472,Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨Z557,(R Z5068 u84 84),Z557,Z557⟩,⟨Z1712,(R (R Z5675 u100 100) u107 107),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7205 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R Z5233 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z6053,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7492,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4733 u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6852 u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3472,(R Z7749 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4944 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1546 126),(R (R Z5522 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2589 116),Z7011,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3712⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1771,(R Z5698 u100 100),Z1771,Z1771⟩,⟨Z2862,(R Z7253 u28 28),Z2862,Z2862⟩,(R Z3895 u76 76)⟩,⟨⟨Z897,(R Z5268 u107 107),Z897,Z897⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5399 u26 26) u90 90) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2339,Z6888,Z2339,Z2339⟩,⟨Z3524,Z7823,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R Z4979 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5568 u93 93) u112 112),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 Z2645 116),Z7075,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3763⟩,⟨⟨Z689,(R (R Z5136 u84 84) u100 100),Z689,Z689⟩,⟨Z1827,Z5784,Z1827,Z1827⟩,⟨(R u121 Z2949 121),(R Z7309 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨Z943,(R (R (R Z5313 u26 26) u90 90) u93 93),Z943,Z943⟩,⟨(R u121 Z2126 121),(R Z6744 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R (R Z7578 u28 28) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4494 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1053,Z1053⟩,⟨Z2198,(R Z6789 u68 68),Z2198,Z2198⟩,⟨Z3357,(R Z7644 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4843 u76 76) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),Z6933,(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,Z3613⟩,⟨⟨Z514,(R Z5037 u112 112),Z514,Z514⟩,⟨(R u1 Z1666 1),Z5652,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,Z7154,Z2757,Z2757⟩,Z3833⟩,⟨⟨Z771,(R (R Z5206 u26 26) u90 90),Z771,Z771⟩,⟨(R u38 Z1927 38),(R Z5852 u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4624 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R (R (R (R Z5356 u26 26) u90 90) u100 100) u112 112),Z1107,Z1107⟩,⟨Z2253,(R (R (R Z6829 u28 28) u68 68) u88 88),Z2253,Z2253⟩,⟨Z3427,(R Z7719 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z334,(R Z4911 u84 84),Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R (R Z6982 u28 28) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1726,(R (R Z5680 u100 100) u112 112),Z1726,Z1726⟩,⟨Z2836,Z7211,Z2836,Z2836⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5240 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R Z6196 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7502 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2304,(R Z6862 u68 68),Z2304,Z2304⟩,⟨Z3498,(R Z7755 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4948 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,(R (R Z5526 u93 93) u100 100),Z1557,Z1557⟩,⟨Z2613,Z7038,Z2613,Z2613⟩,Z3721⟩,⟨⟨Z653,(R Z5100 u84 84),Z653,Z653⟩,⟨Z1788,(R Z5704 u100 100),Z1788,Z1788⟩,⟨Z2877,Z7268,Z2877,Z2877⟩,Z3955⟩,⟨⟨(R Z913 u84 84),(R Z5292 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2048,(R Z6713 u68 68),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7526 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4286 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5404 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),Z6892,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3545⟩,⟨⟨Z436,Z4987,Z436,Z436⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5580 u93 93),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u116 Z2649 116),Z7091,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3780⟩,⟨⟨Z695,(R (R Z5163 u84 84) u107 107),Z695,Z695⟩,⟨Z1836,(R (R Z5800 u107 107) u112 112),Z1836,Z1836⟩,⟨(R u121 Z2955 121),(R Z7353 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4056⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2157,(R Z6751 u68 68),Z2157,Z2157⟩,⟨(R u111 Z3256 111),(R Z7589 u28 28),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4408 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,(R (R Z5323 u26 26) u90 90),Z976,Z976⟩,⟨Z2167,(R Z6759 u68 68),Z2167,Z2167⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z261,(R (R (R Z4794 u26 26) u76 76) u90 90),Z261,Z261⟩,⟨Z1352,(R (R Z5411 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u62 Z2364 62),Z6897,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3572⟩,⟨⟨Z473,(R (R Z4995 u100 100) u112 112),Z473,Z473⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5597 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7114,Z2665,Z2665⟩,Z3789⟩,⟨⟨Z702,(R (R Z5193 u26 26) u90 90),Z702,Z702⟩,⟨Z1871,(R Z5812 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z7378,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4564 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2242,(R Z6799 u68 68),Z2242,Z2242⟩,⟨Z3382,(R (R Z7689 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z317 7),(R Z4866 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5449 u100 100),Z1384,Z1384⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6949 u28 28),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3619⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5056,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1695 65),(R Z5667 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2767 u118 118),(R Z7191 u88 88),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3858⟩,⟨⟨Z798,(R Z5222 u93 93),Z798,Z798⟩,⟨(R u38 Z1937 38),(R Z6010 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3029 57),Z7464,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4658 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2259,(R (R Z6839 u28 28) u68 68),Z2259,Z2259⟩,⟨Z3443,(R Z7740 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),Z4929,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R u121 Z2551 121),(R Z6994 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩,⟨⟨Z609,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z609,Z609⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5688 u100 100) u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2852 120),Z7223,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3880⟩,⟨⟨(R u65 Z854 65),Z5246,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2013 71),(R Z6410 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7508,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨Z159,(R Z4749 u76 76),Z159,Z159⟩,⟨(R u71 Z1169 71),(R (R Z5391 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2323 111),(R Z6870 u68 68),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3506,Z7787,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z401 1),(R Z4954 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1566,(R Z5546 u93 93),Z1566,Z1566⟩,⟨(R Z2634 u52 52),Z7055,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩,⟨⟨Z680,(R (R Z5114 u84 84) u93 93),Z680,Z680⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5761 u112 112),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2940 57),Z7283,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z921,Z5301,Z921,Z921⟩,⟨(R u57 Z2089 57),(R Z6727 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),Z7547,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4300 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4434 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1023,Z1023⟩,⟨Z2177,(R Z6774 u68 68),Z2177,Z2177⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩,⟨⟨Z290,(R (R Z4804 u76 76) u107 107),Z290,Z290⟩,⟨(R Z1364 u28 28),(R (R Z5419 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),Z6913,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5014 u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5624 u107 107),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7129 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3806⟩,⟨⟨(R u7 Z710 7),(R (R Z5198 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R u121 Z2964 121),Z7416,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4592 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5347 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2246,(R Z6805 u68 68),Z2246,Z2246⟩,⟨Z3388,(R (R Z7693 u28 28) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4884 u76 76) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z5466 u112 112),Z1389,Z1389⟩,⟨Z2507,Z6964,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z551,(R (R Z5064 u84 84) u107 107),Z551,Z551⟩,⟨(R u65 Z1703 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),Z7202,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z5228 u93 93) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R u38 Z1949 38),Z6030,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3033 57),Z7479,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z5377 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R Z6843 u28 28) u68 68),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3469,(R Z7744 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1471 u30 30),(R Z5511 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2582 u52 52),(R Z7000 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3707⟩,⟨⟨Z632,(R (R (R Z5083 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨(R Z1763 u102 102),(R Z5693 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2856 120),(R Z7244 u88 88),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3884⟩,⟨⟨Z877,(R Z5254 u100 100),Z877,Z877⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6541 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R Z3120 u128 128),(R Z7515 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4761 u76 76) u84 84) u112 112),Z164,Z164⟩,⟨(R u71 Z1175 71),(R (R Z5396 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2332 111),Z6885,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3517,Z7808,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z421 65),(R Z4966 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1586,(R Z5564 u93 93),Z1586,Z1586⟩,⟨(R u116 Z2642 116),Z7069,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3759⟩,⟨⟨Z684,(R (R Z5128 u84 84) u100 100),Z684,Z684⟩,⟨Z1822,(R Z5773 u112 112),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7299,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z938,Z5308,Z938,Z938⟩,⟨(R u121 Z2115 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7568 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4480 u100 100) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,(R (R (R (R Z5333 u26 26) u90 90) u93 93) u112 112),Z1047,Z1047⟩,⟨Z2186,(R Z6786 u68 68),Z2186,Z2186⟩,⟨Z3352,(R (R Z7633 u28 28) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4839 u76 76) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1372,(R Z5431 u100 100),Z1372,Z1372⟩,⟨(R u111 Z2441 111),Z6924,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3609⟩,⟨⟨Z499,(R Z5028 u107 107),Z499,Z499⟩,⟨(R (R Z1658 u88 88) u128 128),Z5645,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2740,Z7147,Z2740,Z2740⟩,Z3824⟩,⟨⟨(R u7 Z722 7),(R (R Z5202 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1921 u102 102),(R Z5845 u112 112),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7434 u28 28) u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4602 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5353 u26 26) u90 90) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2250,(R Z6813 u68 68),Z2250,Z2250⟩,⟨Z3417,(R Z7708 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R (R Z5474 u107 107) u112 112),Z1393,Z1393⟩,⟨(R u57 Z2521 57),Z6976,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3653⟩,⟨⟨Z559,(R Z5069 u84 84),Z559,Z559⟩,⟨Z1714,(R (R Z5676 u100 100) u107 107),Z1714,Z1714⟩,⟨(R u62 Z2790 62),Z7207,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5234 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7493,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z6856 u68 68),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3489,(R Z7750 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4945 u26 26) u90 90) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u116 Z2590 116),Z7012,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3713⟩,⟨⟨(R Z650 u93 93),(R (R Z5088 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1773,(R Z5700 u100 100),Z1773,Z1773⟩,⟨Z2865,Z7258,Z2865,Z2865⟩,Z3899⟩,⟨⟨Z909,Z5276,Z909,Z909⟩,⟨(R u38 Z2031 38),Z6614,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4783 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5401 u26 26) u90 90) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2346,Z6889,Z2346,Z2346⟩,⟨Z3525,Z7829,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z428 65),Z4981,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5571 u93 93) u112 112),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u116 Z2646 116),Z7077,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3775⟩,⟨⟨Z690,(R Z5151 u84 84),Z690,Z690⟩,⟨Z1829,Z5785,Z1829,Z1829⟩,⟨(R u121 Z2951 121),(R Z7310 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4030 u76 76)⟩,⟨⟨Z956,(R (R Z5314 u26 26) u90 90),Z956,Z956⟩,⟨(R u121 Z2128 121),(R Z6748 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7581 u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4506 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1056,Z1056⟩,⟨Z2209,(R Z6794 u68 68),Z2209,Z2209⟩,⟨Z3359,(R Z7646 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4847 u76 76) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1376,(R Z5444 u100 100),Z1376,Z1376⟩,⟨(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u112 112),(R Z6936 u28 28),(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u112 112),(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u112 112)⟩,Z3614⟩,⟨⟨Z515,(R Z5038 u112 112),Z515,Z515⟩,⟨(R u1 Z1672 1),(R (R Z5663 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,Z7166,Z2758,Z2758⟩,Z3835⟩,⟨⟨Z774,(R (R Z5207 u26 26) u90 90),Z774,Z774⟩,⟨(R u38 Z1928 38),Z5865,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3019 57),(R Z7446 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1108,Z1108⟩,⟨Z2254,(R (R Z6831 u68 68) u88 88),Z2254,Z2254⟩,⟨Z3428,(R Z7723 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4914 u84 84) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5480 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2542 121),(R Z6985 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩,⟨⟨(R Z571 u28 28),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1727,(R Z5681 u100 100),Z1727,Z1727⟩,⟨(R Z2848 u56 56),(R Z7216 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3876⟩,⟨⟨(R u65 Z847 65),Z5241,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z6220,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),Z7503,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4742 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,(R Z6864 u68 68),Z2313,Z2313⟩,⟨Z3500,(R Z7759 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4950 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R (R Z5528 u93 93) u100 100),Z1560,Z1560⟩,⟨Z2625,(R Z7043 u28 28),Z2625,Z2625⟩,Z3722⟩,⟨⟨Z654,(R Z5101 u84 84),Z654,Z654⟩,⟨Z1791,(R Z5707 u100 100),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7272,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5294 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),(R Z6715 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3181 62),(R Z7527 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4287 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5406 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6893,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3546⟩,⟨⟨Z440,Z4989,Z440,Z440⟩,⟨Z1606,(R Z5582 u93 93),Z1606,Z1606⟩,⟨Z2651,(R Z7097 u28 28),Z2651,Z2651⟩,Z3782⟩,⟨⟨Z696,(R Z5170 u84 84),Z696,Z696⟩,⟨(R Z1839 u52 52),(R (R Z5801 u107 107) u112 112),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2956 121),(R Z7354 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),(R (R Z5319 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2159,(R (R Z6753 u68 68) u88 88),Z2159,Z2159⟩,⟨(R u111 Z3257 111),(R Z7590 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25423 ok25423)
