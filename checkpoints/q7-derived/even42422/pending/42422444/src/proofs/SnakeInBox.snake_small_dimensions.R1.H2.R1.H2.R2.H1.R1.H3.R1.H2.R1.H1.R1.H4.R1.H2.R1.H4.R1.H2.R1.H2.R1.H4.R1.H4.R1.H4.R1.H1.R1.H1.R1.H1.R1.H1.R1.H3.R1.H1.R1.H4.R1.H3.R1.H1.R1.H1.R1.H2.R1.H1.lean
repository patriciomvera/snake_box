import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37113 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408249) (lf 972858889278324756) (lf 155653)) (node (lf 125355399856260) (lf 17046683688) (lf 1071965575314260038) (lf 125355399856260)) (node (lf 13490512069) (lf 981901274113589332) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 138000521216048) (lf 1941677) (lf 1941677))) (node (node (lf 1663115) (lf 900819990092513334) (lf 7969786155846221561878) (lf 1663115)) (node (lf 8707709974640019669132) (lf 8486367059599694495788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 137998641561608) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 675621309442588680) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 123154362990688) (lf 891809487940616224) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 100063611895862) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189259) (lf 138001058529300) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 792726996127137800) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 8043735265026314502172) (lf 7969786164642314584102) (lf 86322065875085)) (node (lf 13356277955) (lf 15301689444) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1103473179177041956) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 828747003226963980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3383707) (lf 7453277320681902964756) (lf 1204363)) (node (lf 1035927981061849222) (lf 1008922871206674472) (lf 972881979425620030) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 1144030862041350228) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040960209) (lf 1130511271360757822) (lf 16040960209) (lf 16040960209))) (node (node (lf 385055) (lf 15033171979) (lf 7674737329858134196246) (lf 385055)) (node (lf 16040468655) (lf 1008900880974135340) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 16443179016) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007709) (lf 693636807732150280) (lf 1007709) (lf 1007709))) (node (node (lf 3691175955) (lf 1008892084880736284) (lf 936857579513495584) (lf 3691175955)) (node (lf 12886417590) (lf 100063612059702) (lf 12886417590) (lf 12886417590)) (node (lf 6241869909) (lf 1130496975025029142) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 114361557975048) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 981870488727535644) (lf 7969885243834116915238) (lf 6375612447)) (node (lf 6778691653) (lf 1035933474257289280) (lf 6778691653) (lf 6778691653)) (node (lf 15369789605) (lf 134701181026340) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7969732107153134878732) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 954848892238331932) (lf 891794096388620308) (lf 4630683653)) (node (lf 783720904639398026) (lf 123152416636968) (lf 1071967769371328586) (lf 783720904639398026)) (node (lf 12249124504285802479684) (lf 1144040757645852758) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 1144019867529101376) (lf 891797393312579610) (lf 7600842271574581133446)) (node (lf 11215908654132681310224) (lf 1026915280154820652) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 138004682096648) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 765696601867108360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959255) (lf 100066027552796) (lf 7010528450110397169700) (lf 5972959255)) (node (lf 106115691372719) (lf 123158724870216) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 1071965570347876360) (lf 3408169) (lf 3408169))) (node (node (lf 4362346513) (lf 864785690750451752) (lf 7453367404769078444074) (lf 4362346513)) (node (lf 56630151028807) (lf 8265096218100487585864) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007367) (lf 1130514568285077542) (lf 15504007367) (lf 15504007367)) (node (lf 3162463) (lf 5682272796012252938260) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1630343) (lf 119855827861544) (lf 891795194289324054) (lf 1630343)) (node (lf 97318390292645) (lf 8264961094718503436332) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1144034160576233562) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 134704670687320) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 123151745466379) (lf 8781559990880253329434) (lf 1204243)) (node (lf 20669939732) (lf 864791189785149494) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769429) (lf 1103496267310956556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 6308495368) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 10469851164) (lf 1071957877390688292) (lf 87421711769747)) (node (lf 175926223028256) (lf 15435874390) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 138000118136864) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 828743704692031500) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 1008906378532012072) (lf 7969876242132420296752) (lf 12013854883)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 1130522265135022122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 828747003763834900) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 828752501322055700) (lf 286739)) (node (lf 56627600613411) (lf 1026926274868150312) (lf 972891881070067792) (lf 56627600613411)) (node (lf 119311039013061) (lf 8486511196778003169364) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324303) (lf 134703329247300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86321394720901) (lf 1035927978913873974) (lf 891813891356016662) (lf 86321394720901)) (node (lf 3288719399) (lf 7822320301741961707564) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 134700509380616) (lf 14295916691) (lf 14295916691)) (node (lf 139654554501302) (lf 747678904554258440) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 5704491029) (lf 126453166309478) (lf 107764488110112) (lf 5704491029)) (node (lf 135802102669463) (lf 981884782378696758) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 1130512368053829652) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 909820588183601160) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 954848890023739420) (lf 909828290939273254) (lf 103914386137229)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1103478676735262756) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7453178237092054122508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3506559) (lf 909828289731313684) (lf 1597587)) (node (lf 26940786663433) (lf 116556286296104) (lf 7969930296323065118788) (lf 26940786663433)) (node (lf 5436432453) (lf 119853881704534) (lf 5436432453) (lf 5436432453)) (node (lf 1941713) (lf 1130517868430622782) (lf 1941713) (lf 1941713))) (node (node (lf 1302673) (lf 15435874315) (lf 7674755344256643710998) (lf 1302673)) (node (lf 12819226791) (lf 1144008871808516140) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 134703328296968) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 765694402843820040) (lf 2056413) (lf 2056413))) (node (node (lf 5838921751) (lf 1144000075715117084) (lf 936859778536783904) (lf 5838921751)) (node (lf 12886417590) (lf 116561118134336) (lf 12886417590) (lf 12886417590)) (node (lf 794717) (lf 1130507970141470742) (lf 794717) (lf 794717)) (node (lf 3277089) (lf 909831583300042760) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 1008892085552283676) (lf 909818390502785062) (lf 4228112407)) (node (lf 125908377215173) (lf 981890279936835648) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 1103478676869480486) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 7453250294686092181516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 1008892087498440732) (lf 8781559987581718446100) (lf 13221601413)) (node (lf 95668988559498) (lf 125351439925288) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 134703462727750) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 7969732114849716273178) (lf 3288473613)) (node (lf 12953460911) (lf 1035922480349102124) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 1130488178260787212) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 972862187813158920) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972860937) (lf 8264961085922410414108) (lf 7010555471708161441828) (lf 5972860937)) (node (lf 140200686117023) (lf 139651399532616) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701911) (lf 138001058578458) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 972891874627551240) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919820304) (lf 981879282806915112) (lf 909820589526040618) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 981894675970048072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1130522264866586662) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 828744804740546580) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899086345) (lf 9060679720) (lf 82469680578582) (lf 4899086345)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 1035951067651424352) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007269) (lf 675616911396012040) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 9060679766) (lf 909817289648668704) (lf 1812127763)) (node (lf 34638307680295) (lf 900819989085880374) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 1103464382010146836) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 882795691481792520) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 8043645193033766928412) (lf 7674737337554715590692) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 123159932829786) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 16845832224) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 100063611633704) (lf 972874282844225584) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 109959216709704) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 1103486374122078256) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 7453178241490100633620) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 6494001592850987663380) (lf 1106053)) (node (lf 56628540203047) (lf 981894675969933352) (lf 130854232637534) (lf 56628540203047)) (node (lf 972891882211819716) (lf 1026937270387376212) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13503584176538449985582) (lf 138002266783818) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 702640716170477700) (lf 12886007872) (lf 1071957876451164182) (lf 702640716170477700)) (node (lf 4228243499) (lf 900814491527741484) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 134701180551176) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 855765297221763080) (lf 25233924184) (lf 25233924184))) (node (node (lf 117108525670533) (lf 139647037456504) (lf 12348801056) (lf 117108525670533)) (node (lf 135802505322647) (lf 1008906379203444790) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961242) (lf 972858891627593748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 891809487940616200) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873428) (lf 1026906483659030556) (lf 1071957877524906022) (lf 990895282651873428)) (node (lf 8338874188302428700867) (lf 900825484362317888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1130507971080994852) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 101164465258508) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 1105931) (lf 7969849205141493235732) (lf 872488965)) (node (lf 1333091880732508168) (lf 7114244136) (lf 7969903275824812474438) (lf 1333091880732508168)) (node (lf 6241738821) (lf 123152416637014) (lf 6241738821) (lf 6241738821)) (node (lf 130857723101360) (lf 1130534361105285182) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1433739) (lf 1106040) (lf 972859989193064470) (lf 1433739)) (node (lf 26941189365801) (lf 981879283881033772) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 134703730999304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 882787994900283400) (lf 2007229) (lf 2007229))) (node (node (lf 86871553228934) (lf 774704903586414620) (lf 118753564753952) (lf 86871553228934)) (node (lf 12684992669) (lf 125357211287616) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 1103492969447112726) (lf 761885) (lf 761885)) (node (lf 3227941) (lf 909834881834975240) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 1026906485001322524) (lf 7305703380186586021930) (lf 12819095707)) (node (lf 954873085387358340) (lf 1008911877701107776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359063) (lf 7969786150348663422988) (lf 3359063) (lf 3359063)))) (node (node (node (lf 882795696851353733) (lf 94560953106443) (lf 693636808134836246) (lf 882795696851353733)) (node (lf 59926672416811) (lf 126451891093544) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 9371954915616207143002) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 138002266046538) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1144024265575612488) (lf 7453277323980437848090) (lf 5435957257)) (node (lf 864788446912544912) (lf 1144008871808794668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401685) (lf 1130494775330652172) (lf 5973401685) (lf 5973401685)) (node (lf 140204511707326) (lf 96760244731912) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1269787) (lf 819740902141902876) (lf 7969786163542802956324) (lf 1269787)) (node (lf 1144019871287656622) (lf 125358553464916) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364451415) (lf 1103492969715548186) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 130849266450440) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 94565113888808) (lf 891813893100847152) (lf 2886000675)) (node (lf 113812943986883) (lf 109959216545864) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 1130500274902138922) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 7453160227091591118868) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 94567060389932) (lf 828753600967917590) (lf 1138699)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 125352379498596) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 747674506507681800) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 909818389160312864) (lf 10403094675)) (node (lf 65425170161687) (lf 8486457137089800208438) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901705) (lf 1130488178797658132) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 90166262005768) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 7969930278730879074340) (lf 1286173)) (node (lf 106115624304816) (lf 14630715482) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944727638820388896) (lf 138001997414432) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244351) (lf 8781316788803793485836) (lf 3244351) (lf 3244351))) (node (node (lf 6778331173) (lf 14227767336) (lf 891820490707484740) (lf 6778331173)) (node (lf 48933166948361) (lf 1008922871206690900) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 1130512369932877872) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 747678904554356756) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 6494019607249497178132) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 109959216431144) (lf 7969885257028256448574) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1035944470581657684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 138003206307928) (lf 16040911023) (lf 16040911023))) (node (node (lf 139271) (lf 14630838362) (lf 7674728322658879438870) (lf 139271)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 12544200349672429617172) (lf 134701583253512) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007707) (lf 936830091722391560) (lf 1007707) (lf 1007707))) (node (node (lf 116558232961156) (lf 900805692213231644) (lf 936856480001851424) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 1026920777712959542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 137998775877654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 104465953177608) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 1144000075715493916) (lf 7674728331454972461094) (lf 1302559)) (node (lf 5704851525) (lf 8412670166292385923136) (lf 5704851525) (lf 5704851525)) (node (lf 1603340847750594596) (lf 1130514568150859812) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3195211) (lf 909804095509102604) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 85770966990876) (lf 7969876226739257507860) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 119853881704488) (lf 972886377472131142) (lf 10994466657705893576714)) (node (lf 7315480589) (lf 125352379449430) (lf 7315480589) (lf 7315480589)) (node (lf 974899) (lf 1130517868833275972) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 17046790270) (lf 747682203089240090) (lf 1695879)) (node (lf 35737416572945) (lf 1008900881645305900) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106488855) (lf 134704670638088) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034063100707004) (lf 972859988789870600) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214780949) (lf 8486276978811053899804) (lf 7453232293481722200100) (lf 2214780949)) (node (lf 11732417495893667069982) (lf 139650862661696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305045) (lf 1130522263792844822) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 909835981346619400) (lf 3227943) (lf 3227943))) (node (node (lf 4362346525) (lf 1144000075715657756) (lf 909828291207708714) (lf 4362346525)) (node (lf 1026937276696404100) (lf 105561170198592) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13208400242012121219142) (lf 1130511269750145062) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359067) (lf 936849886958714892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 1138728) (lf 747680004065984534) (lf 319495)) (node (lf 59926672416805) (lf 139646433427496) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 1035947769116541018) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 134704133816400) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 116557293224020) (lf 7453376403172240179226) (lf 11879456909)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1130507969470382092) (lf 66526426882121) (lf 66526426882121)) (node (lf 3219847) (lf 108856349032456) (lf 3219847) (lf 3219847))) (node (node (lf 10404098780955983101962) (lf 119857237147676) (lf 909828290805055524) (lf 10404098780955983101962)) (node (lf 1144019320927797406) (lf 139652204838996) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424664121374) (lf 1130534358689366042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 900819985864507432) (lf 7453340386469849055280) (lf 11476967587)) (node (lf 1035937878814244998) (lf 981894677983346760) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504023753) (lf 1130512369530224682) (lf 15504023753) (lf 15504023753)) (node (lf 3506533) (lf 6051225691885624573972) (lf 3506533) (lf 3506533)))) (node (node (node (lf 614411) (lf 12214919222) (lf 7969741119849947774998) (lf 614411)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 139646433427562) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 882782497342062600) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 1144034161180262490) (lf 891806189405683744) (lf 12013723795)) (node (lf 105015777091763) (lf 1008906378532274230) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564360392) (lf 1130494775867523092) (lf 14564360392) (lf 14564360392)) (node (lf 3195149) (lf 891803990382395400) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 900805694495195164) (lf 7969759143044550311974) (lf 18143888187405)) (node (lf 4765294659) (lf 15033253984) (lf 4765294659) (lf 4765294659)) (node (lf 15101296848) (lf 134704670638112) (lf 15101296848) (lf 15101296848)) (node (lf 3408193) (lf 7453160222693544607756) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 15301640232) (lf 909835988728627270) (lf 125905692565637)) (node (lf 12101460473106039095304) (lf 116556286312532) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 893029) (lf 1103496269726875696) (lf 893029) (lf 893029)) (node (lf 3424627) (lf 882786895388737556) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 81370168950804) (lf 286725)) (node (lf 1026915284114751620) (lf 954868679756480552) (lf 936859785516154954) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 981901275053113428) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676909) (lf 1103512762401538096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 954863185621057590) (lf 792716004097916950) (lf 1155085)) (node (lf 8707709976289488437388) (lf 864785693569187884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 134700240912392) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 693635708220506120) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 1144037459715145824) (lf 909823886718533664) (lf 1220629)) (node (lf 135802505339063) (lf 1144014369366655030) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 1130507970007253012) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 101166478606344) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 8265096193911231774748) (lf 855785095410728998) (lf 103914386186389)) (node (lf 13624713411) (lf 15301804132) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130494776941264932) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 7010456379322219577356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3408255) (lf 7969786154746709934100) (lf 1335435)) (node (lf 1035927981531652230) (lf 1026937269984591912) (lf 7674737355146901635140) (lf 1035927981531652230)) (node (lf 119860593516682) (lf 1008926169741606998) (lf 119860593516682) (lf 119860593516682)) (node (lf 1958097) (lf 1130512370872401982) (lf 1958097) (lf 1958097))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 7969885235038023893014) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1026915279752052780) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 16845832200) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 82465519747080) (lf 893021) (lf 893021))) (node (node (lf 5838659603) (lf 1026906483658653724) (lf 972886377069330464) (lf 5838659603)) (node (lf 12886417590) (lf 1144014369366818870) (lf 12886417590) (lf 12886417590)) (node (lf 761947) (lf 1130500273559961622) (lf 761947) (lf 761947)) (node (lf 3178785) (lf 118759604551688) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 9371927859933582409756) (lf 891803991993270310) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 105560230510656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 137999715909668) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 828753600296828940) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 85770967367708) (lf 7674755343157132083220) (lf 4630814725)) (node (lf 783720904639398026) (lf 123153356161064) (lf 972891875030270032) (lf 783720904639398026)) (node (lf 12249124504285802479628) (lf 8053932118) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1144019866924613643) (lf 909811792090497050) (lf 1187857)) (node (lf 11215908654132547092496) (lf 1026915281094344748) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038939215151174) (lf 1103463281961631756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 882790193923571720) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972877321) (lf 7379517370382741323804) (lf 7453250307880231714852) (lf 5972877321)) (node (lf 106115691372703) (lf 125357748158536) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 1130494776270176282) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424553) (lf 936859778536783880) (lf 3424553) (lf 3424553))) (node (node (lf 6509830161) (lf 900814488306286632) (lf 7453376411968333201450) (lf 6509830161)) (node (lf 56630687899719) (lf 954873079279550536) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007335) (lf 1103496269055787046) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 675621310113693716) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1140924421) (lf 123154362794024) (lf 909809593067241494) (lf 1140924421)) (node (lf 97318390292621) (lf 819749697295401004) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1026943868396666976) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1103512765085892696) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 125353386082390) (lf 747687700647411744) (lf 1543675923)) (node (lf 169328146415636) (lf 864791191127326774) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510288981) (lf 1130517865075179532) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 765702099425329160) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 10469965852) (lf 7453340379872779288612) (lf 120407194837147)) (node (lf 175926222913568) (lf 868438) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 138000520839200) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 7010429357724455305228) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 1026920777309929512) (lf 7674737344151785357360) (lf 15235080355)) (node (lf 48933166964805) (lf 1026930673317609544) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 138000118562858) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 7010456383720266088468) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 7231862348601457147924) (lf 548883)) (node (lf 30239724216359) (lf 105560230330408) (lf 1071971072872398928) (lf 30239724216359)) (node (lf 14027399365) (lf 1008922871877861460) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324271) (lf 134703463465030) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293082253) (lf 100064618692662) (lf 909828289865531414) (lf 95118293082253)) (node (lf 4228259887) (lf 900814489246040108) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 137999044263944) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 765693303332175880) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 696341) (lf 1144040758250029158) (lf 108863999754272) (lf 696341)) (node (lf 105015642841239) (lf 9371927874227233570870) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1130514567077117972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 972870983906312200) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 954848890963263516) (lf 936849888703545382) (lf 121506572181645)) (node (lf 14161600707) (lf 983146) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130500274499485732) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7969687071156861091852) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3539327) (lf 936849887495585812) (lf 1597603)) (node (lf 26940786647049) (lf 1144030862041055272) (lf 936856480941473860) (lf 26940786647049)) (node (lf 6241787979) (lf 119854821228630) (lf 6241787979) (lf 6241787979)) (node (lf 1941681) (lf 1103500668712976446) (lf 1941681) (lf 1941681))) (node (node (lf 1433745) (lf 15436177510) (lf 7969903249436533407766) (lf 1433745)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 138001863180296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 792716001010696200) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279781031942) (lf 6715389547731715719196) (lf 972888576092618784) (lf 84023517546408279781031942)) (node (lf 1573049) (lf 12885606464) (lf 1573049) (lf 1573049)) (node (lf 6510321693) (lf 1103489670912180246) (lf 6510321693) (lf 6510321693)) (node (lf 3293473) (lf 936853181466918920) (lf 3293473) (lf 3293473))) (node (node (lf 6375596055) (lf 1008892086491807772) (lf 7969930279830390702118) (lf 6375596055)) (node (lf 117111478853765) (lf 9371927879724791709760) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 1130500274633703462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473749) (lf 7969759128750899150860) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 85771235967004) (lf 7969930269934786052116) (lf 11074183301)) (node (lf 1417261) (lf 125352379449384) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 138001997611078) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 109960223342664) (lf 828753601236353050) (lf 5435957261)) (node (lf 106114751766673) (lf 9371981911925203976236) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 76974068596748) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204511772910) (lf 84668703784968) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 5972959241) (lf 8412535038512355262492) (lf 7305703376888051138596) (lf 5972959241)) (node (lf 140200551833775) (lf 14227783764) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001951) (lf 1130507970409906202) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 114355518177288) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 1008900880973791272) (lf 972870984309342250) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1008916274136924232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 134701315244070) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 7010438369321756573716) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926016521) (lf 9329115176) (lf 828752501456273430) (lf 40134926016521)) (node (lf 103915460059277) (lf 11543429164) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 123153356243040) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 693631310173929480) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 9329115222) (lf 792724797103849504) (lf 3422773267)) (node (lf 34638307680279) (lf 954863182332723254) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 675621316220600340) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 891802890870751240) (lf 3383707) (lf 3383707))) (node (node (lf 981871590655615114) (lf 8412580074508629049372) (lf 7969885242734605287460) (lf 981871590655615114)) (node (lf 106115557171377) (lf 125358956118106) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 138001460477984) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359031) (lf 7674512144379207122956) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 1144014369366392872) (lf 891817192172601406) (lf 1351717)) (node (lf 48933166964745) (lf 1144024264971468872) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 1130507971886301232) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506539) (lf 7969687075554907602964) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 828753600833699860) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1008916274136809512) (lf 7674728344649111994430) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1026937271326900308) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 134704134553680) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 12885426187) (lf 7453340372176197894166) (lf 774698310208405636)) (node (lf 7449468971) (lf 9371846803936382615596) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731908) (lf 137999715434504) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056315) (lf 882786895388639240) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 774704900767809564) (lf 909831583300042784) (lf 85771907383428)) (node (lf 135801968320663) (lf 1008906380142968886) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 137998642167828) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490073) (lf 909823886718533640) (lf 3490073) (lf 3490073))) (node (node (lf 990895282651873420) (lf 1035913683047989276) (lf 7453340380972290916390) (lf 990895282651873420)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 1103489671851704356) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424585) (lf 855760899175350284) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 9060401163) (lf 855765299369590804) (lf 1409359877)) (node (lf 1333091880732491784) (lf 8053768232) (lf 909835982688829510) (lf 1333091880732491784)) (node (lf 7315480645) (lf 123153356161110) (lf 7315480645) (lf 7315480645)) (node (lf 1007735) (lf 1103490773510832196) (lf 1007735) (lf 1007735))) (node (node (lf 1695883) (lf 983051) (lf 8781623039076013375510) (lf 1695883)) (node (lf 35737416622121) (lf 981879284820557868) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 138002265882632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 891795194289242120) (lf 1941725) (lf 1941725))) (node (node (lf 100065692762246) (lf 8043555121041219354652) (lf 1071975465952673824) (lf 100065692762246)) (node (lf 105565801250972) (lf 126456722931776) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101305051) (lf 1130514567211335702) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 936856480001851400) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 9371972895929856196636) (lf 7453277332776530870314) (lf 12819095703)) (node (lf 1026930679425286276) (lf 8486529200181396406336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 56631493189671) (lf 1103486373450989606) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 882806691430170636) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 94567328481320) (lf 6125012669280108625942) (lf 1105927)) (node (lf 24741897609229) (lf 1144040757645852712) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1026940568922259546) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 116557292945492) (lf 909828290133966874) (lf 3288604689)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130496974353940492) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 12348293128) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 109961632350236) (lf 855785095276511268) (lf 50029859676187)) (node (lf 1144019871287656606) (lf 126458065109076) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364451407) (lf 1130514567479771162) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 5534689831825006821388) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 94566053412904) (lf 909828291610361904) (lf 3422904355)) (node (lf 127007486189767) (lf 1144024264971305032) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 138001058709546) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 7674521155976508391444) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 1008900883591462956) (lf 7231871356900223533078) (lf 106507)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 1144039658134257764) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 765688905285599240) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 972868784883023904) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 954863183674900534) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 137998641659924) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 792724797103849480) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 900805693153017884) (lf 8781623046772594769956) (lf 18143888236565)) (node (lf 106115624272048) (lf 139652607492186) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709890961617) (lf 134703730999328) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 5682272791614206427148) (lf 3277119) (lf 3277119))) (node (node (lf 6778363941) (lf 704552) (lf 909834889216999492) (lf 6778363941)) (node (lf 48933703852041) (lf 1026937269984608340) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 1103492971191943216) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 792714901499150356) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 7453250299084138692628) (lf 1204359)) (node (lf 127005875298467) (lf 1144024264971190312) (lf 7674755366246876266558) (lf 127005875298467)) (node (lf 58829979607107) (lf 9371981933915436531796) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718415) (lf 16845832286) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 14630871130) (lf 7969876227838769135638) (lf 253969)) (node (lf 11879702699) (lf 954857687056285740) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 138000118136840) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089211) (lf 972858889278226440) (lf 2089211) (lf 2089211))) (node (node (lf 954848892909928580) (lf 954848888546983964) (lf 972885277557686304) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1026920778652483638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 1103472078725873686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 107764488110088) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 8265123215508996046876) (lf 7969876236634862157862) (lf 2214846491)) (node (lf 6778593349) (lf 954868681233039424) (lf 6778593349) (lf 6778593349)) (node (lf 13134568224772871192612) (lf 1103496268921569316) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260747) (lf 972854491231813644) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 774704906874748956) (lf 7453376399873705295892) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 119854821228584) (lf 8781623065464292442182) (lf 90068884478223274941366282)) (node (lf 7315529797) (lf 1144039658134208598) (lf 7315529797) (lf 7315529797)) (node (lf 1007715) (lf 1103500669115629636) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 105562176667712) (lf 101165404782618) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 1008900882584829996) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470535) (lf 138003205521416) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 82469680496648) (lf 2089087) (lf 2089087))) (node (node (lf 1543675913) (lf 774704904928591900) (lf 7969741127546529169444) (lf 1543675913)) (node (lf 11732696719620923834398) (lf 116561655005256) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101304989) (lf 137998776385558) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 936857579513495560) (lf 3260711) (lf 3260711))) (node (node (lf 6509830173) (lf 1144000075715772444) (lf 972878685991010346) (lf 6509830173)) (node (lf 1630279) (lf 1144019866924957760) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 1103490771497566246) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391835) (lf 972878683977744396) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 105562176487464) (lf 792716001010778134) (lf 581639)) (node (lf 59926672416781) (lf 100067101294636) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 9371981937213971415130) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 138002668699728) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 119852807929863) (lf 7674755346455666966554) (lf 14026940557)) (node (lf 12282388627) (lf 12214681654) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 1130511268005314572) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 111055640723464) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 936849888569327652) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 14630469718) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 134701180551200) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 954863182198259752) (lf 7969849220534656024624) (lf 12013838499)) (node (lf 1035941177416278150) (lf 9371927884122838220872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892553) (lf 1103492970789290026) (lf 1892553) (lf 1892553)) (node (lf 3539301) (lf 6125012668180596998164) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155211) (lf 12214951990) (lf 747680007824130070) (lf 1155211)) (node (lf 8707709976289488486564) (lf 864785692227010604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 137998104625160) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 891789696731021320) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 1144034161448697946) (lf 909820588183601184) (lf 14161207443)) (node (lf 101717107957927) (lf 1026920777310191670) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034163400) (lf 1130496974890811412) (lf 15034163400) (lf 15034163400)) (node (lf 3244301) (lf 909818389160312840) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 900805695434719260) (lf 828759099599880230) (lf 51129505521677)) (node (lf 5033730115) (lf 15033368672) (lf 5033730115) (lf 5033730115)) (node (lf 15101264080) (lf 138003205521440) (lf 15101264080) (lf 15101264080)) (node (lf 3440961) (lf 7969669056758351577100) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 15435874344) (lf 936857586492899398) (lf 94569074278532)) (node (lf 12101460473106039078920) (lf 1144030862041071700) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315693613) (lf 1130517867491098672) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 891794094777696276) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 6125057704176870785044) (lf 548869)) (node (lf 125355869642884) (lf 105558888153128) (lf 972888582535184458) (lf 125355869642884)) (node (lf 14027399367) (lf 9371927890719907987540) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 100064618528822) (lf 855785094336987158) (lf 3020136461)) (node (lf 1433647) (lf 864785694508711980) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 82471626653704) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 81366008102920) (lf 17114783927) (lf 17114783927))) (node (node (lf 172051) (lf 125353386246244) (lf 972874282441244704) (lf 172051)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1103489670777962516) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 882798990016725000) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186381) (lf 8412670146501176623132) (lf 882806693175001126) (lf 103914386186381)) (node (lf 14161584323) (lf 139653278580836) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1103475378200330276) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7231817308207136849932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3441023) (lf 882806691967041556) (lf 1597579)) (node (lf 26940786663461) (lf 1035944469373550632) (lf 7969885260326791331908) (lf 26940786663461)) (node (lf 119860392116362) (lf 1026940568519524438) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958065) (lf 1103492972131467326) (lf 1958065) (lf 1958065))) (node (node (lf 1187979) (lf 15301959780) (lf 891795195900248086) (lf 1187979)) (node (lf 12819226795) (lf 94565114232876) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 134702925594632) (lf 121510599237781) (lf 121510599237781)) (node (lf 208915397443676) (lf 738672804676943880) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3691241495) (lf 85769020833820) (lf 108857959956512) (lf 3691241495)) (node (lf 12886417590) (lf 1144014369366933558) (lf 12886417590) (lf 12886417590)) (node (lf 6241869853) (lf 134702523662358) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 12348801032) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 7674755353052736733222) (lf 4228112411)) (node (lf 117111478853827) (lf 105561170034752) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901)) (node (lf 3342673) (lf 7453232280287582666764) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 981870489734168604) (lf 7969903248337021779988) (lf 10000375941)) (node (lf 95669055742090) (lf 1144037459110920232) (lf 8781623070961850581072) (lf 95669055742090)) (node (lf 12249124504285802430476) (lf 139646433312854) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 679987) (lf 1130517868967493702) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 972862187813208090) (lf 1140957193)) (node (lf 106114751783085) (lf 9371972904725949218860) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1130484879725854732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 891797393312530440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214764553) (lf 7822239228152575868956) (lf 7969759141945038684196) (lf 2214764553)) (node (lf 140200686117047) (lf 13422641224) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 1130496975293464602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 972888576092618760) (lf 3457321) (lf 3457321))) (node (node (lf 6510092321) (lf 954857684640038952) (lf 7674755355251759988778) (lf 6510092321)) (node (lf 56630687883331) (lf 954873080219074632) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577847527) (lf 1130517866820010022) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 6051207677487115059220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751537157) (lf 126452897726504) (lf 936831191234117654) (lf 2751537157)) (node (lf 130304007577771) (lf 105564659515436) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 9371972933313251541088) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 138004682096734) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 126452897726550) (lf 792723697592205344) (lf 1812111379)) (node (lf 20669825044) (lf 900819986804178998) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865737) (lf 137998105296908) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 792723697592205320) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 139648446742556) (lf 7969849213937586257956) (lf 120407060603027)) (node (lf 106115691421881) (lf 983126) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 16443179040) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 7231790286609372577804) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 1035927976698888232) (lf 7969885249331675054128) (lf 12013887651)) (node (lf 40136939708425) (lf 1026930674257133640) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 1130534359763107882) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 7231817312605183361044) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 7674584206371291693076) (lf 548899)) (node (lf 56628003282983) (lf 105561169854504) (lf 118759604600920) (lf 56628003282983)) (node (lf 14564270277) (lf 1008922872817385556) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291535) (lf 138001998348358) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 100064618807350) (lf 972878684648833046) (lf 95118293049477)) (node (lf 7449485359) (lf 8265042159511796252716) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 16441933832) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 792714901499052040) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 1144040757645852683) (lf 111063023042592) (lf 5704491029)) (node (lf 105015642742935) (lf 8412724203990356328502) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 1130517865612050452) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 101166881308680) (lf 3277079) (lf 3277079))) (node (node (lf 846763051944411276) (lf 9371900838335818137628) (lf 972878685722574886) (lf 846763051944411276)) (node (lf 15235342531) (lf 17046683754) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 738667307118886924) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 9060024331) (lf 972878684514615316) (lf 7158066364012550996100)) (node (lf 1333091880732508196) (lf 123151745466408) (lf 972885277960503364) (lf 1333091880732508196)) (node (lf 7315529803) (lf 1144034160575987798) (lf 7315529803) (lf 7315529803)) (node (lf 15906513073) (lf 1130522266477199422) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695889) (lf 868363) (lf 909809594409762838) (lf 1695889)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 134703462531080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 101165136265224) (lf 2007277) (lf 2007277))) (node (node (lf 100615985488019) (lf 7379472334386467536924) (lf 111056983244832) (lf 100615985488019)) (node (lf 12953559213) (lf 119859653066816) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 1130511268676403222) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 972881979022753800) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 9371954881531346681884) (lf 972868785286086694) (lf 6375858207)) (node (lf 125908377182341) (lf 8486511185782886891584) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 134702523793446) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7305703363693911605260) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 85770967646236) (lf 972858889681436692) (lf 13221666949)) (node (lf 26941055131685) (lf 1144039658134208552) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1008926170412744794) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130534361642156102) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 109960223457352) (lf 7453232287984164061210) (lf 2214731785)) (node (lf 12953460909) (lf 94566053920812) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 137998104789004) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443678910) (lf 90162369658888) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1261056276323024904) (lf 8486322014807327686684) (lf 7453277329477995986980) (lf 1261056276323024904)) (node (lf 140200551833759) (lf 119860995244116) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701903) (lf 1130511268944838682) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 118753564753928) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 1026915279751708712) (lf 855785096081817648) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1026930672914841672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 137999850127398) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 7231799298206673846292) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899282953) (lf 11543863340) (lf 7453223278585886048278) (lf 4899282953)) (node (lf 103915728511141) (lf 119858310889516) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223433) (lf 1144037459111002208) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 76967961526280) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 139647037456470) (lf 101166210138144) (lf 5570256915)) (node (lf 34638307581975) (lf 8265096208204882935862) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 1130485979774369812) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 909817289648668680) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 864776897476165660) (lf 891802892481642532) (lf 981870491076804746)) (node (lf 869299194305118384) (lf 126458467762266) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600452128) (lf 138001863180320) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 7969660049559096819724) (lf 3522871) (lf 3522871))) (node (node (lf 3020234789) (lf 12885426216) (lf 909831590682116158) (lf 3020234789)) (node (lf 48933703852101) (lf 1144024264971583560) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 1103489672657010736) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 693635712783958036) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 7453232284685629177876) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1026930672914726952) (lf 7453376422963449479230) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 9371972926716181774420) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 138002669437008) (lf 17114718439) (lf 17114718439))) (node (node (lf 774704907479523466) (lf 13422878792) (lf 7305793441184017317910) (lf 774704907479523466)) (node (lf 4228243495) (lf 954857684774584364) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731860) (lf 134701314785288) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1040507) (lf 891794094777597960) (lf 1040507) (lf 1040507))) (node (node (lf 954848892909928580) (lf 819740897712603164) (lf 972881979022753824) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 9371954895824997842998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241050) (lf 1130534358286712852) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162395) (lf 936845484885409800) (lf 3162395) (lf 3162395))) (node (node (lf 8117414155484147122316) (lf 85769021210652) (lf 7969849215037097885734) (lf 8117414155484147122316)) (node (lf 46734143692867) (lf 900825485704495168) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162274341) (lf 1103490771363348516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457353) (lf 882782497342226444) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 9060679691) (lf 7305793440084505690132) (lf 2483101701)) (node (lf 1400875) (lf 139646433148968) (lf 7969930297422576746566) (lf 1400875)) (node (lf 5033730061) (lf 1144037459110920278) (lf 5033730061) (lf 5033730061)) (node (lf 974947) (lf 1130512371275055172) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 1138808) (lf 1071939182069006358) (lf 1302663)) (node (lf 35737416605737) (lf 9371927868729675431980) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 134704133701640) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 909809593067159560) (lf 1941693) (lf 1941693))) (node (node (lf 100066162565254) (lf 8264916049926136627228) (lf 828753601907441700) (lf 100066162565254)) (node (lf 1564735) (lf 12885770304) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1130517865746268182) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 972885277557686280) (lf 3162407) (lf 3162407))) (node (node (lf 104464276209814) (lf 9371981903129110954012) (lf 7969786166841337839658) (lf 104464276209814)) (node (lf 8412670170696942895236) (lf 1026926275271098432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391780391) (lf 1130507971215212582) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424599) (lf 891813890684928012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 100064618266664) (lf 7453178242589612261398) (lf 73735)) (node (lf 59926403964941) (lf 8053932072) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 9371972930014716657754) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1103500669920936016) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 981901276328181844) (lf 972878684917268506) (lf 5436088337)) (node (lf 450611) (lf 109963377180726) (lf 450611) (lf 450611)) (node (lf 66526963769431) (lf 1130500272888872972) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 104457765650440) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 116558702215196) (lf 882806693040783396) (lf 50029725442067)) (node (lf 1144019871287591070) (lf 14227947604) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364418639) (lf 1130517866014703642) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801))) (node (node (lf 6644129827) (lf 1144008871808172072) (lf 972878686393663536) (lf 6644129827)) (node (lf 927851487757353094) (lf 8265123239698251857992) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 7969669061156398088212) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 1026915282100977708) (lf 7305658333195195957270) (lf 221195)) (node (lf 103915460010125) (lf 11543593004) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 1144040757645885542) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 792710503452475400) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 119855827992666) (lf 91265773649952) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 954863184614424630) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159866671304) (lf 1103472078591655956) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326217) (lf 101166210138120) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 8265042150715703230492) (lf 828755801064947750) (lf 18143888236557)) (node (lf 106115490054320) (lf 125359358771296) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709823844560) (lf 138002265882656) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309887) (lf 675616912067182604) (lf 3309887) (lf 3309887))) (node (node (lf 88255274378863047984037892) (lf 14630469672) (lf 936856486981271620) (lf 88255274378863047984037892)) (node (lf 12101460473106039095364) (lf 1035944469373567060) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 893035) (lf 909823890007081008) (lf 893035) (lf 893035)) (node (lf 3359091) (lf 101165002129428) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 7969759133148945661972) (lf 1335431)) (node (lf 819750800901554310) (lf 116554004594728) (lf 7969903271426765963326) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 116556286476372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718383) (lf 134706147819630) (lf 17114718383) (lf 17114718383))) (node (node (lf 647185) (lf 15033171975) (lf 882787996645490710) (lf 647185)) (node (lf 11879702695) (lf 9371900847131911159852) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 134701985955848) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 81370168852488) (lf 2056411) (lf 2056411))) (node (node (lf 116558702747780) (lf 85767678656540) (lf 107758448312352) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 9371972910223507357750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1130493676490096662) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 108863999754248) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 8412697168098940895260) (lf 7453376409769309945894) (lf 2214846487)) (node (lf 55531042054213) (lf 1008911876090413120) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603340847750348836) (lf 1130517866685792292) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457357) (lf 828752500785184780) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 819740903148535836) (lf 7674737328758622568468) (lf 4630618117)) (node (lf 10994736874783114616842) (lf 1144034160575987752) (lf 1071965570348073030) (lf 10994736874783114616842)) (node (lf 5436383245) (lf 126450951569494) (lf 5436383245) (lf 5436383245)) (node (lf 1007699) (lf 138001863393348) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 105562445267008) (lf 855768595756744730) (lf 1695903)) (node (lf 11215841098488869093392) (lf 9371954890327439704108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 16442441736) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975227967) (lf 1071939182068416520) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5972877333) (lf 774704905868115996) (lf 747687704405524516) (lf 5972877333)) (node (lf 96114251527134608588390430) (lf 13422477384) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 1130534358420930582) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 972886377069330440) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777233) (lf 819749693805658152) (lf 7453340383171314171946) (lf 53328528777233)) (node (lf 47833655337027) (lf 1144019866925072448) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400238163494748198) (lf 1130512369261789222) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440987) (lf 7969885229540465754124) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 116557292929064) (lf 101165136347158) (lf 1237127)) (node (lf 59926403915789) (lf 7379517379178834346028) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 119854821359706) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1103512764549021776) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 119855827861590) (lf 7969903251635556663322) (lf 14027202705)) (node (lf 100067571941522) (lf 12214796342) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901719) (lf 1130512367516958732) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 114354578259976) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033204142090) (lf 125354795368476) (lf 972878685588357156) (lf 10404368998033204142090)) (node (lf 35738356162593) (lf 15033172054) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658223678075989245982) (lf 137999715434528) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 100061329932328) (lf 7305793455477668479024) (lf 15235063971)) (node (lf 1035941177349128326) (lf 8412724213885960978504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876169) (lf 1130514568553513002) (lf 1876169) (lf 1876169)) (node (lf 3408231) (lf 6272586620770541846548) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1269899) (lf 864791193073483830) (lf 7453250300183650320406) (lf 1269899)) (node (lf 8707655931444491223180) (lf 8043645201829859950636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 134700106678280) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 909804095508938760) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 1026943869403299936) (lf 972870983906312224) (lf 12013756563)) (node (lf 101717107957911) (lf 1035927976699150390) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866671304) (lf 1130500273425743892) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293453) (lf 936839987327189000) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 9371846795140289593372) (lf 7305703377987562766374) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 139653010145376) (lf 5033746499) (lf 5033746499)) (node (lf 123709823844560) (lf 16845094944) (lf 123709823844560) (lf 123709823844560)) (node (lf 3506497) (lf 6051225687487578062860) (lf 3506497) (lf 3506497))) (node (node (lf 125355869642914) (lf 868392) (lf 972886383511928902) (lf 125355869642914)) (node (lf 114912455614661) (lf 8265123246295321624660) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 1103500667773452336) (lf 892973) (lf 892973)) (node (lf 3252619) (lf 909808493555613716) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286731) (lf 3473785) (lf 6493992585651732906004) (lf 286731)) (node (lf 1368103) (lf 981890277923356712) (lf 1071967774337515594) (lf 1368103)) (node (lf 14564270279) (lf 8412724220483030745172) (lf 14564270279) (lf 14564270279)) (node (lf 69826438324327) (lf 138001461477438) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 981884783385329718) (lf 882806692101259286) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9371810775139363586092) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 137998775795720) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 738671705165299720) (lf 16577781943) (lf 16577781943))) (node (node (lf 237589) (lf 126452897874022) (lf 104465953177632) (lf 237589)) (node (lf 135802102669479) (lf 981884781439172662) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 1130511268542185492) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 891806189405683720) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 8486457122796149047324) (lf 891813892429758502) (lf 121506572230797)) (node (lf 15235326147) (lf 15436021862) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1130496975964553252) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 7305604284502109274124) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3473791) (lf 891813891221798932) (lf 1335443)) (node (lf 22542605918217) (lf 116555346772008) (lf 891820484667686980) (lf 22542605918217)) (node (lf 981897982089117834) (lf 1035947767908483158) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040730801) (lf 1130514569895690302) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187975) (lf 15436144742) (lf 8781541974282720559126) (lf 1187975)) (node (lf 16040452267) (lf 94566053756972) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 138001460477960) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 747680004065902600) (lf 2056429) (lf 2056429))) (node (node (lf 5838725143) (lf 85769960357916) (lf 1071965570347876384) (lf 5838725143)) (node (lf 1515702) (lf 109964048269376) (lf 1515702) (lf 1515702)) (node (lf 6510321749) (lf 138001058545686) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 130854232637448) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 8486511165991677591580) (lf 7969903258232626429990) (lf 6375596059)) (node (lf 125908377182403) (lf 1144019866924793920) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369543845) (lf 1130496976098770982) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 7674593209172499939340) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 981870490002604060) (lf 909808494898135060) (lf 11074117765)) (node (lf 94569476931722) (lf 1035953265466703912) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 139646433427542) (lf 1695823) (lf 1695823)) (node (lf 13651140118577370775602) (lf 1103500669249847366) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 2214731789) (lf 109960223178824) (lf 828752501724708890) (lf 2214731789)) (node (lf 11879702701) (lf 1035922479409578028) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 1130485979237498892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902398014) (lf 909811792090447880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959253) (lf 819740899860201500) (lf 828759099465662500) (lf 5972959253)) (node (lf 140200686117039) (lf 13422755912) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001999) (lf 1130500273828397082) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 111056983244808) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293649) (lf 94563771711528) (lf 7969903260431649685546) (lf 53330676293649)) (node (lf 56630687948871) (lf 9371900862525073948744) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1103500667102363686) (lf 16040911047) (lf 16040911047)) (node (lf 3342687) (lf 6493929535256949604372) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2751602697) (lf 126450682626059) (lf 972859988789952534) (lf 2751602697)) (node (lf 103915460059301) (lf 109962706092076) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 1035951066711900256) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 666609712007053320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 126450683002891) (lf 891802890870751264) (lf 5570207763)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1130534357749841932) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 101166075904008) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 7822284264148849655836) (lf 7969876235535350530084) (lf 711654513434574986)) (node (lf 106115691421873) (lf 17046683734) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332287299617) (lf 12349038624) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 7305577262904345001996) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 100062672109608) (lf 7969903263730184568880) (lf 15235113123)) (node (lf 48933703852103) (lf 9371981927318366765128) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 138001058758704) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 7305604288900155785236) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7969732111551181389844) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 954873077803057192) (lf 1071975470918910040) (lf 56628540153895)) (node (lf 14564335817) (lf 9371954912317672259668) (lf 14564335817) (lf 14564335817)) (node (lf 13503516619794991923246) (lf 134703731900490) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 100064887242806) (lf 101165136855062) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 900814490588217388) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 16844587016) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 101165002031112) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670547) (lf 139646433312779) (lf 118759604551712) (lf 117108525670547)) (node (lf 135802505322663) (lf 8486511180285328752694) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 1103500665894404116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 882802288551657480) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 981870486714236956) (lf 101166210596902) (lf 990878240020267148)) (node (lf 15235375299) (lf 17046683768) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1103486373316771876) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 747674506507845644) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1138695) (lf 7453340371076686266388) (lf 1089541)) (node (lf 1333088032240467976) (lf 125351037157416) (lf 8781623064364780814404) (lf 1333088032240467976)) (node (lf 5436432397) (lf 1026943867054456918) (lf 5436432397) (lf 5436432397)) (node (lf 1712305) (lf 138001460740158) (lf 1712305) (lf 1712305))) (node (node (lf 1302667) (lf 1138794) (lf 7969930271034297679894) (lf 1302667)) (node (lf 1450033) (lf 8486484153190006341676) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 138001997414408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 855766396733407240) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 7822194192156302082076) (lf 972891874627551264) (lf 819742003734659206)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 891820483057057800) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 1026906484061798428) (lf 828759099868315690) (lf 10671579287)) (node (lf 1026937276696404162) (lf 1008911876761583680) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808365639) (lf 101166210834470) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 7453277316283856453644) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 94567060045864) (lf 8781623037976501747732) (lf 13221798021)) (node (lf 26941055131661) (lf 126450951569448) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1008926171352268890) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130517869235929162) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 109960491892808) (lf 7453250302382673575962) (lf 3288473609)) (node (lf 11879686289) (lf 1144008871808679980) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204511772862) (lf 91262015504392) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1261056276323008520) (lf 819740901202378780) (lf 7674638258362913259556) (lf 1261056276323008520)) (node (lf 864796144030826654) (lf 123159530176596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909938767) (lf 1130512368456482842) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326251) (lf 1071975465952673800) (lf 3326251) (lf 3326251))) (node (node (lf 2885984291) (lf 1035922479140667432) (lf 882806693846089776) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 109958277021768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1130534359494672422) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 7305586274501646270484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 954857688062918700) (lf 7969732112650693017622) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 1144037459111116896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 738667307118723080) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 891803990382395424) (lf 10134659219)) (node (lf 65425170161703) (lf 8412670160794827784246) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967257) (lf 693635714730115092) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 972867685371379720) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 864776898415689756) (lf 7969903257133114802212) (lf 981871590588432522)) (node (lf 106115624304824) (lf 14630600794) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738332016672) (lf 134703462531104) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211583) (lf 666609716973174796) (lf 3211583) (lf 3211583))) (node (node (lf 55528357437477) (lf 13422362664) (lf 972881985465417790) (lf 55528357437477)) (node (lf 44535120437257) (lf 981901273039814740) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 1103490772168654896) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 738671705165398036) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 8781397857995132813332) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 109958276907048) (lf 7674737351848366751806) (lf 88859811120685952419553286)) (node (lf 7181393995) (lf 1035944469642133588) (lf 7181393995) (lf 7181393995)) (node (lf 16040911055) (lf 134704671424600) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 1106006) (lf 7453367393773962166294) (lf 774704907278172292)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 137999849668616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 909808493555515400) (lf 1007723) (lf 1007723))) (node (node (lf 116558702747794) (lf 10469310492) (lf 891820483057057824) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 8486529194683838267446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820175514) (lf 1130488178931875862) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195163) (lf 972874282441244680) (lf 3195163) (lf 3195163))) (node (node (lf 990895282651824268) (lf 85769960734748) (lf 7305793449980110340134) (lf 990895282651824268)) (node (lf 6778560579) (lf 900825486644019264) (lf 6778560579) (lf 6778560579)) (node (lf 1603340847750594628) (lf 1130512369127571492) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490121) (lf 891789696731185164) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 139647037456395) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 25841543503907) (lf 1008926169741606952) (lf 936857580453101638) (lf 25841543503907)) (node (lf 6241738765) (lf 1035953265466703958) (lf 6241738765) (lf 6241738765)) (node (lf 974931) (lf 1103496271069052996) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 17046757502) (lf 738675003700281370) (lf 1433735)) (node (lf 26941055115281) (lf 8412724198492798189612) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 138002668584968) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 936831191234035720) (lf 1810621) (lf 1810621))) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 7305658340891777351716) (lf 819742003734659206)) (node (lf 69823350956087) (lf 12885884992) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 1103500666028621846) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 107758448312328) (lf 3211559) (lf 3211559))) (node (node (lf 6509830175) (lf 85769960898588) (lf 855785095679164458) (lf 6509830175)) (node (lf 1026937276495052932) (lf 1035933475465379904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 909828289194442764) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 1105960) (lf 738672804677025814) (lf 188423)) (node (lf 26941055082509) (lf 139646433312808) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1035947768177016922) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130522267685158992) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1035944471588290644) (lf 7453340374375221149722) (lf 5436219409)) (node (lf 417811) (lf 119858981978166) (lf 417811) (lf 417811)) (node (lf 6510288983) (lf 134702523580428) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 107756703186952) (lf 3195139) (lf 3195139))) (node (node (lf 50029859659795) (lf 10469687324) (lf 891813892295540772) (lf 50029859659795)) (node (lf 9371810785588483047582) (lf 14228062292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105784551419033653416149022) (lf 137999044821018) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211569) (lf 666609712812425228) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 12214255656) (lf 1071957878195994672) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 981894677043822664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 1130511270018580522) (lf 1892581) (lf 1892581)) (node (lf 3457381) (lf 675621314274443284) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 94567328989228) (lf 7453232285785140805654) (lf 352267)) (node (lf 130303739076749) (lf 11543707692) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 1144040757646000230) (lf 14027399313) (lf 14027399313)) (node (lf 8523800679) (lf 101164465094664) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 119856096428122) (lf 101166478606368) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 981884780365398070) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034163412) (lf 1130493676355878932) (lf 15034163412) (lf 15034163412)) (node (lf 3178765) (lf 882796790993436680) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 8486403079600620503068) (lf 7453250308979743342630) (lf 15944730714125)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 15101296856) (lf 138002668584992) (lf 15101296856) (lf 15101296856)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 15033172008) (lf 972885284000301124) (lf 125905692565667)) (node (lf 12101460469257547055112) (lf 116555346788436) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742765) (lf 1130514568956166192) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 855765297221861396) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 828759098391920660) (lf 1597575)) (node (lf 1035923583015338118) (lf 981901273039798312) (lf 909831584642318398) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 1144030862041235540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144045712428351662) (lf 138004682702958) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 253959) (lf 15033491552) (lf 8781532967083465801750) (lf 253959)) (node (lf 12819243183) (lf 981879282807259180) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 138000520839176) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007725) (lf 1071938082556772360) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 981870486713860124) (lf 909835981346619424) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1130494776001740822) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 111063023042568) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 981870487788011548) (lf 7674737338654227218470) (lf 4228128799)) (node (lf 46734143692805) (lf 1026926274868330560) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369789637) (lf 1103500666968145956) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 7453223273088327909388) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 954848891969896476) (lf 7969885233938512265236) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 1026943867054456872) (lf 8781623067663315697738) (lf 10994736874783047434250)) (node (lf 6241787917) (lf 126451891093590) (lf 6241787917) (lf 6241787917)) (node (lf 1007667) (lf 1130534361507938372) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 105562176946240) (lf 882790193923620890) (lf 1695919)) (node (lf 11215908654132681342992) (lf 8486529189186280128556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907527) (lf 16845094920) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975096895) (lf 84664543035400) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214780937) (lf 9371720694350722990108) (lf 6494019616045590200356) (lf 2214780937)) (node (lf 11732696719070564040734) (lf 119860189937736) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1008927827197329564) (lf 137999044313114) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326247) (lf 108857959956488) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 11543085096) (lf 7969849217236121141290) (lf 53330676293661)) (node (lf 56629748359235) (lf 954873077937373256) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911075) (lf 1103492970520854566) (lf 16040911075) (lf 16040911075)) (node (lf 3473755) (lf 8781623033578455236620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 9060401192) (lf 882787994900365334) (lf 1368199)) (node (lf 11068532859376786243596) (lf 7822239236948668891180) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 1144034160576118874) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371))) (node (node (lf 114361021636748) (lf 123154362794070) (lf 909811793433018394) (lf 114361021636748)) (node (lf 20669939748) (lf 139650191573046) (lf 20669939748) (lf 20669939748)) (node (lf 53332287332425) (lf 1130514566540247052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 118753161641992) (lf 3293443) (lf 3293443))) (node (node (lf 10404368998033136959498) (lf 126454307012636) (lf 101166076379172) (lf 10404368998033136959498)) (node (lf 175926223028272) (lf 15301640278) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 137999849668640) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 6493920523659648335884) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 981884780365135912) (lf 7674728336952530599984) (lf 11476983971)) (node (lf 1646665) (lf 1008916275747618888) (lf 1646665) (lf 1646665)) (node (lf 15436906696) (lf 1130517867088445482) (lf 15436906696) (lf 15436906696)) (node (lf 3424615) (lf 6493947549655459119124) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1400971) (lf 864791188308672523) (lf 7453277321781414592534) (lf 1400971)) (node (lf 8707709976289488486540) (lf 8412580083304722071596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 81372115009544) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 972854491231649800) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 101166881308704) (lf 14161240211)) (node (lf 105015777091751) (lf 100062672371766) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 972868784883023880) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875768844) (lf 954848888681562140) (lf 7453277330577507614758) (lf 10478164982626875768844)) (node (lf 6644359235) (lf 126459138850916) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 138004682096672) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 6125012663782550487052) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 983080) (lf 108863999950918) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 8412697198885266473044) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941733) (lf 134701986332720) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 936830091722489876) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p37113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350c6a985b72506353a933c6470d4a499c3fa536b808e023a9b4c73726cf203c3a35347a68e1ce29b2cdc119664d54067927ea6c71bfc40686f6a6a70124049533988ba4d4a3c6c45508b2390239ac78f0dc7028c37187088dc31cd439e86d50dc21bb43c69338a6c31b749afc70301454d7605186ff0e061b5436e86ed0f124ce699c806ea6b71ff43c4535980b2016c6de5357839609229aac1d104294d4e03d93518d3a108a9a7c6ab0d36197c329831b06ea0d429a6c05904264b8c0e58dd1054a09229a5c69d08aa11649a2cdf7250637c29a1c5e706fa142c20e52e180fa4b829a0d2831c95333e07080e925ea351204cd2f30132333c9a153319a9e4a0c6a9532ba682113c65b5329888e4cfa993c08705761be498ec80f0ead333e98392e50552017c35586a90d3a1a6c17f835106b208741ad80af017a06640d8802b0396075c0c98427264e333c6b18d4719aa362c6e88e011bee05d428582531265333e02b8d87263a4ca4126824f199d4c7602b8d9926564c726c3c6ab0d52064c34e8cd31b0e35146b08ddd1bc6095c0ba850b12654c9e0d980af25ca4c9c69040998552017c04c81d726624d0e9a181b326894d2638593478ffa1c0a9a2cd27194604fc6b4534385521aac34d92c8a6830a34991933f81461c1c15f875d8dc21d7299ed33b1aae06ac68b533b8346069c69d5339800a0f2a99ac5e71a654cbe03a80771a894c8e06b80cf196d379e0eb804703f5026615486ab0d3602641aa835905fe0dd204cd3230552017c0d9932f0132087417f8de6a65f34746ae813f192502660d980991ac6348c09f8c9e81334bcc154807b26364c8c99781cf036206cc0cc80bd0d561a9c13d805f049a4cc499a807b0d3a02640699329084635d299bc4c102554cd61498077266a1d5436a86ff1a4e386c02b845b01454cd614982bca6670aa402f933185fe0872997c2a900be087417f8dd2a65b1fb438c532b845609346599329852601dc34e84550bce2ac411d87470db21c0405180d31a7e142c6be4de79bce08ac6515327804e4bd4015869d017a06cc2138d231a3a345c6998d3b049a179c2858ab0a6471aac35382a900f64c6c13d9322a64b1aac34d80a925914c8e00b807b0d4e4c8631880db01254c7e34d8a010c0e27ea4e7c69b13a2275430389cea63b0a4c03b8df71b3235d4728824d01a6116c96f531b83be092298cc69b06d20bfc1a8531785ce0d6c9865315a4fa0aea989c28900b21a6c05192df0e060d6c36e83510e720b9c109531186b60b9c1a8530f80f60242986c2bb24fa084a985c80d0e694c264078716a60f1aac353930584fe0a0c03f82a526014c0e141930183b2092297fc80d0f094bf638b92fb901e1c02979d2f31c3d4bde34e816b80fa05aa96dd2db02ea01ec67352f3a5e602dc97b52f981520b42979d2f325ef35fc66092f903664bda97cc69b06b20c0497bc13f1a794bd60d892c0a5e702ec9798d7f1982051409f8d151a7a03bc09752f3860234f46bf813f19814bc63f6873aa5cb01fc97252ef8dc21cf2975c50b25d54bb641187e5902a1f92975c4231ca54ba6180812ea5cf1cf405186e10e0d4b8634e92e0a5cb0a9412241fd83fa005c102409f8142027c971c1d104254b8607b816ea5bf0aec96ec0a30eaa203437f52db82e205cc0ba8d1519ce4b66022808ea5af1a7422b845325ab39349418e52938f27544e48551138d4b4e34d92d1815202ac1ac52cf83ae0872966c4a702314b2e02f82a903ae087a964c37506a91b1633786c524b3496434552c780c20e041ec52c580324b0e01581fa8dd7207c375881190221a92960c69d24b701f40b743538cde496a1a8c35301760d4295fc69b055a187c05e83548edb185436646e98dd21db20f1c1e103c6199a95ec49525771eb434786e78dce202294ec52925394ae629581bb0ad54ade338868aa56b19bc94f52b385c24ac64008761902a1d82957c8010d1d1b9637288030d154ab640186e50ef60d7a955c67d0786130a954c46b0c614a9e0ed802ca54b07141b0476b90421daa951c5690f4e20543e452a1837e0d8294fc6950d8d4a762368568a537134c1e1923aa53304a417a47f98ff2191a3d4c8050f511c4e3738712a52f0f0c0368f1c8f7320843dc47b190421ec23b1c8050ec54a5634084d7252704a42625291865e1ae2120c2a504814a3e1518242a51b1a2c2b4928b900620143e55289899a11fc2495287802a00a41d8426783b2099c120528581e6044a941c08108c60e2421352818226009c100527f857a49f639a880d0ea949ee34d9279865a1ae22e5c06107a917062e085cb0ccd49de05980b9005949d62ce81dd8d4a1f54402881683b7076c0ee8666a4e7018423183d48adb15142b647c1901a1f02938c69b171949be40687a0a4db32cc2858cbe883f02041c1841e87fb117c03083fd07020f5a20fc45d083d49ae352835f102620543bc526986621ae2933c821102149961538244a4c71a342cc926190021f4e40a87d2a4bf1a943a987f31031497633786950baa181492dc68d0d8a49663ff92579042207a92ac67309ba1a3a929c0ff02d149462758690a49f19d4347524d890e1224016524b8c720b7a5cec51f0d321504241850e9727134c236924697232e4426a84d917252e465c884eb173949265d28bb109a62e5a923c3c307e9) (ReplayFast.packedGroup 6 0x35f436093f38c4a35fa9f8d26d0d5606c41b8813f271634ec36086251a794fbe53e9270a7db1fb43a54a7da58203c49368a7d19da4fae0a28d18a7d349c493692d90cbe194c34d832b06320c6c0d882a906a94f9e2eb8200a7cb044c0c9807b01b24f429f1c06108be0e041ea53e18e9a4f7e3e286fca7bb10141ed536b80f60364137936a8ef7200c3bd46e38dc61e929edc2ff06e14f660ef82a304914f5e40093b6a7ab041c0858988a7a734ec3608d3ca7a309bc04953cf853a08729e6c68d27971a94400881510251d163f98744a793065c0b653c78fda1c129e2d3c51a32052c64353c5828605046474d399a7235ec09f8cbaa77f01749dcc0ef02654b6696c92719aae1a745b793b924e14b669df926d0d3a2dbc93892d916c54f0e24084e90a424af2373c6e70f594f06945856aa77f2b6c0948b62a77b1aac1b853bb8d360da41a853b98aa22d8a9dbc66f0d194ed62e682228f7720543dd4803900a200a9c8c70701454e2e6a5926d1a514e1e9368d488f4f20543d3538382720b829b2c4271c4d4d3e1248dd4a6574cac938533786d23522995c33715b54ca6971833705811b1e33c85490d8d4b8671384551c614ad603e92b4a59306c41ac52b5848e091401380bb258149b60d792e0950f01f434e80f1030205b253ec13f027633ca40fc821103e4ad2159c2b3137d271e6a285e71aa50ace15782b30132027c6d8822919450ae69368c8a85670acc34d82ad013e1aac15792c885670ab404f92e5055e1aac34e869b017a06640d881b30c3e4cbc1ba934f0ba60d441738a7d1c1a386c4e3845705660ae46938d49098203a49a44a7d8d3a1a6c5438a7d14f6154470d4cf1850e0a246d34ccf80ae378c6ec8ccf03564cda04fc2af013e4e34156927f19e20bfc9c34cf1813e0abc9c689bf19e20ab493f933d25ca4cbc34e869b06a20d641ad80bd0c3e172468f8da72722373402b8287267e115c2299382a5b3154469d527f8d3606cc180835899e30abc9c682ad0d3606c497a8359004e005417f8c9703f608ac6c149cf81e24bd2428c0a9015e4b620b0c16110a233140b98cc890a305e40ba8cf082c333cc69f81771999027e04f89cf25ca4dec0b0801525ea4cbc974927f10a208a49ce8c8f190e012c102c139190105860b0820525d301740d992e8840b4b940b092f5265e273c156937b013e0a2402c927f10a24e74102832b06b6175c98ac69b26274ca430f527f9936361e9c58d6090a30ab414480590d36074498984470c3e16b493f935482c3273c156937b013e0a24103805925ca1a7434d8027004200a442880a9017a187c21385ad02c206c4047932f03f64e746c3869d1392274496e841926c9058601080290d3a02f421380270512081c02c8161265e07ec9ce89c913a24b7420c931490a300a40108027139e0ab49bd809f0512081c02c92e50d3a1a6c1aa835b03f64e744e489d110a24b7c22384190c3e109c2d69315a6ca377204fc9cf055a0a24972869b0332026c995835906aa0b9c180835b267a4b04013801503f64e7498a809ea75f109c990c45d0c61273e53a86d903324bcc144820700b24b9434e865b0ca64cac2f389cf267a4b04013801503f64e7499049cfa5e64b9436c932b0bce066497089cf034e4eae0cd8d7c939f081c34e865b0ca6322c6a98229250617544e7532b833235840cd819d1a8a4b846905321939e16b42ea928326c91b6615786d8a6230164382873b0146183410c4a4f81464bec3a346dd8d4e4aa236cca4f25e64e349cd93ab0db2115422c93928db34bcc9c6939b149e4eac0698059051a4ebc64d807701461b5438087030db21b743a3873926224cac1278c7b00f64c82995c05925e60a3403b80a30e061b7439c87010db21d1c0e8869b0476179c9c985b704320b9c99f835b06a14c869ce86a7008e4c82988c1d100ee0164146869b04964c1c11d85e719664e4c99c85b726564c4410c53af80fe0a94122824904964c1c134802703964e7497a931300ea322a9d5c0d304524eac03f82a50492009c01592f5275e4eb403a813f1a2d4ebe34e844708aa116c2138e50a7574ebc9d5844708aa4dfc9d9c13f1a654ec634e8ddd250637629d7c07727154eae11480d30daa4e2e09f8d208dab016414680a30e061b7439c86ff0daa1d549c54a4fa71a4bcc04c869d0cb6194c9bd8c8f04524eac6ba92830baa35c42db931f149d4eae02c828d00f2115405186ff0e061b5436e87550e724eac6b093ad80fe0a9412282490496072c98953ab80b20a349c5c69b27164b8a9d4c1d10b6e08629d3c0a3274b4d1c97153a38ffa1ce29d0cd2119f604ec64d539f819e032463d539d844a08a4649539b83664e661809394a72f1ff4378539580ba04d29c9c69d19664a0c657538da5e6026434d938d00ba06cc1808359016202fc1528da7025e4b846a18d5f0d561aa434e802901de109c67c81911b8205cc2f3899f0a1637329c8c0cf192d4e3e2f38dc0a71b02649c3cd1f270e357a9c5c2e706a24e261ad82c0a70f04fc64b53858d3a115422c93839b824a0c6de534980ae028c9a4812aa647033c0649323267231ea9c0c0bd06b14dfe34e937d8102108a9bdc0d3019e323a9bcc2df26ef4ac4346537580f6024a9b9c747263a0af29b8cdc10b6e390237cc80f0df14b7696e82bca6df0b9c971536d8d3a)) (q (ReplayFast.packedGroup 6 0x392c732943b8ba6187aa1cc5e71ca150de09f8d5ea86b114c22d845725ae187c2e984231c8150ce14c8de4a863179c3138d7ea85f0d74160542d827e35d2967c0bb016a4b3aa0fc3e5079550562d6821ea7eb15942375357a4da21fc68f93fb1a4205442a180bd015e1a744ef8d3d0bce108c69949df817a02ec34d88938b92187a43fc1b124da066405e80bb00aa197c329869b040e0c7c44989df1a3234a469d80cd052a504443f941501461c0c3fe873926ae089c68e93eb1a42074410c85ad0c3e34f43608adea6af02ec05792e304264d5c690487fa4da06c44ef8d29052a346406688930cbe194c103831f00aa1aac1b88d2304520d7443f941e93bf277c9fa940f819a4dec6b153f593be4fd4114813f1ac54fd6449926d033202f40578055281e0a549e2813f19e635f45438ccd00e650ac9fa873ca85702ec05792e3042650869ab8d6093bf277c58ac13f1af927ae22d92d693bf2c54a07889324da06c432f8653040e0c7c34d89df027e50844f55347a68e085aa10c89324da06c432f8653040e0c7c35486c10aa215146bf86270af22be24efcb15112649b40d8865f0ca6081c18f869d13bd2c560a885430362089ca108b15027e4fca56bc69d15ad2c56113940d02a2150c05e889324da06c432f8653040e0c7c58a81d100ee02bc34e85e72856108c728542b852a224c0cc80550d3a116c05187030ffa1ce410c85b7027e50a66ba92831ae12c56354869b284650a4354869b1b4618943178da5162a3672a14d3eb1bc618943178de51bbe2c562bc86c10aca2c52a13c705284b1fb43b954239ac24fac6ae540d819a03443178d769127503444954219b224fac6ea80bd015e1a743128e310bce505e2118e26912706c493680550d56346469480cd052a505c1b8940904520d74449941fa4da34640d88d2906ba34eca088199283b028ca0dc6ff101a1d541605417a4da34eca0881b11a520a5468c80cd02a2150c0cc80bd017602bc02a869d282a028c37f880d0dee505c6638031278a33b4078816d02e2021c1258423256a34cc690842f0bce34d43138d3ca8330d6c12582d0a82f49b468c8a87028a33b2a0ac07700e63484a09d3d1198d504634e845308ae34cc9418d2ea81b06c4176940ca81f06c4a06c13f1ad550266f582ed1a454f9634d829f2591027e04f8cf799ee35a297dc00f01464bec36b531b8f8a1d3267bc65f0ca6051409f8d011a4e03bc02e8131026606cc18b409f813e089c1148cf7050a0a541478d8b263635ec6c8531ba7d635ec6ea4d8b9b163744980c07f260133de04f82290d5633dc6b18145027e33f469182b1263533de04f822719ee4f946c88d5d281650229f2d407028a50249f2940b86024eea9f2d26d0d561aa49f28d02a81304fc6bd8d28a80f35ac6bdc369065533de04f822700da1aac3548cf7020605240a293c51af63574936819126d633340b08953081a103c6b6843d1aed33de1958cf7066a197c329940719e60c9ca04831ea80f33dc04f806700aa0c9c19a865f0ca60b9c18f94071a26502693686ab0d524f92a03d26d27d64cbc0cf835b0d561aa4a03940919f64f9602580ef27c950260e883390d361dc43ba87fd0f8a1ce43838219014616b422d92d70542187aa03d3eb06b6067c223932f01461c143f6877306714fae0ec93ea99ef027c113806700aa33dc6ae813f033e347493680ef1a82368ca0282e706560d6c03a94070eea1f1438380a308b6189496b5407867a1b043128da4a80b017409953ff834a01d4a02409f813e37240a58d5e99a3076413f409fa80e36c46688db5013e0a641458dcf1b7318946d54cd1a8120ac607792e8813f027c66894071b72350c6d8806500ce01543558db527fe357c158941126370dc419542b182ea03bc02e80730562028c37f8705101a1fb437b8773010e092c0988133015e02ec17382451b4e094c127931b067d1e3e3bb878ea7ff197c329831f064d36e6936940885630ac46da81a503524ffa158c9cf0562350a04fd4071b622a1c6a1809f1b720ac60cd8d5e813f502c6d5822b05160ac46788d831b6a09a404f540b850a4f446d38293281d4f4603d826304894ef620684f89b73501c5438d4300ea011403d8db100ca019c03680550cbe194c195832728160c7c9de80ef023212442538db927a207c4a068783101e1c040519411a70a503e3128dcea81b1a741d1837706f610946e053d181b201ec9e88d82a8170c04a04cd5f027e347aa03ccf9028a357aa02c33902b21dd43e2871aa6c74d8c0515403808e09a40ec81faa8031c0405152fd81464bf40ac526f814611bc93786fea7ff350c9368d1ea7fb01f4070816ca7f701fc9ec53f98ef60d8a9f5c07f04c2091a9e2c13b27d54cce0eb93329a734f1469c53f7819a03146b18d5d26d633329f8c51f0906150428853ef8a8231929f4c69b03620a7c1aa53c980ee08e298dd3b7045a1d144035271a58203c40cb490f856a0d8a395c07d0d561aa434e80150096011c9e4454380aa49c4936807d25b20b9c4fe869d0cbe194c34d93e906b64fbc05d80bd033206c418f931b00ce4fc462f890f27ee051409f8ced271634ec69080f1052205b419e81710eea1f14383872b0146150c0e453f780aa01f46b58d7d1ac20a4419e877527eb1f1438380a308a64d446ba53f18d5606c41b893f11ad6) (q (ReplayFast.packedGroup 6 0x373c6ac8d7f1cca4b5c03a80a30e061ff439c88c31bca09240e581d91b4a089c10982e7064e387a461c72b1ab201d40cc805525ae028c380880f0e8e1c5c05e80a9015e1a740e8823904964b6c975815c8267504c34e81331b9a230c22a845926834d0472848c39186378c0e8872b1aae01d40cc80bd015e015434e80a30e021c0c40787fd0e8e1e2411f85e71ca24a0c2138e4b06ee0e0c2db941f1c79230e3958d5700ea066405e80bb016a02bc02a869d049200ac0e581d9084e368c7288227006a1154a2480a30b5a16dc37f8e4b101a1fda099d41310fe06cc0cc80550d561a7434d845b02660dc49a888c300ea028c38187fd0f12514ca038d5f1b6a37046d594238d82508a5d5c35d1755501e05d942b280e08a41138d8aa8571aac0d98371017602bc34e869b039607349a782491b161b046b08ddd28470d742858baaa80f116c0cc805500ea028c38187fd0e721aac0d983712892084c2db82e728561b04a1194071aea142c56b542b8b5a02f405d80b5015e388c6ea824900560f72a11c6c1280e0d74a118ad6a80f01d422d869d0d362eaca0394238a1637da461c6ab10fe06cc1b8845b0e56066434d8d431a9634fc6a386c104520d744619406a6a321fc0d9813308b61cac0cc8077286e350c6a58d3f1a8e08a41ae94068267116ca09872b033202f405780550d3a04cc2a18d4326a24cbc6a289c70146179c94184270e064db46a7837707061ff46a68789283d4d463958199017a02ec05a80af00aa09249e893eb0056072c6648d4100e600c411380a328921bfc2d685b7101a353c3fbc6ed0fed04ce22d941310fe066405d80b5015e015403a80a30e061ff439c943726a2357c6b094230492089c013942b05ce04ca9a8c45b2826066402a807501461c0c3fe8789286e514c38287ed0f861bfc40686f710fe06cc05d80af28b21b04a2a850b1bba09149e8824b26a2337aa2cc075017602bc6ea824527a2092c9a88cd8a8ab06642ac856528aa515e3178ddea8ab1cac05d86ab0d521a7434d93d1032606ec4d15453817a02ec05780550d3a104c213802b06ee0e0c1248dd71b4e514c9d8543788b6504c0cc805500ea028c38287ed0ee621fc0d980bd015e1a742119436a8a716dca0f543783321a74a2894371c4d514634e86930d361b045b9833f171a142c28485030bca17846e082ef85de0ba493354118d3a5042a09c72b01761a7406680cf018a034469f8d7d1afe358c6668d7727a24ce46b09411a86e35d243fc0630e56066405d80af00aa345c68f8d3b00ea4bc4a08887f1a42092401581d91a3a089ca288d3d052e514ca2480cf018a504c6915453817a02d42d685b707ba34baa28c0630e56345c69d80af017a1a7405d887f1a42092401584271a66142c68f81d91a3a089ca0892f100ea066402a86a90d36187c2d6945128920a2469186271a3234d42bc8565146d5126973821490ff018c69d94111a3e4bc43958d1700ea066405e80bb00aa1a6c147887f1a7a187c2d69449042a1cf43e287070146514606780d11a46189c69a544984521894691487f80c634ec3958d170d3a21fc69994378a164c462f38b6ea5e302ec05781cb03a2092469040638332015432f8653023e04fca1b92f100c60cd414a82ed063e4c44a1594490e71509e34e845508b250a2a06d4270145085e93e8216a6231cac69f822704520bb414a8199017a02ec02a869b00ea358ca06942303a22b7c19c87710ee61ff43f68739262208649ab8d7e80c704fc0318d6aa843179c6ea5407852e0154067941ca7ef0a2405e80bb0d36187c2d6821524fb49f41604063827e35f497894370e5634fc9fb8063280e0a241478d631ac20b3497254078e5634fc03a8199017a02ec05780550d3635a41b48d63019e501c6bf861f0b5a0b043ac87fd0e7208549aa9420a87f09246b054079ac6116c9d686d51ac14bc609f872b1a7e50fca1b813f25e24fde1148d69280e358a978c13f287e35f41ad80631ad51fde1eb83df00dd1c3640a86df8fee191a031c0e9286e04fc05d80550d360d44173870d1aea018c144828f052e358c6b08d7f27a23334313842f1aed018e02a80e90e1a35d4285845300ea047c0cc80bd016a50ac39e87c50e0e1b7c387871b014604ac0ad937b01a2018c69c84c102e235dc6b893f7080607341ea8377001d1c360cc80bd017602bc34e9283084e35c401584c1049204ac6b0870d051e4bc497153df810e4f7c39e544f83a22382a1fc335287d2b5e34e869b15ae0cdc5b9544d8d3a2cb2a25c04b022551263fe87710671511e1668370a88b0a4419c5441a72e1d629a7c0bb015e072c0e8934ea87f047c39581b4a86305cc0ba8d0319b24f160228090a6a300c49a853578b5a187a9a8c175010d33ce6f293eb1b492386125823890ff02f405793508e5721fc9ab943726ae02f405d80af0d3a1a6c9fd943f11c250d439548e18d5201dc03980791ac2334c6ee93b1267213042bc8ddf0aca2382395d3fb26ae1cac09f8d608e574d5c0d8926d033202bc02a869d28624f1409f8d6b288233cc148803101e2028c0b686ff02e2203437b80870496094c3958d5ca86303349bd80c52862358aa21c291050e37aaa20cccd150e33caa18c1510a8603340688d77199a4ce4a188d748e57075c39581faa87f2c549ab543d817a02ec34d845108aa) (ReplayFast.packedGroup 6 0x58466d4d5da65e1a7434d8b7302be03a49e94cdb8f4a4cc4031872b017a02ec05a80af0d3a507c213935d070635320b0d4370e56018c9fd932f0f4a066402a933127ee028c38287ed0f8605846f28ddf1ac2336c6f186c10aca15620b0c161286e1cac03193fb265e1e940cc805526624fdc0518701101e1d1c38b8133015202ec05a86a92832056400580090472092ca1a83df07d60fa472b8e390af2341c0728d0c9a0f129c27e4cdb80c64fec05e80af0d3a378c28584231bb90586395806327f64cbc3d2819900aa4cc49fb80a30e02203c3a38717026602a405d80b5015e05c46b68cdb02c23574a0c815f0012039411c8d07049601240474d5d9ac205cc67d4cdb9ada05c4a1b872b00c64fec99787a50332015499893f701461c0440787470e2e04cc05480af278a50ec0af8d5d0016002466d82390496023ca1a83e919c54f160b8806327f602a40578d6102ea4f146694d6da86e1aa42bc8d6c91c3073c4704d5d82ea35846ae81cf04a608e26b6d331286e05c46b6817302ea514c66d943ea8a71a6c6868d151a2615943608b7ca87f02f405480af0d3a108c0488cdf0a16339266dc06327f64cc49fb87a502661cac9978199015202ec05a804d008a334ca0c8cda9adb018c9fd933127ee1e94099872b265e066405e80a9017602d4057869d1afe35846be9419282235b41c18426a87705c4031872b017602d40eb936b043e058402593e6a86f18bc09954358e56018c9fd932f0f4a066402a933127ee028c38287ed0ee61c0c3fe8789026602a405d80b5079616b4a19c22305a20b9c1ad8338a833015405187050fda1dcc38187fd0f121c04407874707ca0de41e585ad043e088c0e582e70472506419c542b86b60b42a14c017043d509e34e869b16e62d9c28584c11a65507e03193fb0e56506e2a189c71ab1504e2f3841ca80f1a7434d86c10a16268a9fbc29128654d7638187fd0f120ddc015805507ca50541e547a5a662116422b8e648f471a743d187a50ffa1ddc3c487090796028c1bb837d0522109c6ee526f8aca49ba4efd3191c35075698c8d268267018c09981d51bd6277c04c41d580c604cc05e80bb015e1a749ae934b1c0a4d946f88451084637da0e9c1d503a617f493353658d3650ea20dc291001600340af841b047d4d76395806327f64cbc0998dd10522066402a80a30e0a1fb43b9872b0266351c0318199017a02ec05a80af13be381470093fb1ba20a4434e869b0d822dcc19f850b05ce37dc213802b043904ce03189df02654b3e9bf8e4085e301549ae413385e2018c9fd80990dc604cc395932f03320154355869b1afe509c05187031ac20dc43fe8b39166a1e242f392ce85e304cc6bf80550e56018c099809927f61b8c6b5932f03324d946b085e7284e028c38187fd0f120bc4967d427017a02bc02a869d0c0e35d494184271ae20ddc1c183cb07ca35b2178c1330e56018c9fd932f0332015405187050fda1dcc19f82e727f61aac34d86a7259e357413d824d14f10bae17882eb24cd4d969978d6103324d943a3880f0e02509c05153f3a50639429b2c23d056a27f270fc4c1269121fe03193fb1baa1cac99780bd015e015434e8035039e003c11d83770bce4d92099c72b00c64fec9978199017602d402a86ab0d4e04cc99880990c620dc4371887f049609ec13f81d72672087c2e6878d267e0d74717478d8f1a39342288e5290ff018c9fd8e2f1bc6387c9a8824d10fd4d461278e1e9bcf1bfc051487f80c6379c6d1887f1c354d3e99c8e269bcf04fc6638de71a39387e1ae8a648267018c05e80bb015e1a7434d94350e56018c9fd932f033202ec05a8055266202640da86e301461c143f68773026608ac70f835d267e092c9a78da50d820cea9a7c1d7043e175c0fe4e1f9c3e3642099c0a30dfe20343aa93fb026650bc0eb821d060a381a998c9df00c5387e703887f860a4b3a371d44305163752099c0a325ba1bfc4068755285e37541268d9080c71aac354887f036604cc0318d5f1b6a373437183711b560d7431185791b8a36e62b28b2e8dc718940994063817604cc057805500c61b8c6be80cd1c3e1894700835d27ee072c0e88db89c3f1b8c09982290c4a38026dcc2491bc51b8e6dc80bd01761a6c099861f0b5a1cac0cc80af00aa1a7470f86e31a7e03346b192eb049200ac0e58427289201e46a952eba65e35140e894489ac71a74229845726611b8e70f8db9017a02ec34d81330c3e16b40cc80550d3a01d437192eb1ac6512422984572851358e06780d11ac6189c6bb52eb817602bc0e581d1287d1b8e06680751c3e018c6dc81330332015431292eb0dc6028c1ae941aa5d702f405d869b0c3e02bc229845725ae0d749fb81cb03a209249d852d78b8e37c270fc1330c0a08a496b8625019a188c371844d1bf51b8e395813325d601d430292d71b72066402a86e31c3d4bae3128d46a5af4fcc6b14e1f817a1a6c05d81330c3e18942e386231be237ec2b283e908dd018e6dc80bd01761a6c099861f0b5a21fc0d98063033201549c58d6b269e38bc03a80cd25ae51241148e1ea5af1a7422984571c4e4a0c7114db9826621fc0d98db9052a0a2470fc6251bd536e6099887f036636d41458db8826721fc0d981331187230c14b82991b69230e6e782951c6104cea09872b033202ec05780550266)))) (q (q (ReplayFast.packedGroup 6 0x37340e581d91b46089c01a806f0dda2034369800f02ae4e9a9e9d34f08ce392c1f480ad01661124068807500aa06943958de305224d760518701101e1d1c20b8429085e08f471e8ce526a7092c9a9472b80aa4f641248dcd03b20a543958da2a69f188c9a74cd5819e031466a534fa6ba0ab405f80b10a161a74a0b935d05560a8414280bf0162140c284850b034e01d434e934f08464f4a099c133014550d61f282f0a85b0744a0ac22928914f4e02a86931c9e37dc6e080d1089a074411480a328921bfc3808703101a203c3fe87550e8e1ce415e823f042617dc2c282eea69f4d74153850b034e4d3a9aec6230d3a50549be935d0a164f4ca13d42d1b2d50569ae850b0d52119c2328e4127a6365ca1384c10a8a15e45ae535d8c464d729e2c07f049200749e2535d8d3a4d0c9ae8291286e142c0d3807500aa1a6c6cb8e4f01d2034422680a30dfe1c04381880d101e1ff43d087170e8e1e2439c8159282a187c2d694391c824d946e082ed03a20862a0ace4f089a02cc05c80ad08ce39041f49415286a08e2a1bc50b00c61aac353805d286e118431393c526fe37746fb9351018201ec66f827f049e21b29a8cdf71bba0cd435586a701b635d41b88cdf04fe4d429e2c6ab0d4e01fc1228249018207649e254378d3a4d7414893430a16069c03a80550d36393c068844d01461bfc381880d0ffa1e843c494370c3e16b4a1c85c71c8150e622680d100aa0fa42378541079950de03a850b1c9e03440d38055089a028c38187fd0f121c0440787470e2e017403180b3015a119c72083e9282a08e4a1a815901c204c2a0ac055039600340e883cb282a3702a1ac171049602540428cdea6bb142c0d3807526ba4ecc9a7d34f27614d767278ddd089a01fc9ec82492662072c0ec935ca863007c060542b849a0acaa0fd27f1c354e9e72d80750892507c6f1828f274d507e72d844900ea4eb470093d1282310bc67253d39c4e0ab493f8e10a78b036c14153b380fe0a9c124802b0d3a1194213535d80aa1a6c7208e4f1b82366423380d1089a0a54113861f0b5a51229a7c4570a1601d434e9343266301546ee8e4f00fe4f6415380d126614d0e040846508454cc612483e91b82076414a8d990e57028c113803502671c0c9cb806e80c71cac09980cf018a03440318d471992355499c8627283d4b6e2e683da9adb4d946f886271c8934b673284c11a79349e34e869b1baa34846f18de509821b046164cd399ca4ce472d4ccd99ce4ce472f4b159ca63944360942690a338bc7148cd90a164d3a0b0cde319a6377c28593391bb9018e09980cd018a33340688d772672018c9fd8d61266235fca088d7c8267018c39580bd01761a740b081331a9e4a0c9b2941e8e1334f4074815e8267018c9fd8709266202ec05e81611ada4bcc14981332632374a384d33100c604cc0b08d2d162a1cac9fd932f033201540518709263206cc69347098e0a1fb43e18701101e1d1c38b932f033205740cc80a9015e05c43848e5710a250c46b548518d3a1a6c4288b7316de4a0c96ac6c12871395e6bf92db0496057c00482388e1337546b08de31bca1b040dd85588d7b1c2405141d38a4a1a4c34d85e70a1a2e3411e823f0d7a074a6cbcd3b0a1634ca6b6cd6d05220a4c71193651c6135b69fd8dd51bb24d949fb4cdb87be0f52470d3f7268521460b88d7102e605d46848cdd26d621444708d96962b336c6b68b151a7535b666d869d0a1635b494193b31ae935b60b08d699ae204fc6974cdb80c604cc0b08d2d27f60754395932f0332015434e81b30f4a0a440518cdb0e02203c38b8747266205640048239047e092c6b48e4b1cca4a0ca1c4d698e56018c9fd932f0332015405187050fda1dcc0b08133015202ec285887f0d8250ac19d4d2d817a02ec34e8d2d13d6392ca1e93f29a5b4d943138e4b089a391266dc17100c64fec0b081d503661e94148872b265e066402a869d01461c04382880f0fda1d1c3b9933119b6392c7328d7d250605cc0ba8e511a2633942f38851049608f266dc7a505221a74285887f0d820cec0dc8d712506504243fc69d25a91e9634e8e231c5e4a0c2858e2683ab4ec42858de282c31cac03193fb265e066402a93310f4a05846ac8d4519b60a4c05141618d3a34b45b7869b16e6395c3d2933102661cac03193fb265e066402a81b503aa4bcc051860702c22db443f85db01d218bc59f83e91a6934b672b87a526621cac03193fb265e066402a8d2d1ad2028a0eac69d0d3606d46b692f282c3395c0b081330e56018c9fd932f03321c04407871702b603a40ea8d28a68737541498e309ad3018c9fd872b036a4bcc1498d869a5b395c09980630e5606d498c8d69027e395c3d28063017a02ec05a80af0d3a34ec2858d33084e4d741c18d2c9caf05843d293310e56018c9fd932f033201540d98e2f1baa38c414980a30e02203c3cc8e572686389a72bc72b00c64fec99787a5033201540b093311c62375414980a3017a02ec05a80af0d3a38e6213935d070638826b6c2931a42378c2608c290c1630b243fc87f036604cc03193191a4f35a409f8d2690ff05c40b087a5266204cc395806327f64cbc0cc80551baa38c46b5829302e605d40518d0319b21c049b58851101e364412586d70e8e21fa0b0c7a526621cac03193fb265e066402a93f70146) (ReplayFast.packedGroup 6 0x4a0c031869b0e16388c1aa83691c19509e9ee8e44a83f020434e9426a7bb0a4c03180550d36371471481d10b6e0d641738218a6c3054c329869d04a24a0c32d85d503aa069c03a869b0522507c3608b89286a4f740689360a7bb1b044f5805501461bfc382880d0fda1e843b993dd067d50d622e937ea7bb1a7404084230d821a6c329869d2506196c2ea8b8913d611749ee85b7286a37129eec69b27ba36f2a1ac69b07d24d0c237541fa83e03140688ccca83f373c14886530d3a4a0c32d85d5010227ac02a80a30dfe1c0c382880d0ffa1fb437687890ee6507c2f2943187061092a0fc69d2506393404089eb00c6507c3858e5f284f117406e9431084d1c2e02a83e90e15507e34d8b89067e4f761078a008e17020434e85510a070f24177c37708490756128815313d6069c03a80630d36140c71882ef27f607546ea82a906b20584173830d1a4203a4260934916c6182c5b342ef82a6140c7188251010227ac0d380750d3a1c2c17780bf050a0a9414d84270f4a36d46f583830b6e033c11494351c410bbe38582510d3a020417753619b8a16dc7224e31a5e638c2385c5030d3a0944941815313d6069c03a80551bca369c6ea829727ba05849b0870aa7bb09449a8c0810d3a4d42385c70b00c61a6c1ac82e7199e348493f8dd28a070944040869d0a064d4605f8422a69f033c0688cd599aa4ce46fd53438a822d9a6bec6a70c61179602a8dcf1c9a381471f8229006e0f94037450384a2054c0b085e10a050bae34d8b490bb60baa2f0d3fb13d601d40d3805527ee028c38387c50fde379436086130a1316b4175c05f01021a74175821e82c3020403180c3019e0314068816104920074060845d1bf64f44671450382a61a7412880810a060bbc360815313d601d40d383351186015405187070f8a1fbc0ea8da70b6e184a281c0810d3a3794177c24905d700ac21242518a16054c4f581a700ea394c1288d7d1bba0bac71382a9053e4d44a1b42eb8a1635f46ee8251050a02dc0a98e530a0614244f581a700ea018c02a86930d361b045c685e10bca0bbc14e8df7019e028c38287ed0ee60cfc17382eb269d0bbe0a9850b1ca61b046be8ddd04a20a1405b89eb034e01d403180551b82074417780a326860b9c176934f826a365a9a1c055067e1dc43fe873900ce084a177c50b1b821a6c3608b8d0bca17842818509034e1a4c38287ed0ee60bbc19f4d7d82a627ac03a81a704a20a1402a850b053637dc06780b127b2394c1528e270d8202fc05b8d7d1b3216b49ee93709b33028c38387c50fde184a128cd7d02a6142c72985030a1227ac0d3807500c6015434d82511bba0a4c9a1934f1c4e0d649a880a30e021c0c382880f0ffa1fb43a387390ee6509c6cc5351819a35d29a7c69b0d8222e445b80c101ba4d429a1c1530a16394c1288ddd052635f44f581a700ea01549a180a3019e18bc6fb534382a6142c72982511bba0a4c6be80630d361c0c3fe8739162a389c1ac835505ce4d3ca138dc0962b1c143f6877308be390405c8e530526069c360833f162a0b9c09a425182a6142c72989eb034e01d49a182510fed4d0e06780c51bee4f4466f4d7d82a6142c72989eb034e01d402a8e4f01a24d0c14280a30e0a1fb43b9941f1bba35f471382a9053e50de6e08df70dab08a436a4d7d8d4e35f414e86309afb142c6be8e52a83f1a9c14d8630a687142c72780d102a6394c281850913d6069c03a806300aa1a6c9a187f71bba0a4c05187010e061c1440787fd0fda1d1c39c87731b32507c7138359284f0c34a13541f9ca61b0472786a90d3615e46ba93b58aca2df26ccc29300c61a6c6e08d991c4e0d641aa82e7269d36666e081d10526069c03a86930d8208e411f833f0bee179417747f780aa01fc9ec82491b82007401581cb03b20a5c6cc80a3044e00d437f9449101a16b43fb9370a687142c72780d102a6394c4f581a700ea018c02a869b017211a41dd82511bba0a4c05187030e0a1ff43f687390ee64d0c3d2835906aa0b9c9a78dc105fe38429a7c05525c608a470883691bed4d0e2858e530526069c360833f05ce4ed46bec1a705265142128c0b90166054c2858e5313d6069c03a806300aa1a6c9ec82491b82009c0e581d9052e366405182270e061ff439c821305ce04bc1ac8d9705da389a0a9c69d2686054a0abc46526fd054e311934f1ca21414286807500aa1a4c72d80d10892054c14282a105560ab41538e011b9a38bc6f1822903a2069405187010e06203c3fe87470e724b7411f92e304a217a41774153a69e394472d844902ae054c6f193ab1af9505e114927c9afb1a6c30f85ad269e3944031841b1c5e0d646be941726bb112402a837d26b9106e34d861f0b5a1124068807500aa0a4405187010e06203c3fe87170e8e1e2420d93d3282f171c72553d380aa4d761f483ca82a74d3c72d80d100ea018c02a86ab0d4e01fc9ec824504923734125801d03b203046d182cf044e3804141828925ba022c0a9891682af4d3c7288e5b016602b42338e4b06fa0fa49e98e2f02ae378c9ae941f267549f693e92e2a6bb018c34d8355269e3944068807500aa4d741438e01274f0da470d535d88924d726bece510892034403a80550f121ff438180a3051e37341868d7d027e365a0abc0630d360d641738e5b01a201d402a93d90492)) (q (ReplayFast.packedGroup 6 0x2fc059806b00ea1caa6d1c701101e1c5c0d280ad016601ac03a887f085210bc0ae8e3f19ce05c402480909ae31a740358b5a8e571cac72894131bc51576360855c9abb1c0440787170e7934760358cf38d3a1a6c7258e4d19bb1b045b94c4b834a111c03a846508ce39046de829501461c044078747052a02b40598075085210bc71a8cdd04a201246ec944f0125140e035807500aa1a7432d86530d360eec22583e90a06189446185d5189638bc6da8e31034e16dc0518c5b0dfe1c0c40687fd0f421e24237854913bd312e28186251186112c03a8055034a028c02a844b07d20eec31287030ffa1e244ef8701101e1c5c37f880d0f420694329865b0baa1a7466a937d08d61aa42bc83e90896312c9e985b72876373266ac46b0d5215e4035869d1cca35fc2b28b68989701ac03a869d00160df41e2815b1aea06ec62549df87760f241e6837706fa14349b88e528a070fa422583bb00d601d402a869d0cb6194c34d85031c5e36d40d386251c62230c2ea85b70146316c37f8703101a1ff43d0878908de15241e6450387d2112c1dd846b00ea018c02a81a50c4a230c23480a30a06277c05c80b30d3a04c4669c0290849277e03a81a500aa028c380880f0e2e02fc059806b02a23574696872b27d609242608d1d0396096468f45038e061ff43c480b307d2112c02a869d0a05214602a87010e06203c3fe87170f121cf41e447a5817204c40d2807501c2057a39ec1a500d601d4385c00b02bd1b763118e30842f018c02a869b055a0d541ac861f06b60b9c2d685c725ae36f411482168dab054434d819b267a35ac2dac30d06b116c614f93608a1b1a74284c081084d141667182511bbd1056155936485df1a6c17742f180aa16b4a24822925ad0bbe155889284b301542db82272891074e38187fd0e72379403f93d91b9e0cd4461806300aa33cc14d8227039a0924109801d004e0b9c176812f1a7905860b08e410892188c722416188a2112c3118e4e82ab0a2c14a8daa82a71a6c15385c70c3d01ae34e815300d605549418e4b02c2074c09a8e2f2756075673282590526116403a805503a207542db8509289104d60e98075034a04d20e9c0c501a2334a09ac69d010204d436e943d1cb504d634e92831cca392c22c829300aa028c38187fd0f121ce409a805f0e0a1fb43b98701101e1d1c031829d283e396c0e993d30b5a087c11181cb05ce08fc303833e83a7020434e82ee826b39941498e4b00c6015432d86531b9a17540e885b70432229c17382ed026a34ea0b0c15300d6399434e81552506392c22c808100ea378c9ec8dcd052e16dc0b081d31c5e0694178416180d6378c0aa80cf02c20a6c70042f181024f646e685050d3a4a0c725841505e214261148e008a0b1a749418e4b07ca0fa471e841f1cb5105634e92831c960204031829b0e56507c1f48e5a82ab01ac0aa80cf1c0203443178e5a84a30a6c9e8415582a601ac7328e5108aa055471781d31bc6179c12882599b9a277c04c425180d60754700822913f90756031869b053e4e9c1aa41d380ea018c02a869b00fe4f641528dcd04920d6414b81cb03b20b9c6d1822704261cf43e287072756028a0aac15300d6399422a807500aa069414c80a30e02203c38b874702aa4fec6f185e703a608fc004815882ab054c0358e6508aa01d40d280550532028c380880f0e8e37340aa8de30bce074411f415580d637340a98e6508aa01d40d280550532028c282850d02aa3804114807f0532028c38187fd0e721a4c96e824b048e072c0ec94490426368c2da85b105d20964933415580fe1c0440786d70dfe203437b806b00ea015414d93d1048a0924672824b039600c4043841502aa003a035c15300c609440ea86d500d6142406680c501a221441549361013114260ea815304a21b540358e31052602044f581a700ea015434e80a30dfe1c0c40687fd0f421e2438580990f4a1424a1e8e288e17054c4f58075034e075412886d500d638c4149805501461c0c3fe87890dfe20343d08063053a507c3858063283e1a7494186a90d3650dc6b88509810201542844ccd81021a74954470b9c524c6470a45098d3a0fa423785410a0501ae0d3807500d60a749a780810d3a01ac05f842700560a7414889eb00aa028c66a87050e0e1b043f687c50ee61fbc19f861305ce017c2d6822080d71c2c06280d1199a1b04284869b1712280403585db16911c2e148870b286a35f2954c2ef27a5335635392a901021a74a1e8e5e8e1727ac02a80a30e0e1f143f787050fda1dcc02f870b0d820cfc17393510c251c2e031941f13d6015405187050fda1dcc38187fd0f12017c34e92831c9a397c385833f05ce33549a8c5ad0445335602a80a30e061ff43c486ff101a1e84a1c46d584a24d4412880630daa033406780d119aa4d86a0f8d768dab07540a993611c620a4c34e8251250602044f581a700ea015405187030ffa1ce49da86d5284e4f74a1ec45d0845509e4f58075034e38c4149805501461c0c3fe87890dfe20343d094270b6e50e2a13cdb5271b4e346d846d59c62388c6de86d51be14ed60a989eb00ea069c0ea93611c620a4c02a80a30e061ff439c87890dfe20343d086530d3a0944941865b0baa018c354869b283e509ca1b8b89287a35c66b88579276950f61f485b728774fd46af54378d3a) (q (ReplayFast.packedGroup 6 0x1ac03184238d3a1a6c5b9889b0d82030406e8e5e83a7106c00293fb00ea01540e986d511c2028c7178701101e1e6420d84230dab118472d41d38836001414e93fb00d601d403180550daa23840518701101e1e640e9872b9baa38a4718941f1cae389a0e9c07500aa028c380880f0e8e1c5c056841b000a0a7402f806b00c61a74349869b03a62dbc5b9941902be057436086bf1c7e002407680eb1cbe107c11c8b150bee17a43fb41d380d61a7434d8cdd03a51b5603a869d0d261a6c23284611c9e38a46ef829101462dbc5b987010bc617a435f880f0e2e057c395815c8837001414e8063083617860d286d4883738f42f0800508361e8c1778d6a9c2b14147134d6ba7f6357e0358cd58d3a392c6f18e6525064c4472847a3800a106c9fd806b0d3a189466a8e148837178400293fb00d601d402a87a3083623840518701101e1e646ae8dd51c62395c9bf8e269abb1c044078799084700149fd813580d601d47328de3026a395c728441b800a0a749fd8e2f00d61a746f1841b084639423d1c5e1000a0a749fd805f00d601d402a869d0f4623840518701101e1e6466a8dd51c62395c71380811c713356035869d0d36337466a47a380d61e8c6ae8d6a8f47001414e85e10d36187c2d693fb07d211ac035807500aa1aa434e85790f46357c051873d0847226c21147a38d3a15949fa88ef0f4538362338e0c9caf0df4a0941d583aa378a2f0c5e11c7b001498c8e1b08d61aa42bc806b1b45313662f8c4d1c6b15246144da38d3a1a6c5b98b690a922d6a2f0cdc90bc200149fd862500d61a746d18e159baa388c71892832622389a6d1c00527f61894470807500aa028c2f0806b0d3a1a6c6d18d2916de2dcc3038b6d0b9a392a694c69d0d3633722f0c00500c617840d281a31c2a34a22f0c00527f6189447085e11c5e00149fd862511c201d402a80a30e0a1fb43b987030ffa1e24380880f0e8e1c5c2f080ad053a017c0358e3502be002c00493d3047216b412594329c6b4fec6f145e187d21894002806b00ea018c02a80a30e061ff43c485e11c6238d470ace151c0d38d634e869b1a52130461483cd0c0e30b22f0c07508d60eec23480ad0166001414e805f00d61a7434d85e116e6506436094311c7d1786002829d0bc1385602f8305279e009c09b4dc9834a069c7174d5d88d61aa42b285791ab935c6035869d0d3621442a48b729abf35ac1488d609abb1a745b4473d8e061ff43c48701101e1c5c9ae93d30e7a389a68ec44b1ab933de3138e14800b018c34d8005053e0d541b48cf699e74d1c05149df851e4b8a3fbc53124cd141634e807f284223da1eac69d0cb6194c1dd8504800b00141ea862f1c510f5603587f707a923ee34e844726fa1e323fbc69d0c4a27ac732845908aa4fcc67945058baa336a1eac06b0d3a1a6c31283d51b9a33746e743d5834a01d402a800513be189446180a300d61a7434d8d1d2506357c1ea8b6f25aa2dca1eac69d25060eec03081a500ea018c1ea850527620a6c3fb43d59cb6378c06e83d48a0b018403580630d3a1a6c36088fb0a0a030414d94568a0b054435586a901ba03642828d77032605d4a034d5f834a01d402a80a30e02203c3a3871700d61a7472f81d301ba074444d815d047202140b8824b012a339a68ec8c3000a01ac34e865b0ca617546798cdb0e02203c3a38717034a01ac03a8e5f03a6037472b815c93bf0014035869d0d36189446189df1a3a117c72d8cdd1cbd277e0d2807500aa028c38287ed0f8601ac34e865b0ca61a6c1dd85d513be37346e28dcf0abb1b042ae8c5b096a0f0c6e4840f17b5277e035869d13be336e2db8b6c93bf069403a805501461c04407871700d6018c34e86930d36399472f81d308ba2c545b78b7302ba057c2f185e90d7e1cae29880ed01d6499a281c80f0f310f5603f829b01810f4e02a83e913bd0016035807500aa1a7428183d31aba0f547178db51c46069c03092831c4e18944618e3101461bfc380880d101e1bb43cc872b06ee336c0024d5d8d3a1134224934087ab0f4c281806b0c4a230c679869d250601d40d2805501461c04407879900d61a6c6ae83d51abe2dcc6b881a500ea01ac380880f0e2e057c070806100c604c43844d5f8e0a1fb43e181a500d638d40e943d587be01841bb83d49abb1a749418701101e1e6403580750d3635746af8b7319aa35c6a098e3c9abf1a7494180610e0a1fb43e181a500d6018c34d81d31ae21b042ac8bdb0ac21c2c9d88de107fe10a46eb470b85361c2a625c05501461bfc40686ed00de000ca24470b80fe0914167c2cf01810f4e281806b00ea015434e844707a638bc71181a72506119c71388c31c62028c380880f0e2e1e64385872a885710ac933472ba8263754217825119b1001634e92831c4e01541bb800506f601bc71082271b2210042d3804f07650f4e223850300d601d402a869d0d36069462588c301461c04382880f0fda1e643e18d1d25061cac1e98da31abe38d4a098b731c7b1b047284e359ae21b0423685589ae339446f182512821357e281805500d6312c2238075034a230c0518701101e1c5c385472b834a111c6e68dcf0d8215642b28d5e87a71a749418701101e1e64035869b1aba35c46d1872b0d82317c5ed83d318b619f42c285dd0bea28f462a8c61044e498a395c1a5088e) (ReplayFast.packedGroup 6 0x146fd807500aa37ac0d284231c0a0a6405187070f8a1fbc04f8df108be01846f58e050532380420ec6c10c2610142d683da813f00146f581a5084601ac04f93fb0839108e00280910c4637ea20ec41d1ba1024668e8090882b1a749a2409188d6001435380910c61085e114938c83a701d402a80a30e02203c38b806b005e0004001803102b603b467381710496025a076c07500aa028c38187fd0e7201ac11492df04260b9c56b40918122018c34d80ed055a0d640e982ef05fe38320e9c00503a6105410b8cf10512054c6de441580c61a6c156835905ce01d402a84671b7a392c1148289034e4eb405193a51bb1074e6f8846702a6105410b87591ba103b6048800500d601d402a869d0d261a6c0e9842327f60bbc371846508ce37247208e4b1c463764051870116de2dcc40785e30bd21afc38b815f01da03ac21544239b9202440e98423000a01d402a869b097e388c6da815304520a246ea81d105e2187c05880ab25ba092c127824d19b236440238092897f02440e98605000a01ac03a80550d3a1a4c34d828b01461c04407871716de2dcc0af800901da03ac25f8b6d0b0a19dc2dc85b58e1a1f7225fc5c705e236f2211c06b00ea015405980bf08ce37246de8e23052a08a405186ff0e0620343fe87550e724b74160824b15ae091417392e31bb1074e302800500d601d402a869d0d261a6c6f58df1034a4a0c23381531bee10546e88dab02aa07445b78b7305e2028c2f48b6d0e0219dc40785b90e2e1f740af881501da03ac36f409188d6001435380910c61027e1dd86530cb6175434e869b1bd636ac7028e010d8216dc62d409181220fa4035869d0d261a6c302809f066a0ab430f85db17b60d4c5ec409f81220bbc6e483e9000a01d402a81d32886028c37f8701101a203c376871700d601d402a869d02be0004037809f16e1107603a8055000a510c0518701101e1c5c03580630d3a22640af80e101d217820e9c00503a610740aa82891b6910760e9809107d201d402a869b014610749d982a726ae1cf220ec07500aa028c380880f0e2e1bfc40686ed00d6369c114806f0002057a0e9c0051bd637449d9841d1c01024623580050d4e18c40e980bf00c61a6c0488dc90b6a4cea048c46503a64fec05f83e9000a01ac03180550d3a1a6c048835905ce0bfc18684bf08460a1c3888b5a8847108c70d47119c02130469144bf8776378c6ee8d2106fa333c26087110f1e0f22048c46503a602b405f80b901660fa4002806b00ea01543d2944301461bfc380873d101a203c2d687a10e2e50a423784bf1ca210bc672815d02e2024225fc7030ffa1e241f4806b00aa1a7434d85611ae238b4713837d08520f2425f8e208f4b11940e993fb07d20014035807500aa1a7434d8dd51bc637446ee828b01461bfc428880d096a1e846f0842908de375c25fc549081a2f6a0e9c46b000a1a9c31880bf000a018c02a869b03a602840d38dc91b9a38041aa835904520d6c17382c324fa378a161c0bf0166092412281cb04964c320e9c0bf000a01d403180550d36074c1ac82e70586373470082290512028c9d284be85870014161823508461e166788759851e36aa211c07500aa028c37f880d0f420fa4035846f0abe368a161c0bf00c61a6c0e9835506b6119405983e9000a01d402a84230492091401381d9049612fc3c282891b0600d4115806f0de21ff43ac82c28f0b02fc05c800500c601546d58df71b160df401a822700de1bb44068785079213042f0c1311a4512fe05f80b300c61a6c1aa835b08460914125846500aa028c38187fd0f121ce425f931525be16b4114935d1b8112fe031869b017e0d6417380b31b56362c113934c884701546e88da7051208a4a0e41d3800a01ac34e81d31b9a380420dc22913e9074e23280bf01660fa4002807500aa106c0e9824903b210746da8deb1b220a2411480350265107630283e908d60014035807500aa1a74349869b02aa4cc4051837d0dfe1c0439e8851101a203c25f84b50f421e6420e85850bea11bc2f685490fc620843ff868b18c1106e23280ad01660fa4002807500aa510c05186ff101a1e842378d711b6a389c6f5842f085208a496e8cd926a638820e9c00500d601d403180551ba2375414580a30e02214440784c10e2e1e94690400580c60abc00293fb053a074c223841b084635b44f58d5e8847106c223829d07761144211941f0c4e1e32211d37f1c9d106e223844b089e112443f8415259d074e002829d00c6178420d8005053a4fec02f82af00d6054403186ab0d521a7434d81d308460d641868b151ada4bcc6c388e101ba507c060807b11ee064c2f388471aea05d466f4b1591c2117c6b448e19aee04fc69a442383a6106c002829d27f6017c157806b00c61fdc6b688e1084635aa470ce291c620374a0f8e1501811fde0ea860b0e561e8e6948cd48e5738a422f8e228c17075472f845f1c99140e6ef845f1bb1075623084671c89074e20d8005053a4fec03580630d36074c1ac931905ce33dc97985030c160752281c1d3000a018c34d829d06b20c3420d93fb00d601d402a8d351a42507c1498d330146395c28187008c1701d434e869b01d213046148c2d0c164d220e9c41b000a0a749fd806b00ea018c02a862511c2028c380880f0f321cac6ae8005053a106c0e9862500be))))) (q (q (q (ReplayFast.packedGroup 6 0xbac048825927f64fdc35f860b0a06179c39e8e4108be393a35fc0bf017218949fd86bf24da1a74059806302de009c070844707764f3c1738759283e10ac72d8d351bbe130403b93488eb318bc23446bf800a150c0318d551ab2507c4e34259800a0bac05f80b30c4a018c34e82590d7e49b40b7802701e2092438b873da506507c72246bf9aaa117c6a742598ca6189432d83bb0baa0bac05f800500c61a6c12c941f1cbe35546e28e5b0b6e49b43608d350bc313046204259800a024431288c3017e02cc031869d04b249b40b7802701e2092438b455d8ca6196c1dd85d51bc617842ae4259888e02fc05980050a8635646a18d53138e01e49f582510492350466481cb018a0962175c2eb0c4a02fc05980630d3a1afc936816f004e03c4124871725061cae697813b1a111c5e002854327421b7c2f387099a6604ec68546df9a7a1b5609d8d148d7f00142a1869d1a9e356494189c71aa609442178cc885d7189430482ea8c27179c6904609877602cc34e806302de00a4235842508d1179669d813b1a2517866f285b71b4d157634d8de51b4e348436082ed163d0bae1f480bf000a150c6ac850527f6271c6ab86c105d514160028d591a8616dc1dd86530cb6175414c80d108d6111c02a869b012211a46ab86c1121a028c38187fd0f12333211cc07d25ee05bc00d80f104720302215c0cd01a235da04fc0050122119422380b300c61a7404f8d531ca23704936816f1a6603841768e1e847303640cb41a9a5fe1bb204fc005082e150a048c1a9035a34ec9368d5680d7015403c873526b90016035869d13ea019c0358005013e10ac04892f3013204bc9c28229047110ae04f800500d61aac34e869b012204bc2158b6f16e618241b88d7f097f0d74596442b813e024434e92e1250623ea048c623013e024434e842b1c8a4a0c72784531cb510ae04f809108ae396a20dcad728990b0e34e9340842f1aac34e8e311bca01fc9ec8dcf06e235fc114835d140d04be9a58e0481db111c9d9815302c1027e002806b013e03b40978099042e08e634e89f483ab015411482c2825f03b404f809100c61a6c1568359025e0a1c11c862305ce01d46e2830d05de34d40ea86d501d2068c70f4239813e04bc14380630d3603b40e9c2ad06b20b9c1aa835b026b0154a0b412f81da0ab404f80910c46018c34d835905ce0d541ad80551bbe01fc9ec92e50492371412581cb04520a2498640ed813e0244002806b00ea015434e8dc901da4fec37180a30e02203c38b87470f3204bc0e98135047238a47188e232506389c28285e72826002c006815b047605c4125824f19b2036c04a42398dc6372403a869d1136057c0ae8d7d001203940b882390496093c12687a3083504d60e9812f0122372403a8055013e001407693fb0dc6028c380880f0f3201ac34e81351c5238c472b8e27083b0204a1e413583a604bc6e4807500aa027c00280ed27f61b8c0518701101e1e643a3871700d61a7444d815f02ba002407281710472092c127824d1afa04d420dcd1519ce369402584be83a7024407693fb00d6377c6e981d30fee37641fec05f080a4b6a0e9c0ed27f63754097800500d61aac0e983d595ae0dc4a2641d3a7f60c1469341358d3a1a6c66e8134825f02446e4807500aa027c00280ed27f61b8c0518701101e1d1c38b812f012201ac03a869d1136057c0ae800901ca05c411c824b049e09343118d0d19c63674177804b015a023a097c2ab27f61a6c6ef8461112503b66e4809f00ea01541ea88c301461c04381880f0ffa1c5c39c841b01da01ac04882350fee230c34e8b6f26fe04bc9c78dce825f372403a806b02be038434e88990d362dcc031805504524b8c9aa82e70c2604bc38440ed883602446e4807500aa0f5446180a30dfe2034376809f01da38a4711872b1b6a3754030822903a60ff471080370bc9074e03f85ad085503b620d80911b9201d402a83d51186028c38387c50fde03b46e78dbd1b8a018422f841d1b9903b620d8dc900ea01541ea88c3013e01ac34e869b0452178403f80ed0aba02dc05f85ad03a628f4309c69d0c0e2dba0e9c09f045201d402a80a30dfe20343768e4d03a6179603783df07b5178620d83d5013e001403586ab0d3a1a6c6f28cd50d820dc45d58d608abb01fc05186ff101a1d54679944905ce072c56b824704960aea076c07f01da027a20dcdc900ea01541ea88c301461c0440787470e2e1bfc40686ed013e00141dd8d7d0836194c32d85d5000a01ac03a869d0d362dbc5b9889b02be05745b6800901ca05c430382391a2a1794125824f009a339c25fc0db011d106e1ea88c31b92027c03a8055083636d46ea8e31045201fc2db842ba892108e0e5824704964b7220dc06b000a0f546be86530cb60eec2ea8dc900ea015446180a30e0a1fb43e1869d0d36106c6e7855d1b99106e03583d50ca6196c1dd85d51b9201d402a88c301461c0c3fe87390dfe20343aa809f0452106c03f92dd0582092c56b824705ce072c109441b8d3a336c6f240ed849203b4122441580aa028c38187fd0e721bfc406875504524ca21eac623013e0244035869d08363712076c1cb049603b204fc091000a01ac031869d1bf6027c2118e0507aa37c420a845f085637442f38a39080a01b45eb442b854a4f121eac0991b560f54702409f8122) (ReplayFast.packedGroup 6 0x1c031869b050a0d540028d4305124cdc6a3415382a605560318a7c82a7027c0038335000a351c6a98d4302a6115422486dd1aa9054e11480051aa601e4003806300aa1a6c05193ad0e060bac6a287fd055a1ce49b78358813f001c00280630cbe194c34d829f06aa0d641b493870635001e00280072716352c34e807d00c60962003c239000a027c003805f27f60f4c0ab80910d3a4a0c040800500c61a9c0a98d4f02de00a49d741538d3a0204031815502a6334c0b74153800a01546a38d17265e3564067845901461c0c3fe878902a614341bb83831a9a0f941e484c11aad055603181530a1a00a409841538d4e4c82003c00501221a7404f92830102001403180071a9e49b40b780f10e55001e11c809f02aa04bc34e808100c6197c329869b000e49b40b7831f0052109c304845d1a6a371472f8e5b05da1b042608b02800f05540978413000a01546ac8d471a864db422c80cf0452054c28683831a9a0f9462586e1000e08520a9c00508ba14146aa412f8d3a4a0c002806300aa11949d9850d00520e0c9608d4d1a8e353c6a1932f006e0f94067822900de1bb440686ff0146112c3118d54813f027c09793fb05d61a7403e806302de03c49368709013e04bc9fd82eb0d3a01f4031816f01e249b4002854327f60b0a097c005012208e404f815311860bbc34e807d00c605bc078926d0e12027c461823902a60bbc002854305e208d4174812f08aa106410b42e9a56a1a7403e806302de03c4a07926d082a1b7c03c82e8882b348c09d8cfc85e31afc2f042ef800a35641758d471aa6353c6a1807908aa024411480cf00fe001402a80a30dfe1c0c40687fd0eaa1ce41778d1705da108c10942ef8452033c03f82ef004e091c12582bc85df018c030813082a7027c0a993fb05d61a7403e806302de03c4936871685870b0416185e70da90b0e09d8cfa8583184c69e4153800a024404f823902a601f4936869d00c605bc07886df013e08e4461815324da0bbc34e807d00c605bc070865f0ca60c7ca0783bb0f1a0b0416192b505d3092c17442ef8ca60eec32d85d500f2394c6998e5126e2130447342e98452015496e42c39bee5024691871100f24d22160c15324da503c1dd878d00aa10ac2ae85e11bee01dc0e893712829054e1dd86530cb617540028d591a8616dc0028d4704521a6c6ab86c114a5027e04f82ef0a0608e404f82c102a601f4031869d02de006c01482c31b7a171c1ee42c38472027c160815300fa49b4031940f0d3a05bc00d80f105860a9c01481550c161cac1ee870903a201dc17884530bc90b0e34d861f0b8e1caa0a9c155000a354c6a180051a9e054c6a281d10a86178c2f480791a8e08a406780550d3a1a4c34d80911aae358ca2480a3082a1c0c3fe873925c619fc1748b730a0e140493342c1813e0bbc04f82c124da140c11c940f0d3a01f4031816f01e2197c329831f05860a9c21587088a070014048442b86fa114403c81550d3a01f4031816f01e249b402a80a30e021c0c40787fd0dae1ce421585030dbf347c09d8cf88a071a7403e806302de03c4070926d00aa0744007803319fa33b411482ed25c510ae34e807d00c605bc078926d0c150b0e34e807d00c605bc00d802724da1a6c30f80c1049216b4061862302aa001404882c31bee37046998e510452130417689dc8587015403c845100d6377c6e2942d1bf50b0604f80051aa60bbc11c80051a8e00146a1822905860a9c6a281d108a201e414580cf0a86015434e869b0122028c37f8703101a1ff43aa87390582084c19b841716e50b0e00285430d3a1a6c30f85db0c4635541f484171421027e11c80630d3a02cc23382c324da05bc078872b047202fc059869d00c60b0c0b780270172027c1eac5c9043d0f4ea2186e31ba1027e11c815508c210ac05f80b30d3a018c161816f004e092493680f1274201dc32f8653063e1aac04f83d48587001404884610856119c22380551a8e354c6aa8d571a9e0a2c03c83e901461bfc40687a127ea34fa11cc00500c61a7411c8d4b271601f412cc16f01e204ec68142398c4a018c34e825905864fec14e823926fa0baa161c259000a018c34e83d30586020494184271a9e00a40b742c387a6189412c80630cbe194c281926d04720c7c14d926d0d36178435f82c31b8234cc36082ed15bd1afe34e807d00c605bc078926d000a150c2f3860b99f604ec69045e18d3a01f4031816f01e249b436f4503800a018c6a782eb00c21c2a1e9c6530c4a196c1dd85d511860964002806300aa1a7434d809107a6104c040842700520ddc1c192c11a9a35646ab936d07ca116436083cb121a1e243fe870301460314215933919910f4e32986250cb60eec2ea88c304b200142a180630cbe1a6c3c683d30a0649b411c831f0536157403b860b0bce4dc47288d330d821782305c69d00fa018c0b780e124da00140488d3d1a5a373c1769349019a35fa281c6530cb60eec2ea800500c61a6c6aa8d591a86355c17580dd0d8216dc03f829b121603021e9c62507761e340028091118609642a1806300aa1a7432f865301a2140c03e926d02de08e418f80f1053615742f2807701461c0c3fe878907a61b7c26093348a0703441dd878d000a35646a18d530b6e01aa11cc6ab0d521a7411c42eb800a506a12cc625000a150c031869d017e)) (q (ReplayFast.packedGroup 6 0x5860b0878c87fb117c1fe46e380be4f3a36fc69927e11b1e34a86c68dbb4cac59a46d58d361db2368c07f251d090603f82408d9f012c942426780fe099a04bc07b012d087602f821c88430204210442581021092110c05f0441087e02f821e8447017c111424980fe0922121c07f0485091603f8244848f01fc12346cd8d361b42365c69b0d991afe34d86ca8d271a6c36744ad8cd612b228ac69d0a29145e34e85168a331a7428c45138d3a144a1ebc06107ad04de02e8136811f01ec047409580f60252098c05d026116ae33485aa896719ac25944af8cd612ba255c66b095512c633584b08cbf01f4929416980fa05a20b3c07d02cd05b603e816c8a371a7428d43d980c20f621edc06107b5027e209809e812306940484613800a4e4a308c38924e5182e0028cc08c13001465f45e9800a32ea2f2c005196d178e0028cae8bc3001465545b1800a325a2aec0051925153e0028c8e8a8700146434507800a32020b7c00518f5028e0b780a322263ca40a293bf205d10ae1458edb085639f2051c16f014643448bf91b300ea069414a81d1047e1d343e2871b220614149df90208a0b01d4072817302b1028e0b780a31e1243ec0a293bf2035140e96691c0897f1fcc3a940a382de017425f80a31d8e430c0a293b91fd1028e02e80a32772140a051c28b00ee074411f8747101e1c043a487fd0e721bc436d81a500b2039416081731db6033c114803301464d54007806f088e16b41bb83bf07be0f5c88f4503851601dc0e8823f0e8e203c3ab8e971ffa033c114942e897f017477d90f1028a4ee480a418f865a09ea0c6c18f0d6e0632215c0c9049e05d40004427884e05d40b98f68884f3e640bb8ffc800301dc11f874d0f8a1bf41608001010d108e14580d306ba0aea160c077034a0b040ac441ba63a1d1a0b7c16f1e520bbe849813f2225024e03d824b0125094603a82ee82df05bc20d412b87aa4d2409585530e1e094419f43d58aa2153ca06833e82df0a540b782ed20aa41fc75a907d00ea08a406781d1047e1d1c4078757285e418a0b7c16f1d8e415409f90c282df0a5402c8075034a0f540e8823f0e921d1c3fe880f0e721dbc971833902de0d6c190441b9df641dc09f90f087bb01841ee43d5a0fa0bac78442ef82be0b06160823e85d704fc87d42c1a7da1c62128c7c50ee905be8e982291e3d027e097865f0ca6027c936816e813f04bc04f93bb083108162a48a9e813f1064173812f00f2502c99e820504a20b9c160812f053e1a6c1b483550152502c99e82f100f2001464b8cbf1936114c14781d105a2092c11d809f0e8d0b06102812f28164cf403c82c104a34fac12892e5049600146458c8f0572324c63d80e9007605d4063808702b61bdc4068714858300141754205825e0a7c34d836906aa02f4a05933d05e21a7468f8d171a324bc469d8d9708a60b041028b6e858304bca0583691a2e365c68c82af066a1aac354869d0d2609440c98cc702ea25a421c843724d5081603c869b1a420b0414786270c3e34d42d680d525ce0862097c2051c2204bc1028e0683830a2406492e3049e4f7a097c12f02a2197c329926d040a0c6496c81c10d560db41ea4205800a329c0e082ef27f61aac1b8812f24da001464f8c87191e0d7410280051936327c35586a7150e31ec13f824f14c90bbe097926d0cbe194c18f86ab03820dc419041c1814204bc0e0815125b20bbc9fd800519660bae64d86250bce33020e0c2ef27f604bc93680050d3632cc6478c87193601e40cf80570522189466084550bce32fc36082eb177618443f787c50e0e070405142eb88aa0a44002926d190e015c647819f00f20bac0518139018e32045438c7a85d71c143f6877305220014647819f05ce0d6c175833c883300146514415800a105c65942ef85de02821eac41708350bbe097926d0cbe194c18f82ee87a707c493142f180ae016468f42ef82a24b6493680050d3a1a6c64b8cb3190e0bb43128cc1082e2c2c175c6c1197d0ba60eb82ab0587017c1ea409f901e1c04051862f013d0966527823e847301fc932412f825e028210bc07f0d561a9c981824483ab028c9e387c283a7001464f4157800a32ca0aac705014504be355812f06e2001434e8c9f191e0ae425f4153800a322a097c005194e18940028cc1057234a465f40a1800a329a04fc005191e035465b4063818200840984007993600160aa8007042e05540a98081013e04bc04d80a1000e0014031869d0d36350c6a381571a8a0a941aa835904920d6c173802b03aa109a0abc09f000a351c6a182290d3a054c94180070a86196c329815725e6175498f4157825e026c050800700c61a6c0e9415382aa027c097809b0142001c002806300aa1a6c6a18d470452054c03f92e5054a0924125835506b2072c98b4153800a04bc04d80a1000e018c34d82eb03a63512097c15500c6054c003823902ae04ba11cc00700c6033406885b1281d04be0aa8153013e1a749418007000a015432d86531a86353c6a38229051204bc97985d508b216dc97588672759054e0aa800702a6085e03181578d360aa41ac82ff000a35220a9c0070cbe194c0a9815724da503c0b7d3e927ca0da418d4157819a001469f4153800e018c34e865f0ca61a6c0a9828506aa0d640ab807d24da05bc18d802706d209243c28d8682af) (q (ReplayFast.packedGroup 6 0x8a47768cb11d8e011c3fe880d047a1e4c0c4825484eb09dc13a86b8847b036c0c5930e8407024c06d87e081271f1c0ab80010fde02a4049822504523bb46588edb008e1f8c74b8793011606240c581fd0b4a1ae2049c00104fa024c76381451fd20ac409f905481271fbc13e87c702ae000404980c303a20a1c3fc80450562052c09f8d31215242ac11e906d0fbe092c39881890316080c84b803707de01bc376930b0fba0c9a101c4a70232009c10185a90d711fe60548145027e4e647e847ef8f8e074402c828700ee1f8411282291dda3b1c7a180470ffa066c06b880f0fdd1f863e381d104fa034c3fc8ec7028a3fa402287e08ff309f43e3800101261fe400a804525d2051409f8fd09027129c27c427d84fa430a049c7fd0f8e000404980ab0152036c7a180d30336074402c828700ee203c9c892ef0eba084c1739389069d024e00087c70ffa2034069804501251f8e09c87e2901f11347a3480d9d2e04e49cd8eb48fd31fa41a747fd8f8e1ff413e480587020f723fec2291db51fde00e81fa8fdf4e4498d87ee84fb1f1c0e88edb019e1fdc13e8f988ff7084c173834e8fef3b6c06787c700b20a1c03b80010fee3ff488682b10ff6418c05580a901b6068c89487fd05ce1bc497787f327211ff61589063034601641438077069e0d6c3f9941c8ff700043e38edb0fee3ff402287f9819e024e04987de8fef04ec831939b22191fd6023930e8fe7113489647f1a72e01ba3f7c09304751fb636d875e84ab095435c47e9855a1afa3f1d3991d691f76173821284fb093c3ee427984fa1ad413c47e181261f7211ec287049a08f23efc1d10fbb0a1c11e47d787be11ea3eac1b327291f3e02387cd81b64c3a3c9c7930d9e044c2d080f50cce0c0c19347c7a1e2000477d9189028a4054158813f20ed1e9606d93748e63011404b442b810e4f8411d432186020c821c3c6a5070b1db41b0433d870e0e14333425584ee4dd211ed3730475028e39887488003028c173823d00b20cf421591d921a246cc6fa8faf0522069403a81d1047e1d243a5936727464cb4a128219067e19dc8818175018e057400094010aa6095430686c31046148c381442b867a08f409780a3085646f43d291b88f5b1c143ac85688f4b3ea487d835d219e05d43e391430192376c1448f09045200c409f81450f4a41f480d814b0496017418482fd01de012c8e38113023214f424e819303b6199c19787ad04051f1e14482250f8b032401d82570f4910ae11e8289067a074411f93670eae10ac86b90c31f120d74063824f057d10ae11e80a305ce0744144833d047e1d249d18213045210ac79447c38e8e1c123dbc0ef02611ed620383da8f5b162445e802c8e770f7c27d454d81de512a19ec23d025e028c173833d23b243448d98df31e260a440e8823f0e921d2c9d1932d0426089c8a6804722061414810813f20fe03bc08c81130a7a062435c85a504ee07f219ec23d01461eb486791bd1e1201d40d290fb028a406c173813f20fa01148de835d019e08a46ed828900f60164097814b238e46e48e4833d0426072c0e691430f6a470c22b92df04961e2219ec35d0e764bbc985870b284a4e443aa833d089a108c2a691c50496072406d8171011d1eb611e828900b2028c173807703a21eb479490d7222608a4067813f033605143789093205e1cdc9779367272208ec1269163008a389403d812f0296487490f8457242a47b43dac0ef00ba0c2417e8119093a199c0ed838d00591eb60e8828905ce1eb41148edb1d8e0d7437e823f26ce1dba3d6c1d105120b9c378873726ce08fa18ec0e505810c5618a8659063908f605182e7219a464c8bb917f05221eb47d2824f047a1d2ca1286fd06ba43c23d6d0cd232606948bb829122fe028c1738efb21e20d7419c81450ede40549b38045047e08f4004824b27fe05c404b412b835a04aa000c29100011e960399326838301cc0e047a380b251223cfc05919e501ae228806a826b0a2409a46e180b61b82160c29105811e7622693f48f330a2ca17479780f2395a3cac05b27510d4e34a83528f27012c940478d9722492215cc00505711e2602581fa8d8b1a54362478581564c92037c05500dd17be34b85ee8bdb1a5c2f645eb8d2e17aa287c6990a1d056603a815884270164109423b80ee08ea0adc07502b5057e03a815e8797016c1e5408780e6021a1e4c05b07910f3e02d83ce879b016c1e6415d80ea057210cc0590431085602c8214847f01dc11f46c38d2a1b0a288c6990a2108f603b823c8f0720143fc4781900a1f7a3bfc8050f691dde40287928e8720143a14775900a1f52381c8150e051d4640a8750801f1ff400747318ffa1cc23b9c80d1bcd1b4e40686d28edb1e043bf47698f021da2390c7810e411d663e787cc8ea71f3c3db474d8f9e1eb23a3c7cf0f3d1cf63e787968e3f1f3c38f47398fe61fa2399c7f30fc11cbe3f9879c8e571fcc3ca47298fe61f5a36dc8210db51c6e41087e28e331ddc3f847178eee1f1a38ac7c50fdd1c463e287328e1f1fb43e1470b8fda1ca236bc80f0dad1c2640787828e0f203c39746a5903a1a92382c81b0d491c0e40986a48e03206435246ff902e1a92323c7fb0c8d1b6e3fa8646801f1b6c00746d78dae003a369c6d3001d1bf60d294448def0a9412446f180b2277a282c19b0a09) (ReplayFast.packedGroup 6 0x2e4606c9374962b16042cc4b0b88fe132c24a4adf8eb220a256bc5390d7104760788166822f047400a8116953f12142554a8787120f5a0bec72102f929f63ba87e694cb1a7435c4a4f8bfe1ae21dcc3310c021ae21d7c3af00320ee2508c04907060ec24f5c74d0e09277e28f856a93bb14d424284ac8dcb17cc37246418f4e1f4c2cb86410925271e24284b092d307ac16f490d8a9213542b548c3875212ca45ec2d5066e0bd244cc8030d19219e32282e0902f1e9c2a487c90ad1205616982e0902719bc347480f8b16162401647fd890a144a3fdc6570a250b3e16382ce8fe7187430d80c10fbb11e42bc47bd8c3a03023bdc77b06c11e76267860c8f271a94319868e8dfb1cbc3df46ed859a18c2372c07900ee16d2306d3cb0d1d174636f85cf8dca1ef22dac5830bdd154e15292c88a9b00540fd43ff87020ffc2e545038b6a16ea190c049261d0c76025820083530f2c0d4806e861319a410042fd8a76065a12ac25123ca0fc48ee425187ca0fac8f0412b835e03dc0b340ff82ce05ac07f85128003000409591771e1243ec0a2814b027e46e480d91c720fa03bc12882272286012c2a687dd065604641b588e084a30ac48de8295019a433c0cd807500b209547d4803110ce4724226825102650bbe376806e84ab03bc8e482b1237a0a5406690cf033601d402c8ddd1bb609548e282ef2386115c3b986ed05fa01bc01a87dd22850bf602283e50a05095602280d92392033422687730dda094403780350f26450a128c3df07de204c8e0423d80924dd2095c001061204ac0618251019a034406291291f3244340e882fd008a08f44618d73000a095498742fda18627747fe82fd1032444a17ec0e5020e0b02128cec702560c24000825105fa030c76d80c71cfa0114461823d1962055c12a88c31126023a17ec1d1063909460958edb01aa3d0a095c309051e016403b8001101e00140958d51218605140a5813f21a63fa486e905501de0ac486b90df033e094486d82ef21b2115c9c892ef11320a3c3ca862721c10bbe201940505fa16a2128d0d3028a3fa409f90550562435c0cf80ef21be0a3c02c807704a106d60d9813082570004184880f0c5e0a3c0e8805900ee04ac14f81b5015206640d98321027e422c48682ee86430a7c03b87f3221a0bbe9c88369102906d609583210f6e0a7c147805900ee205c0da813f2152422c48690ad06d21dcc3fd87a100da1e720dac29f221a0da41aa834f0c4a109a095c321051e016403b87fd025603bc0da921b2226487c128c44d0aca4e443b992ef0f4222f4036846e836b2264128412b864206d409542598b9e1744333412b8f6e04aa128c28f03a2016412c823f0e96509437e87f303721894306412b8ffa0a3c0e8805900ee0bbc12c890d01d204fc1768251025644b2190c62f00b2074414785531422277419087fd13be09644b481450fe71fcc894455394220d6c1b487fd13be27ac12c823f0e96509419d85530c4e271a508d029028a44324f5c35b0ffa277c12c823f0e96509419d89690aa703940a282510aa644b24b4c9692085277e8178145222527764ee9063028a3f424eec13b027e3ff2306c28f03a201640d28259047e1d243a593a3265a509410c815d067e154c3069240902b4c6c40a49c7a05e412482381a508b609624b4c44d208d2436854844d2159203e18480011db63b1c317880e912709c435c481b8a7a1ae2407cf1f1e86203c6bd8f28901f066c0e88059101e096218ecedb1d2e224c09c881b0639109e34286be861300046df90cd1b823bec02a90f1019a05140a5813f231240548d3907701de0ac48c991a9084e111c2268457234a467420194050b960bf617e8309071b0e341c58666884f43c40cd82590012073c47d913902e24dac21348fb80ee0a4497e425980ee0a4412c48f788be0f5a473c11911c314f40c948c384e64dd245ec6f111330b9ca02431d9e520c7474b48939d2e05cc76d487f8c361afa433c62f238921460138112908f0dac35c481d85ce4e52213c427103a3de40ba9062904318ac35c481d82e215347cf817521d1206e75a88191e3d205640a82d0903306cc14f836906020d3a40bc19b0346418a3fdc28f03a201dc02c935f27461fea40ac24b0475203615082d08ffb06940cd91128ff318b435c47ef8b02166a3f1c2d10fc302fc23d47df808a4c3a3eec0d9008e1e4a3e3c3310c020a023c9c26f26e9028e0e7823b014607d2049c3790791000604991d3012646e404990d30ffa024c0008f1f028a04fc814908b05d706cc3db40938002024c175442b806203142154093812600043e382890f261f7c8678f8903a21f747f482b120aa04fc76347dd81a605e401c87dc8fbf1f843ef8145027e406c158907c82b303a40ac47df851207443f180310fbd1f8e0a28f69056204fc7bc47e19e121f843f187e1005e07440cd807501a60a2402c8139028239f474b8f45049e00f411d8f3126ce129ca00811900520ec4204880f1e851f8e73e8eb500720ac474b47e183a20a2473e87df81a605d43eec24f08551e4e86187fd21f5024e000809305d73c4c17591028b53117c2e542eb828a04fc81082b120fd09f62e383dc84ef117c23d42038c521ae2049c00101263c24101901b05620bac83e425583121ae2101c14521f5024e0ab80010f8e024c06d8203044a)))) (q (q (ReplayFast.packedGroup 6 0x3d0e11488629e63089c4314f179e2e3a72794c0b50036496a78bc05d1b8337047eb4f138d161b6c3ff4f099d360f9c74c4e2d8abe38b277dc01b00221ae419781129ddb083c43442c183a20b0272bce570d7139962c185f30b3138b61ef80b9014e38b423d8e649cfb0fec39e88089ccb11b47a54e5f8c56396e35c836b0655395e0898e53865e0caa716c73b08da0f7c71683eb0172029c23d92429ca30174857813f225d0c762d3831c9c9f393c113822b235618bc8c04e4fa27645c4114862f22a138b6716846d00c2017c91a91a10c5e4794114886900c20174851869110121d6409f856e9c9b11ec91a4e4b8ec20b92722c19d21713906843813f221138fe1f291f49c7b06240474d978b4e365a71cce39218205dc7cb4e3982f205cc7c34a4f8cd2293a718c06100ba418409d8ffa9c5f19bc3614e2d89d6134c4744e298172007c2104357816e02d41b283569c4f0cbc1924e259002388e3b082de9c4338847428e6702ea3a0a710ce211cda05dc75f4e2182f205cc7354e1f803e004470dc5a3076506a614b82891e4e1894786400d9c023c72001c00d000606a270ac47f2555384619682cd06e938160308e051c1b0fa41f790349c0b01846e8ce9507c23a4a441c05d1ba10496441885c8243049409092fa9c030fa41f791f09bf7180c93d406580ca4bea6fbc2011beb180c35c4df38216126242ac2ed10a937c689b822b22f937ae030805f07ce0fcc77c4de79bce232426688de9bcf132c26f88c69bcb08941138f169bc7347416f4de1907206fc89142bda8820af26efc05f00ba3bfc83c813f21e537766ee88df09da231a6eec4d709b62322441c8d7041e220a6edc13f226137661e188648973018402e8f4d1d7612e479f4dd791ca2214107885e9bab3c8c0a08eac9ba3373c6e88e8f00ba374e09c8eac9ba301747698dcf9b9e04fc0a28fc89b9f3fd409d905c9b9b3adc09c8e989b93006c00881189b8b04fc8884dc1827604fc8014dbf80ba3aec77081391d3936f603091fe9b6b1d841704dab827e05147e9487583da07c443a4da78a6e1ae26d2c06100ba368e8448f1d027e442a6cec229044e451a6cbc011003a08026c8c05f00ba0d1418a4d8b8172029c23d4d8782162c2a66dc6b119b5360e14487a28dc31b8410a4d7f835e04c26bec37907c60f226bdc1cd1aef0a5c10a4d758232044c29e84aa8e9f006400f802500564934257473f88ce0f5a132c1df04ca1b4238cc6850d951c56285815e8c1f0a3c10c42b780b616dc03c85e703a20adc10a860f0e7d0ade15b823b0e9e183e38c860e856f0adc38a860e9ae70eb402585aa9ae307146b6c77b0d2135ae198819305fa03c492d4d6988ca0e3c21047bf8e721efa6b1c1070216261241fc107021620fa031c05d00c5358640087d30b2d357e30a86830d7d35762fe84409a9717e46a54d578c860b8a6aac39d19cf160c2cb46378c6e18e46734d518a7615e26a6c685068a1a4a6a5c39b0b2d352635a83709a8f17ac97686c29a8317f404284458e021cbc2224d158a3e15142874cdd866e0d82452c049012d21ee77a918507ca461a436d1752312179c8c8482f99b201c2105c76305bd01c6193886d10f63374058807b0026008c10e88591a82082c10788ab0bae22940ff81ef1dce3e74062906b00fa431c0409159115620bc43d80b1015e01c4176915306b2068c35d86151a2a45826a0c86d010201ec009807f004645d47d19189049e094c8bd91350c5e07fc2d3918b0852461269fc67f0b0a499a69ec3350dab1a0c36a48e180f601f44704d3b810201f429b85169a6b04a48474d338732333a16ec2dd0ccd34c663d856a8f3b19cc3ce46478c8e34be3a684929a5b14b43064d299fea3f840ba8f609a0714cc6814d2785c2348e3b4880b0d1d21de2fa88769a4301ec009807f004608041404d1f8b323476394876499b30cb403d807f059a336268cc2d5020e0b8268bc2d505c133f6197807b00fa33f268ac4551b311c5638a93909a273fbc0ba8f589a1b3dcc7bf82ed1f0505f60be86a49a1717f43064d098b061662681c08100fa145a67ec53b032533ee20b85ea99f3105c2874cf789c6120424a4ce3810201f429a8ce299e71a0494c4ced88fe134424a4ce7892a339617087af8ed21eba473c07b0042004c03e88e70319338e242851899bf004c01181fa99bb02bc01081368b7f16fc3334cdb86120a0266cc60104fd335638087290b2d3336009802304011ba6374868c999333246664cd38cea334a664ccc91fee05dc7c94ccd999a42f2669c2f50d1e1ba6374880a8a2315142884ccf93d6124a666cfe302f23e0a664c17302ea3d8a663c1771f351cd639a83c899830a8c0ef821e997f0a7465b425d94460e6c50741e78ec21c0c12e82e483cb07940f3866699771eec3e4856a996f075c10f4cb38f4a0cc498746d380b207343694cb180f2114c3b94caf8192034c73645678ac6159c7a54cab808a03641319374994f107c28a84a30ae613f2651d02b07de409264fc46707b5326e07481a300ae50049af93490dae4e8c1e28218903f207c3ff4c97a4c21a32649c42f191f10a47b24c8ba796493a643c289051a405a640c04b023105660d1815898f71d643824c5b855208725ebc60126e9106e2c686870ccd0aee14382bb08364f225d5c1af01ee04da543c463150d) (q (ReplayFast.packedGroup 6 0x21c602e88711d02394c6f5487190e21adc35886ab0d6a004400e81fb24f20caa438c4c10d6e15e422b80a7002232cc35b8579112618bc05b801d1d1a3b9473a8ddf10e2090c7f448938d6e1aac35a80d305123fdc0908e931cf23ba4782803b1d85048605a805300360de443883311bd6059c7438e671d06073402180730242326a3ebc0690ac60c74128806100be01742d88c951df23bd47538e891dee13041f08efd0ae61f5c35a8ddf11be38f47d488711fee3bca3ebc05f192a16c4101406980c2017c02e80690fae41d409f90ee8faf224c01b8069063a234c6ec87d70ae635bc6ee8de69bd7006c00881129bcf0174030813f211137762b9806100ba37746f0c13f1f9d3776002801b00223e9472b4d6f800a02dc03080530036004400e8ffb221635bc46f86b921ce377c11381131c7a3ea40b88e271f2e440412182e7038243e23ebc0b91bb2029c3eb4dd991260fbc034805d00c2428409f912091bf006c008801d02320cac3c484a524f1234e18e83df0c521acc2bc84fa9127158c034806100ba425409f911690cb201c348406987be094418e856307ca0fa4432889309f212947d28457000a017c02e806d00d2234c84c90730c463f247a3909f20be3ddc14b85b703420c9403982e70f3d234e0368de104a1224e1f2856300ba3902432c05d1f9a04fc7fc456387be007c00883b30ac621942eb806d1bb2217a432c31d07be13ec008801f0762129c251856304a2017474084c110ca15e242dc05d034206ac751484f816e029c423889305a1158e18e8f8300c201747b98e948ac31da417244b7803e004425183b0863b15841ef801f0036004418e853b0a720ec42b1811b096d159e339868e8ac7006c008811b00c2158c74a83f12069158e1f583e31d250c766c5831c896f018474d903f07ca40e2254c1bf0ae10c762b0825100c2007442d8563063a159c6f584a9246a448c1f785651e624892254c3df00c201746f383f107e6488c85084a9096e234a18ec56307be0c746f383eb07ce12d41f188d309523cca18ec05f00ba007442783e507d248a48d590af063a13048b8822710bd158e00d80110a7614e408a456184a2158c7bd8e1b0ac2237c2ba884e91bf0f7c2ba8ddc8ac3018402e8f3b1e7a3acc2b084b70aea237a70dc06100ba39446f58f1707e642848f184b71c353c5e030805d214604fc8914e5187d60fa47284f09a5661a3270dc22910bd362e1ef8d8a90cb017c74480611d2a007c008862307663a7c2eb8f168ac7158c317885b80c2216c432903f07e640f2432c3eb07d2412a42dc0611e123a522b1c251003a21947bd8e1b0aea406c42d8567109e12d41f388df0ac63b7242dc05f00ba216c1f583e9215e393c6f0c4c110bd216e1b580b7014e01846f58f79044e0b4442f885b10c60cc42698de09ef70f7c05c80a70aee11ea78bc5b711c9386e03090151c360fac726c3e92411386e8fe8ca987e647ea432c3df00c221941da8ca90c5e386c1f483e507d648a270dce4307de38ca432cf9f1041213e02e8edf1e923ae42b284c111bd159e030805d1db23cf42b38eb3096e237a128c3df1e2e09447268fe11fa60f941f58865109e18bc2be48659f3a48b2427c2511c9a15f47268fe11fa60fac1f2805d109e446c09f909a8f4707443d1484f9e2e39347f08fd307d6386c02f805d003a21948409079063a08a48378ddf1c7a3dec12b884e9bbf006c0088331022521967268fe11fa60fac432813f220921967268fe11fa60fac6ef8e4d1fc23f4c1148864a04334742ce486587d60f7c00f80110766188c2eb88650b6e04fc8994e1b87be0f941f590252042386a812c3b51c75408600282029c370fac1f283e9000a0f7c00f80111caa48a470d86b8a03709b43c44fd39fc2094478b8e4d07be018491c83f11fa6489a80bc81f276d40560308f1d1e460f9c7904fe184a23c5c7268fe09e8f029c0088f469c7b029c0088e3ca0074e8c10a4ca980c232e465683e319513fde05b801d0496090c7fb8e6f049a39ca7fed3771a2d3fde12782571dc53fa61298f00876b007c008866b0cd20ed27f0c3df00c23d3479f83e31e6e3f4e2bb8f9d803e004425483b09c9b094478b8e4d1f3a15cc7928609197a0cac7e4c6291df53e767268f171f3a3d2c1f08f831e6d3d0e1ef8f429f5f50ac0034fa5803600447d24f05816e006c008801d1b92044c253833104863c12761c1d1051e01dc02e801b00220464089866b094e1ae475881831c4e3b0c1738c9a9f5302dc053801b00220b447cf8efb1f4b19ac08c4f9f8172017c00f850d013f027c0ab4f9d9c9a018479f4e4d9c9a0f94030805d214a04fc8924e4d9c9a3c5a7c3d11707d244627c1c4a71b913d0e00f80110761393600d8011259a017484e813f2239094639d82509c5b089c8ad42519c9a38b478b8f4307d20fac7ce82509e873e1c7a6425187ca0fa402f9229233618bc7a1825090e70cc44394e4d8e7601847268f871e7939367c183df0172029c0308f87244a0fbc7264f839c5a24047c18f169f3b017c00e831d1c9e218a7ccc63905c13e1e7168f8712013e4e4008f898ec2345a7c1cf831f0f136446f4f8387be02e4053847b003e00441d884a71bd6018400e8f3d1e630c747988f789bd7018402f91a11bd6467a7bcd16b07e645a27b9cfcf027e3fea7a3ccb30405) (ReplayFast.packedGroup 6 0x15b20f0c1e10e752c2e07b8d7e926f149c58548df81b632ca3c2c0d90f09216e03a869d00f2354c9418d4f00ee35149fd8d432766356432d865310b5224e34e816d005205ac05e8509036204ba439c0610bc6326c30441a98b8606a2133c2a504cd21c69be8421090a0e0c258485d8056108242dc5b70baa22a2427c4b11093040c172482d821633b22e7c5cf173920861a287188faf0a7411147c5804e0054100473b85f60882396c1d704411b8640492b68007033c00146d181b60252001c0030dc1183e0e8860e8cfb012c08d464d899e11fc26346299bba331c86245a38a7212b22b9c67d0ce619e463b41419b9e3ab46e781411da5158e29984b7890a1452213c58f00590f3e337872c877f171c39f43bd83be1b421dccdf10452158a1dac355084e0d3a18ec0f725d1085610a81ed03e224da10ac91303e6248a109c53b077106a632a864d0cb619840f1829d043d05363838736827b134426b84dd1819039e2fc8596819319c42c08d610d19026e2fc9262807f16dc6bb403d80ba00fc06481a9007a026c1f580b9828a419a04dc05d00be3ae475383e707c63adc758862f1d563aec25a8d971d4a089442f403f80ba03240d4803f0136039c751805d0a860f7c05c80a7003e00441f2814d08f6168c09e40e7807a0514064805d1906026c01f854303520f7c6c5813d1d6e12dc23688211d56017402f8ea707be007c00883b30b4e3a941128862813700fc06481a907be02e4053809b07260f9423d8dd8813700fc02e80c9035200f41ef80b9014e026c7518eb101ce11ec75b40e78192017446f803d08da365c75280e71d56084c73486290fee3a8419881731091084e236803d02f2095c43987d681cf1adc35886b500ba150c427831d1cd20cc40bc88488137017408183e91b160efa01fc0c911be06a401e803f0136039a0a6c05d076a34aa04dc3e500660f7c0a68145013601742a180b500be006c82f905920d21f143178d97034e3dd482d905720a208a40b38171042505361f2803300ba150c1ef805f00a6051482f905920d21f1431784571eea416c03980c50512500437c8d9720ae041c43840e7807e017406485430352320c073857310ba379c734805d019200fc0d48ebb10b6115c751803d0072031c0bc814c8383142c75a414d80ba017c75380530c5e3aac14494010df221c40438ea504960f3a073c3df0d6a387c449403f81921cec02e81a9027a00fc6cb8ea4807f0174064873b1d6e0f7c46f8543035204f41da81c1007a397c75580d70896017c75384c900a600fc0e6822510d220b442f828907860ef43398d83042a1a2c39b87ff10121b5c3d8871301ce05340d084c48e7706a4064805d007a040c1f483bf9b56419209ec05d1bb20f941f49098819300f409d80c9027a00f40d4810302720efc39d471787c23d2a1dfc3df09f214e425884850172007c77084c111ba3ca475f850b0a123b6a064c03d027204f401e81a911be0efc06443578a42120424940c98a9e0f7c1da80e3020602e4053813b1dba387c3e2862f1cda3b44657847b00be3b3c14480730a9e014c2af85731b7e06ac22b84c101924d2438b82e705da156c76a86bb06ad1cb692c86c2877f00f409c83df027a0efc27d45a387620ecc25185a30d710efe1df81a907be07041f483b5014e007c008854f1cda0ecc9ba930f0b4649a21dfc1a9027a00f407188df00723d0c25183df003e00442a783b30b46164403983e907be0ed402f8ecf0b4e396c7668ed1039a0a24112825703ea1cb498586d3077e085263dcc7b0ae1381618182f90ccd15ce2b986b89bd707ec2d54de780ea01cc03b80b7016a006c00e885d1cd639cc121833102cd2176053801119651f161da87c49073217408688389bbf123c333413d807a04ec09e4ddd82f205cc7c5413d807a04f401e81391dbd35be32b8665063d237e01e81031105234e20c86b88f8b387c05c80a7002211ec65981c10d71084e0e682890f8a21c41ad86fb2746084c173832490e3095c04347f7814e00449ba41a9807a06a43fb81031c611fde0d4814500791f5e23688488c5302d400d818502cd158e113914a879f00443fb431d816e029c42382d084a301dc0e886d68383007c0088539076106a6030803d00ba3acc09c8ed88243198425840699dae3b741f08ed8807b0c7439d80690ac60c7412880610fae00f40d48ed91dae0704090862f1da1048602e8ea309823a1464d84571ade234c14486290d72237c6ee8ff7195e04820e0c3e11db90326039828901921af20d4c03d00d23b4a01ec7d700d2158c18e825100c2068401e841919423c7478d845707c20de47908573038206a47a38e768353014c03980c703521af20e0c0611e3a017475684c108ae1e3c1e785b70c463c9a01ec7d700d2158c18e80b700c2014c00e88d31ade21c42f18f2f1d2a379c73d803d1c0a1ad46ef88df1bd63ea477581711c4e3c4412182e7044a07047834e0580c2178c10185789bcf01842f18f470af137766ef8e3c90e30c742b180691ade18a44384d6f803600442b985390a7604546b74dd980ba3ac41f08eb690e3158c034831d11a6094464d87d710e21ae26b7ce051d31326e05c80b500ba007c00d869d0a86143496084c105722372469c01b002219ac08c8c7c8c531acc3148578912701742a18c831d620f8475b85730405))) (q (ReplayFast.packedGroup 6 0x451e2fa91468a2312042884ab98bea17f455c46e18e9a1b826cbc6450c72365a8e1c6990d2e30028e0c6750ce22bc28d4c4e3235146f660784eb178d46e616a867505e546ce62784811819412e5ef8c6f18d630cc63483c30c0e48ea6a9c4f5181a30846a98c1c9ab3412c6ac84ef027a2fe2825d1b3209646a28d9cbf1181a13645e051a997be133461951a7a11a3c8c09f910e963f19bc33a8671163d469609883149bd700ac00c85891bd5467627d84aaa327135c553517f89ba13c45e5517d8d321a5c62e4b078d321a5c583479390161e4a8bbc63f0c72183257cc6730cea2be26aec38308411f0e3e18d5ca2e317d42fe8acea2d713542758bd2a2d3495462251638bea17f456651478bfa2ac276ac47d0c8a3b528a1c2d305bd44e60f682dea25f11f42554501a76e39e43ff92570a024252896c1031a4d44a62a484d5079d3b5676a84b0a24707ac9bc511983b607ea88bc6950d32317a889c1ed2049424e34c90928e3b1de41b1417f8e3a05fa886c25705c944161c184249aff35fc319863f1a4d440e9db8e23a4c620043218e229bc718e46f14f4ba45648dc1f28f4aa203040c26490fb9ca61a4287cc581013543ce34a866f0bf243ca38ec71d0e421d8c352863f05c143ce294860c9a3b347458a50f183e62aba77dc5451df543be0f981f1139543a62918529189d439e2ee84faa1c3176c27d458f8d0e163c33350df81b218c286ec1f303e2274a86dc5510a8a30ca86cd0d9189e14944d550d98a3e14ac4d050d78cde435a4e4c1f31391435e3398c2c988319c43398c40a1a7498434550d18a6a121425589dd0706433e02683b29133226480a501b8bfe406a6bfc60d0dfe18e46bf50638b0a418a546ca8d09b22a82866c1ed147d431e29885291355269629489a4a18b14c449049a58a622692861c5290a6226b2860c52918c91e063f387810b7542f629a8485009e012c258438f8bfe0e3a376c5ff26fa109422e84650dda0e3a84cc5f3213142be30086eca15b4ab43464c978be6325c67350a989062fe2697c5291cf11f661ce8c9b1a5e1f62851c47f185527060f981f1138142860858494a13b1da4925509b8742333a84cc58303e2166284bc6710c19425630386770d85424e2408cce9e270b54789464187421902845c551185d42066f8937ca0ff17d46a2507d8a42149c6285079821618da83bc5f90e0541ce042817ea0df378c58a506d9002041c7254ce599ca1262833c1f113a9418e1e184d90d1e201c39985b8a0bf16043389262a0af0b5433f86da9bb316143038dd89ca3347417247538eb21d4c3a6867908fe152472850558d0e0c6a828c76d121d412e26784e517953896712924ea0930b54824876505bd41262c187290b31406e1c7901aa0871afc30285eaa07f160c6b8503588d61814318502b808e025a814c1f3204b0b5416f45618ac21a9239cc7010e72405280dcfe1084135de34b85f51aed0e3e0158019071d3f8605f80ad1fc140562c286070bd53fde2c1869719a92b062fc85fd15813fa608186369fc30b446f8438f871e0e0c6f54fd38b5617741d84fcf89c23f360868636930714b42988529130525a616a89689f9306fc1c340e78742039a7d4c4e10c6d3a4e22e85748c6f18dc7494f9f8bea350a7cec6710d193e666918d169f2f043431b8f049f271b041af4f8b884237c622e8df09f071a5433785f927993dee0868ffc9ef311742104f778ece1da43a686a50c7a125a7bac5f901913dce342869290cf219c24b4eb19d62318a7a3c5f50c193d0e2fc860c9e631524698482b8d2e17d43814385870a20aa794c5f30e053c5e01e88c883bb07742cc4e2585aa3892783c6230d7d3c16729868e9cbf181c72f4bdd89de13c45ee4efb8a923092779c7e70eea339a468c03d11a13ba601e88cc8ef70cdc3bd48cb807a232a76dc0270052092405f85089b0702ec05e8d829db306c41aa4ed78052006408c41959902496c0ca4ed582060b82761c2d505c53ade08582e09d6b4fe434745b58be616d2758c4cb187136361958d8c9d4f1d343ec4d83849200ac28448259b0620925e7c4cf09ca2f3a749c68f1002353e3b087a71a9d3a1671286909cf31a546bb48998cde22643f34e778e061bfc40087631cdb3e643464e6b8aa230c2734c1bf02fd27ae4f584969cbf15441e1923c9947328c7474e5b8ebe0b7a72bc5450a922fba729ce4b100134562408d149ca3124c26183e10ad13906086899e9aa72f1460c8d5317f138f66308c7717da311c1e18541247138d632088009c63151471a4e2798d6151462e4e1f8032080270dc6490d7137c623286309bcf0b2c1414ddda5161a4240fc81f0d1d37661e185b89b2f4aec2494d8b8ed20b826c3cf93249d1dee3bd924e9b07200c9db4d7f8ec60b826bbc70327ad35c633792629ad712646b0c7af05c9231601e88c49ab3137c27084cb17a135565bb860716f9354e303929a9a9f219c24a4d458d2a19bc3064d43a7961a426a0c3231c2d31ee0df8c7a9a5721cc77d42b7850e0ada67bc53b1ad533b62988d4099b713bc6b848fb834a23ea663c6ad19b50cfe148833e80d703440354135819e04d2326c6730c9932ce2938d8684a301641284caf8a4233da38ac1a70e29326e2f98d5497af036c5eb479985224f223cbc0d30f311e5622887968e770a4c3ca456d8a3e) (q (ReplayFast.packedGroup 6 0x13d46ac91c5234e4b646a9904b05be1d7c3dc8d1525b546ce29b908098d3327c13b86308c8f47148d386471d0a4c72596cb29164e2cbc59687ab1669191e88b92e91d0a31ac6348c0d236619dc32352e99d0a0b7c99d87650e5611b41fa51a7a5d24c6474291a6a6a716dc5285351943211b45214b918bae2e4299dcbc517d24cec5ec534f8d0e4ce433352fda5fa2cda98fcb7b0a922d923a8c68f10021d4459c82b50bfa097a5f3cbc717d62f9c5f085270d2e17dc84b8beca39b07b498f4ba3856a2e8c5a34d9da36e454c12691cc9207240c7738d9d22694d36277917e94a712149754a1b948a28d450d8b9314a508b60f6822c981f13ac59d4c05980a303a9a5c31b268f03ec3334ba383da2e8a51eca2b06ae28f29a0c0ab01520d5294bd3030c61453e0f689fe9747453c8a583e91dc92e460248ba317224d02554ca9313aa2b2c94b8aa8a68b061435c533985b24ce295fd2bf0d714d065d18d470bfe4d043184d4780921e92564ca730c0e29d2414ca79105235545668607159120a634a83cf159a2b243618abb22c6161433b88291a8d4d065d1804926ea4c0e05580ad0c3d2a265448296957b2aec2a28ab2956b2af455a85411551240e48193029747169c5d1533b8bea424a99cc2db00590ade0d082b6a66f0aac10f52bfa57e04ba990cbc717c22fac5f685270bea1e4a361c6c30cee2e1a414c8290eb2495c2948569085a20428d3cc7917da48dc9904ba3866217fc33491a714220e0c29e8a6508492e865d08ba3174a17d444c5335a5760cac20c51a7a34e14f419885ff0cd20cac46953318a7a121428c818113b94cbe0e292658a5249926e2cf251b8a423a932c46d0ae1469e02483310bfe19a41d8802b24ca4cac13d91a704924aec152812ea6570b1c10f809f0d71469e02483b100560cc413d8249017613f49438d5902620cac8d352e7a1b6412c72bc54918552ff672b8bfca4cb14ec97351a9a31a457486ac2271e450a5e8d49265181901ae9049205231a47bc8fe8f23241e435414b85b7034a01aa993c27b0c621f841244d55a76e0f3c40487591aaa14a49938568a65317d45c64c5198da105c6284bb788f618c2375c69526522ee45d88bb7212a14a42fa86eaa6530f3c599cb350c0e2cca6aacd5516f14c9e34a866f0c1a11b42fa8b44a64b2e2c3038b86a64317d423684448f5717d43d549038456089477a48f9920623e42a088eca63f29645158a53147a042c33893c2a623120c2a892aaa61b14f4926802d021e12b28ded311261a46f298cce8526314b069608b7c9c7b38f4637531d96ae0e645a3531997da0e6461053178cca0c5a98acb3f0aa22cf2988cbed1842137c637530d89ca13845f0530ba3de47541ae910e97fb2fc42a88bfca60745ec6ce8f0ca5ff013408c52fd866e2b7297bcb5716e22dec9248b46a5e7148c59640f381e603d433352f1807a2252976d25b03194bae29b8512a5832d249608b58913f227c2a48896a5cf062c97352e99d0a31ba973c4f51ab20cac96152e38d12199a970cc0325b72f64960c46d25814b6616f876910164b3296bca43041e31a296ac0c1011633da967c6731469469619591a4a59b1a349db8c409a5b133c69652c39e46443c0a2902ca5830e6426f9228a57714ec35c4825904a38ba95bc08b04fd4ad6198808b059609fa5f7c4e917dd4ab62458420952b13a454a4bef89ba2fba954d2a909ce13445e84a9589ba2fda544ca8909ca133c5454a89952a13645444bcf979e2f0c26c8bf6a5532fe426d8bc4a547148c37f51738b06352a881c1f3220530fe33b8c3ea2df45148b785e722e54a6e2c185eaa50b1544942529982524232949c5230c194a3e34a8697183d4a162419292a5030ad48a8527d8a4614b460152618a761fcc35f50a9890242a2897c53d0959426e26e8c2ea0fb040c2564de381ca4ffa2c6cde30b31109e2c68426a0cf15445504f13872644ba2cdc5fb0b35207e337881e90cb21942cc459b83e61bfc3ba876305ca0b7c08186430b3612c23d7c5f30f5d174626a85d09de717ec2f98acc8f3b14b43ce48658e52219275bcef30bd9342633a8f1299671a5c2f9909a8f5f1a2c9308d08892f1ebc24b46fd8dfa1102607d07d181d28de2918a36995f0b5475b49c983e6419a3c1c1f113911a0616a86810f053016293851f180930b66168541195e2fea616cc2d1966301265dc51f09ae32ec5ce459b8726166a1c2c3850d8d08162a282048bdb160c2f6504983e24122105c64504151c3676a870ca4e71a6434b8c52a4d7083c2dd47bf8f7e17aa895c417088142ae0948aa2958317d45605045a08a42ac09c912aa4d306440c99267808a0462323c5850c8d49962768bc48ba319cc2e85263817a11ea92cc2a70d99494e07d9404a0a3071482886a48a03140444c524b838a34c240bc4df102e4a22924c39908da137c9518356a487191489c52418906150494a523d809e4b0c1d8523b804e00ac24748238e06208c36152378d2a1a5c63c522d87324a22657c10b195d1d260e7800f0e924f22915d1471a89487e2749078a4371eec288521585aa0bd28e2c52d23891eae240841709be0e64236849308821cbc3d551e58cea4f328ecc5fd0bea298a8e4c5fd0bea2a628e3c01700560ec28e2c5290a462ff25e0c5291781445e34b91168f271e4c3b4917705bd) (ReplayFast.packedGroup 6 0x1cec82285e71c4e38c42b2451186d20cd4212835b266e0adc15680bd06b213d41738511175a2e8a288c6050d8a2e8215fd1511dde04d489d423b86b60dc431281a9064e0b9c11d8297a37a2a243b38296847713f411d8355057e445c53285111422453c2b94511a22e15949db88010f7619bc148860d2392451c31b8de30a2115ce5598a9b157a15ca508cabb03da290a3abcac914da151441245659572351215fcf2d222a0514818423ba28a44ec8b7900f219208ec8b240e98bfe0cbc1ad81710cd21ae432d84190b562844097836903a6153c9bd82bf0322054c158819b0a8603a42b2855f03921c9498482b902b51b9e9728fae8acb341c2b242bf942204bc94392f484a300bc197835b0bfe19a40239403057e14ec95d85a70a9e106400385d704a201dc0c0815303360c9c640802701de07ec2a1824b059a015c0e98371050e4dec36c834126250afe2d3802f065e17fc33482bf03161ae427e85659ab217a215fc5d7005e0cbc33486e704a21aa415f82cd1c220dc42d08e05064d0dee05f82ad08f642ba15fc5ff0ac90946a018047065e0d6c2ff86690d721a742f08419000e141c0208c2d03f6092c16686ed03a604bc0ab828726660dec2d8819126f64bd415f80e104a21d5a616c32f03222ff601580270d3a496c97a80bd1723143409746e78bae00bc19785ff0cd2197435c85370aca022c70894030dda17fc2eb8565059a0dc419a86690cba1ae428e847d06b60c9c27e82e706824ccc5c891bd17462eb485782770dcd2eb68de84fd0c3e119c373c8c51c7a1a443738c2c974729145f08c5100da3d125c8c4fd059a175c1ad8b91052e2e84857827725ce23125d0c623118a436c9708c4e97234edc80b88010f4e35648508bfc8acb011c2b248298962195c3328489249a075c0dac31b036a0c5a017c829005e14f45c885ff0cd22e8c2588ba10cc216aa5d1c18926692e860238669105200bc29e8b910962197413a87a50af12cce29e919c919749348ce48298cd22e4401785ff105213ec29e84ab117b197435c4899890a4672414c02f0a7a2e440c484fb0965191e86d8c2b0a92313a2b9d249152111a629d8576805f00bc29d84f90aed05962b98c3e81134c74667406b8522378a017cd59005e232c0358b910bae059404443559e1640740a290fc856f0ab430f4165808e07ec0eb940303d614dc3d29375015a03649a0930308420f5c27a92c10a2e060423486eb02ca44cc82781451e9d0596360845b222a476c90c91bf232a0adc90e40899722175c035802f119617fc33485ab0b16191c33085370d3a059497585150112104c543842102c602fc1688355105213d445e8ba10a922ae45d78bb111322eb245ec32b261520a641481850dd6080c6aa8ba313fd191e33086470842117445e46478a6e1a749a2851888d313d4323931f276e202c3b68b2d166615242348b3c96672d3c74285fd0a5a45da234c4690a92243c4f94b2d94de152453548bd89ea4b02361cb3306a519ee33d88bc805f00bc023806b0bae17fc2b2c7a526ea028e06c9296805f00bc8e28b2c805f2e442eb806b1196365c05191c50b2217fc5c885d700d6232c2d5858b005e365a051c2af01b218941688d59017e0f5c27a80a3209615942a28e5681474edc6aa880b17fa1db47c98d53245d00be21282471bd618c406d87a508f600bc05f80bd06aa087c6ac86c3014613d432340a38d820cac8f691b7120636748a985e70526028a6f5c6051ab21b0e88b8deb22c6204492b931f0d8537ae6aa86c509ea2ff46a9911b06ba47826cbc06b180b46f4602911714cb45c46a18b8e91a3202c3b6835f14020ad453c48cb80d62e442ff8dea918b3d348e591e9026a46b23b3cbcf0bee39e239dd04f1e9e04ec8594647a26248841ae91e88acb471497b44698aca0b041ae92131e560f9490b42c19e2a477c1f291e284770394160406b9722175c2ff866904960cc4323806b0a764aec32d869d0b561094134826f257e055c09780070c62074c305835101320a1c47b85e705ce16c42f181d10e764da411d406b9ab21d9c2c58647011a01ec0358c69005a234446588c51dd23c5c2fa85271a8901ae3b385a10c8e1d9c212858b0cc61984046808b0662175c03d85ff0cd2299413d82c70c5e189499581a90316061c27a83d908d24bc401680c102020cac0d9806a94cb022c198826304920a9c99347679ab217fc5c885ab03ee191c04685d700f629943b34d15a3de4834360920e98d312340b24a6582ca1234978802c8ecf07ac8e280830ece4b648e28d971d091d9e8e291a70ece46ca0b2c53725d61454210816524ed1d3685490a31805191e19885ff0cd24cd46ac85ff0b122e442d5826f03d600a419885d7010631a43a6838907164bac1dd91c50c8e4b6c32291c50d2220043d38d151aaa0f6c5fe80bd092a496c08181908e9b19a42ff8b910bae16242d581eb04de31a41988a650e994ba60b185148e9b47143a692db238a365a96dd2d9236747149908c61184231bc3d58c789a2b47143b3474da38a020c68a847d0e993456041839126fa119422e8d1498d3022c041851d0a6e46cc634839108fa13d43a68d971c7a4b6698f92f69b2f1d9c6aa8bfd1b2e354e1cc93148ecf18e488b93290c191d368d38e8505be1d7c3b392570e9a4c94361931d09262ff268aca870826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c99a425181461d443f18251101a07b444c47518cde1a5453a8a6914d617d4696443f874e0f644e785fd0d22201c3958b891692280433881ed0ea21e4c21f8b66939f0cac55448d18786311a3c4cb59140217f42968788887f10fc92348c5878601b41fb4089811229da44cd3b710161db440387450cde3c14406885b856a243c105c1450465022634a8b5713fe17f429681ed0dfe082c04447e384a214b459440dd81ba2e3c8b887c31a8614a45be47c38d2e2e323c4c1ed0f251b9e34c8b728d870e9c24384b081bb175c06e437b8a52148c5b440dd8d2a028c06e82b394ee458c59b8b7b13fe14a482840e98d2a2e2c5b8841701d103761bd80dd0c162264159437b8d2a03741c9837b14ee1b9c5bd86c30826294a373c69517162dec5b884170d850dee06e86e714a60ace1bd82b28eaf27f44fd89f50bee14021bdc37b15722de45b4850116ed1b9e05185ff1fc23572361cb4708da17f429487c28abb1b048a9437b8bfa34ba14bc5fd0dfd03a65c585f710221c6c80a8b8681bb0a5c06e923722c60dec07492eb08fa02245ab437b8a5a14a4606423b8bfe08ea14bc0a3203506560ca86308103020414b42d185a246d47d8825322a10b46168824d04ae3eaa168cfa1049e4512159c75714dd09560e9812f0dce157206ec0a30d22201c39585d701ba17fc074878905662ce453c92eb09ea198424582550c460b4491e92c085a316ac1c9837b143509562eb80dd0bfe18c447b80a30d220acc59c8a7917ce1b0c3c480e9100e1cac3a292eb09ea198416881eb247a23441ae8a0104aa08ca168c5ff0b563f4c3f18017048d0ace3c485d701ba00bc1688d5509ea2cb4159880d056a3ec421b91e6901b14b44f842b39a8a0acc8e442d18146203430282d1079d20363c480e90c16145c06e85ff0c62028c40693410fc23b62406c4f5065634523c4c0dd0ea717fc6f887668d87202c3b688090eb2243c9328a448ae7058c2b9435f8096065a168cb2f0a922caa052c0a501620b42159c813101219bc34a860d0bee2de45a2875316c5037636180a3032a1d9c2eb82b301ba1e14157802f0d22201c405872b0eda0d7c3c48a7909ea4b043f1c393247a286c0f6916f17191e266aa86c109ea3efc922842f247d1e1614d82448dd71ae493881928d87028c2eb82b31672037437584f50d861b048998db924891d9e1c78420832b02fc0ca40e9a38a03a2305c53d0a76356429d853d0a6e1474074c5d701d108f6054926281d33014074860b1aaa1b0411e460ba2c62d5c98e909316e115ce06f80c086f707b494042bf81764be206ec0dd0fc50ace981880c84a317f46a24195815a0b42051c02f0bfe19a419780a30a764aec0c98197032a273ca2340a3865e0d6c01785ff0cd2028c29e86b90d3a094412582cd02c24c1c13f81f7025e4fec12493b31db6104c9418d8326b20a14305925b03a60284309845910b64e7c048933e84a317fc29e8194800f4b94159824f000d0656334832f0d72196c1bd82510b55028e197802f0bfe19a405182bf0d721a7412882cd260e09fc0978d831db60652128c32f0326065c5fe8788847b08f412842bf81460cbc01785ff0ae60b340fb82bf04fd15ce6ac85728e7702ac05f8bb68afb06c492d45738146153464080a30a9a14dc017818d24b606bc27e80b88a9b009c2a645659856105c62140a3865e00bc2ff866901461ae432d85ab06f721cc0c9819700fa2ff407889cf009a04bc14bc3830059094655c8e78847b0f3c2a291471cf1086610c8b4109ca2d3a10cc4e1181d06062128589070616aa074c219047a03a2051cd59005e06042ff832f02c214dc28e911722e2350c61080a318dd08f680b8545245508ee00b802b1fa506062ff802f065e058428e82190a3a14dc07481811a8a05448e48fe9031908662b28b7a830303a49db8d451002472490d914681d303a45b840b98172400474d813f1fa9058616682828173058405c8eb882c304e409d8ede814731e45f687ab18c101261938e10805f00bc19785ff0cd2028c29e86b90cb61a740c085ab00921bb409781610432157429e832f06d2074c373827b0a220a945fe927f03224cf425386d90c4615f20b0c02f0cd217fc19780a30a7a1ae434e81810dda00bc33485ff065e14f435c812f0cb616ac0248161043338443c2937482c300bc33485ff065e14f435c815700f204bc32d85ab074e15742eb835b06d2074c9bd86e70496022c13d851106f633045fe927f0b624cf417883d90512058499f4181805e19a42ff832f014614f435c8251047606043c28296830300bc33485ff065e14f435c854f0abe500c00380770cba0d6c0b883692666074c2d88cf126f601640e8823d03020ac4193933d05ce0d0436c81c90e4e1c8c9d187730432111c9ab4297808e38449ba4251805e19a42ff832f014614f435c8419047609440c884fb056234e2128c65d0a7a060411ec5a7096108ee33485ff065e14f435c869d0dda04ba074c54525ed028e017832f0bfe05c412885d701d214dc29d818b030e08ec02483b1005614442ff8d47014608f211dc51d0bfe175c2d585890b16144411d84f5052e4b0a288c2cd06ab09ec15fc6f706e108ee212851d048e08ec6ac8369048e10941ad85110c62036c23d80bf017a087c1ac82e7060213d41aa88c5057e15cc8e68ab48ae7) (ReplayFast.packedGroup 6 0x4442029c033064a01746e24033811e22dc350820d011e00cc1e9806506b619b402982f3106623741bf851f09f61a3c40f83cf10120a643ac856b0ad206dc0e1844f02aa1af4a12878f098a0b9c19c44c587be1a242d683cd064e36f2179c35b0cda495440f83cf0ffe0a643d885d10d0e0bcc94284c485e7017417988868ba3207c1e7829906b619b434482e7098a23cc30388f4898b4954404875925721ffc3d884830ba2131409193fe86ff018402f91ad247223344728687110a0dfc40f46a180ca15c627783d2841b0f4c03284ef04190dfe02f805d235a0bb485842f3864e34d2106c20d0066017400d8011023213dc8588f4d02764132108c5f10a521c0c34b888a824b14a4381408f80ca0f4c1bf80330cae023c108808f0cae02d4053801b0022059c28a86b30d6e14d4987866d10c20b547128d2703d620e40f6816110de043441d408f8d0a029c0088125065a0cbc04788790cda1a3c40487590ae215ac05a801b24b61ffc3d882d51a4e0bcc19a86a1108a210c24192948d43017c02e817302f234322b8c51f0a562112179c2d50cda1a3c3ff876b05ea20043b09382824b19b434186850d1e20243ac87ff024a0cd436485290ad621e43b582d505e60bd4453813f0a8f018479f85b71ea1049609286cc86ff1a0c1e984d50a8e2392092c62506e100ce1e9806500660dfc092454b821a345a2a3c03d118e19b42ee885f11c607c487c437f8d0a19b42a3837f025221821bfc88510860b541bf45478d0a151c2a588850a82221a2a5c129112d151e32b82119c524baa092c21102490dfe27788e684230dfc1e9403387a600cc108837f8a9222da108c033024b227c476403380ca19b434186850066221416a8dd70dd20bda019c6850d061aec1e980650cda13542a585410a8e00cc44488f305aa159c66988010ffe1d843b582f7024a11fc10688d6824b0d6c09282950f6200f426386db06fe0f2c3c594250675049614a805d190a0b7c19d8227039a400c3b8403387a6152c03284d50d760d6c336805d024a1a3c3ff88090ed61ec43ac84c70786218416a82f719a616cc10782111a121a846428d27067600cc3b8939700de0514068857090c31a1443c412587a61504342868300c2017c02e847f097641d4430820d02492186030805d00be41d43428887041e2182106c657041923362db83ce906b0174176908e8bb30f4c47c85490a8a2372106c535024f38a4289406580be0174474890500ca23f48384065920a21a401e88cd00ba004400e80651d5a2404113888d20d6083c10085d9120d0196474883507a6018402981290246049c44686871b22241c47f8209041a3c9403291fe920b21a401e88cd11d220d41e9806100a6004400e89110bb617744838905040207c4554820f04120834446868511fe048c093916d00ca3bc2554c06100be44dc260913c878f14f49484065878a0f1c033806492230c9c480c3d300c2017c02e86870d0a241c47f907b1d7642942db8229216a1894841484d87a6017400d8011109a044c0dd81071f8523fe488854911d11266297849891fb018402f91870982463a464c6630caa0c6a369cef50b6e3c72177c0350da60bba431c40d09610f4e4318901007a23242ee88fd155223fc2c086710bf20f4a554c03d0bb6232254fc603024304842d54a898ba64cda19fc1a5067d29e62f9929a8bdb17cc2f64a698d36293a532c5f319cd1f0e34a87c294a714d454f471d8d2e34fa12dc409194d079e529869f04b6079c38e4a538e061bfc3bc8763221a0d8a165c56915be4a7a162c2cb058a0302522c5330af1286e02692870229284627c8e1693eb13cc2bb49cf8a5a48b21d8c04d0761239e0838d268f7b186c3de48d386920d1c06048cb837e14ac2b54899a05a3c8c09d908c902f0a0c14082c504911f8e0458de68f5b01f403d81928f13149c40b4757a41a13048fe443f988a31b42a08c5e884b311c5f684cd18410b1e0a281391d550596337816485670cbc17e40a38a5a2f02017c5d7005d0226242848924b500be0448331014617fc334832b005e106495d402fa5e202240178331084a0acc0fb82c711ce07e429e88ca884b022419882c7005e14f41d385ff0cd2169c14082830d72330434e8425013d0b1e2eb80a30656022419885ff0cd20b1c469442b832e064c0788c80858f028c19580890662092c01785ff02e214dc29d843f03ee0b1c1308cbf0eae13f43128d5908551d5e212937d005232043ab443f866217fc21f4757817a4bb2215d1bb240a46347dd8f23241e0a3c0e885e708551d468c182271e31182e05e8501a6fa04ba21fc2510477162c11d42c784fe092405580bf054e2eda159c5ff05020a0c2d582c70b160922128c28105060b1c124420b8a921eb2074c4f11691022607480890992182c2bb40e9811203a45c7916b16f903a634a80a301d20aca0b7d193157503a69a680898bae022206ecdcf1da6374c747408981122e3c53c8789014602248b887c3171e05bc80d80dd0c1603a41c9843e82df2e245b98671252503a62428519030612c2044c0a3203602240b78a7714a62dc429180e882df028c80d808902de294c128881310161db440387450cde1d5c15a890f03da082c78242518bfa4bcc6a2416f94a629d45368a730bea1402044c2510111001e0e9800702dd037633485ff01ba)) (q (ReplayFast.packedGroup 6 0x5ec0cd81c90e461f0439286f926120f7c2838083056600c41f580870ac6107c0ac83110bfa066c7eb8fd108ae0bb20efc1270cd605ec02d835b018e049c2af819b03921c9437c87230a0e020c15980730a7219ac2bb85630992107c0ef8e9d2066411c0188451010e1dcc125826483bf016c1ad80c703360724391850700e6115c3b98285086e3a4414a829905223a2474f8e8b03be0b0a21bc41f06b6031c0cd81c90e461f0439286f90062021c12585fd04ca40bc176c50b086e26846a2855884cb0a2c14a829104ca174480883bd203105ee1ef93e30a0e031c039835b0abe3a0c7f3805500623fb40d0845703921c9439186f90ee6021c125856b06223f8c14a82911fb60ef47ee412785f6155c2d7817b07be0bb4093817102ea16340bc85390cd6126c3648311027e3f02188c1b30faa04c4180830d06160c4400a80292696167c1d946e9834206747eb46c982e21b1e0d8816b0bb2144a2abc5af05da049c0ba81790a723a0c0b881b10bb203fa17dc5390aed0bb629c856e8483079412041278b5e049c132c62f06e5049e0b881750b1a16bc29c866b0ba214e42bb866b0b5e05ec25383df27c609940b881750b1a05e41ad8b0b07be4f8c253849b0abe19ac36482ed024e1b1a176c3270bbe0bec18385c30ccd049e3508123024e0a2c02d819f018e01cc3b982ed0eaa3a04036879685db016c0cf81550e1e04fc74e8e8909820bb42ab934909fe4ff2364cb0b00fa0f7c9f1803d0a7219ac36183ad0b4e167c31183272672199c18386c7033e1a8402d81270246031c0398c87267e095c7e2813f1d0d1b1e748813f1f95049e22b81271d391a866f08e9484cb05c40ba858d02f2031c04180731fda3a0c6648fe70342115c02a806d04ca1dcc3aa85d10f2e3f7a132c28b052a0a447ef8fdb1fba099442345d186d61fe22c6c89302a505ee29c817b0adf129c2bb417b82f214e433585070d42168c279817b24f20214533417b8d42168c27984c90ba217c40bc817b02ea15bc3008d450b1a353430686750ce62b92350c539093615da2ecc45d1ab917463008085152116be29c85788b1b0214549457182ce15a600a85688adf31fc677813f161633aa091c123058e3a322b5cfc1027e3a0a15dc1cf049a0aea2b4c02907650a8e0ef82a304391556231838907b906a60d48cbf0b55063e300818e8a8f14cc28a45278556088a262c10b1b6912f67498512897312e431a858c8973388c34644b7821a14bc31b42bd819e0af403743d38a82277a1e2c53913e90dfe33085148677493425543398aaa0552179c733104d0bbe1969446842314c46a140038512000a099c05502650836153846510ba09220e3c1e30441070e03f807b04f2214a0dbc4571af90396072819b02b5048e0a2813f1f8d02de29a84b6816b1e9c3c840338066225a030c345064d00ce1e9806109ae04a4019806105ce0174193908c80cb180493d403380a61aec03084f700ca04a41738033016a017c02e832710d23ab41139070816b04a4426853d0cd621cc19786b905ce0174008801d064e41ac2d282008067018416a8053025213240198cd3011f0cd4349406582521324173803d07a6017c02e83251106417475690710206129c16a81c5036e070c84388bf006e49546698801052a1d8419d82e30ee2089c3f8406180a6023c1e9806500c202d4260832b1b4902d602e832b20b9023e6a6887880cb0714448406187a6017426b8061016a12e2030c05309ee22c433583d309ae21cc2b38673100220243ac92b900c220f429e8065065e084435c406587a60c94032887c80c320043b083d3007a018402f8d4d0246040c25388911062071404782e105ca3ad477090f5224a447416b822b06f20bba029c1c70066014c4588897016e13241e985670ffe495c030805f00ba0c9c45b85490d8e0f3c19a8605063e198c2ea88a6838f00cc02988b1112e02dc1e98327116e13242b387ff24ae20043b0867300c2017c02e86950a921b1c1e783350c0a0c7c16981c70b6e151c852813b05c1071e030805f00ba468c83d85af097a1b6a05bc4c907a6159c3ff9257038e02dc45b41c789920f4c45b85670ffe495c01e806100be01742a486c723fe463c19a88cd062a22242ed8880816f017c2a480b70d8d048e02e8dbf02463702093c13f1fad048e09d814520d1014e02988b68237149c7d440b7906a463a029c89f112e12e402e8053016b376c8584033806615c401988e900a7135c1e940338066014c05a88bf07a607141959110816b014c474805307a623fc34280330d06241c191888d016e02d4030805f00ba046c844918705da0d3c091411b80be01742608eed20e1014e019811b117600cc08d805307a619b42a488c10d0a21f419282d5225a220a08dc0530236049c33683d30d1e202c3b6803300be01740e292a506c60c9476990ed20ba08a442a41278d0a176208dc05d0036004409385350a6e046c27b80b8824f195c093412380c2017484284c123d5023e405876d10121d640e3856f01ae0d8a029c03300ba014c1928dc480a7014c05a803300be006c40f83352349014e0198053011e0c944418053011e19b40818f991109023e34288ec80a700cc1e9866d00c2017c02e80530d0e1a1448588c1106e071401e906921ea44947708eb502460f1409d8229019e0bbc87d4065838a) (q (ReplayFast.packedGroup 6 0xe2e20383ff0b9613ec27c838b121714e425847b58b5a16dc3da8f66920f116c7b74901860a2402482c62f1ed5240610e8027280923fe14488fd8c4a3d7a47cc0f9268d23d67ab813f1ccd23ce7b485551ecd23be226926e91db10147b5419f833e0a2c3b948e980ee0a449af44498892113c7b38f691ee2171c2aa48e786f23d92068c0d100dd238e1828f608f470bfc7b045c580ee1e8a211c2291ccd0416211835d033e04122dfc5c50b7d2376198808b032d235643f80c0919b233479a83e9245123361f083e51e911c1e34b8706918f13a42778c06824f049c69448c196620cdc56c4143a21e3b4c0a1905c917f4bf45c748bba49e2c7241dc107021624ba41ac53725d11c1e34c8b6e8df71bec89f828b22811bee14382912291174e2338a890ba600ac1ee4147906a0b3419581468df320ec72a4147828e173635783cd8c5e15e20a3c3cd117619ac1669267118e051c70b866b09ed0f3638380d10df2180435888c1006a19ac166824b065623d445f80870df64d6c9cb806f044e36b431288d50b9a38742d685db1c16113c46e83cd09ba284245fc171117d1c1e166832b11c51be646086690cd6092c1ef862f0c4a177c2d688e719c2397437c8dc30b9a390c1f288cc8df303141ef80350cd219ac11381cd1af61cdc37c8707010e07d40b8810707360ebc08b8d0491cf0f7c33582cd07e60cac50848c191ce0b3447a88ed11ce23a413088c1059a23bc21e88f891db239c4748261118219a433588ed11ce0b3447988f58656335a479c8e711d2098446082cd11e623d421a88f98656382247ac32b1c1d23ce7bc832b1c2523be334866b11db013c1db48e9859a3632473c2cd04de363245dc2cd065620d445d80ef1a4a239609f8d6491c718bc70948bb906a0b3445d48dd8cd22f940f88a18918f0cac67f4835859a231a0a4c669106a05242678c6303e2290a41ac6690cd6132c26a883491af119c1ee48d5998232fc14048cd875e38da463c32b194123060158019198d22fe335811711770cac6b2814519fd22de085898681fb03f40b344c38906130a458c10d1cd918a634b88ae892b11fc2678494839318a40e448418a6214b442048a7820e35fa44fc53b10a5226e29c84f31185225e34c889a911b148c29488ee8f8f01ec03f87c6911713cc2d147bf8a5a148c46a450f882e17d43df850e911314ac7e448879a263f620bbcf8d216e05dc7f7425782ee3e3a127c7612049070671c81c0849b095c1278e6f049a39d2127c24f04a63b92440c52b18f5095e7398ee304ae3c0243ece53276d21be29e832f14d121a634b85f50a621c0a430c5f32091217e5328c970fb618e46c5485da1a6299242ac6a30d8d214e34d86b8909b21345b4852b12b12136292851f12b52116294853112b5210e14080d9261d20f62958702904f19a4413483b87d2391a41cc5f9097120de06880cf1bf120d660981f1145120ce33a9377204920c687790cd156d209e13781fc903f190c16f41498cd219ac60381f11441051e0a481471919206e9e58f9c8d9317ec36447f18b0233523e0c5f31fed1e462778c088f17042c4c547718cfe49aa3adc08b05051c9e33587258662206a391c34d02611c2e33586e9862e0c6c0d9934b02611b260f984b88d8f07c425c45d180aa1742350c6ab0d4e09ec12a45d180ae016c759458d8346066c751456f8cde17ec881456b8cd61a7429a86b88aaf151471745078ce6150494641698a6614ec0b4433b8a7a0cea282c0470f4910de3378c96883f326c27290d2860701342554159890633e2093c303024e05621bec0f101ea1452188c53d09610c0e0bc815885db05e40b98f7e858f195c98b4265854e092212dc45f07b509064698692846f14bc38141df83be05dc0b98f9483bf3e140bc90be838307047b3417b82f63d6a0e4cf6d1fd605d480041c19ff605d47f3417b9fb605d47f841599f2205cc7c0412782ee42ea082c1c90e161d6a072cdd5029604fc84640c78446087c18381e2810703cc089400f8a7215bc0074039865e064a007c5390aee126c2798159018e049c04182b30072157c1ad813902f601cc29c866b0af24f8c0078ebb0a863acc06e81a100b6115c0e487250e464c2437c87c10ee6021c0728ea1020a0704757828b0ba2048a0e0c1b101fd041612581a10a86107c2e884ff058e1564145824f0d763abc754855306060902072cebb02a2039412d81c0801f13cc29c857927c6126c0ac80c7024e157c1ad8b0b04b6003c0cd81c90e4a4c24282400f818e2c2c0ac817b0072049c039835b0abe3b2c7628ec70342016c1be81c90e4e1c9439186f91962021c142824b020a003c0e5823704863b020bdc14502b314e42bc812701060acc0ac85390aee13cc4a9415988d6031c04182b3024e0d6c1c985390abe19ac0ac8b0b05f6132424d817b0dd207240ef87231d023a743e084570982156c4cb866f1cfa1a3a0efc17b0062016c5858507018e01cc1ad81c90e4a1c8c37c8087049604fc7eb84570d8e1dcc1328fca82f72c2c1ef93e30d4105661ef93e3018e020c159812706b614e42af866b02f6066c0e487250e461be43e081591d2a00c404385fd0aee158c82084c9083e40ec22982ec82b30d6c06381270abe19ac0bd819b03921c9498481590ac63a7420f8e970a1605720acc1df06b6031c093855f0cd6) (ReplayFast.packedGroup 6 0x13c426e84e9177d16fe107812905ed027618c831b055202722d4d0ed20e204fc77a45638b02039a28dc1f10e021a9439487690a3515662fd81f30fa61d8428dc81f0b3113fe36389ee89c707f4100860119a1118e23f86732579117e083810b12cd1166289816c88ab0e342e5425d84ba11541cc8a1488ab0e8412e4451820e22da227c7e90d250d3e0d982a9069d112622e850884ef101413b44238dfe18ec2cb415b865a056a200c0450f990e2e2008c470a7214d45c684010716318420b8c6f0a8206ec65d4401871614d429c840118da317c0dd84230f96200c8b4442389920f4c6224401871617d428e84c9114d0e2e4dc8539137614d44d18417135a0e2c4cc43ff8bfa17e455643dd8c8e31ba1c5c4d50ce6173a1b6c36d07163b4411390ea871708ac1128ece86db4394766822921c50b0e3e987611aae1662153d0d7054e19b435f42ab86620642153d0d70ce619c430a8c26854300a400c8112827b04f414784e909de2fc214dc4e90f210a3e09e8c33027a138c5fc414182822262142d0150b0a1e0212cc2cd06d908fe46683ef1e79056629185f5082e1bf40ac414381ca050a10ec4850cde277425884c9072621720f7c6030b55078e0f889f683a313ec25641bda6ea06320ccc47f074214b4249415f85aa1314400925482b718042b541558cc6195418b40fb865e0dc207bc7a500323de201fc03f120d03862e38c9e81a3089c0e6803501a207d438886f2813b078c10f403f807e0e2a033c06d046500fe4838029007e3dc403381bd013a00fc7b882ab1eb603841538f5d05423d7c21186f105ce0a3a070c09d007e3dc41558f5b00b203dc7aa82a11ebe24440ad80bf00ea0a1407080290e6e4e8c984935f02be11440cc4067807e3dc407d80f9198a330c2df403f82b6027407b8f5500ea03ec07c8285198a330c0aa8f5f053a07bc01f80670b823d9a033cf5b00b21164a008563120900fe0f78737013a05547af829d1eb6016407b8f5505363d740e8815b00ea0a141619401043a3d9c01f80671ccd087604e80bf00520f720f7c0f71eaa02740aa8f5f05363d7414e8f5b03a2056c05f828501c200a49b39309047e057c2f3819989fe14247b4415582aa3d6c7b08305051d0556211802902aa113c22c8f6b07ae3d9a0aac0591222056c04e80f71eaa01d407d80f9050a00a49c8875d25de05547b187971ead055605f82a51eba074401f81551ecd056e07b84491ea905566628cc302a9027607d80f900523314661815b013a3d9c0aac5c107b902760aa8f7104b2008400d819902b60304061809d1ec608747ad80f71eaa0a142db8459089201d43cf82e70fa9055601480f701f203ec0ad8021003606640608cc5198608747ad85bf03de030c02c8f5500ea0a140708f6f034e0554996840082b7056c12cc21d1eb602747b18e6704523d8440c8f5e82b70ffc7ae80f71eaa03ec0ad8f6708c6119c7b7851b1ed23dc428585e71471056e10e8f5b02b60ffc7ae844700b203dc7aa8075050a038412c8f7108ca3dbc7b481a702aa4cb438a4259888e03dc7aa828504b111260d38f6e84b33dbc2db81a70b89056e2b18f6b0f6a3d5a04ec0f71eaa038404e815b265a112423282591edd112607b8f550052056c99680e11ede100621082598e2a3da20f7cf6f08ae06f646b8f6682b700a407c80fb013a03dc7aa81a500ea0a1410e8f5b00b2056c0aa8f6f198a330c22684571ece0964476873e82b7006c01081990186158c06084611ed5027607b8f55034a038400d8021004e06647b881ef0186158c0608f6b08be11747b38f6f1ed21b04285809d0f361e541248f5c813b158c7b58f6f08ba3da4285809d265a1c3c0ad8559037a3d5a0f7cf7103de03dc7aa8075050a069410e8f5b00b20b0c9c892ef005211242db8f670aaa0f641eb8f690802323c7b54449843a3d6c013819904923d7440e860e8587116422a88f283df06640f78687272907be2d68f7101ee3d540d28335043a3d6c02c80fb01f20a1400a8027198a330c333858704923d740e882c30f3208fc12585e71ed211242e281ff1eb207bc7b786cb0d822e12224c029088e1082161c075050a03843a59367265a50040af845908aa13fc7b392831ed10876471821c851f06649ca421d804e0872142c28f050a009c10e828f05863dc414c87a285870a3c142802705850a3e7ad828f1eba0a141ffc02704910f5e20285a8871704c40ccce670332277c7b588ef1ece02f41f983ef07fe3db20ccc9df1ed6066447784488333399c7ab819900ea3d540d788e6833324047ad838b1ee223fc1c58f7113be3dac2b183d712023d6c0cc8c4b045223f22b1c0d51ead0f5e73385ad11de3d9c4ef8f6b017a158c1eb8a870702324c7b445638ac623bc2038f6691df277c7b589011eb601640cc88f51ea606cc0d78f631eaa3dbc7ab829500ea035473383e911dd27d61f0809293bf399c1c586231ee10ffe1ff8f649223034c7ab4901920e02ec4808f608f471e8c7b149079eae399c473c13f1ea51ed6069862f1ebd0e2e1c585639eda052c7ab438b9eae02ec09f8f531ec20e2c4808f5a871702f4483813f1ea60e2c7b380cd033201540d98f63053206bc7aa807502aa1c3c9af935b1ede1b043da856307be103447383ca8ac73dbc7aa8199017a13ec27c855f0ac61564285937d1ed1)))) (q (q (ReplayFast.packedGroup 6 0x2f961a180c097b72b5c3334bc785aa448a17dc4c905f50c261848bc697971ed42a2855117952de62948b4092e32de44b84bd583ca091a5e8cb4709ff2d0c2fc84ff16852f366af85de878f19ac1e34bc989ba2cf25e0c67309ba3d0a2f6c7d10e3617b25dfca7d095914964a98525167d25d6298852912e910be5df8bc1085e10a47d94bc1a3e610f47db4bbf9f72480c21a91f4976f15f43494bad81f601841ba4ba387262aa25d0cbe509ba2f32546c3931daa3422283c51f0a0d2a2e54684d515152e3686887fc97132eac0c844558cc2199422a46278c4e1b325bcc97b099e25ca5b4c67327992d9e06c8094867f17d41c3401180220cfa246c0110919122e008848a8f4700443d1479b80221e6a213c011084d235600888d4960700449a7480f8022203a120c01104810cee008833a858b004416248d38022234a3dec0110f7915ce0088572810300440404829802220a2575c01126192b7e008926095af004499c4ac980224b52167c011059d1fce00887f281830044060402d802200b253ec011249922c638186ff10021d8c45849058a5a487a416cd6110590d8e0dc836291f3151c956851690a71b4486f80948c5b004419785371a06354447c88530c5a11e423988d31a911fee3fd86be920300443428693069a498247cc0111a06193c324883524c1236632092ae912b07ac0b0487583e21604439c2d520ae396a42bc6150bbd211e1248265054a1b2a41fc41714f9207e06b92fa8fef0cb41ba462b875a35cc25843b7812e229402284b08613133c5e94199978a0e845f240e781ce3a9c0cc41cf920a240208ac697168900ee01d8253039e021c9f08798814f23e4098405f87ca4662029c6330c7a4af2008c01110ad00f68fe918d0b6e483a019c5f90629007e1978374802300f40088894803b17d467d401b844a3252008c03300a621cc23a801b065a0b3430086fd00220c2440f805f1aa220fa008c0530bba0cb405380110a764c3c39b401b8bba18ac23a85390a761fdc008801f076e00740ff801b022a20fc43a900b201a10f401f405f80be23644238e89044a3a32423c22704564042315cac915ae004400d8113003a07ec02988730bba18ac43a83c5107e33d4423900895af004400d8ac9022600740fd85dd10ea23641e2883e9593014c053801b00220f1408c937505650c26029832d10e6004400e83091bed271e2748fcc91b3017c8028e870452401a448c66b110b14e4429488387ca448243cc535138d014e19580528e3b17d49e643158d324a8a072c5f70e3901762fc87f080a7017400d801100a61244564405380ba006c0088ac91106014c978889100ba2b5c0a0810301ca19d47fe40e580ba050408180e500be006c18a82e110f20b4c18d431580be01743b4876110161de492a8361110a0cd418a4883a5e223644418ad789e600ca441c05d0285014e978805d1106050c27980529593046406e4abd894e4bfa55bcab722ad220e6e48882956f16dc8b04aad84563bfa4f2c6710cea27924f5cf7705c218fc32289ea955314f42594a7d94ca221e53e8a7882ef05dc4434a938bce474a0bbc17702f205cc7be4099813204ba1acc6bf06b123364dd89a10aa2265a06ac6731199032e06580d51f352a26279876f8a7212ca19fd24d096106960d2833f0ede4c240ae448d8d3a199c245c48d091600b2516c4cf09c228b250ac0470401284629490c493eb11e43184307860e199a0d1c9f50336068c82c49f59c8a414a2c6c58d1d7e067475040fd836203f2001c3e90005277e8458c64934715142a08bd292cf14c4296897089a3259c26884e91601259e57584dd15e90afe0d9836f057d24460c681970a6e15f2483c077050e4d7a482d34d09ae2f7a480d34d17a213b461943f59de62b0c2fb8c70816b133494480b507e923fe198896291fb16046a5445588aa175247ac779011e4a92479c08f1ad90976114825c91df17e428d41cd839e07348bc478b820e1e2a476c6c714010dfe331809c852b1adc35a837f0b550a4614a829122e91e463c88baf037226a2473cd690a2523064608b8491c7116428c48cd8cea19bc58148b78c8e3182320c5f90c8116ee33b85ba871714f41c544bd8a6612f2437c02710dd1f8e19787e2869f112c4fa430d861a0d3a003d307000d063e166818e836f12d40db41658d7605920b0c60102c11ff629a87fc914f036c190457380fa15ca414c5391051144630085108fe714ec3f94817865a205a44cc52f1f2d21be00a8c6890bb0d1c92c481f9f4a34aa40ec66f1881058619681609033170495447e98be63ada3d5c5210f55163e16c858e8f9b14bc7e747b597922f6c2a48bd48f47012c953436786ce1ae23cfc1ad0d82366211fc23f119a0fac1f383e31e6508fe11f879f07e20fb479d479fa4460fcc797423f847e4892006c00d23f51e6e088810f084d1e5615482228f2306ec0e2896c8f0313bc6ee92b88ebb38d434842cb8a920b2a393c6010e4d1d2e437802e8acf4f042b3473f8a8a0b2a39bc601059a138c0b046418a5a1902391c52d1a651c563348df48e23137494c470f8c0249e237ec66b15ad08fe11f923484b30cb412c4499821a12622ddc5850c0e16ea07fc0ff0a2d1bce042853124be097a18dc685062e1c8c18d463b84ca09e2307c4f708ea13e22e7c5fd107917162748bfa8b83) (ReplayFast.packedGroup 6 0x20043e9869713c617cc38191730a5219044ec89e113b613cc38842f78b0617cc0f88864837b19d481290ad044a46e20afc1bd02be19d434587ff0ed620042eb85bf0ec20b5433a8d1905ee04a44ab42f785ee083c4af45bf8ec2346448b41bd8cea1a2c400876112d2057c3ce8329118219d434588070e6620043b085d70bba06f42df8a6b09f21c348ae90d5056a46343eb91d494d732bc4f845bf82be0ca43ce88c10bae16fa0dec15f06521e7446085dd0bae19d434588070e6620043b081bd22261c365398585041e16f453383c314d506f63ce815f065223042eb89fb0b0a14ec33a868b10021d8434b8d170e1a040c1d681bd01b916fe33a868b0ffe1dac400876113da0b548898a7b0b7e2a02460c6690832084a3cec8c102be2a342ee832909fa45740af85d7047608848c690d51a561e7255fc111021e203a546c15f0bba14f42eb85ff06522a348ae8abf21aa463439dc7d70446149c39d4abf8cea1a2c40087610ffe1a5c4fd858520ae31a468b4a8da1ce057a53fc331141314f43bd48c183d620ca3cec6750d2e3d1a3bdc5dd198d0af611482bc82bf1e740af86750d1620043b08d1912b9057e0af879d0cea1a5c2fa8d0d0c19057e3ce815f0cea1a2c3ff876b10021d8416a877b118244e455190ab19e619ec17b8335158a083c36a8abe91831e744fc477b8cea1a2c40087611a2e1ffc3b583291646117c34b8f9f0ef64302406c52b1a851e763ce86750d1620043e98e650be61a5c30681f11019117e19886011711057e33a868b10021d840af8c010cea1a2c400876102be1e7422f8d168e1b1d8416a870c8f3b1e7428e8a8c8f3b17cc17ac6971a85057e33a868b10021f4c3b0815f05e91c466a08e1904250bd617a8a7f14110bd64e08e6482bf19d434587ff0ed60ca4388879d173e057c09482d51646230417a479d8c020cc434588010fa617cc7328b8903e21e725c4c4190df91c4619886750d161ffc3b583291aba282416a8b9f0cea057c094853d05ee2e2410787111765357633a86970be64f3428e8a8d10c21e720afc15f173d1c468708710846f14a46054109821214bc0298236980334644b54b99862a30020ded39517564efc05481bc82bf057c5cc4cb38bee20f2591c69b0e4d21be2fe8a748a0f135428340fd8cb203f22b9c02910dd06160c28572850b181c1424511865a14420cfc0d3033d041606981048a1f148c2874b118a5a32ca2b3cae315fe2c4459181c50acd2e269df8b88951b1a4440087610fa61a5c2c18a8d14c92be62f98a6515f20e4c28e84b29aaf041c4b04d5589d213745a54d538c021bf26a5cd4300a6470a628cc51084202f408e80b69a931c1c8e28d4281fb199407e85468ae302f42b843b18cce0cf425083b09a7f22346a14309861213642728bfa9a731f0c6a14d3596ea147c5b54d338a62148c4cf4af99a864f342778af899cb14c46724afb8dfe4f343ba86350ce619d42cb8afa9a5f13bc84d4d2d8a6226ca695c52d0a5228822d1d405277e12242d14d298faa0dba25ec4f314a6121425e8cc5074a10825dbc531176d26062988980930f14b44c34d278a6214b44c449818a5a260268ac4dd15f5344e2308358857b0a2415e4b178756012c25949df9df6277a080c6610cc6195408081b30d250bb633a8671162d09fe5b5854116bd095e196860104fe063a0bdc17b05da095c85c4d0d8a5a2d424c2c52d13092bf63388afc930b14c44c249878a62261a683cb0f09c22bc2682c5f5124933ee2fa894e99f317fc334929094ff444c53f4aed8a5214b45764ce78a62339a677c5310a5a26323cfc45b0f3d33ae26e8b5c99cf14a44a44ce58a5226a266bc69519ad338634a86971645335e34b89b899a714b42988944940714b45014afd8ce619d457e48e78a66239a667c27f04f53326297810d19c90ade46982b691cf19544734cc794d200ba662cc5113b9330e2fe85f5151d03f607e8692976f148c4ce444f8a522dd20b1cbb702c6113a31ec63d092532fe29988e2997707b47124cb18cea0b5408584e91a4d1dee33d81390ef5329e34b8a7491cf198447386be99370cc438a48d791ae1afa06cc0d90fbd0a76660829c86bf011c1af40a78176029a1a5c34b0c3a1c6264ac53b25213026294852d1811280e298891a8f3b282c501879d1409027632a86630cb61984334809d01de04c405d81b3192931060558320853b087c14e827a959719c45654a2d945a310264ac58b043e0552649cb4b09aa2d3a647c1bf24c91fd62fe892c84ff1fd413f40c7853a031a3cec6970f39321e342834d0d25321626e8b5e97e713742748bf298ff13a426e8bf48e7317d420b873898d311f483e408f811e4a822b3c5490acd318e1d28aea98c314cc35c41ff805600640ff4c49998232dc13d49df93be312262fc5090056090a204c4ad081212c22b8c8790ae202da628c4850a6a313647180f10a31260629189808e6f0cb439b4c4b8cd61a742428666800f027c0034c459cd63132620ca1d09aa288261fc4dd09e22cf2616c953037e2d025f1c5f50bf22f8a3eec53d0cc21e6c2564169818205a43ee4a1584f6285413f4911802a02344884c2b90d20c544c04303860612b2613cac10e053086337851f0a8a4a322e2c4dd0b89303e297921e8de717f43794c058a6615da5f8c6950d2e31ca5f3c6971701)) (q (ReplayFast.packedGroup 6 0xa6a550c41716e1037e31280de94fb199c0f48a7c82df2a840b74bb3817a10825d4c6610b56126c9de4ba1924e02144e9493187723be41128f1081bf188c06f87bc925b24bc49889cf125917b62f68e6495c32ee420b8ba881cb11fc07245b58c0216d251bc529146d0e5e6a18ae127990a4e1cb8292973f13bc6754b999d62304a02ec3a100b92e260428aa680a71a5c0298b54954313bc26e8aa0899728b45218a33099628a2549c0bd02cd2a0e26e8c308bcb0e8460642c185822a0c2f248d191a22fb22b8cbf918320f0c5e245698ae215a465f419995260662581c6b5052a16ac03e880e95ff36ac6e64afb8d2e2e2a57ccf070af102e627e8d59017105ae0b581b10d25048e0918ff31da204ec82d47498c1a1a2c693852d1002200c3a4433d867a377a4b7c5f912dd2bde2788ba095cb19cc3388c3695c7324c26784e116b92b8633886751a0d2b4e2968b4e94ff17e4352488394fe220c0e289aa92df17f4562488394fe25ba034c0691f0e0fbc4414aad97d2105c5ec4aa9a13e429c1f28ebc8ae344142b88870891734ec2458514916f3b4c45b9108953f4c945c74a9d8d3a369a411c6951045210e421827a95270e6c1cc8c1290ef17f443b4a7f837606e45d8499b8d3a318245bc3e5221521b69f78c548c8f106433343dd8c8e0f7445b8541188d165e2ff85aa8a870e6460343ed8b2e21b20cec5a70bbd066e1f6899a82a7066c0ce815324da150a0bbc1771c41276e4ed8a5481973b247968f491cfe3c2c7778edf019605d401d41df838238841f281df007e29fc0ba8fe4951f383481b83e520792a3622b844d1e752a0e1f783e923b92a066e88e9894ff3fe41f28ffa94f7161c04e4a738a7a0eba1ebc3d70ba929ae9ce85b082f717fc2c585aa82ef05dc113817a9417282c53944ed94d63bd20e7c4ed039d136e27884da89db4d3427643f38a7249e21f6c3ed1dfa0fc48cc43ed87e60fb477b4a73a3fa39347914a6ba30e0fa48c547179e6e1c5c79f4a5b94b63794777822922a1296e8c08aad2275268e727822707de459a4cdceff23360fbc8d54597933608a42cb499ba35e2a4c8eb43e1a3a2473c1f28f0c80bf017c1f08efc8f6b2f2c3da89a317c1221e4438e6487c33bdc1f08ef880bf017c1f783e9232d017e02f919e8bcb3c3c1f08f1089b7136c51945e18bca17841f085e2801b00344cd8e3f1e4113b627684db1865282e5058f2107ce3c72505c3eb1951278e260920093b7105c51d48f98a6623e24cdce0107c23c6a4b5c0bf270125a624e86668e831d0411940b5873202d24a3c3ad022221e2499c5310a4624ca232c5310a462562213c53112b903fe64386850a661afc07f8465084223e401481668837106c2138b02928319cc831490589d64994945925091831d9c47c92eb0cae058a3cec79d153d22362968b9890cb2a6455289cf151d216e49d810d153120fe8898924846f14b411b44238d1a200440187d308451f1e26788d88f3b07e4008457f872615fc2d5428180fe01ec14047718bee350a3adc5850c0e1dc23a4c5f518551c463008d208e1b482431791d48dbb14a49e645b58f8e0b3c3ad80c085271b9453c85b505261d22090c6b70d6a048236dcce311191906294899a8bcf2a748898a2a8b2f3c7c79385e71e0513a62948b5c81fb03f433344d18e6616f21c3c6970b06165c78986da864b21a44b541bd8d2e32ca092c6971e51035609280d5037a137457f41bd824a13bc27484dd01aa19d42648c3117ee168c34688010ec213241928d170206050206ac125037a035427884dd06c7177457240d586c6049426e81bd15c213744a381b90a6234542f98697279a0e1c57e8d3d01a90d8e09281bd09a2049426481bd09ba13c41b1853d0d2e2b941d488c314a6040c2fa8af70a4639da1b1c125037a137434b84c91a2a17cc1b1852315ee159e4ee8a5302060e4c42f436395f639dc1c98103155106f60de8d55024906f60928c3f0bba06f2194c3a1107d06f609284f1037a0f145e841bd89de137433a868d10021d843e98697099230bc68b810315f1049609281bd13ce2b8c19482f714c50ca609281bd13ce2b8c348880b0eda202438988010ec20ca40af894e865304940de8329120a2bca194ca7f0cd604940de89e706522c6442a83631646159a0dec1bd024a19d434588010ec2355c68b41bd837a19d434588010ec204944fe911314e916fe18a8a3886c718041988213113e1b741a88e06837b0d8c33a868b10121d644008761024a32bc0de83291182177453f8c0b265e2f0a0dec6750d1620043b08363195e049419481bd18220bd451341bd8c0219d434588010ec20cc43ff876b16462e242df81bd05ea0cdc63945bf94ae29048798a4886c719d434588010ec20494505836322262a0a1b1c1250cea1a2c400876106c62ed453f8caf17350d8e0928a0b0cea1a2c400876105eb07c4812415f83720d8c0a7c107029e0b92092c12502be0bd217bc69110161db44038745056a243c0f68233028a43ea17acad313ae1a44405876d100e1d1417a90fb10b6296a17ac1ed14b504960af81250d2e0bd4108894085eb1a44400886919f5053e115814e824b17d40af81250652230453f8aed05e904960af83290b7e049417b890515dd0496194815f0b7e1804348880106621a5c5c485f50d8e049458645bf8d22) (q (ReplayFast.packedGroup 6 0x5dc028807106aa1f0c4c1886f053505de1de9287238e286c02882c9043e05dc35b83cc82ef17fc1c98b6700e219a41b7899b068a05b4383849719de05da1ded287238e286c1c9805106d20dac5b380710cd217fc4cd86ed059205b4383812f043e125c527851d02ee0d56312882082ef1144370817680a3175c028424799c618a469f4239961e21e210bc687077a091411c8bd5017e1152028c0510afe01c410b832d06aa180c19682830a22005c0bd930f114e4a5a04ac095048d02762cb809d0241085e0388d4d042d0d561a283708577330c6064247848e19bc565421780a2207410b8095048f1f0c499886f2799085e3a987fc812b17f440e87c308ca4f32028c05100e200bc1a280fa80a317042ff805100e213f41ad823b048e025410b834b104222943688097043e006452d83bf047e246450787cd142502561ad8095042f045c15d4051842e17fc38a85ab0b160144196835480a31c542d5858b048e045c0288015012e18da028c71500e2353408b85ab0b12162c04a8051005a210443b8d4511711c5638a8217865e085a38ac5ff238e1c54196881704f51c564528a1b238e091c31bc35b09f20aea228c4510c6e306a0bbca3d02ee263224bc66f102620043d38bd085770b4441d90231d36403c80e80cf04560aea249c53109e213744b943638bba2062038c07106c615fc06a436380e2035411d8497092619a403880d5065e17fc54e8b070bae0d8c57691d9072d124e03884930662282406a84930b8308ec28845a3866214dc3bd449380e20354249857f865e2822270c85d0489125e0c7885310ba0922249c3630cd201c406a85ff065e2a748e284930bea168c3838c8a89270d8c334807101aa17fc1978a9d238a1c1c8f291c50cea472455c85fd0d1a1384558880109021e9c684857f09250d8e0388217065e035210bc5ff0cd2227c429407180e2175c1b191c1042e334c57983fb8d2e1c7210bc5dd042e01c42e0421780e20d8c11d83fb092e175c06a82171235125e06a83fb031e08d419685d700e20d8c8e0868b10021f943b0823b0bfe19a468b93d50d2e17d44068217144a28842c2899b0bde105c50f4217859a088410b43fb8bae01c41b191c10d1620043b084970a620fea24bc92f12350fee34591c910060fea1b1c715099e139424b83628e2b01c424b8cd30bae08ec11080d50e2a0b347e6821712291c56038849719a6175c38a85dd0c6e04341cc89428e2b1c54400868b0c7219c4664894c8e2b1d843d3849909262454921892a8c4f17d449d45a38bba356224bc07101aa125c2ee86750d1620043b0854b0f4e08ec2d18cbb0a2224b22d1c91d139e246224bc4e5092e17744b844978cea3dea1fdc6ff05c31a5c5aa42a3821a125c2a540718bba01c210bc327120501c606a8049054601c410b85d705c213ac661862685c3175c151821700e22ae4313421780e20b8410b8a6114ba24ac0dd8904842f0b8410b87150a52329c8f242178cea1a2c400876105c2085c3c9807115720fec68c87f487f7175c3eb86750d1620043b08d1716ce11b448285f5158e24ec107817912690b8610b80710bfa0b8210bc5d713ca1a2c4008217122621a44e842178bae27943458801042e245443489e6842f01c42eb89e50d1620042fe87611a2e040c4048759100e1cac5088217181a1a6434b85a3072627dc2369265028a0fea49ac62f1f4d1e4e03882a30bae1e4c49a86278992189c4ba86330ce219d46738ae692eb1a344008761222644e4673863f279924d649a87150a521e4c49a8ca71a8524d63c982a300e20b8634892b105c11e4e03887930fdb17f42788a8a8f2717f453385fd0bea298c34882a3100e1cac06a85fd0e2a17d43ff876b0bae19d47fe8103158e083c8dc833506e22a94090839317251c560388a6e8c4f189c275811512ea479452e4627926a298429886751ffa4794081869913ba2aaa170c1ed2226339c3c942a380e2175c4f28a1105464f3431f8f090d321a5c08185a3022a279434688070e5601c417045a390f228e2170c39313e627ec5c989f6854701c42eb89e50d1a20041518d0505c217d44e842e18d3e173a151c5fd1395085e6a191e513c213ac4ec41ef8b0a1fb2038c53901aa19a4038832d0c061c544cd865d0cb6060431581ef025e210c96982a3054a0c8404f821680e301c429c83cc8107189c2bc40718bae01c429c83270832293c0bd81210b2e088457e81030cc2240c25584c90d1620047c489d680e30c9c06a84190cd201c41d6859f05c22ea42d18689010605025d4c5390af211cc23c88d306e50b862cf853901aa0c9c20c85ff0cd201c42648ba915fa1a2c40087611822240c60c8c0105a60b840838916983315e4239862308f2234c3664c11838e1a241118527068e1b32587c2a118a12b9e8f28b0f09d62b9a320c803062a200434b88690c821c0a4c6cdf31319303608a89751a8524be49791131289301e2ee934c8c7b18f43814c0189364b8a3efc8430fbe02ac1244817902e2f86620824890a717740174095812a4c0c4294bd18e9217f48e483570bea2ac24dad1711a8523164cc88c513691e062a28780979719bc34a8427279a2f162fe8a70977319bc34a93cd139b17e44e6486f8bea21ba4e6c5fd13991d463a8915285370a6c6a1481b8c4608fa0e1c07b14b60b440e1429b9036) (ReplayFast.packedGroup 6 0x9144fc4247930a25744e38b50846f0b340c782370e4d09161968601059a063c37e8237a7f629ac0e941f589de2a0a0e6c3a10eb9061626e8b6282d70c9c00f414d8aae40d46104109831e0b34196804901f60a941a185b508e63542063c001029a031c4b786c90d8e2752063c14d021200040b5856f030a031c4e541858ade4edc40087d303e2399453a416b958215bc9db88010fa605ac1e289c322e627420b5c56f276e20043e981f105861674081839307362a245334109829a00040478108829b00040a68b84829f1b442d7414d80021a543378a7117962f149e6844f000205349db88010ec20f1400089f90a7a0cbc0f682e5020606445858b4300da3b3409c8ea4829b17f46868e788213273434a93b7100204242b789c50a5a1c0a084ca230a5a2ee2065cee707ca455a063c5291771028e275929c811f17e436340718736150a028c32f153900062eb85dd000100d61d383ad19c62b5c2b9880f18950006038816b011e000402880a30d361c9c6ac869b0e4e08ec198824b0bfe1a141738591053a13f41958f23235245748c68035108e07348dd81f5029a1bc2051c5ff00e205ac342808f0002028c50480c70e0e04242d581210196040c36d88771ced0426038816b0146023c1a58245269a014419583ad074e05ac047800100e21a1434d866902122b5c27d8aeb0b3e07a41d88f73061a0502084c877048d031e2b98ce3128e203c5818c4b074e2b5a051c08f1ab204240b585ff00e21a1400080510cd22a7405185ab018e0a52084c691029e35642fa8d4881470144000816b00e21a1443f8767072619a42ff8a9d0696028c1a68537076a145c31186250309028e11d816b00e20d2c10f868510fe0f6c38c86050c4a023c08482371812028c4a084e88213023c6ac8691100e1cac400886f02120cca0b5c02f0001023e000808f00e201441a5853b0d36326c19589010046029410f890310b1053e40087a70e0e21942fe880310022234381409d9a062b7a04ac13b20c1023e4298001800202746034001811e000402885dd013a053c27d809482bf0f0c7de409d80e20144000815f0bfe19a46438885013a0eb4195816b0042044c09880dc82d70e9c1d6868510fe321c29c834b01820aec23c849b0ae9023e04785dd269a023c17d8000811f1a44405876d10121d6438988010ec201c40af868500a21774047815f000217c403880510cd2221404e832b0d0a03fc0b583a7075a17c40c085f50536126c25382bb00f6049c42542bb8d0a1a6c3348ad70b3e199a14dd205087210b47dd88a72411066e02287de829f1a443208ce50f22350c1958d66811f17d43c8808f18ce19c40a7408fa4ca2e540478978829f1e444d48baf1d6a053c520415f82be177407485dd02be066c2498e78833717d41b384d91689057e00085dd00a2207434588090eb2057c14d90c303360e4c1b782bb27990dbe0e49116857717d421d8bbb137212a4636419b903a1a2c40487590336430c403872b07f631d45f58b9318d90a6e0af80010bba17fc0288071053616ac04e865b0df90a6e99483930f86207434588070e5608444be88c512510276195809c82bf20742ee815f1cf2207434588070e6614c440e896112ae257c6ec895282bf01442fa868b10161db4404871310021d8459a89fd02be25820e4c4fb14a5031e585832b018d066e61a8ba717a6323c4cc41098f4e18f2000c07103360004029c36f1305000615d82e1000207242fa85dd179d000600081c90d2e4f54029400183360aec038868500a20a6c348880b0eda000407f85f51816023c4c4400185761a44400837f100e1cac0388109033608ec1a5821f04921a14301818102d617d41c1843300010e0e2fa8c17000210b42ee924717850aee29682ba86df03fc4c042bb8576133c1b781c90d2e2d8a1b7c4cf06cd0aee1b782bb0ce61a2c40087a7092a350c34b93d486ff25fc4348bf6833735540cd43678bea2d8a0cdc81d0d16201c39985dd03360d9c693898719de259c6ec8b4a833714b40cd836f8576118c1b5c5f527a90d9e0cd83558bea2d52199cb4b16762d4c4f883c307720fda15dcfcd12ad0a6e2fa896d1f9a2e6a084c109130613dc09e82bb053606a608b869727aa3442084c3630bfe0144334810913020ccc4cd4109857601c473c8d4303521a4434b80ff100226e40848c1e85771a8c83c91c883934f343398671132622c45fa41a99a96350c34c86971c82470a0cdc60d1a8a1a5c9478fcd137105de1e1812b877224c477540cb8cc22afc18840c78cc2196c1bf40518bba014204accc513ba294c1c18c5080a301449a6805105f62064028c071012a0d540284095805e175c02882cd00a201c41aa80510bfe031c33481770196147420c83670129032e4378d38812b014403880c7012a05dc15780cb09f64b1c09541778bfe19a41b4836b0ad61bb488b812f0d7214740aa866f13690556437860c812b014404a862f148904ae8fe8f2305760fa438640c780a20b340288b6700e205dc0638355077a13f408b85ff0b5606a4464812b0392207434588010f4e1f0c4c18d0b1259032e1b786b50b5606a40aa40c782ee01c42cb865500a20da432d86690cc2031c331831f02562d9c08b83bd09fa07244c187850c4a18bc38c80cb0f860aec0cd89a31a0a0a6a1dec0510c5e0b2627c857a82ef))))) (q (q (q (ReplayFast.packedGroup 6 0x5841af87368a7b48444f19090897333e42ef44b18cfe19dc59244a999864f2a250c951021a2bd2243c41704491196601839917b1117e34280d484af120c254424f802e214204fc35f03f5020686e8a4b03da2b0a014c0c713b50066015869b049e117c00c812f013e0d4496986f70d420c7496286ab0d52331c12b40198d3a0064014802b2506020420e85e088bf1a743538c5b0dc60f96840812e849f2d1c27f869b1692093c1ebc1eb0001093e9db8801049e2b521d9c6a5213a4f3207ec52f01f90e060f580c686df19c438e42379dca452c1f59150844b17d480a421d9cde39d41128e70843717d44bc421786560032088c7f51cf225f2087c11301b903168ad8f21231647ec905822726a5027651984d31485013e2be86870b22031404e80c7009e0c742ed83b2813b0274195845f018a0e4c088869d021d04462b485f906dd043e335809d0c021c92062c09d06621804062853d0cd622f4258409d8b222b04062810f0b22044434b81430a52148c4188783090a087441a809d1391050e1b782371a8504463638464821f164456084b8818b14f42c88171021e1aac198832f03122b0425c866b0afa0cac2ed82170b2227040888831038a336c7c88ed321ee031401d41118afa0cac08181110daa27249db88010ec2205433584090b8625a42bb4111820615f433582eb0286132424e869110021d8440a86670b861022087c21b094219ac2be8591021e0cac20c8111094e0e4c081853d0bb6080c1d9838114162f8c363885f142d043e08781110cd60f5c30c861707c9086e2be853d0b2215fc255865d0436031c39381fc843714f425584870cba0444335832b0896086c3d68aea8aff2384088857d0afe164424e83d706561064087866b08360b4c264810325661a421ebc111018e33340fe831d04021e6c857821b07ad15fe335857d0222043c24e85910c32185c1f2832b093a19ac20c857f0bb62cca2bfd2bb0c4235421f2c0c7199a07f41f2831d0e6e2e440458be48afb05ac06a456990aa28da0ddc1bb15760f4c559455798b22c241078a3a8a87150c4ef8c3a884b07cc3f7426184c207f2184c3090849076e91d81da8a87277c436438d871a235a28bc0ab0fc104ee7ff8edd02764192288c05500b63c72287cc9f0d7d13be0e784fb1106443a065c0cb22a9112e32b844a895b218c25644e9a30e115c8c744db90462e3a0afca1914a228cc5d084db02bd0fbe4bd83ef1521065612d83db193e06521f7c2b50de50fa61f48f4a870715141c143e98e2e0fa41f7922689cf180c2c581f70b55133e150874e897b1cf438244938d0a1a6c334859f09250bce2a482f28953150428742f38cf242541798dd8892f121434e866b217a4462249c3ad09360e9c5ed44098d0e1022245c9b7021a307218cc10d14510c0e54d810d127906d60da92cb196e0c6405d813085b7199416c82db060612b419d811288cb07cc4e844638d2a3cc222ac107127911465478a8087574ae44db41bb957606ec49e431182220eac188444b8cc21994374443989ce37ca02ec52d00b910ce23f84cd0fb1082e34a820a885b11b43c4442791a231da211c1730dbd102682a80ef03690cee631833a87f7101c2ea43e5863a1e8a1e6c6531c3509de13b8e46863b00ac70f42b185620c740c8416b879a0b340b582e0879b16441e3c1fd018d09661938258877b07c449243b98be620f21c1c549131d0dfe33a8bc700a50b86029819b83d620e2029c0530002109c00080530336257408383668337000402981098bea2e0207fc19b04a103f608682e50b2a219a029c37f02121a6c342805301fa014c2fc86c706ce0dbc081839310f21c1c9e6867313e5014e084837f00a60dfc2fc84b90d8e04241b783a10b260b849e688111a861c6c5138a2d0d0a03fc1538417208504261dc81090a622594232838312c10ee608485310a5a25521c1cb0f043903f63358465108a121447380fc821317e43638e7906de0d9c1c98103070621e488b8108870717e41b783a11cf228aa1bfc0c701a90dbe21186350c6633521b3ce770c6618fc7844345821620b21a1c5370915000e114800286671a6c1e3430d8d2e1ce20b4c07d02d10bee14c879e843b14d410e4257859a095a165c3311221000e2258002858719e416542858cee0a1215dc39b019109de1f28e3a832f065c078857c848b13947e640c7848a031c13b829b868a0bba13bc049048b0914047c08f0d9226fa122c0c71a9a00044fc8a7115b2321465d423789922e8a084d2cf2799031e06381090bf223b2084c0c700022e12063c245018e000430082cd031e058408487e3011a08dc29e872702b61974329865b27f6420409783350dee0d4c01386050c6209dc92e85df0812103c2058d74846f08dc12280c702124edc400829b054b19bc34a85f90db90a6e3e9869505360a7629690768537302c84c8a20846f031c122810900020a6c11b815b147e28dc52484ef20fd0a6e06382450c02042416693b70ffe495c00088c716ea05344fc8b6b00a213dc123ccb91bfa08ac6cf4245848a031c00082470bf20a6a123c24702b625745ba878116d50a6e73c86c714210a5629c8485097a2c3c2b48238848b0a5406382cd0c024edc4018801065a17e414d86fd02b6091484085bf02ae21a420b891e853717e43638a031cf10a560638001048e) (ReplayFast.packedGroup 6 0x11c090890b196e075c3e78489016202ec3ce925b019a207434588070e6605dc0ef895f078626542dd8998808f14e42ee8047064e175c003801110a615e43178cc1040e02cc200800104f22e1c213916317162d1c0538284808f175c29c80070022003c2bb84c9008e207400081eb0e5a1a2c4008761109e018e32b8665091206d2023c5d70a72001c00888530bfe15e420e86230c5e026437e800f0aee177412d8b8701ea011c06e812116161f3c093404781ea17fc334849d004229ec2d592cb06e62d1c07588b680431a240e340118af2188c57c86cd0d0a1e52003c00f0a7215dc2bc862f0c4610742eb85dd0bfe001c193801100422e1c0c48047093a018c44886cd04ce00241f6820f1641018e2eb85a1064e19a442986890d9e191a023c3271216494c06e4021804217742eb85390af218bc00383270022035400f8e1106e615343ea810e804317742eb85390af218bc003832700220054a02804b01b9004600089030311001e2eb85dd000e00045c3819f168d001e00880150026003c29c8577099215e420e85d70bba096c2ff85a103f2012c023862b000e195c57c816302d9004600785390af2107423c84730bfe19a403980110046008403d80af0162001c03186fd02f6242c225803f807e35ba0bdc1fb0426044a008c0730b4207ac00785390aee13242bc862f0c4610742eb85dd04b619a4008841910520024225810307222b5c385866d1e0a2e1c0c48b47010e08a41f04011801e14e42bb84c90bae15e42ee825b0166242c0088657091207dc57c87a510a605b60b680cd103a1a2c40087e502ee077c4af83c3132a263c2438998819b2e1c07a81df168d02ce29c8579083a17fc334832b1a9a214ca2584010a9a001c1f94073801e14e42bc862f0bae17742ff8001004a05ec2d58189101e004432d86630caa240c07786fd063e00fe1b2832a801f14e42bb85790c5e11ac2eb85dd04b60e4c2d383ad094e00040128b870312033446f807300560db4193849310a602cc075800f007e051410e4073875a14e42bc85d70bba096c2d38001170e033446f86ab031218bc0128577094e126c1d3859f0c4619a4660827903c201cc13186590396076460087950d9907662d385d70312124c187885311a207640f6845484c7199c56b81c683c30c9c0f08306812b051404a418d936e105c4d041778a4a330c73c8b4882c717742ff8669005e32540c6890102c502ce4668262804b02c4011821f004a02cc2e58001121223ac4358177119d0446292811084c726dc4cb81591341090e5788a2522262a5a106c5890b5507662ae915e8397475c8b0822b1e4d06e62d782c8834b154452c419f87862d920c4cb8714660f0c50c4175939229340f68ac482bb26dc4d8895110c2249a065c0d50646020448180cb143104665de8c6f037e26ea082c1bf11e503e6107800881eb265c1e1897a81d703ac1e181b9172d03ae0dc8ba4819b17fc3348a4f133644145a385e302ae029e1e18564810f1b4c79340758d7e0ab43494073a012407c1158e8e80df19c42584045917e441a01dc797033e1d52018c7430dfd00ae2ef862f0be1002600490ec8017045c08980f50955002677a8145029616a4809918d01de002c00494050262102405e88050aaa0f6c8c29189080610a48c540098016052c8c68145202616a407780310b82002408b84a7016e461408982a1008a3e8c21a843d231211248c54009836602f40778abd230a21eca02831b05ce0b1c18b88350cda002476b92671f4610d428491888013461c0b881b3230602f405d90cb09d2463c0d080cd00aa12940048fa3032603e421a8331010e317c8c44009892205c40d991830176461c0d080cd00aa062400484bb010e04141bc80370366460c05e80750342033402a81d900760f2c01586ef00de240c13182be8057076489a81cb00560de48c180751b5e1c2436b83a301d6164c2848cab0a0646248bd8373284500ee9ad935f051632ac8bd40098922461c1bc8037230606840668055012600243c3878f020a1c2437a81d9074601bc0f8913480632c2c2d4400b829646340a290130b5203bc0668dad1b62199432c866300163e8c0d282e706160b648c18abd230a083401d918709d2029c2ea918f034203340ba91830062463c02a811900e6021e8ba829102b901ce039824304ca092c8c8808705324d8a01dc0ef1b5a36c40988b0b015e432c0ba843523120e242aa86110f460fec89a8265007645d2106c0ef157a46141ef85c2834b051480993bf0b5104662f080f9a30601cc02a8435012646249ad88e926be45d414c820d2321002e0a5918d028a404c2d480cd00aa03e408c93be8013461c03a9175052223ec4749391001600249ad931b0f320f2412584ed1a8e21ea08cc1af219601d40d991830176011403d918f034203bc17382d915ae044c08c837702e20d0c253810522ea0a440ae8b5b0a1646241c4918709d221ec39a415d80ea0f5403a815d034a4cb419c4105a306090c125826304d245ec1b9890306ba04145038541140903e62d480f9026117c62d389028bc32af48c245d59616432a2e1c87b0c2210d48c445c18b5205143db90128b7f4b142a6848e8b2b1b1c4fb458b8a522b4a2bfc107123513362668e14800f04bc00393330831079e0a9854e82ff079c0bf45018a021ae22b4c53b065e)) (q (ReplayFast.packedGroup 6 0x20043b080af05be190c31f806912b62dec5a0809501322ddc338868b100e1cac5ae821107860fe421d83f6815f2c8c0178062814f2dec5a089f7012a02645bb86710d1620043b0806314de0b9405382b5165e041c3a5895a80d308a403485bc814f19c434588070e8a019a04cc5d700c502568bf8b7a80eb20040f18e4a80e707c415a85590e8101a61e18b5c80c72dec5ba85f90b29012e2b18b74801f357c00786231489003e29986bf0cae144c522804b001e3014207887109f1017e5c48996809714cc22e84610ff5003e007853306fa291402f86bf08c2012c47c405f948a14cc32b851305423de2025c69300ea017a007ca450a66012c32b86850a26151c41a855508ba060c1e685d90842018c0348007001d01a632b88351a061fca007c00f0d9a0ed414f82a90c0207fc0654063878a3b5a025ca450d7e118403a86930a660df4025805f836205a2025ca450d7e118447c403f8f160b846b1400f800e18b414a800f148900ee5b2812915b900a62798b7b16e200a48be851f038a1c0c40887b30f722d945b89241173a2b846a68adc805300ec5b884f322fa2c8c5bd84c90a3e1c0c37f8d310ec6150455380290d0a353447a8ba480772dc4279803b00964364264803e8097220c023c29b009100fe34c87030f922d941e98b7a807713cc86c84c90076220c01f917d0e061c1469887c90e3e011c025854116c9012e4d0810720e500fe86c8c4f176226ac55d8699020e05fa01dc4f321b213248be870310221bfc3d987c90e36011c2ed8b870076310c6358c5d0a8200fa01dc76322fa13cc01d85850c0a208402f80290096120c3408b12805300a4580405f93423464584404ba4822b72023c1bb154d00fe1d58c6a8077161455085ea805340a42ee8c38804b35344174021875214e444d84f30096002a007c47509f23012003c00700421774602800f09f1008642985ff000e15cc334899b065e168c2998a451a0611cc48088c08023169c000400f800e29143fe85d90471001e2ee800700220084012800f1a66258401d8c1f17d61394014403b9cf20d541228b44801f00443838025004234cc003803b01aa003c01f8fcd16a900ee0088001004a07ac6a68adb0cea409401f8d2280533f345ac4025807e004400081eb004a18e4742402580221a5c01080070bea1d22010c02110a5003e01080110002169c00785d70bba1a1435f86230af61324012821b212e25da012cd4d0776085a010c69b0022175c2ee853b0972117c57c4011800e175c2ee8b8724fa004435d8853004226dc4bd898b134206341cc82250fce1fac3d48747005100862ee85d7000e003c0088b8700422fa41e18c42804317d493e8b87061a1194601810d13d500462eb8b87001e00ec1e18c430022003c2eb85dd084d00462eb8b87001e009411a803b0786177434d80210312265c475853b1aa212e44808011083a188c317832307d900860b8800f0bae2e1c012823500760f041e18077000e49f402d83bb0bba17fc2af80730c4a0084031862315f2011c35b8ccf04f6030c2d3806907d20b0402f81a10ab60a240ea40478bba175c003800f24fa01cc0b883bb008e321c5ab88b501be043439888a508a1011e5c383c3008d01ce5c383c30d7e018e34280478ae21d345808399054500fe0038362807717745a340258bba00945a340298bea44ac1ab846b099215ea012c5d7170e003c1e18c430bae2e1c00783c30aca17d42eb8b870b0a003c1e180070bde1f9c3f587a90e8e00941cc8bf8804b003c003927d004a175c5c383c3088211ac6a8802906ae2fe2014cc0309322682012c3e707c61102007c00f004a18bc2ee81b8804b00942ee85d70bfe096c31840258bba0382010c5d705d208ec99b400f800e1774007857b0aee107429d80250002169c3e780290042206491284351f7900a679c8f2f086a39ea012c02510323cf2012c021155a01b44ed4021a23e052c918400f8bba13e4003c5d70bba17fc33485390af215dc12d846b083a188c31784c9000e178c37e800f00520c9c0108025121600ec23e8657023e2c2c1958af909720fcc0a781c1007e2e1c4bd89b7134226ec72f8996807f20743458111100e1ffc39587b107f2131c036891c804b0e4c2d38001004a04ac51d8a551466124c0d28158807700fc4854029801247e4288910b1e3a47fc8e8807908a608a401d91eb028a409c1758da28043003c2eb85390af2177412d80070c5e107419380b3000204ac1958a3b005228cc6a681a52465003e2eb85390af2177412d80070bc615dc311841d0cd20044429800f093a129c2008021008e02cc1828001153e3d048938b47027e2aa2023cfb523f210d48f8400f8bae14e400888530bfe15e42ee825b000e178c37e85770c5e003c02380010b4e1cb4031890a808f14e4361825b0bc619a402380250242167c1d6849b01ba098c1898020801f175c29c801110a617fc2bc85dd04b6001c2f186fd0aee19a400780470242167c24d81e0808f2e1c10385390b4e32dc0eb87cf121602c405d879d0cbe458c0e089b713760634142400f8a7215dc2ee8327060a175c00888530af2096c00384c908d6000440e868b03d6169c65b81d71002201c058879d0ec21cac0bb82e5012a0fe2003c5390aee13242bc862f0c4610742eb85dd04b617fc0078007040e026437e801110a6) (q (ReplayFast.packedGroup 6 0x169c396854d166603e4004902b038e063411e81370a7a16dc8ff40df970e037c8ac91f9240e3c7c0c485b7045600243eb91d281bf2e1c2b28aad13b60f0c8ab8f1d044e08ac00487d723a1025e59e8be90b0a070a012c11307520eb434d86690bae167c0ce8001004a195c332824509c222d453e8d4d04450096089859f012e0e9c1d6869b0cd2037c35b84a302be1a14333802515ad057e1938d290281037e08980070752074404bc1130752175c0ce8001258e17fc19983ad012e001c34d8669094e091412780df043e1a140e7815f064e46a2089c5ff0666044c29a848510f231341c78c50822717fc19980070226175c2ee8c9f109a096c5a3800721ce206a12dc00b04e9044e00385ff04ce165c13186bf0cae0ccc2a6811304b5098e13182678caa1afa131c8210bfe001c1228d7304ce0d24131835884eb1c1c1284267800e17fc6b986cb04c7195c12dd0e7095d09464378d42848b0d1c30e86cc846724ec25b8a98845f15240514225837620043818e790dcd08761d986330c7e4de203bc07705f504ce03b8132843701dc35e421980ee1dca10bc07725b9084603b933e841701dc96f4209a3ea169c8ad420584ea1e920ffc5ad0f2a03e20fdc4a30019077e5b981df16e107d606381e3853607f20f0c00716d5077e59f81df0bba2daa0efc6c9107229b40f585db00a62db45918f7507422d320ecc68d100225644348b6e83ab02ac0568ac88217042c6a741cba4d2045a026d2c50a9a01320e3cb870aae02bc2a080f9960203e451941778656045c441817683872f645f4825717bd01e62d3806880ef22b403b88b30dca1f9c40181ba80ef01e403b81c310021f940e388a9115a16142fa85ee838f175c45141c3916606ee0058690837313cc19d41b58a52012a0d2c34117c904ee57f813a83433344141404586a201120acc103020e44bc0ac419f90d603e4447418d864610ba0c2c6b310861acc5f08250808322dc8848ed31fea43fc02082bc83071acc100828082ff2d1c4128b4882f7283449381bf148505de3c58ff482db005401393e682d30bfc50540c3818622ac45a836f115d050e9ed8374821f33fc68086b881930e6421c404383e2010a05fc3bf11ee42ba058c7c51901013621088e2808707b4551400b8016010c6038d2e8087061434b8043099217d4058846900a5002e05f804d03061a640218bc1017e13c45e481f51aaa01340c186990a72010c26485f9019217e4029899503d62c5c083800b05ca0e4c81040e98726040c3b740c9821e050a05fcb9f0be6355402184c90f820e4c087876e809b013409e800f0b8a06142fa80431cf101360c284c914a60e4c02681cf001e03a43378c9702ed01362648a53075232142648a53074a277405b80f1072601342428ce30cd6061434e857d14ca2b5c20d8729100e2e7c00792cc812b14b45fd4043812a05a4021800717e5010e0b48043001e17149db88010fca19bc40c8a95192e10c411285db18fd02560b48095000e321204ac4c90086294c1c989dd02061a8c2be80c909ba217c0b6816900861214671869d099213c461e8b3d0fba0252021c52302fe0a9c0bd8183192e1a3440087d31cca010c264851d0ffe02fc3f284dd11b61b2416b84310525060e26e8c2882ff05ec0b4817f09ba30920bfc2a70d1a20043b0851d099200040f581771092230a0bdc52317dd05b60b684dd0a62148c4c7416d82da05ec0bf84d90a6226520bfc53112f105ee0b686a302f6160c0bf80671ae105fe0b4800f0992159c184417b82d205b40bbc00715ed05b60b4800f099205b44ee8a5302060ea40bb805303d621f20bbc2e11a5905b60b4816d000e26120b6c169001e1a8c0298d2719de07ac81f41698b1613240b489dd14a6040c1c9934d03ea0ea442f8d2e82d314a426e85231845058e4268169102620040b1816d1a8a17dc622416da0ce2aaa0b4d117156a1dc421f4163870615242a28205037a30a20acc9dd1341053e3de80c10d960a7c318414b9c5a3c82094c903001a27ba093c10b13d50486269820a8223108c1e940958a7219ac3438094821f040c1b340f58b020bd40f88d1e81e717d433786970db9002e00584b281d717e4294851a81c7042c2bf40df809a0a8408990cf0b3e03ca066ce510199037633a9214819b17ec21240bd873210b2059c0bd0165032e339841e81871b6c2c5409f8c96224c35386ab0d522ff404f826f0dd606c434e860a817f17cc1c3407f80fe070a05dc3310b6902ce05f8d12816307ac1d940afa5ae2c4a053c5a70642058204dc58b048a2d3a00ec585003902661a682ce812b0b6c33340758cd237ea034ca53220221e2025cb7b00c6176c5bb86710d1a20043e98069169e01d40f58001009501d634688010ec2018c16f864301360252034cb7b00d202645ba807500c63e742ed8b7681331774031406980c601a404ac5dd16e901a65bd806910aa27da034cb7b0d9229bc083895b16463e0c5be406783d6014a031c9f716f6019c10c8b4101322ddc338868b0ffe1ec4403872b0e8a20043d380630b162d3c44e88a116ba12541e184cd251219341ca839f01c606ac036822f07f208cc1448209089a207a031c1eb00c600045bd406780c62dec1eb8b4113ee2dec04a809916ee19c434588070e8a019c0538b7b168227dc04a809916ee19c434588070e66) (ReplayFast.packedGroup 6 0x431c57d85dd00962e2c5a38b3712c62d942fa846d09a631ea015c027009200242d381eb0bba175c003885300562e1c5a38b3712c62e3c01687c90f961d843bf82df0c8a2d9498f84d3255500b60df846d191e15b426484df16e2294c5ab402b800e012442980270bae177496688090eb200ac5938b2b045e2ce2015c84500562cf45a48c2d121900ae27580a3191e255c2a48964804f001c025400d8e32026431840098bba175c0038001001200341988a09005e168c11d80971ab213d434d86850696143c783821f14b6189438c8b470cd208fc505859f250e0be419e400d800e012c00085dd168e00045b2846d001a002401387190c461a142ee85d70a1e00045c380070786134c27d9234804f17740008049000e009c4dd8c6f177a2fb462384d3191e1f244348c78804f001c02580010bba00ac0138b46805700045b24027800e17742eb8001170e134c2a480bd05e64a743e487cb0eee1dfc5c99311072602940e48c5c801b012400085dd000e431c19a800d004e00ac4dd89ab132e11b426982c28057001c02485dd0002431c19a800d004e00b401581bf009500b65d88bbd0f1a2e9423682c28057001c02485dd00020cd4006802706c21de4015886918d500ae5b2877d0eb2134c9324027972e2f7c4bd8bed167a06fc1c2400d801a0cd402480010bba002400390c70d0a00ac57d802d004e23fc5cb8bdf17d206fc19f40278056167c00486850d3617742eb8603001a00d41ec8669005a009c25383b11e0e0be450540278bae00045c388ff16ca0f0c35b802b0bba180c006803507b20024013804500fa0102022c3ad09262efa020c07b0381009e2eb8001170e23fc5b283c30056167c004834d0d0a1774301800d006a0f64011802705b2124c0b38f07008205a40f4404184d60702016c3ad0d36180c3348a69030a210c24f81e480571774301800d000e139c2cb866109f612ac25786b701fd00360038001009205da004c0490646180c00385d70bba1cec00680010bba175c0038009015e00ac01683311412025a016c5dd000e00042eb800d001202bc015804902f64b1c0c4910a805700245c3820f00562ba4236814a801b175c0008b870bba012400385910496139c2cb82210b120c8c0048045005a0104053806f150e2adc006808701a20312037c5dd0bae139c11085970b12012419180450496001c000802d0082029c0048b870c0601bc318827101b215ac05f820f15d2128465140bf93de249c18c8ca280df17742eb84e70442165c2c48049064601141258007000200b402080a700dd0106004862f11ee1004481817b0081029e31283bf025101be2eb80010092165c2738221064600242ab8007005a431c2ee8045015e1954331865b0cc22e1c30186690c6209c406c86b90a7e12bc26480a700de0e2c45f83510e7e1d449a840a7871a037a016c5dd008a175c0008b8709ce088402485970b120c8c0cf8655066200bc0458cc7011a061c0c5802d02021ef435f40458092139c2ee80070c06029c05f862f031a01142d18180808b180c00385dd09ce029c05f862f0b2e162432a85d704420004024818d06461084004887f008902fe13c81310c61029e312863a808b2e1c56e8045041e05ea024c0070c0619a466c832d059a039405c80490bae177442980db0c6204ac09b81a50a0214fc05384fb099e02fc30284fb10361ed40bf41378bae039430182cd01b64a5a095c603059a036c31880e510a60cb40568017999e099400b930f0341036e2ee80e510a60b3419680070c0604ac273851701b602b41248cce81b71774166832d000e180c23d82ef01b64c12098c517049104ae07288530b4e229c0b040b98bba38442d182ef02b6001c1938301022e02e2089c289042103960548048816b1a1408240ab964600c2054c29b00fd029660e88691315027616a858b132e122c072830280ff02a41a580070d0a00c42ee8d590bae321c03f80ab1a9a02b404e407f8046337c10f8d4d014a01fa055c34b0d0a2352054c007006213da04ec5d7006217fc00385dd0a1e13d46ac809d08f6053c349834d03660354191908d170e1d5c0ff409d8062177400384f5015202742a68c8102620cac0a0409d815600c42ee80070bae08ec000821f012e356427a832b2351025e2c589ef145228cc9a88189016900d61d3820c8063177408980f9004a17fc00385d7032a00c401a84971e0e18c4302809709f6206a04bc6bb03be148c04b40358bfe00940188007000216ac3308b33065613ba018c025203617fc2eb8195022603e400383ad033a00045c38137006222943d29331006a18c487485270c0a025c0b486928063175c2ff8195033a406c003800122c62e1c1c98035040e3304018815f05a204ac04e415fa2c62a9c55d8acd0d2e14a425e8b9282570b44126878d07d60ad47d691b104a6452a018c11513de2e5c5488bdf056a08b42948030806b00041c9812b022a27bc5cb8a9112060ad40f68323229a0fbc01a8aac825704ac5538a33174a07b415a823682570f0c0958a5513a6290c2948b930d2e1ddc14b4137800e13ea089c0f90c4a1afa04bcb3d022a330c5b48097170d03e6012901b0ffa009480d85ff0d0617740ca86850646035432b800702261a0c5c386850c0a149c04b80f900120f0c0e391fe822717fc2ee8195064603545c3800701be)))) (q (q (ReplayFast.packedGroup 6 0x248a061c66b018628a452a84330b1614bc6a8892681871924328866b0afa0c7c19a86c51456032c52b4043807e1ab431886690cd6010c30a85db0b9201ec00d8a2f146628745188a35073a10da021c0bb0cd219ac0218a2f14662874022881d11b1010e01f86690bbe015c05d86ad0c621ac400d8cc10ba609ec05f840d008632446cd8da11b1236146ca8d93106e06ac226890726b60d3a021c669008502fe01f8246817b00fc41b80d7193902ee35784c90aea19ac09e40b98d92085a00dc0b9003632441148d80803708ac00d40b9807e32746c482271b5102c601f86690d621ab40eb80b0816f06b422b80a9036d02ce01f8c9d07e237b2058ca1503f902be1d08a28814f13e465c4099918e2e62043c6690cd6132c0a481f1118e30e201fc03f010e01ac04c8c911ab6029c0574099807e19a4058808700d6031c19540878d5e1ac43358827085501ae04c80b2807f02dc05c866b022e19a43248651007e3284173832b06b60da418f8b0b18fa32346528c8902e601ac64c80871922051c10a40b98cd6045c05c878b18f902e6103866b022e0abc0dd88070e8a08c40718c7c807f0c9c01f40b78cd6045c2e684f7027a35e40a28d0e813332846b286af0d6219ac3568099028a06bc08780ef039502ce6b286af0d621ab46508099028a1edc08740a79ab60c9c35786b10cd605140538cf5035e04b40e540b1828e0202057c0a7028a1edc67a40ad8cd20f742be854281531e3c10d40a78cd219ac0a2813f19d202c468d40998132349201fc6af0cd21ac433586ad022e00fa04cc8e51941021e3348260807f00fc087407b968e13fc0038b79168e01ec08a84a9037501ee03d8009168501ee5a381bb1002164408a8be316f21c0a022c0450b1606ec40087610f4e021c04c807b021a03f41b3407b808a01d4043858b014e1a5c1de807a814f011404381bb1002162c83b4099810e06ec4008075008a162c04c81251311021e04380a580ca002403f40878376200403a80450b16021c6078099802601140128b4f1652002c0824087905626ba041c1bb1002162c381807b8d3e087203ac06500f6002403a407d97ce1c0a03dcc8700ea0d2c012807b10fe02ea03dc07506621c44300834b004a1a6c980807b028e1f1418e8a9d03b61a4c24782010f460b2a03dc60106624adc46a4075808a162c0dd880100fe309c65386c917cd011602280650376200403a834b190e009443f80070a761a6c19880bb04261c440a380c106be022c2714075801e01d43df889710ee1c0a03acc87004a2b7c022c1bb1002003c4c087070e0600ae02981eb037620043b0802a804b01f4342806500ea009458d807b03e227a2012c0250d361924109868500ca003c3418b8700ea01048be874d008a415c3af854b02b901f634280650d062e1c03a8041004a003c8be874d010221cc03dc68500ca0094007927d008a0d145804075800e0092022c025000e009400786850d0601d45c3874d15ea304c0228a28804b009403ac68500cb004c06a40418b0216146384025804a01043418b870d0a2bd4514820f0cda002460e8a9b0b0a444c2ee87650ae21342020c0250d062e1c342866d0012177456e809716ca0b5457d847f14ee2e2c0f79112804b2e0c0208065145228cc012868300df2e1c2c080e680cb1a0c5c385f901e9011643a869f01e901063418b870b0200943428af501ce2c02012cd590d0a0a3c2be85dd118d004e00980490026001c0098045008200942eb80a90bba1c1c42683970fda0942012c0250025011600980a9002600042d08013000201142d28332808b010400980010a9a0114334869b03b616fc16e40458026001c336800b002603e42c580410e0e0552009c01306920bbc1e34013878e01140fa8065008201bc34980b3068e004c060808b00461acc03a87e280df07d4037800b0cda0114235816b0082012c294827f251901d61a380b326024ad4469404580ca004c02280ad0f7a42ba01cc26f018d008e19781970071004e197807d0046004c03d818303250116162804500c901be0328d5100ca07d41e3806f19fa01040ea80750d2602cc120407580ca0f1c037804119ee023429d869b0c920814063406f8a760d2404180fa80cb0194026c16b00ce002c026406583c6014a026ce2515b101161978bac808301140208d4d02d62f9c007804d0c9219b4005806500a626940f5806f0c19019629b8064809b01146a6816b0082003c34986bf009a186c69d853702d60104469808b11ba040c56c867505aa1a344008761112a0b8a026c053134a01340f5806f906617d458c404d97ce479456c4045808235340b58d5f05da01045608d4d02d62f9c007800b089e1832020c669000201042d280508083010400784f7008201bc022804d00010116020806f001e02e4022406f801e2b8a022c1a9008901360f590fa808b162c41d877127a9010629a8075004900b629a84850a9a013454980b680570dac17240098056012400485a103ee07e40f585dd000e19a401680d503761a144008761009601044578b4516c60b7c23682d30a0e12345b74041809200b406a81bb10021d8400481eb000e00ac34285a103ee07e42eb86690d2e030c0209143091901061bd85f5043900b601585dd005a02ac2d18b8b000e012c57d8b4716ae2dc42fa848109be1c8a016c0070092) (q (ReplayFast.packedGroup 6 0x1ae2788045163e1a2c403873300d608cc037809b00cf12dc033406b89e2011458f868b10021d842c59113009e0b94670806b072e04342fb894e80230044010406f927e24e43ad892a80cf20043b0824300ce01ae5798945037a297a033c8070e6620043b08045041e179c6c391130b76216a027d02501362522016c00b0042001c0278031005e00040169117109a0942027c009004101364de81bd122900e6019801a804315f40108b3115b2013c026803906fe2c8c538404f80f613c433a868f10021d8488989f8809b2e1456c807b09e2493c16a833710021ffc40587610ed61db406e938306c100e6010807b09e20134022803910161db43ff876b10021d840278b2915de19ec66e81391a2d013e0228039100214b4085404d808a2c746588c148073204c45d4021878e05ac03d80390042014c0f5804d09d620cc586404d80a607ac009816b009a389458e404d80a607ac0b5881310021d840268899204a2c34577846d02b6308400d404d80a607ac712894a804300e40b5802100f6004c632925110121d6440087a7009a028a010c03902d60c9c5ee84190e4e204c3ff925700f60ebc27e91f7004201c2026d0c100f6032460a84fb171a150a01cc003009a013c29d832d02d6004c033810305fa0aac01c808d01f60cd42a98353170215e43038bd716fe4aec13d816d25e9019e02793b710021d840b58ad907023b0a027c04d02d6004c0018c73065a18044cd8213006f0bbc00d896b26fa1052010c003065e0b34300814d153a006e0108b7100362dcc03a80ab1646019c01b88f1160a06ec40183ff24e61bfc4808d34806f00dc00d81df16e219c434688010fa623f201bc02100362dcc5b88075164600dc02786c9155d019e01b80670042006c5b98b7100ea2c8c02790f11065019e010801b16e62dc403a8b2303be02ac01b83ff057500de010801b16e62dc403a80ab16d5006e00d8b71006e0784079804a806f006c5b881bb10021f4c2f986bb0d2a019c8b9807b044a0f141bd401b803629b45b880210d76214c01b401b8012314c0358b710042013c0dd88010fa601bc62b88fd003501be5b882a5009501ae0048b710376200434a8b6b00cf0a745a64057862206e202ac5f90d2a49d201fc39b0035008601f806700f62dc4035805500a607ac010899d20da06ea02ac06b007e0154035803f00ae2dc2035c2e116e1019e5b88959020e0a9c27880671e09015e0038c0f17fd0156003899c80870e741d79038807f012c5b8803f01aa06ec4008043001201fc5b99117109a1c0c0dd880100ae01542e78ab080af17d44cf40558a5635da021c1bb100225643838b6f07722daa01fcb7100262dcc33781d8806f15bc5b5401b878a01ea001c6690cd6010c01b807b00ae000c1d7827707e20fac7194003807e015c01b80430006006c334866b075e38ec1fe825d1b8d00fe02b803700f600fc334866b1bfa0ebc0594037800619ac307800308ea010c01f86690c9219ac037806b0d2600dc04c80770bb6102c2658087012601546f68de91bde380c1d084b50d822fea02ac055019e08a404a8dbb1b6e36cc14580b6812b00fc66080b10df6364c6c780b71b29024e01f8dff1b4208a46e58cc1016101de3118002806f000c3118e6100de391c22b806b1c5606b401f8dfd0516010c06783df00aa000c73185db00ee02542db80371b8e04cc66080b1017d01ae324806f000611d41ef806b0086015401f80a70c46176c35f80b91cc237f47238e6308b6033c14680ad1a6e13040d580a9012502b6357864f06022eac28a80ac817319ac3348099010e0e842fc8b4f0172135414740b98cd62d8482f8bf8814f000c0358043012a11d401f866b0816132c0438ded0452364c9998db6812b102c71d406f880a000a02bc0030cd6183a021c0030cd6006c3078cb8803719ac09e84751031000e01f801b106e015400180bb0d5e19a4324864f008637f470b85751caa398469b939b064e0c142268b0b1c561a4c6e38515035a0a2c1ee8543045202e2021c6af0cd615e427b401b807e006c1ef8003017619ac64e8cb5197a320c65c80bd089a101c656805b09ee2c2c650855f19124e6c23781a7194a1e841458218803702ec01f86ad0c6219ac07080a700f619ac27c86f8800702ec01f86ad0c62181400d81eb0006010c3348c390d5e193c62188870826144c2b240438cd22d7c33580430cde1ebc46c8bf6808717e4335804517f602540e64003807e1ab4318866900360c7403781fd04960ba408f80bb0c0a19ac0218e59197a37fc7248dcb0452000c06180570b6603140738a2880af19a433580450ce61a2c40087d3104a28ac2b18a4c8087015c0d584c1008501be233827c808700fc7218def195a36ec05e844d051208a410b401b817600fc35686310c0a19a4358866b008601bc00d85c91982174c13d80cb010201140ba83cf098237bc1158cac819736842608d9480df047c01f86ad0c62181433580c3018a032c0378a28819700fc35686310c0a047c06180c50cd6011440e868b100e1ccc0658a25145616041e784c10b71032e01f866b008a047c061881d0d5a18c430287c7018b19a43358a4b1446291c57280450d1629344008807079e1ccc26085b90c861312061c03f0d5a18c430286690cd618542ed85c900f6030c5258a23149a44a425b8a3f1aa2) (ReplayFast.packedGroup 6 0x357c0638d1d01a601bc17a8082801f010c01286bf001e006c00980430c0a105c00380d314f21f9c3ba8e65065207c40154043800e0f145e64037801200b62fc80d2804f02ac00fc46d00f500665a78b291112009a00bc2ef0092005c00283af017e0064001860100f60b3400f8631005a063c2ef87c50b8e19f405b8450805b0b3430086310c0a012406982350fd2004a00fc01919b211cc23c801e8033001400b807b0092034c27e8d59003202dc08b8e9b00da010c0154019865a180400280171ab213f42f4802d00f6012453980bf1e6a01b4037400582b6005c00c8005053602ec03d84fb039e01bc0368f4c800b016400c815b00360cb4166835b0c02092c6a9800511260f9420c82b90c124e6c17f9283083a2a34027401982b60cb430080191aa6224401b80128033056c00d8017065a0b34024860104b2011c31882ad0bbe18542e3861700c200b496480190a1a0ae2030c07b064e07ec5054047802e0964023896b25a211ea00bc0170025007e70881a5064d005e7088017215e11c423b832719b2069417740178bb60cb4166804906b61804125860501b20bbc15687f718920184981861f088e119c19382e706024c142e8801700b2007c016818b030e04ec09180d7012a0a1c108858d026a068a04ac0d30bda02543f440d999b211c423b82b705dd0356090807a80ab03ac037402383e60b9407480548003000401140d380022e0a049c00101250106000804081a300048a740978002025a067c001263d033600081588197000426d405f8002017a01dc001007500a600080288193000408c40c780022e1a040c001010103160009350818700042b840c18002179205fc001033102f6000874c817700041ee40b980022a7a05bc0010f1502d600090da816700045b240b180022cda057c001176102b60008926815700044d540a9800224f2053c00115e902960008a428147000452c40a180022aea04fc001150902760008ad0813700045de409980022e3a048c001188d023e0008c6e811b000453b408380022b7203ec00116ad01e600088b480e300044b1406f800227fa034c001137501960008aa680a7000451940458002274a01cc001132d00ae0008a28804f00044c5401380022e2a008c00100fe0fd2005c4850035000600880010056002c00480131572046c08685fd0c4d004e0058009002200040dd8013005647242ee807b0fda009c55c88090eb2058c05140118026214c0054001802600ac0058011000201140dd88010ec208943818e790b4600e2022c0750b150006015800b000207ac041821d00f2213201cc63f0d2e44e4567402b800e002a013c00b000207ac03c400b80ca004c013802b001600e461d86730d1620044d9886918e500ae0158039170100ae0348601004e004c01c8bf100e2014c01581eb04da1f1418e80451f16121465f402ba76e200401c806f130a00ac5b440718c0201a4038802700a607ac013804580722edc022821c80df00e4434899080d317d40138039134a39e2013c0390376200c013801b02120c52013c0270d3a01ac032c01100160f1c01c8a7105ee2cc2013c04b004e1804032801b066201ba032c1bb1002147c01c807d008b00e4084402783762004034804a8027004c02580a5008a009c59181bb1006003c00d8ac10629009e05280650d0a01141a58027190e21fc02981fd199a180406082cf13ea0f1442b40278096004e0528045004e002c03281bb1002004c01c8b23011a0c9401c8685020a2572046c039002601944d780b51769009e01381bb100201a601c8ac10a5201f2013c0310089004601c89f9004e023404780690022245c0488a01002602d44f64091811a01a40dd8801004e245c404875900f6023c34a85cf191e26fc02489ec80d302340348027122e1f344f84069811e023401383a900021a440f58801101243ec03487bb0eb2006c48b811113e5023e01384eb0bba01ea046c075008a214a013c027007227e2045c10300b721e400d4059803e1c9a01cc19b00b206ec401803880b3023c02983310119008e0078023006204345ab40238062175c5c3807f094202744c5401f803e1a9c19782cd04f64fec125835b03a610642d8805905124e740f3837126f61b64076820a803f10641ad801f014204bc01186a9065e09bc04f81928047104c309805b0d3a092c0e9828b26464df422380910421007e354869d0d4e092c197835b00460da499982b103ce09a40e982f119e24dec30490810422114c0ab4003809214ec1978569003e022c67e824b06b60c9c16680fb02860ac40d284470006013e2a7815303a616c417880d30225007e29d801f083209cc027409583d6031c5c181f1015d024e47f808d8c0201ba043c23f082201ea03bc1f3019901d605588528007000c387405180060142038c003133501be0018a9c80d7000c10940678006163a027c00324f1013600187f8805f000c101402d80061ae2010c4d708c50046010807b000e00b4022802f001200442c3804509e21a44403873310021d842c5804d009e12dc033928f144e1dc44e2404f808a335c6a1804f129e20fc119404f8bee01bc489404d808a13c434888070e66026c4d48921135a269c3ad8948802300842eb8021001200b4022802f00f6001c2ff80110b5607ac2788045163e1a2c400876100d6013c812804d13cd))) (q (ReplayFast.packedGroup 5 0x14e02e80aa802300443e180d300aa012a008c5d70021001601b80050022175c560404d806e00ac005806309560e4c1d4807701a5004600b8010808b01140518053014a03142fe80d4803b07b400a40198082130a008c01900220034437800e803300dc0028ac10102034c2ef80130002031c2c085990fa21c6c0268019003901363ed8769006e00ac00588490959006e015800b003500de026858b00b200dc093807c809b01f402c8001006e0264026806b00da0232035c0070d2a034c03580130052160c2908cd480db001c34a80d303e614b493a405980fa016400883a101a5016603e804d80021f0c0068037009a1bfc3d480b7126e02ca026c0010f86003401b80b700961bfc0038763008f034c02382e4806f00dc437401b803603c422c8bb3023900be06280588033181c04c4015803e0282001c003003202da001c53b02060cbc0c88003056615e43d280f7002a00bc02692f5025d00be29d857902060acc001850501ee0cbc12a802e8033040c29c801700320acc19781910af2351c485865d011201340d880fa80c7002c066406183e2034a018c1510061017667680a080b3011467680ac80a302d49a1808e809f152401e88ca80930fe403d404380da01ea020c3c300f500f6269807a8037145400d40318a32006a015c535003500a634e801a804b14ac73440118002214a007c007000202642eb80cf01720594065400d8a6201c2000c001001a01fc6af80c71582003c069863f011a0344837400f8002003403f8d5f018e003c0698581010206d40ee400d801a05c400780091646024c0698707002200945a74011801a05c404987070012034c6af805d018d0036000800d00fe034c0408d5f018e004458a87db0ed20b9400cc10700e1003600686850001003600080091abe003c0098697018e034c2f9800d108a006411c87f101820e84012c0eb005500661c987f0801b003c00480d30026357c063801907263c1c0064019909a17cc34b87f0801b003c009800901a617cc6af86970536177c0068087099200a405e869316220cd400c400d9abe031c0048013001e18042ef80790036010446b83d1001a18140258257016500066af800f008617fc2ee873b008617740078063001e357c021800900621774012807b00261eac000801a804b0094063802b014e083c28780c309ea35648d040018086002401885dd00f611b402485ff1abe031c007839909be00041918209032a13d4311803c8003010c00485dd00f60e64024800f0062162c2ff8051000235aa024c043001201240f6808c8093357c02180090bba00c400780968087034c021804783e201ba021c0d30bf2) (q (ReplayFast.packedGroup 4 0x34352876d0e0212fc00c802f003a158415a890f04be05e4013402180ca02a402780a08037005c00686950d4a1da400780050bfe00dc08182e503d600d400d8036803317740024017806e01d4002400f801e001400088530bba001c02880130bfa019405480a10cf2013c01e87cb0efe175c00c80c6802700048b8400f800a148c0074005805a00140098523002e012a009c0230025001606985f9006e002c01f86950026001400686a50ed200844458103008d00860258005001a005a002c0370052001200bc03f0076071401080b2800b00dc01f8695002600ec1e2800502de02840198b2d249500160268017007e1a5400980d3000a06d200bc0370016004c015803b007e1a5406986a50eda015c0e283c5002d015e01d890f00dd013601b800b005600fc34a80d3001a166c046403f80020262019c5290141004e009804d01a600dc03780611cca1dd401f8033001a00a60148726809b023401d80d300de010c039403f80021f0c47780d28077000c0584023878a00da00bc0370b360282008c01f01a9001601b8079000602c40f984f3000a148c005804d00c6015c063802905ca019c3af808300761dac33d400594fe1da401140038002005c0088003000e020400282e5000e034c01b87650e5200fc2ce4055801a1a5406a805f0889) (ReplayFast.packedGroup 3 0x2002400240018006002c04f8037165600142fe80010136001c03a80af001a0064008400b800a001c01b800f0056002c00b83b70002000c00c801500260274048808f019201a401e801f010a332c4404015801e005c00c8005001a000400a801b0bfa01940508021007a1f2c2eb8777018e010402480430089006e34a800d006e002c01587010e061cbc3e480210036014c0558393010a016c2218103082600c40be401b801a1a543528721006e035402a805f00720e4c0458024802b006400a85fd0d2a003c00b8019001a00dc38187c90036016c1c98021002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37113 : (runProg 6 (evenMask 217) (s37113,get4 s37113 0) p37113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h111 h116 h117 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37113 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R Z7078 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5114 u29 29) u84 84) u93 93),(R Z7753 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R Z5764 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6524 u111 111),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,Z7244,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,Z5242,Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z5960 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6731 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,(R Z4666 u124 124),(R Z7437 u80 80),Z436⟩,⟨Z1373,(R (R Z5479 u107 107) u124 124),Z1373,Z1373⟩,⟨Z2297,(R Z6132 u28 28),Z2297,Z2297⟩,⟨Z3384,(R Z6818 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z683,Z5013,Z7584,Z683⟩,⟨(R u65 Z1689 65),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6350,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z6922 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7122,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5150 u84 84),(R Z7791 u111 111),(R Z967 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5788 u124 124),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 Z2907 120),Z6572,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4395 u29 29) u93 93),Z7273,(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5278 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R (R Z5990 u28 28) u68 68),Z2171,Z2171⟩,⟨(R u62 Z3182 62),(R Z6748 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4914 u84 84),(R Z7469 u80 80),(R u12 Z496 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5504 u117 117) u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6188,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R (R Z6843 u28 28) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),(R Z5034 u124 124),Z7614,(R u7 Z714 7)⟩,⟨(R u38 Z1729 38),(R Z5620 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z2590 116),(R Z6390 u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z6955,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R Z7155 u111 111),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R (R Z5174 u84 84) u117 117),(R Z7841 u111 111),(R Z1070 u93 93)⟩,⟨(R u38 Z1945 38),(R Z5810 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4466,(R Z7300 u80 80),(R u71 Z333 71)⟩,⟨(R Z1207 u56 56),(R Z5299 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,(R Z6028 u68 68),Z2207,Z2207⟩,⟨Z3231,(R Z6767 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4952 u29 29) u93 93),Z7503,(R u12 Z553 12)⟩,⟨Z1584,(R (R Z5525 u29 29) u93 93),Z1584,Z1584⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3509,(R Z6868 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z775 12),(R Z5060 u84 84),Z7661,(R u12 Z775 12)⟩,⟨Z1771,Z5665,Z1771,Z1771⟩,⟨(R u116 Z2642 116),Z6428,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3750,Z7037,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4158 u84 84),(R Z7195 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5215,Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z5837 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z6690 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4595 u107 107),Z7387,Z387⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5434 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,Z6082,Z2254,Z2254⟩,⟨Z3326,(R (R (R Z6790 u68 68) u80 80) u111 111),Z3326,Z3326⟩⟩,⟨⟨Z626,(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z7530 u28 28),Z626⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5554 u29 29) u93 93) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6304 u80 80),Z2459,Z2459⟩,⟨Z3564,(R Z6891 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),(R Z5095 u84 84),Z7708,(R u65 Z851 65)⟩,⟨Z1819,Z5692,Z1819,Z1819⟩,⟨Z2723,Z6480,Z2723,Z2723⟩,⟨Z3789,(R Z7058 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z7085 u28 28),(R u1 Z15 1)⟩,⟨Z921,(R Z5121 u84 84),(R Z7759 u28 28),Z921⟩,⟨Z1855,Z5769,Z1855,Z1855⟩,⟨Z2839,(R Z6538 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z284,Z4350,(R Z7250 u28 28),Z284⟩,⟨(R u7 Z1135 7),Z5248,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5966 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3069 u107 107) u124 124),(R Z6735 u68 68),(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4704 u124 124),(R (R Z7445 u28 28) u80 80),(R u12 Z453 12)⟩,⟨Z1377,(R Z5486 u124 124),Z1377,Z1377⟩,⟨Z2308,Z6144,Z2308,Z2308⟩,⟨Z3390,(R Z6823 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z5017 u117 117),(R Z7591 u28 28),Z695⟩,⟨(R u65 Z1698 65),(R (R Z5580 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6358,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z6926,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7131 u28 28),(R u65 Z32 65)⟩,⟨Z976,(R (R Z5155 u84 84) u124 124),Z7808,Z976⟩,⟨(R u38 Z1925 38),(R (R Z5792 u107 107) u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6584,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4403 u29 29) u93 93),Z7278,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5284 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z5998 u68 68),Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z6752 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4920 u84 84),(R Z7474 u80 80),(R u12 Z503 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5511 u29 29) u93 93),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6200,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3472,(R Z6850 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z5038 u117 117),(R Z7620 u111 111),(R u7 Z722 7)⟩,⟨Z1752,(R Z5630 u124 124),Z1752,Z1752⟩,⟨Z2605,Z6406,Z2605,Z2605⟩,⟨Z3710,Z6976,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,Z7162,(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5179 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6642 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4486,Z7316,(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z5305 u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨Z3255,(R Z6775 u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z561 12),Z4959,Z7513,(R u12 Z561 12)⟩,⟨Z1589,(R (R Z5531 u29 29) u93 93),Z1589,Z1589⟩,⟨Z2407,(R Z6256 u28 28),Z2407,Z2407⟩,⟨Z3521,(R Z6874 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z782,(R Z5065 u84 84),(R Z7675 u111 111),Z782⟩,⟨Z1787,(R Z5672 u107 107),Z1787,Z1787⟩,⟨(R u116 Z2646 116),Z6436,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3759,(R Z7043 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4182 u84 84) u124 124),(R (R Z7199 u80 80) u111 111),(R u12 Z159 12)⟩,⟨Z1108,(R (R Z5225 u29 29) u93 93),Z1108,Z1108⟩,⟨(R Z2024 u111 111),(R Z5845 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6714 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4614 u107 107) u124 124),(R Z7405 u80 80),(R u1 Z398 1)⟩,⟨Z1352,(R Z5452 u124 124),Z1352,Z1352⟩,⟨(R u12 Z2258 12),Z6102,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3339,(R Z6798 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z647,Z4983,Z7547,Z647⟩,⟨Z1637,(R (R Z5559 u29 29) u93 93),Z1637,Z1637⟩,⟨(R Z2475 u64 64),(R (R Z6312 u28 28) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩,⟨⟨Z859,(R (R Z5100 u84 84) u124 124),(R Z7727 u111 111),Z859⟩,⟨Z1825,(R (R Z5703 u117 117) u124 124),Z1825,Z1825⟩,⟨Z2738,Z6498,Z2738,Z2738⟩,⟨Z3806,Z7062,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,Z7096,(R u65 Z19 65)⟩,⟨Z935,(R Z5130 u84 84),(R (R Z7767 u28 28) u111 111),Z935⟩,⟨(R Z1866 u68 68),(R Z5775 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2849 u56 56),(R Z6548 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4370 u29 29) u93 93),(R Z7256 u28 28),(R Z295 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5256 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5974 u68 68),Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6739 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4730 u124 124),(R (R (R Z7450 u28 28) u80 80) u111 111),Z484⟩,⟨Z1386,(R Z5490 u117 117),Z1386,Z1386⟩,⟨Z2318,Z6155,Z2318,Z2318⟩,⟨Z3430,(R Z6832 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R Z701 u80 80),(R Z5023 u107 107),(R Z7596 u28 28),(R Z701 u80 80)⟩,⟨Z1706,(R Z5589 u107 107),Z1706,Z1706⟩,⟨Z2560,Z6368,Z2560,Z2560⟩,⟨Z3653,(R (R Z6936 u28 28) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3919 u29 29) u93 93),Z7141,(R u1 Z36 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5161 u84 84) u107 107) u117 117),Z7819,(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1929 38),(R (R Z5798 u107 107) u117 117),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6600,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4414 u29 29) u93 93) u124 124),(R Z7287 u111 111),(R u71 Z325 71)⟩,⟨Z1183,(R Z5288 u117 117),Z1183,Z1183⟩,⟨Z2187,(R Z6006 u68 68),Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z6756 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4928 u107 107),(R (R Z7483 u80 80) u111 111),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5515 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6210,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3491,(R Z6857 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),(R Z5045 u124 124),Z7636,(R u71 Z745 71)⟩,⟨(R Z1760 u102 102),(R Z5636 u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,⟨Z3716,Z6988,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4123 u84 84),(R Z7173 u80 80),(R Z87 u68 68)⟩,⟨Z1080,(R (R Z5185 u84 84) u124 124),Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z5822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6664 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4510,Z7347,(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z5312 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2246 12),Z6052,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z6782 u68 68) u80 80),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z599,(R Z4964 u124 124),Z7518,Z599⟩,⟨(R Z1601 u93 93),(R (R Z5545 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2413,Z6270,Z2413,Z2413⟩,⟨Z3528,(R (R Z6882 u68 68) u111 111),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5069 u84 84) u117 117),(R Z7690 u28 28),(R u1 Z823 1)⟩,⟨Z1792,(R (R Z5678 u107 107) u124 124),Z1792,Z1792⟩,⟨Z2656,Z6452,Z2656,Z2656⟩,⟨Z3775,Z7047,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,(R Z4218 u107 107),(R Z7217 u28 28),Z194⟩,⟨Z1116,(R (R Z5229 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u120 Z2062 120),(R (R Z5858 u117 117) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),(R Z6718 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R Z7417 u80 80),(R u65 Z418 65)⟩,⟨Z1360,Z5468,Z1360,Z1360⟩,⟨(R u12 Z2262 12),Z6108,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3353,(R (R Z6803 u68 68) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z652,Z4992,Z7557,Z652⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5564 u29 29) u93 93) u124 124),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2480 u64 64),(R Z6324 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3609,Z6900,Z3609,Z3609⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5105 u29 29) u84 84) u93 93),(R Z7741 u28 28),(R u26 Z879 26)⟩,⟨Z1833,(R Z5754 u107 107),Z1833,Z1833⟩,⟨Z2772,Z6508,Z2772,Z2772⟩,⟨Z3825,(R Z7069 u80 80),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,Z7107,(R u65 Z23 65)⟩,⟨Z943,(R (R Z5136 u84 84) u124 124),Z7778,Z943⟩,⟨Z1885,(R Z5781 u124 124),Z1885,Z1885⟩,⟨(R u120 Z2858 120),(R Z6556 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4390 u29 29) u93 93),Z7267,(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u58 58),(R Z5982 u68 68),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6743 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4909 u84 84),(R Z7463 u80 80),(R (R Z490 u76 76) u90 90)⟩,⟨Z1390,(R Z5495 u117 117),Z1390,Z1390⟩,⟨Z2346,(R Z6176 u80 80),Z2346,Z2346⟩,⟨Z3446,(R (R Z6839 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨Z705,(R Z5028 u107 107),Z7607,Z705⟩,⟨(R u38 Z1723 38),Z5611,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6380,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3663,(R Z6940 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4050 u84 84),Z7148,(R u1 Z40 1)⟩,⟨(R Z1044 u29 29),(R (R Z5168 u84 84) u117 117),(R Z7827 u111 111),(R Z1044 u29 29)⟩,⟨(R u38 Z1934 38),(R (R Z5805 u107 107) u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z2941 57),Z6612,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u29 29) u93 93),(R Z7294 u80 80),(R u71 Z329 71)⟩,⟨Z1199,(R Z5294 u117 117),Z1199,Z1199⟩,⟨Z2198,(R Z6014 u68 68),Z2198,Z2198⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6760 u68 68),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4932,Z7495,(R u12 Z547 12)⟩,⟨(R Z1574 u29 29),(R (R Z5520 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2386 126),Z6220,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z6863 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z770 12),(R Z5053 u117 117),(R Z7646 u28 28),(R u12 Z770 12)⟩,⟨(R Z1764 u102 102),(R (R Z5648 u117 117) u124 124),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2634 u52 52),Z6420,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3733,(R Z6996 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7189 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R (R Z5192 u84 84) u124 124),Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R Z5830 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6678 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4582 u124 124),Z7377,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5425 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6068,Z2250,Z2250⟩,⟨Z3320,(R (R Z6786 u68 68) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4971 u29 29) u93 93),(R Z7525 u28 28),(R Z620 u29 29)⟩,⟨(R Z1605 u93 93),(R (R Z5550 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2425,Z6292,Z2425,Z2425⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z5090 u84 84),Z7699,(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R Z5685 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2695 116),Z6468,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3782,Z7054,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4314 u29 29) u93 93),Z7223,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R (R Z5234 u29 29) u93 93),Z1123,Z1123⟩,⟨(R u120 Z2076 120),(R (R Z5871 u117 117) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3030 57),(R Z6723 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4646,(R Z7427 u80 80),(R u65 Z427 65)⟩,⟨Z1368,(R Z5474 u107 107),Z1368,Z1368⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6120,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3373,(R Z6811 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4998 u117 117),Z7574,Z663⟩,⟨(R u1 Z1663 1),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z6334 u80 80),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3615,Z6911,Z3615,Z3615⟩⟩,⟨⟨Z909,(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z7748 u28 28),Z909⟩,⟨(R Z1843 u52 52),(R (R Z5759 u107 107) u124 124),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6514,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3837,(R Z7074 u80 80),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R (R Z7079 u80 80) u111 111),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5117 u84 84),(R Z7754 u28 28),(R Z915 u90 90)⟩,⟨Z1849,(R Z5766 u124 124),Z1849,Z1849⟩,⟨(R u126 Z2816 126),Z6530,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,Z4330,(R Z7245 u111 111),Z247⟩,⟨Z1128,(R Z5243 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R Z5962 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),(R Z6732 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,Z4670,(R Z7438 u80 80),Z440⟩,⟨Z1374,(R Z5480 u107 107),Z1374,Z1374⟩,⟨Z2299,Z6136,Z2299,Z2299⟩,⟨Z3385,(R (R Z6819 u28 28) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z684,Z5014,(R Z7588 u28 28),Z684⟩,⟨(R u65 Z1692 65),(R (R (R Z5575 u29 29) u93 93) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z6923,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7124,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5151 u84 84),Z7798,(R Z968 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5789 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6576,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4399 u29 29) u93 93),Z7274,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5279 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R (R Z5992 u28 28) u68 68),Z2173,Z2173⟩,⟨(R u62 Z3191 62),(R (R Z6749 u68 68) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4915 u84 84),(R Z7470 u80 80),(R u12 Z497 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5505 u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6192,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3469,(R (R Z6844 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),Z5035,(R Z7615 u111 111),(R u7 Z716 7)⟩,⟨Z1736,(R (R Z5621 u107 107) u117 117),Z1736,Z1736⟩,⟨(R u116 Z2598 116),(R Z6392 u111 111),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3691,(R Z6961 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u107 107),Z7158,(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z5176 u84 84) u124 124),(R Z7843 u111 111),(R Z1072 u117 117)⟩,⟨(R u38 Z1948 38),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4467,(R Z7301 u80 80),Z334⟩,⟨(R Z1208 u56 56),(R Z5301 u124 124),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R Z3232 u64 64),(R Z6771 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4954,Z7506,(R u12 Z555 12)⟩,⟨Z1585,(R (R Z5526 u29 29) u93 93),Z1585,Z1585⟩,⟨Z2403,Z6244,Z2403,Z2403⟩,⟨Z3510,(R Z6869 u68 68),Z3510,Z3510⟩⟩,⟨⟨(R u12 Z776 12),(R Z5061 u84 84),Z7667,(R u12 Z776 12)⟩,⟨Z1773,(R Z5668 u117 117),Z1773,Z1773⟩,⟨(R u116 Z2643 116),Z6430,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3754,(R Z7038 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4162 u84 84),(R Z7196 u80 80),(R u12 Z152 12)⟩,⟨Z1105,(R Z5218 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z5841 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6698,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4598 u107 107),(R Z7398 u80 80),(R u1 Z389 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5439 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2255 12),Z6084,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3328,(R Z6794 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z629,(R (R (R Z4977 u29 29) u93 93) u124 124),Z7533,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6308 u80 80),Z2461,Z2461⟩,⟨Z3566,Z6892,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),(R Z5096 u84 84),Z7713,(R u65 Z853 65)⟩,⟨Z1820,(R Z5694 u117 117),Z1820,Z1820⟩,⟨Z2729,(R Z6484 u111 111),Z2729,Z2729⟩,⟨Z3801,Z7059,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,Z7087,(R u1 Z16 1)⟩,⟨Z922,(R (R Z5123 u84 84) u117 117),(R Z7762 u28 28),Z922⟩,⟨(R u116 Z1856 116),(R Z5770 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2840,(R Z6542 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z287,(R Z4354 u117 117),(R Z7251 u28 28),Z287⟩,⟨(R u7 Z1137 7),(R Z5249 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5968 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6736 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4706,(R (R Z7446 u28 28) u80 80),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1379,Z5487,Z1379,Z1379⟩,⟨Z2310,Z6148,Z2310,Z2310⟩,⟨Z3425,(R Z6825 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z696,(R Z5019 u124 124),(R Z7592 u28 28),Z696⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5582 u29 29) u93 93) u117 117) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6360,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z6928,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R Z7132 u28 28),(R u65 Z33 65)⟩,⟨Z982,(R Z5156 u84 84),(R Z7809 u111 111),Z982⟩,⟨(R u38 Z1926 38),(R (R Z5794 u107 107) u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6586,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4404 u29 29) u93 93),Z7279,(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z6000 u68 68),Z2183,Z2183⟩,⟨(R u126 Z3199 126),(R Z6753 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z519,Z4922,(R Z7475 u80 80),Z519⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5512 u29 29) u93 93) u107 107),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2364 62),Z6202,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3473,(R Z6851 u68 68),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z723 7),(R Z5040 u124 124),Z7623,(R u7 Z723 7)⟩,⟨Z1753,Z5631,Z1753,Z1753⟩,⟨Z2611,Z6408,Z2611,Z2611⟩,⟨Z3712,Z6978,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4108 u117 117),Z7163,(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5181 u84 84) u124 124),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z6644 u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4498 u117 117),(R Z7322 u28 28),(R u7 Z338 7)⟩,⟨Z1222,Z5306,Z1222,Z1222⟩,⟨Z2243,(R Z6043 u80 80),Z2243,Z2243⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z6776 u68 68) u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z4960,Z7515,(R u12 Z564 12)⟩,⟨Z1597,(R (R (R Z5542 u29 29) u93 93) u107 107),Z1597,Z1597⟩,⟨Z2408,Z6260,Z2408,Z2408⟩,⟨Z3522,(R (R Z6875 u68 68) u111 111),Z3522,Z3522⟩⟩,⟨⟨Z811,(R Z5066 u84 84),(R Z7682 u111 111),Z811⟩,⟨Z1788,(R Z5673 u107 107),Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R Z6438 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3760,Z7044,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4184 u84 84) u124 124),(R Z7205 u28 28),Z160⟩,⟨Z1110,(R (R (R Z5226 u29 29) u93 93) u107 107),Z1110,Z1110⟩,⟨Z2030,(R (R Z5848 u117 117) u124 124),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6715 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4616 u107 107) u124 124),(R Z7412 u80 80),(R u1 Z404 1)⟩,⟨Z1353,(R Z5464 u107 107),Z1353,Z1353⟩,⟨Z2259,Z6103,Z2259,Z2259⟩,⟨Z3341,(R Z6799 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z649 u93 93),Z4985,Z7548,(R Z649 u93 93)⟩,⟨Z1643,(R (R Z5560 u29 29) u93 93),Z1643,Z1643⟩,⟨(R Z2477 u64 64),(R Z6316 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3572,Z6896,Z3572,Z3572⟩⟩,⟨⟨Z864,(R Z5101 u84 84),(R Z7734 u28 28),Z864⟩,⟨Z1827,(R Z5704 u117 117),Z1827,Z1827⟩,⟨Z2740,Z6500,Z2740,Z2740⟩,⟨Z3808,Z7064,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7097 u28 28),(R u65 Z20 65)⟩,⟨Z938,(R Z5131 u84 84),Z7771,Z938⟩,⟨Z1871,(R Z5777 u124 124),Z1871,Z1871⟩,⟨(R Z2850 u56 56),(R Z6550 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4371 u29 29) u93 93),Z7259,(R Z296 u102 102)⟩,⟨(R u7 Z1145 7),Z5257,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u58 58),(R Z5976 u68 68),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3124,(R Z6740 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4904 u84 84),(R Z7455 u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨Z1387,(R Z5492 u124 124),Z1387,Z1387⟩,⟨(R Z2342 u111 111),(R Z6160 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3437,(R Z6833 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R Z702 u80 80),(R Z5024 u107 107),Z7599,(R Z702 u80 80)⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨Z2570,Z6370,Z2570,Z2570⟩,⟨Z3654,(R Z6937 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3939 u107 107),(R Z7142 u111 111),(R u1 Z37 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z7820 u111 111),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1930 38),(R (R Z5800 u107 107) u124 124),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z2938 57),Z6602,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4415 u29 29) u93 93) u124 124),Z7289,(R u71 Z326 71)⟩,⟨Z1187,(R Z5290 u124 124),Z1187,Z1187⟩,⟨Z2188,(R Z6008 u68 68),Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z6757 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4929,(R Z7485 u80 80),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5516 u29 29) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2377 126),Z6212,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,(R Z6858 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),Z5046,Z7637,(R u71 Z748 71)⟩,⟨(R Z1761 u102 102),Z5638,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2629,Z6414,Z2629,Z2629⟩,⟨Z3718,(R Z6993 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u84 84),Z7175,Z88⟩,⟨Z1082,(R Z5186 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5824 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4554 u107 107),(R Z7356 u28 28),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5418 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2247,Z6056,Z2247,Z2247⟩,⟨Z3317,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z603,(R (R Z4967 u29 29) u93 93),(R Z7522 u28 28),Z603⟩,⟨(R Z1602 u93 93),(R (R Z5546 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2415,Z6272,Z2415,Z2415⟩,⟨Z3531,Z6884,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5071 u84 84) u124 124),(R Z7691 u28 28),(R u1 Z828 1)⟩,⟨Z1797,(R Z5679 u107 107),Z1797,Z1797⟩,⟨Z2658,(R Z6456 u28 28),Z2658,Z2658⟩,⟨Z3776,Z7048,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,Z7219,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z5230 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u120 Z2064 120),(R Z5859 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3021 57),(R Z6719 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R Z7419 u80 80),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5469 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,(R Z6112 u80 80),Z2279,Z2279⟩,⟨Z3357,(R Z6807 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z653,(R Z4993 u107 107),Z7563,Z653⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5565 u29 29) u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2491,(R Z6326 u80 80),Z2491,Z2491⟩,⟨Z3610,Z6901,Z3610,Z3610⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R Z7742 u28 28),(R u26 Z882 26)⟩,⟨Z1836,(R Z5755 u107 107),Z1836,Z1836⟩,⟨(R u62 Z2777 62),Z6510,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z7071 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,Z7112,(R u65 Z25 65)⟩,⟨Z958,(R Z5137 u84 84),Z7782,Z958⟩,⟨Z1888,Z5782,Z1888,Z1888⟩,⟨(R u120 Z2859 120),(R (R Z6560 u28 28) u111 111),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4392 u29 29) u93 93),Z7268,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5275 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z5984 u68 68),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6744 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4911 u84 84),(R Z7464 u80 80),(R Z491 u90 90)⟩,⟨Z1391,(R Z5497 u124 124),Z1391,Z1391⟩,⟨(R Z2347 u111 111),Z6178,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3447,(R (R Z6840 u28 28) u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z5029,Z7608,(R u7 Z707 7)⟩,⟨(R u38 Z1724 38),(R Z5613 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2585 u58 58),Z6382,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3666,(R Z6942 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4054,Z7152,(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5170 u84 84) u124 124),Z7829,Z1046⟩,⟨(R u38 Z1936 38),(R Z5806 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2942 57),Z6614,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4434 u107 107),(R (R Z7297 u28 28) u80 80),(R u71 Z330 71)⟩,⟨Z1203,(R Z5296 u124 124),Z1203,Z1203⟩,⟨Z2200,(R Z6016 u68 68),Z2200,Z2200⟩,⟨Z3211,(R (R Z6761 u68 68) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z548 12),(R Z4933 u117 117),Z7497,(R u12 Z548 12)⟩,⟨(R Z1577 u29 29),(R (R Z5522 u29 29) u93 93),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 Z2390 126),(R Z6224 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z6864 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z771 12),(R Z5056 u124 124),(R Z7648 u28 28),(R u12 Z771 12)⟩,⟨Z1765,(R Z5649 u117 117),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6422,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3735,(R Z6997 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4138 u84 84),(R Z7191 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R (R Z5208 u29 29) u93 93),Z1092,Z1092⟩,⟨(R u7 Z1997 7),Z5831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z6680 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4589 u107 107),Z7383,(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2251 12),Z6072,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3321,(R (R Z6787 u68 68) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z621,(R (R Z4972 u29 29) u93 93),(R Z7526 u28 28),Z621⟩,⟨Z1606,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1606,Z1606⟩,⟨Z2426,(R Z6294 u80 80),Z2426,Z2426⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R Z5092 u84 84),Z7701,(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z5686,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6470,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3783,Z7055,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4316 u29 29) u93 93),(R Z7224 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5238 u107 107),Z1124,Z1124⟩,⟨(R Z2078 u102 102),(R Z5956 u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),(R Z6724 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4648,(R Z7428 u80 80),(R u65 Z428 65)⟩,⟨Z1369,(R Z5475 u107 107),Z1369,Z1369⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6124,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3375,(R Z6812 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z667,(R Z5000 u124 124),(R Z7578 u28 28),Z667⟩,⟨(R u1 Z1666 1),(R (R (R Z5570 u29 29) u93 93) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R Z6336 u80 80),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3616,Z6913,Z3616,Z3616⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z7749 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),(R Z5760 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2790 62),Z6516,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3840,(R Z7075 u80 80),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,Z7082,(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R Z7755 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z5767,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨(R u38 Z267 38),(R Z4334 u107 107),(R Z7248 u28 28),(R u38 Z267 38)⟩,⟨Z1129,(R Z5245 u124 124),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5963 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R (R Z6733 u68 68) u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4686 u124 124),(R Z7440 u80 80),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨Z2304,Z6138,Z2304,Z2304⟩,⟨Z3386,(R Z6821 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z686,Z5015,(R Z7589 u28 28),Z686⟩,⟨(R u65 Z1694 65),(R (R Z5576 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6354,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z6924,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7129 u28 28),(R u65 Z30 65)⟩,⟨Z971,(R Z5152 u84 84),Z7799,Z971⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5790 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6578,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4400 u29 29) u93 93),(R Z7275 u111 111),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,(R Z5994 u68 68),Z2175,Z2175⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6750 u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4917 u84 84) u117 117),(R (R Z7471 u80 80) u111 111),(R u12 Z499 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5508 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u62 Z2358 62),(R Z6194 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),Z5036,Z7618,(R u7 Z719 7)⟩,⟨Z1740,(R (R Z5623 u107 107) u124 124),Z1740,Z1740⟩,⟨(R u116 Z2599 116),Z6400,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3696,Z6965,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,Z7159,(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5177 u84 84),Z7845,(R (R Z1073 u93 93) u117 117)⟩,⟨(R u38 Z1950 38),(R (R Z5813 u107 107) u117 117),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2947 57),Z6636,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4474,(R Z7303 u80 80),(R u7 Z335 7)⟩,⟨Z1210,Z5302,Z1210,Z1210⟩,⟨Z2212,Z6032,Z2212,Z2212⟩,⟨(R Z3233 u64 64),(R Z6772 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4956,Z7508,(R u12 Z557 12)⟩,⟨Z1586,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1586,Z1586⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3512,(R Z6870 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z777 12),(R Z5063 u84 84),Z7673,(R u12 Z777 12)⟩,⟨Z1779,(R Z5670 u124 124),Z1779,Z1779⟩,⟨(R u116 Z2644 116),Z6432,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3756,Z7039,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4170 u84 84),(R Z7197 u80 80),(R u12 Z155 12)⟩,⟨Z1106,(R (R Z5222 u29 29) u93 93),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5842,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6708 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4602 u107 107),(R Z7400 u80 80),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z6092 u111 111),Z2256,Z2256⟩,⟨Z3333,(R Z6795 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z632,(R (R Z4978 u29 29) u93 93),Z7535,Z632⟩,⟨Z1633,(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124),Z1633,Z1633⟩,⟨Z2463,(R (R Z6310 u28 28) u80 80),Z2463,Z2463⟩,⟨Z3568,Z6893,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),(R Z5097 u84 84),Z7714,(R u65 Z854 65)⟩,⟨Z1822,(R Z5696 u124 124),Z1822,Z1822⟩,⟨Z2732,Z6492,Z2732,Z2732⟩,⟨Z3803,Z7060,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,Z7090,(R u1 Z17 1)⟩,⟨Z924,(R (R Z5125 u84 84) u124 124),(R (R Z7763 u28 28) u111 111),Z924⟩,⟨(R u116 Z1858 116),(R Z5772 u124 124),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2842,(R Z6544 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z290,(R Z4362 u124 124),(R Z7253 u28 28),Z290⟩,⟨(R u7 Z1139 7),Z5251,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R (R Z5970 u68 68) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6737 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4707,(R (R Z7447 u28 28) u80 80),(R u26 Z459 26)⟩,⟨Z1384,Z5488,Z1384,Z1384⟩,⟨Z2313,Z6152,Z2313,Z2313⟩,⟨Z3427,(R (R Z6829 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z699 u80 80),Z5020,(R Z7593 u28 28),(R Z699 u80 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z6932 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3903 u84 84),(R Z7133 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5158 u84 84) u107 107),(R Z7812 u111 111),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1927 38),(R Z5795 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2920 120),Z6588,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7280 u111 111),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R Z6002 u68 68),Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z531,Z4925,(R (R Z7476 u80 80) u111 111),Z531⟩,⟨(R u126 Z1541 126),(R (R Z5513 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6204,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3488,(R Z6852 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),Z5041,(R Z7627 u111 111),(R u7 Z725 7)⟩,⟨Z1758,Z5633,Z1758,Z1758⟩,⟨Z2613,(R Z6410 u28 28),Z2613,Z2613⟩,⟨Z3713,Z6985,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4114 u124 124),(R Z7167 u111 111),(R u65 Z70 65)⟩,⟨Z1077,(R Z5182 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5819 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6652,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4506 u124 124),Z7326,(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R (R Z5308 u117 117) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2244,(R Z6044 u80 80),Z2244,Z2244⟩,⟨(R Z3259 u128 128),(R (R Z6779 u68 68) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4961,Z7516,(R (R u12 Z571 12) u28 28)⟩,⟨Z1598,(R (R Z5543 u29 29) u93 93),Z1598,Z1598⟩,⟨Z2409,Z6264,Z2409,Z2409⟩,⟨Z3524,(R (R Z6878 u68 68) u111 111),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z5067 u84 84),(R Z7688 u28 28),(R u1 Z814 1)⟩,⟨Z1790,(R Z5674 u107 107),Z1790,Z1790⟩,⟨(R u116 Z2649 116),(R Z6440 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3762,Z7045,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4200 u29 29) u93 93),Z7209,(R u12 Z161 12)⟩,⟨Z1113,(R (R Z5227 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u38 Z2041 38),(R Z5849 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3018,(R (R Z6716 u68 68) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R Z4618 u107 107),(R (R Z7413 u28 28) u80 80),(R u1 Z405 1)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨(R u12 Z2260 12),Z6104,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3351,(R Z6800 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),(R Z4987 u117 117),(R Z7549 u111 111),(R Z650 u93 93)⟩,⟨(R Z1654 u128 128),(R (R Z5561 u29 29) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2478 u64 64),(R Z6320 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3579,Z6897,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z7735 u28 28),(R u26 Z875 26)⟩,⟨Z1829,(R Z5707 u124 124),Z1829,Z1829⟩,⟨Z2741,Z6502,Z2741,Z2741⟩,⟨Z3823,(R Z7065 u111 111),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7101,(R u65 Z21 65)⟩,⟨Z940,(R Z5132 u84 84),Z7776,Z940⟩,⟨(R u38 Z1876 38),Z5778,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 Z2856 120),(R Z6552 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4374 u29 29) u93 93),Z7265,(R Z297 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5268 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u58 58),(R Z5978 u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6741 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4906 u84 84),(R Z7457 u80 80),(R Z488 u76 76)⟩,⟨Z1388,Z5493,Z1388,Z1388⟩,⟨(R Z2344 u111 111),Z6168,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3441,(R Z6834 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z703,(R (R Z5025 u107 107) u117 117),Z7601,Z703⟩,⟨Z1714,(R Z5594 u117 117),Z1714,Z1714⟩,⟨Z2579,Z6374,Z2579,Z2579⟩,⟨Z3656,(R Z6938 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3967 u124 124),Z7145,(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5164 u84 84) u107 107),Z7823,Z1023⟩,⟨(R u38 Z1931 38),(R Z5801 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2939 57),Z6604,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4416 u29 29) u93 93) u124 124),(R Z7291 u111 111),(R u71 Z327 71)⟩,⟨Z1193,Z5291,Z1193,Z1193⟩,⟨Z2194,(R Z6010 u68 68),Z2194,Z2194⟩,⟨(R u126 Z3208 126),(R Z6758 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4930,(R Z7491 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6216,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z6859 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5050,Z7639,(R (R Z754 u80 80) u111 111)⟩,⟨Z1762,(R Z5639 u117 117),Z1762,Z1762⟩,⟨Z2631,Z6416,Z2631,Z2631⟩,⟨Z3719,(R Z6994 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4130 u84 84),Z7182,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1086,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1086,Z1086⟩,⟨(R u7 Z1993 7),Z5827,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6674,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4560,(R Z7358 u28 28),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5419 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2248,Z6060,Z2248,Z2248⟩,⟨Z3318,(R (R Z6784 u68 68) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z606,(R (R Z4969 u29 29) u93 93),(R Z7523 u28 28),Z606⟩,⟨(R Z1603 u93 93),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2418,Z6276,Z2418,Z2418⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z830 1),(R Z5072 u84 84),(R Z7693 u28 28),(R u1 Z830 1)⟩,⟨(R Z1813 u107 107),Z5680,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,⟨Z3778,Z7049,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4230,Z7220,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1119,Z1119⟩,⟨(R u120 Z2073 120),(R Z5865 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),(R Z6720 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4634 u117 117),(R (R Z7420 u80 80) u111 111),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5471 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6114,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3359,(R (R Z6808 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z654,Z4995,(R Z7568 u28 28),Z654⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5566 u29 29) u93 93),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6328 u80 80),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3611,(R Z6902 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z887,(R (R (R Z5107 u29 29) u84 84) u93 93),(R Z7743 u28 28),Z887⟩,⟨(R Z1839 u52 52),(R Z5756 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6511,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3833,(R (R Z7072 u28 28) u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7114,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5148 u84 84) u107 107),Z7783,(R Z964 u84 84)⟩,⟨Z1897,(R (R Z5784 u117 117) u124 124),Z1897,Z1897⟩,⟨(R u120 Z2860 120),(R Z6566 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4393 u29 29) u93 93),(R Z7269 u111 111),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5276,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,(R Z5986 u68 68),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6745 u68 68) u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4912 u84 84) u107 107),(R (R Z7465 u80 80) u111 111),(R (R Z492 u76 76) u90 90)⟩,⟨Z1392,Z5498,Z1392,Z1392⟩,⟨Z2348,Z6180,Z2348,Z2348⟩,⟨Z3454,(R (R Z6841 u28 28) u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),Z5030,Z7612,(R u7 Z710 7)⟩,⟨Z1726,(R Z5618 u107 107),Z1726,Z1726⟩,⟨(R (R Z2586 u52 52) u58 58),Z6384,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3675,(R Z6949 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,Z7153,(R u1 Z42 1)⟩,⟨(R Z1047 u29 29),(R Z5171 u84 84),(R Z7831 u111 111),(R Z1047 u29 29)⟩,⟨(R u38 Z1937 38),(R (R Z5807 u107 107) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2943 57),(R Z6620 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4456 u117 117),(R Z7298 u80 80),(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),Z5297,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,(R (R Z6018 u68 68) u111 111),Z2204,Z2204⟩,⟨Z3229,(R Z6763 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u12 Z550 12),(R Z4935 u124 124),(R Z7498 u111 111),(R u12 Z550 12)⟩,⟨Z1578,(R (R (R Z5523 u29 29) u93 93) u107 107),Z1578,Z1578⟩,⟨(R u126 Z2393 126),Z6232,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z6865 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z773,(R Z5058 u84 84),Z7654,Z773⟩,⟨Z1767,(R Z5652 u124 124),Z1767,Z1767⟩,⟨(R Z2637 u52 52),Z6424,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3737,Z7018,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4150 u84 84),(R (R Z7192 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1095,Z5210,Z1095,Z1095⟩,⟨(R u71 Z2007 71),(R (R Z5833 u117 117) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6686,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4590 u107 107),Z7384,(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5429 u29 29) u93 93) u124 124),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2252 12),Z6076,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3322,(R (R Z6788 u68 68) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4973 u29 29) u93 93),(R Z7527 u28 28),(R Z623 u29 29)⟩,⟨Z1614,(R (R (R Z5552 u29 29) u93 93) u107 107),Z1614,Z1614⟩,⟨Z2427,(R Z6296 u80 80),Z2427,Z2427⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5093 u84 84) u107 107),Z7705,(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),Z5687,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6472,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3786,Z7056,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4318,Z7232,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z5239,Z1125,Z1125⟩,⟨Z2083,(R Z5958 u68 68),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6725 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4650,(R Z7430 u80 80),(R u65 Z430 65)⟩,⟨Z1370,(R Z5476 u107 107),Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u124 124),Z6128,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3378,(R Z6813 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z677 u30 30),Z5001,Z7581,(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5571 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6340 u80 80) u111 111),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3618,Z6918,Z3618,Z3618⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z7750 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,Z5761,Z1845,Z1845⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6518,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3854,(R Z7076 u80 80),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3862,Z7084,(R u1 Z13 1)⟩,⟨Z917,(R Z5119 u84 84),(R Z7758 u28 28),Z917⟩,⟨(R u116 Z1852 116),Z5768,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2836,(R Z6536 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z268,Z4338,(R Z7249 u28 28),Z268⟩,⟨(R u7 Z1132 7),Z5246,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5964 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z6734 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4702 u124 124),(R (R Z7444 u28 28) u80 80),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1376,(R Z5484 u117 117),Z1376,Z1376⟩,⟨Z2306,Z6140,Z2306,Z2306⟩,⟨Z3388,(R Z6822 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z687,Z5016,(R Z7590 u28 28),Z687⟩,⟨(R u65 Z1695 65),(R (R (R Z5579 u29 29) u93 93) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6356,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z6925,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7130 u28 28),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5153 u84 84) u117 117),(R Z7800 u111 111),Z973⟩,⟨(R Z1923 u117 117),(R Z5791 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2914 120),Z6580,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4402 u29 29) u93 93),Z7277,(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z5283 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z5996 u68 68),Z2177,Z2177⟩,⟨(R u126 Z3197 126),(R Z6751 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4919 u84 84) u124 124),(R Z7473 u80 80),(R u12 Z500 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5509 u29 29) u93 93),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2360 62),(R Z6196 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,(R (R Z6847 u28 28) u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),Z5037,Z7619,(R u7 Z720 7)⟩,⟨Z1746,(R Z5624 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2602 116),Z6404,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3708,Z6966,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R Z7160 u111 111),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5178 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5816 u107 107) u124 124),Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u58 58),Z6638,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4478 u107 107),(R Z7310 u28 28),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R Z5303 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2213,Z6036,Z2213,Z2213⟩,⟨(R Z3234 u64 64),(R Z6773 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4957 u107 107),(R Z7512 u28 28),(R u12 Z559 12)⟩,⟨Z1588,(R (R (R Z5530 u29 29) u93 93) u124 124),Z1588,Z1588⟩,⟨Z2406,Z6252,Z2406,Z2406⟩,⟨Z3519,(R (R Z6871 u68 68) u111 111),Z3519,Z3519⟩⟩,⟨⟨Z778,(R (R Z5064 u84 84) u107 107),Z7674,Z778⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨(R u116 Z2645 116),Z6434,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3757,Z7042,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4171 u84 84),(R Z7198 u80 80),(R u12 Z158 12)⟩,⟨Z1107,(R (R Z5223 u29 29) u93 93),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z5843 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),(R Z6713 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4603 u107 107),(R Z7404 u80 80),(R u1 Z396 1)⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R u12 Z2257 12),Z6100,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3337,(R (R Z6796 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z646 u93 93),Z4981,Z7542,(R Z646 u93 93)⟩,⟨Z1634,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1634,Z1634⟩,⟨Z2472,(R (R Z6311 u28 28) u80 80),Z2472,Z2472⟩,⟨Z3569,Z6894,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5098 u84 84) u117 117),Z7719,(R u65 Z856 65)⟩,⟨Z1823,Z5701,Z1823,Z1823⟩,⟨Z2735,(R Z6496 u28 28),Z2735,Z2735⟩,⟨Z3805,Z7061,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7091,(R u1 Z18 1)⟩,⟨Z926,(R Z5128 u84 84),(R Z7765 u28 28),Z926⟩,⟨(R u116 Z1861 116),Z5773,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2848 u56 56),(R Z6546 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,(R Z4364 u124 124),(R (R Z7254 u28 28) u111 111),Z294⟩,⟨(R u7 Z1141 7),(R Z5254 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),(R (R Z5972 u68 68) u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6738 u28 28) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R Z4719 u117 117),(R (R Z7449 u28 28) u80 80),Z473⟩,⟨Z1385,Z5489,Z1385,Z1385⟩,⟨Z2316,Z6154,Z2316,Z2316⟩,⟨Z3428,(R Z6831 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R Z700 u80 80),(R Z5021 u107 107),(R (R Z7594 u28 28) u111 111),(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5586 u29 29) u93 93) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6366,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z6933 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3918 u29 29) u93 93),Z7139,Z35⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5159 u84 84) u107 107),Z7814,(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1928 38),(R Z5796 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6592 u111 111),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4408 u29 29) u93 93) u117 117),Z7283,(R u71 Z324 71)⟩,⟨Z1182,Z5287,Z1182,Z1182⟩,⟨Z2186,(R Z6004 u68 68),Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z6755 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4927,(R Z7479 u80 80),(R Z540 u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5514 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2367 62),Z6208,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3489,(R Z6856 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),(R Z5043 u117 117),(R Z7633 u28 28),(R u71 Z742 71)⟩,⟨(R Z1759 u102 102),(R Z5634 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2625,(R Z6411 u28 28),Z2625,Z2625⟩,⟨Z3715,Z6986,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4122 u84 84),Z7169,(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5183 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5821 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6656,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4508 u124 124),Z7337,(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R Z5309 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z6780 u68 68) u80 80),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4962 u117 117),Z7517,(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1600 u93 93),(R (R Z5544 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2412,Z6268,Z2412,Z2412⟩,⟨Z3525,(R Z6880 u68 68),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z817 1),(R Z5068 u84 84),(R Z7689 u28 28),(R u1 Z817 1)⟩,⟨Z1791,(R (R Z5676 u107 107) u117 117),Z1791,Z1791⟩,⟨Z2651,Z6448,Z2651,Z2651⟩,⟨Z3763,Z7046,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,Z4214,Z7211,Z164⟩,⟨Z1114,(R (R Z5228 u29 29) u93 93),Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R Z5852 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6717 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4624,(R Z7416 u80 80),(R u65 Z415 65)⟩,⟨Z1359,Z5467,Z1359,Z1359⟩,⟨(R u12 Z2261 12),Z6107,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3352,(R Z6802 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),(R Z4989 u124 124),Z7553,(R Z651 u93 93)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5562 u29 29) u93 93) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2479 u64 64),(R Z6322 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3608,(R Z6898 u111 111),Z3608,Z3608⟩⟩,⟨⟨Z877,(R (R (R Z5103 u29 29) u84 84) u93 93),(R Z7737 u28 28),Z877⟩,⟨Z1831,(R Z5753 u107 107),Z1831,Z1831⟩,⟨Z2744,Z6506,Z2744,Z2744⟩,⟨Z3824,(R Z7068 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,Z7106,(R u65 Z22 65)⟩,⟨Z942,(R (R Z5134 u84 84) u117 117),Z7777,Z942⟩,⟨(R u38 Z1879 38),(R Z5779 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 Z2857 120),(R Z6554 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4386 u29 29) u93 93) u107 107),Z7266,(R Z298 u102 102)⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u58 58),(R Z5980 u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6742 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4907 u29 29) u84 84) u93 93),(R Z7461 u80 80),(R (R Z489 u76 76) u90 90)⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨(R Z2345 u111 111),Z6172,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3443,(R Z6835 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5027 u107 107) u124 124),Z7605,(R Z704 u80 80)⟩,⟨(R u38 Z1718 38),(R Z5596 u124 124),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6376,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3658,(R Z6939 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3971,Z7147,(R u1 Z39 1)⟩,⟨Z1024,(R Z5165 u84 84),(R Z7824 u111 111),Z1024⟩,⟨(R u38 Z1933 38),(R Z5802 u107 107),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2940 57),Z6610,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4418 u29 29) u93 93),(R Z7293 u80 80),(R u71 Z328 71)⟩,⟨Z1194,Z5292,Z1194,Z1194⟩,⟨Z2196,(R Z6012 u68 68),Z2196,Z2196⟩,⟨(R u126 Z3209 126),(R Z6759 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4931,Z7494,(R Z545 u107 107)⟩,⟨Z1560,(R (R (R Z5519 u29 29) u93 93) u124 124),Z1560,Z1560⟩,⟨(R u126 Z2384 126),Z6218,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,(R (R Z6860 u68 68) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5052 u117 117) u124 124),(R Z7643 u28 28),(R u12 Z765 12)⟩,⟨(R Z1763 u102 102),(R Z5645 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2632,Z6418,Z2632,Z2632⟩,⟨Z3722,(R Z6995 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7188 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5189 u84 84) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5828 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6676,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4570,Z7364,(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5423 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u12 Z2249 12),(R Z6062 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,(R (R Z6785 u68 68) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z612,(R (R (R Z4970 u29 29) u93 93) u107 107),(R Z7524 u28 28),Z612⟩,⟨Z1604,(R (R (R Z5549 u29 29) u93 93) u124 124),Z1604,Z1604⟩,⟨Z2423,(R Z6284 u111 111),Z2423,Z2423⟩,⟨Z3546,(R Z6886 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z7696 u28 28),(R u65 Z840 65)⟩,⟨Z1814,(R Z5683 u117 117),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6464,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3780,(R Z7050 u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),Z7221,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R (R Z5233 u29 29) u93 93) u124 124),Z1121,Z1121⟩,⟨(R u120 Z2075 120),(R Z5868 u124 124),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3029 57),(R (R Z6721 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u117 117),(R (R Z7424 u28 28) u80 80),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5473 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6116,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3372,(R Z6810 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z657,Z4997,Z7572,Z657⟩,⟨Z1659,(R (R Z5567 u29 29) u93 93),Z1659,Z1659⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6332 u80 80),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3613,Z6909,Z3613,Z3613⟩⟩,⟨⟨Z897,(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z7744 u28 28),Z897⟩,⟨(R Z1842 u52 52),(R (R Z5757 u107 107) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2781 62),Z6512,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R Z7073 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7118 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5149 u84 84),(R Z7784 u111 111),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5785 u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2877 u117 117),(R Z6568 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4394 u29 29) u93 93),Z7271,(R u7 Z311 7)⟩,⟨(R u71 Z1163 71),(R Z5277 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2167,(R Z5988 u68 68),Z2167,Z2167⟩,⟨(R u62 Z3181 62),(R Z6747 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,(R Z4913 u84 84),(R Z7468 u80 80),Z493⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨(R u62 Z2351 62),Z6184,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R (R Z6842 u28 28) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),(R Z5032 u117 117),Z7613,(R u7 Z713 7)⟩,⟨Z1727,(R Z5619 u107 107),Z1727,Z1727⟩,⟨(R u116 Z2589 116),Z6386,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3677,Z6953,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,Z7154,(R u1 Z43 1)⟩,⟨(R Z1049 u29 29),(R Z5172 u84 84),Z7839,(R Z1049 u29 29)⟩,⟨(R u38 Z1939 38),(R (R Z5809 u107 107) u124 124),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2944 57),Z6628,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4462 u124 124),(R Z7299 u80 80),(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),Z5298,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2206,(R (R Z6020 u68 68) u111 111),Z2206,Z2206⟩,⟨Z3230,(R (R Z6764 u68 68) u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u12 Z551 12),Z4936,Z7501,(R u12 Z551 12)⟩,⟨(R Z1579 u29 29),(R (R Z5524 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2396 u102 102),(R Z6236 u80 80),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3506,(R (R Z6866 u68 68) u111 111),Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R (R Z5059 u29 29) u84 84) u93 93),Z7656,Z774⟩,⟨Z1768,(R Z5663 u107 107),Z1768,Z1768⟩,⟨(R u116 Z2640 116),Z6426,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3738,Z7033,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7194 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),Z5212,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5834 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4594 u107 107),(R Z7385 u111 111),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5430 u29 29) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,Z6080,Z2253,Z2253⟩,⟨Z3325,(R (R Z6789 u68 68) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4974 u29 29) u93 93),(R (R Z7528 u28 28) u111 111),(R Z625 u29 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5553 u29 29) u93 93) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6300 u80 80),Z2454,Z2454⟩,⟨Z3563,Z6890,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R Z5094 u84 84),Z7707,(R u65 Z849 65)⟩,⟨Z1818,(R Z5691 u124 124),Z1818,Z1818⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),Z6476,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,⟨Z3787,Z7057,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4319,Z7242,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,Z5241,Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z5959 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6727 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R (R Z7434 u28 28) u80 80),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5477 u107 107) u117 117),Z1372,Z1372⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3382,(R Z6814 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R Z678 u30 30),(R Z5012 u107 107),Z7582,(R Z678 u30 30)⟩,⟨(R u1 Z1675 1),(R (R Z5572 u29 29) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,(R Z6348 u80 80),Z2507,Z2507⟩,⟨Z3619,Z6919,Z3619,Z3619⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5113 u29 29) u84 84) u93 93) u124 124),(R (R Z7751 u28 28) u111 111),(R Z913 u84 84)⟩,⟨Z1846,Z5762,Z1846,Z1846⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6522 u111 111),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3858,(R Z7077 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37113 ok37113)
