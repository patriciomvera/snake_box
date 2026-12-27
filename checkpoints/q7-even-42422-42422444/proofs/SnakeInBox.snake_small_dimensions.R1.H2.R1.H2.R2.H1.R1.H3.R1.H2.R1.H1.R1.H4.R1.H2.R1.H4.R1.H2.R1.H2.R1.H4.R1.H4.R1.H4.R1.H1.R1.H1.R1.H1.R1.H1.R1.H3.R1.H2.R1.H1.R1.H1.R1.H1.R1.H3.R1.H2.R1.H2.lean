import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 999900283486847014) (lf 90117)) (node (lf 303109) (lf 9150485875051465343020) (lf 303109) (lf 303109)) (node (lf 1663051) (lf 137998104789004) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 882806691161735176) (lf 16040960177) (lf 16040960177))) (node (node (lf 106507) (lf 954863185621057590) (lf 118760409858116) (lf 106507)) (node (lf 6936768500368374268044) (lf 9371927874227233570870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 1103473178505953306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 9395503116) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 17046757502) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 139651399532616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 16845684774) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 101165002522644) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 1144030862041235540) (lf 6644392003) (lf 6644392003)) (node (lf 1603336999258325028) (lf 134704670638160) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 93468823470106) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 108863060230186) (lf 1597575)) (node (lf 30239724199971) (lf 8486484153190006341676) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 8191246156226359771144) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 14496235600) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 109964048269376) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557378146326) (lf 137999715434528) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 140204310388959) (lf 909828289194442764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117108525670547) (lf 1035947770123173978) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 9371954905720602493000) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 891795194289324054) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651824268) (lf 136349911810076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377182403) (lf 9371981940512506298464) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 630578716770140168) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391835) (lf 792724797103849504) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 1026906486007955484) (lf 999903583229689918) (lf 2483200005)) (node (lf 1400875) (lf 7822284278442500816950) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076880) (lf 1130514567077117972) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 991351) (lf 828743704692031500) (lf 991351) (lf 991351))) (node (node (lf 1302667) (lf 1144019866924613643) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 8043735284817523802176) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 138003205521440) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 118756651761676) (lf 3547567) (lf 3547567))) (node (node (lf 12416376981) (lf 125353386131556) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372703) (lf 14630600794) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051105) (lf 16845832272) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 101165136740374) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 6912860231) (lf 137997836353544) (lf 6912860231) (lf 6912860231)) (node (lf 59930564976683) (lf 6493929528659879837704) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 999907975236206624) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 15973417070) (lf 188423)) (node (lf 59926403915789) (lf 125356540198966) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 138001058545686) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161176) (lf 7231817308207136849932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 14630838362) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832092710) (lf 9371954901322555981888) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12765561280206010400794) (lf 1103500666968145956) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260687) (lf 747678904554356756) (lf 3260687) (lf 3260687))) (node (node (lf 6107144219) (lf 94568469331996) (lf 6107144219) (lf 6107144219)) (node (lf 175926222913568) (lf 17046683754) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 134703328395332) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 747682203089240090) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 7379562415175108132908) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 134699301863432) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 12349374500) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 7969885243834116915238) (lf 155659)) (node (lf 125905692565637) (lf 125355869110316) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 1130496974353940492) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1949872) (lf 12349145096) (lf 1949872) (lf 1949872))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 111063962566726) (lf 1155211)) (node (lf 8707709974640019669132) (lf 9150593966940080570422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973368855) (lf 134702523695130) (lf 5973368855) (lf 5973368855)) (node (lf 1941725) (lf 7453232280287582666764) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 981901273039798283) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 954873079279550536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 138001058709546) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 107762072190996) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 9371810766343270563868) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 2056272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260753) (lf 12349292570) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 999900284157935664) (lf 1335443)) (node (lf 127005875298467) (lf 8412724198492798189612) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130488178797658132) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 111059801817096) (lf 2056403) (lf 2056403))) (node (node (lf 774704907278172292) (lf 981890277923356683) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 8486403099391829803072) (lf 16040468655) (lf 16040468655)) (node (lf 8120901717) (lf 138000520839200) (lf 8120901717) (lf 8120901717)) (node (lf 1148555360443547838) (lf 7305766414088694906892) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117108525670533) (lf 1144034161180262490) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 1117002666804592712) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 1130522265537675312) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375405) (lf 6125057705276382412822) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 954848890023739420) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1117018059967381604) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 630578719991365640) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 999890383049900064) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 13154844740) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 8486367065097252634678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 696403) (lf 16442884116) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 81373255860236) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 954868681233039424) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 2056224) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 82473304375316) (lf 3227913) (lf 3227913))) (node (node (lf 14564139159) (lf 1117018061242564708) (lf 14564139159) (lf 14564139159)) (node (lf 140200551833775) (lf 126458870415456) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 2007224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7305766419586253045782) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 1116978477548781596) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 1130494775062216712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355938164705535475786) (lf 82472499068936) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539303) (lf 14496235552) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1237127) (lf 1035922481355735084) (lf 8191264200311683235902) (lf 1237127)) (node (lf 97318390292645) (lf 139650191573046) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731860) (lf 1130514567211335702) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775325369) (lf 7969687071156861091852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 9150620994035402981440) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 16845668388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 882786895388737556) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 7084369465202851627036) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557171377) (lf 8486484175180238897236) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 134703462613062) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 882790193923620890) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 8412580083304722071596) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 1103503963624030216) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438324271) (lf 90169080578056) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408249) (lf 108862657576996) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 8191327237512327004198) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 139649520484396) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860392116362) (lf 1103489670241091596) (lf 119860392116362) (lf 119860392116362)) (node (lf 811091) (lf 104462731952136) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 100064618692662) (lf 118760544075846) (lf 1155085)) (node (lf 3288719399) (lf 9150611981338590085174) (lf 3288719399) (lf 3288719399)) (node (lf 5973270551) (lf 1130514567479771162) (lf 5973270551) (lf 5973270551)) (node (lf 2089087) (lf 7010528436916257636364) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 8486484168583169130568) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 138000118448170) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277089) (lf 9932767252) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186381) (lf 8486403079600620503068) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 16443441240) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 108861986488346) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 10470121500) (lf 11811815472) (lf 1089541)) (node (lf 1035927981061849222) (lf 9371972904725949218860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1130494775867523092) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 1026926277217255488) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 138001460477984) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139))) (node (node (lf 3691241495) (lf 1035951068658057312) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211759) (lf 125358553464916) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479630) (lf 134702926594110) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1130480481410842632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 6051198663690790535176) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440993) (lf 12348686368) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 111063023091786) (lf 11074117765)) (node (lf 95668988559498) (lf 8265042165009354391606) (lf 95668988559498) (lf 95668988559498)) (node (lf 679955) (lf 137998775877654) (lf 679955) (lf 679955)) (node (lf 17114800375) (lf 82472767504396) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 109960223342664) (lf 1695919) (lf 1695919)) (node (lf 100067571941522) (lf 8486484164185122619456) (lf 100067571941522) (lf 100067571941522)) (node (lf 52233044189259) (lf 134702523777060) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 828747003763834900) (lf 3195149) (lf 3195149))) (node (node (lf 14564139145) (lf 1144040758250029158) (lf 14564139145) (lf 14564139145)) (node (lf 1144019871287656606) (lf 126459138850916) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944727638820388896) (lf 1130514569895690302) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 8191246163922941165590) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516225564) (lf 7379517379178834346028) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1035941177349128326) (lf 1130500272620437512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164155175485482) (lf 738665108095631368) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539307) (lf 91270471270436) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4899020805) (lf 864791193073483830) (lf 8191327250706466537534) (lf 4899020805)) (node (lf 103915460059277) (lf 8486457137089800208438) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330785989) (lf 1130522263792844822) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521802424) (lf 747674506507845644) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 96766755176584) (lf 15435874315) (lf 96766755176584) (lf 96766755176584)) (node (lf 135802505339063) (lf 9372062987713613070400) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029609626) (lf 138001058676774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 999880487445200916) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 8043600157037493141532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272048) (lf 1008922871877861460) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 16845946950) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 10335027226) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 9371810775139363586092) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 1103512759717183496) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538449985582) (lf 7969741112153366380552) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506553) (lf 122056797306916) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 1105931) (lf 909828291207708714) (lf 1335429)) (node (lf 3691307043) (lf 8486457131592242069548) (lf 3691307043) (lf 3691307043)) (node (lf 5436465223) (lf 134699570298892) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 107761266884616) (lf 2007267) (lf 2007267))) (node (node (lf 9887652997286160605194) (lf 1144014369366392843) (lf 13556645962) (lf 9887652997286160605194)) (node (lf 4228243499) (lf 9371981917422762115126) (lf 4228243499) (lf 4228243499)) (node (lf 6375923735) (lf 16442933274) (lf 6375923735) (lf 6375923735)) (node (lf 1720444884563640382) (lf 8191120057635816423436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5704425477) (lf 1144030862041055243) (lf 5704425477) (lf 5704425477)) (node (lf 21072691242) (lf 8412724213885960978504) (lf 21072691242) (lf 21072691242)) (node (lf 6510338127) (lf 16443064362) (lf 6510338127) (lf 6510338127)) (node (lf 3260711) (lf 7010456384819777716246) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868501719538221060) (lf 8486529217773582450784) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 56631493189671) (lf 1130534363252768862) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 792723697592205344) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 981870486713761803) (lf 882809992917844030) (lf 4630585349)) (node (lf 3288653833) (lf 1144008871808679980) (lf 3288653833) (lf 3288653833)) (node (lf 53331750363153) (lf 1130507970007253012) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007253) (lf 130851011411976) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 105560230330379) (lf 1187975) (lf 1187975)) (node (lf 4362477615) (lf 126456722931776) (lf 4362477615) (lf 4362477615)) (node (lf 123709622493385) (lf 138002265882656) (lf 123709622493385) (lf 123709622493385)) (node (lf 3285391) (lf 111060070252556) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 1117015860944044043) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621381278) (lf 138001998348358) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506485) (lf 93468555034646) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 4899528771) (lf 1130485978969063432) (lf 4899528771) (lf 4899528771)) (node (lf 1108016365720617126) (lf 666607517010395144) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375461) (lf 104458973855776) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 11543085067) (lf 130854232637520) (lf 13221798021)) (node (lf 24741897609229) (lf 9371846809433940754486) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731789) (lf 1144024264971190283) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 8412724209487914467392) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 693635711844433940) (lf 3326221) (lf 3326221))) (node (node (lf 972878684649324680) (lf 139647037456490) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581121) (lf 15435907174) (lf 1581121) (lf 1581121)) (node (lf 15101313240) (lf 1130525565012131902) (lf 15101313240) (lf 15101313240)) (node (lf 3408193) (lf 8191327228716233981974) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1130507969201946632) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 74772159660040) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 96768029491236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490004101) (lf 12214255623) (lf 7969885260326791331908) (lf 13490004101)) (node (lf 130304007577765) (lf 8265123229802647207990) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 1130534358420930582) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 882782497342226444) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 16643981319) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 125357748158536) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321755) (lf 137999850012710) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 6494001592850987663380) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 819740901202378780) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 9150611997831264501844) (lf 5033730115) (lf 5033730115)) (node (lf 55531981545509) (lf 1130525565817438282) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 828755800259641370) (lf 3195211) (lf 3195211))) (node (node (lf 6778298403) (lf 8265042159511796252716) (lf 6778298403) (lf 6778298403)) (node (lf 110514207752328) (lf 1130485979237498892) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 7305703361494888349704) (lf 16040911023) (lf 16040911023)) (node (lf 3375485) (lf 7969786164642314584102) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 12349390886) (lf 155653)) (node (lf 827429) (lf 116559775957036) (lf 827429) (lf 827429)) (node (lf 58829979639883) (lf 1103472078054785036) (lf 58829979639883) (lf 58829979639883)) (node (lf 1949932) (lf 891813890416492552) (lf 1949932) (lf 1949932))) (node (node (lf 221195) (lf 981884783385329718) (lf 122058944790596) (lf 221195)) (node (lf 8707709976289488486564) (lf 8412724203990356328502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 1130494776270176282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 90169349013516) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 17046683659) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8265096218100487585864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 972878684514615316) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 9372062998708729348180) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 134705073340496) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178833) (lf 855785094605422618) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 118758665027626) (lf 1204363)) (node (lf 56628540137507) (lf 981879283881033772) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 108860778528776) (lf 2023635) (lf 2023635))) (node (node (lf 702640716170477700) (lf 954868683179196480) (lf 14898937936) (lf 702640716170477700)) (node (lf 11879702699) (lf 7822320312737077985344) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 134701314785312) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 101164465651724) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537312389) (lf 119856096428122) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 1026930673317609544) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1130512369932877872) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 972859988789952534) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1117015860944126048) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012120989734) (lf 6051162634893771505672) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440987) (lf 855775192826560544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 12752191550) (lf 4630683653)) (node (lf 58827026571307) (lf 8043645207327418089526) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502259728) (lf 134700107169812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 13422878792) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 8265096213702441074752) (lf 12953460911) (lf 12953460911)) (node (lf 16711885013) (lf 134705073340448) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 122055186694156) (lf 3383707) (lf 3383707))) (node (node (lf 14563860629) (lf 125351439925259) (lf 14563860629) (lf 14563860629)) (node (lf 140200686117047) (lf 136354072559706) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018385) (lf 134704671424600) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473719) (lf 972878684648833046) (lf 3473719) (lf 3473719))) (node (node (lf 14966841503) (lf 9371972895929856196636) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1103472077786349576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 7305586267904576503816) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408231) (lf 13288128544) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 7969885257028256448574) (lf 319495)) (node (lf 11068262641749675245580) (lf 126456051843126) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51133264076869) (lf 1130507970141470742) (lf 51133264076869) (lf 51133264076869)) (node (lf 25233924214) (lf 7305604284502109274124) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957257) (lf 14630469643) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759832092694) (lf 1026926275271098432) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12765570287405265141786) (lf 1103503965503078436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 765693303332274196) (lf 3293455) (lf 3293455))) (node (node (lf 6107160603) (lf 8043555121041219354652) (lf 6107160603) (lf 6107160603)) (node (lf 106115691421881) (lf 139654620758136) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 765696601867157530) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 105564659515436) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 137997836746760) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 7305649318299359805448) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539315) (lf 104464611000356) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 8191246172719034187814) (lf 286731)) (node (lf 94569074278532) (lf 126455380754476) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 134702523580428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1933488) (lf 7305766411889671651336) (lf 1933488) (lf 1933488))) (node (node (lf 1269899) (lf 1008906378532012043) (lf 972886377069412422) (lf 1269899)) (node (lf 8707709976289488437388) (lf 9371954895824997842998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376071239) (lf 138001058578458) (lf 6376071239) (lf 6376071239)) (node (lf 1941693) (lf 8191102043237306908684) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150539933640156676168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 8191246162823429537812) (lf 3178785) (lf 3178785))) (node (node (lf 10478164980977407000588) (lf 109961632350236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624729795) (lf 9371954915616207143002) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 138004682096720) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342673) (lf 7453340374375221149722) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 900805696709787676) (lf 12349472816) (lf 1597587)) (node (lf 127005875364007) (lf 9150593961442522431532) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 137998641659924) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 972852292208951304) (lf 2056371) (lf 2056371))) (node (node (lf 139275) (lf 1008911878707740736) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 900825485704495168) (lf 11745452199) (lf 11745452199)) (node (lf 6510288969) (lf 16443179040) (lf 6510288969) (lf 6510288969)) (node (lf 1148555359906676926) (lf 7453340366678639755276) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 954848892909928580) (lf 1144034160575987723) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592311) (lf 9372062992111659581512) (lf 4362592311) (lf 4362592311)) (node (lf 140202833862815) (lf 1130525564072607792) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 6493992586751244533782) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404162) (lf 1144039658134257764) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941383) (lf 76974940848136) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 11140382752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 1116978478823964700) (lf 108863999836230) (lf 11074084997)) (node (lf 783720904639398026) (lf 864791191127326774) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 16845537300) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 5682272791614206427148) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 1008916277022687304) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 9150539929242110165056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 1130494776941264932) (lf 16711885001) (lf 16711885001)) (node (lf 3260681) (lf 6051225691885624573972) (lf 3260681) (lf 3260681))) (node (node (lf 12416360585) (lf 1144039658738401380) (lf 12416360585) (lf 12416360585)) (node (lf 140200551833759) (lf 15033253984) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 2056376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 7969849206241004863510) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293649) (lf 1144000075715657756) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486430125394151096454) (lf 1103475376321282056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164705535475754) (lf 693629111553441800) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359083) (lf 14898937888) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 972881979022901310) (lf 1368199)) (node (lf 97318390292621) (lf 8043735279319965663286) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 134700241387542) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905708437720) (lf 8191048000041778364428) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731940489) (lf 15033524320) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 9371981922920320254016) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1130496976098770982) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 891794094777696276) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 7379517370382741323804) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305118384) (lf 9150566961834990714964) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 138001997496390) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 891797393312579610) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 8486367059599694495788) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 1130525561388253192) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826438291535) (lf 7010510420318724866056) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424633) (lf 11006509092) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 118758396592166) (lf 1106053)) (node (lf 1026915284114751620) (lf 8043735273822407524396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1103490769752735756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 203417570787410) (lf 7305793433487435923464) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 80999653353768227677749252) (lf 100062672109579) (lf 122059079008326) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 9371972910223507357750) (lf 4228259887) (lf 4228259887)) (node (lf 6376022087) (lf 137999044706330) (lf 6376022087) (lf 6376022087)) (node (lf 69826975096895) (lf 7305676342096147333132) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5704425491) (lf 1117009264881107028) (lf 5704425491) (lf 5704425491)) (node (lf 16711688377) (lf 981894677043822664) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1103500667370799146) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 118757188632596) (lf 3326241) (lf 3326241))) (node (node (lf 121506572230797) (lf 9150485866255372320796) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 1117012562409242714) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 16846094424) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490133) (lf 8191327230915257237530) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 954848891969896476) (lf 8191327243009885143088) (lf 872488965)) (node (lf 1035927981531652230) (lf 1035922479409578028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1130496974890811412) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 118756383326216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647215) (lf 1026926274868150283) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 134703328296992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 8781541968785162420236) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856606773254) (lf 1035951068926492768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 126458065109076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 138001461477438) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 7969741119849947774998) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 8486484144393913319452) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 1103463281693196296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846502) (lf 6124985639985762959368) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 122058139484192) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 972888582535184458) (lf 13221601413)) (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1103472078725873686) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 8781325796003048243212) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2523172) (lf 981890278997311552) (lf 2523172) (lf 2523172)) (node (lf 51133398278219) (lf 138001058660388) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 7010456383720266088468) (lf 3244301) (lf 3244301))) (node (node (lf 101165137297544) (lf 136348502524010) (lf 101165137297544) (lf 101165137297544)) (node (lf 1144019871287591070) (lf 15301689444) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025212121) (lf 138001460625470) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244351) (lf 108861718052886) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516225552) (lf 100067101294636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 134702523547656) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 747672307484590088) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 93469494558756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899086345) (lf 864791188308672523) (lf 118760007204926) (lf 4899086345)) (node (lf 130303739125901) (lf 954863183674900534) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 1130525562327777302) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905573990584) (lf 765688905285763084) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1204243) (lf 1106026) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 9932374036) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 8264961085922410414108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115490054320) (lf 9150593983432754987092) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 6272640667264605274138) (lf 3408201) (lf 3408201))) (node (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 1103463281961631756) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 8191102041038283653128) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539321) (lf 130852890460196) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 126452897726475) (lf 972878685991010346) (lf 1597573)) (node (lf 3691372583) (lf 9150539918246993887276) (lf 3691372583) (lf 3691372583)) (node (lf 6376005711) (lf 137998105182220) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251))) (node (node (lf 86321394720901) (lf 900825487650652224) (lf 8191327257303536304202) (lf 86321394720901)) (node (lf 7449468971) (lf 1116992771199942710) (lf 7449468971) (lf 7449468971)) (node (lf 7986733079) (lf 16845586458) (lf 7986733079) (lf 7986733079)) (node (lf 1720444884563509310) (lf 93467883945996) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10182981046450943836164) (lf 1008926169741606923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 21072691226) (lf 8486511190180933402696) (lf 21072691226) (lf 21072691226)) (node (lf 8523620447) (lf 16845717546) (lf 8523620447) (lf 8523620447)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863))) (node (node (lf 990895282651873428) (lf 125354795368476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 9150612004428334268512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 16846274670) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 101166075904032) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 891817192172601406) (lf 1409392645)) (node (lf 3288637449) (lf 9372062976718496792620) (lf 3288637449) (lf 3288637449)) (node (lf 1513262256791076936) (lf 1103489670777962516) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 12885770304) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930389) (lf 16442327072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 8781559983183671934988) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 1144037459715145824) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 123159932829786) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530023070) (lf 134703731900490) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 96767089967126) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 5302198343) (lf 1103466580228128776) (lf 5302198343) (lf 5302198343)) (node (lf 9076870067985174806694) (lf 81372987424776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 972881979022753824) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 11543863340) (lf 999917876880851032) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 6493947545257412608012) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 14228185172) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 8486511185782886891584) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 1103492970386636836) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162383) (lf 7969687075554907602964) (lf 3162383) (lf 3162383))) (node (node (lf 118759605059720) (lf 139646433312779) (lf 118759605059720) (lf 118759605059720)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101296856) (lf 16443228222) (lf 15101296856) (lf 15101296856)) (node (lf 3440961) (lf 118757322850326) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 8486322023603420708908) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1103490769484300296) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 999873890375434248) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 891813892295540772) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13490069641) (lf 12214919222) (lf 108864805060676) (lf 13490069641)) (node (lf 103915728511117) (lf 8486484158687564480566) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 134700509429786) (lf 121510330671253) (lf 121510330671253)) (node (lf 25502253148) (lf 891789696731185164) (lf 25502253148) (lf 25502253148))) (node (node (lf 5570224147) (lf 16644104312) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 126457259802696) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1103500667102363686) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 7010510426915794632724) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 9150404801462079504412) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 9371972926716181774420) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 16443326538) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 7453250302382673575962) (lf 3244363) (lf 3244363))) (node (node (lf 3020202019) (lf 8412616112101741101100) (lf 3020202019) (lf 3020202019)) (node (lf 972888033719779464) (lf 1103466580496564236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718415) (lf 792708306576998408) (lf 17114718415) (lf 17114718415)) (node (lf 3391869) (lf 96768163708966) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 8191210143922015158310) (lf 548869)) (node (lf 6778363941) (lf 119858310889516) (lf 6778363941) (lf 6778363941)) (node (lf 58829979607107) (lf 1103473177566429196) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973843120) (lf 101164197216264) (lf 15973843120) (lf 15973843120))) (node (node (lf 352267) (lf 981884780365135883) (lf 909835981749305414) (lf 352267)) (node (lf 8707655931444491223180) (lf 8486511180285328752694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 1130496975293464602) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 6272640659568023879692) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 17046790270) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8412670170690432434248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1130500274902138922) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 12349243412) (lf 3440925) (lf 3440925))) (node (node (lf 51129505521685) (lf 8486367050803601473564) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750348836) (lf 138003608223824) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3211601) (lf 909828290133966874) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 819740903148535836) (lf 122057199960106) (lf 1335435)) (node (lf 56628540203047) (lf 9150566939844758159404) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 1103464382010146836) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8781541966586139164680) (lf 2023603) (lf 2023603))) (node (node (lf 774698310208405636) (lf 954868679756480523) (lf 122060286967896) (lf 774698310208405636)) (node (lf 11879702695) (lf 8265042170506912530496) (lf 11879702695) (lf 11879702695)) (node (lf 6510288981) (lf 137999849668640) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443678942) (lf 972878683977744396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14295474325) (lf 1117012563415990362) (lf 14295474325) (lf 14295474325)) (node (lf 12684992669) (lf 9150611991234194735176) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862875) (lf 1130514568956166192) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 999881586956828694) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 1144037459111002208) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563297027211302) (lf 6272523563778688778248) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490139) (lf 891803990382395424) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 85769020735499) (lf 891820490707484740) (lf 4630814725)) (node (lf 7181017131) (lf 8265006136212335362102) (lf 7181017131) (lf 7181017131)) (node (lf 1513262256791027728) (lf 1103500665894404116) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523800679) (lf 7305577262904345001996) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 954873081225707592) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 8412670166292385923136) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930377) (lf 138003608223776) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 8781650055176219508748) (lf 3178761) (lf 3178761))) (node (node (lf 12416376969) (lf 1117018060974129252) (lf 12416376969) (lf 12416376969)) (node (lf 140200686117039) (lf 139652607492186) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018337) (lf 134705074077790) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 999900282413105174) (lf 3522871) (lf 3522871))) (node (node (lf 999903581552459926) (lf 9150620974244193681436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127007083520195) (lf 1130493675550572552) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 675614716265152520) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 13556596768) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 1026915279751708679) (lf 8191246185913173721150) (lf 581639)) (node (lf 11068532859376786292772) (lf 12214681654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972254741) (lf 1103490770423824406) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362191382) (lf 9371972915721065496640) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610379350227) (lf 1130525563267301412) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326223) (lf 101165002129428) (lf 3326223) (lf 3326223))) (node (node (lf 6107127827) (lf 8412490002516081475612) (lf 6107127827) (lf 6107127827)) (node (lf 106115691421873) (lf 8265123246295321624660) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024067) (lf 16443277380) (lf 6913024067) (lf 6913024067)) (node (lf 3227973) (lf 101165404782618) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1103500665089097736) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 738665111048454152) (lf 61030076833871) (lf 61030076833871)) (node (lf 3252619) (lf 107763145932836) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 108862791794726) (lf 286739)) (node (lf 125355869642914) (lf 11543593004) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 138001058463756) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 855758701360300040) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 13288210502) (lf 1400971)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 7986733145) (lf 1130507970409906202) (lf 7986733145) (lf 7986733145)) (node (lf 1810621) (lf 91268860657676) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 1026937272333533268) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 9371900862525073948744) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 108861583835156) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875768844) (lf 8265042150715703230492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161600707) (lf 1026940568922259546) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 1103503968992739416) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375445) (lf 7969849208440028119066) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 10470088732) (lf 8191246178216592326704) (lf 1597603)) (node (lf 819750800901554310) (lf 9371954890327439704108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 999873890375827464) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 1008911876090232843) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 9150485886046581620800) (lf 12819226795) (lf 12819226795)) (node (lf 8120967257) (lf 16845832224) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1144034161448697946) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 119860995244116) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612367) (lf 16845766704) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522861) (lf 6494001593950499291158) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 9371900838335818137628) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 1144050653250650218) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 5682263782215928414216) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 104465953177632) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 1144000076319801372) (lf 999907981276201030) (lf 13221568645)) (node (lf 95669055742090) (lf 9150449851752004452406) (lf 95669055742090) (lf 95669055742090)) (node (lf 745555) (lf 1130488178931875862) (lf 745555) (lf 745555)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 9371900858127027437632) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554312) (lf 1130496975964553252) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 14563844233) (lf 1144039658134208523) (lf 14563844233) (lf 14563844233)) (node (lf 864796144030826654) (lf 136354475212896) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517664) (lf 1130511271360757822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723))) (node (node (lf 10625612834976808796176) (lf 9372062967922403770396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 1130496974085505032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535279146) (lf 6272586614173472079880) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391851) (lf 7305658340891777351716) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 1144008872412823596) (lf 999903577189777470) (lf 1630343)) (node (lf 130304007577771) (lf 8265096208204882935862) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544200349672429617172) (lf 137998776270870) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136905708437688) (lf 8781343810401557757964) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456909) (lf 15301640203) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1116998268758081600) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675210) (lf 1130500274633703462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 81369229426708) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624304824) (lf 9371927890719907987540) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007363) (lf 1130525565549002822) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 84667764310042) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 864785693569187884) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 16442785800) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291503) (lf 7305658325498614562824) (lf 69826438291503) (lf 69826438291503)) (node (lf 3449251) (lf 8191327236412815376420) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 100064618266635) (lf 122056931524646) (lf 1138821)) (node (lf 125355869642884) (lf 8265096202707324796972) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 1103492968776024076) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 882780299124572168) (lf 2023669) (lf 2023669))) (node (node (lf 9887580933094851559428) (lf 1116992772206690358) (lf 130855172161606) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 1035927976967716918) (lf 7449485359) (lf 7449485359)) (node (lf 6376022039) (lf 1103500666297057306) (lf 6376022039) (lf 6376022039)) (node (lf 69826438225983) (lf 7453250294686092181516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946329093) (lf 1117009265149542484) (lf 1946329093) (lf 1946329093)) (node (lf 136352328261814) (lf 9150566955237920948296) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338139) (lf 1130522265135022122) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 122055723565076) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 116558702215196) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1144034160576118874) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 16443490398) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 118757591285786) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 954848888546885643) (lf 118759067680816) (lf 1409359877)) (node (lf 3288653861) (lf 9150620983040286703660) (lf 3288653861) (lf 3288653861)) (node (lf 16040845519) (lf 1130500273425743892) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 122054918258696) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 134703462531104) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 7969903243938975268876) (lf 3227907) (lf 3227907))) (node (node (lf 10671546515) (lf 123152416636939) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956079) (lf 14227947604) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621479582) (lf 134703329247300) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424565) (lf 8191102048734865047574) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 981870487788011548) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 1130484879457419272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1071983720075411622) (lf 6493920521460625080328) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 1507360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 900814492534374444) (lf 13557497930) (lf 11074183301)) (node (lf 26941055131685) (lf 900819988146356278) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130493676490096662) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 6051225687487578062860) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1117002668079775816) (lf 1187857) (lf 1187857)) (node (lf 2523156) (lf 9150566950839874437184) (lf 2523156) (lf 2523156)) (node (lf 52232909905995) (lf 1130507971080994852) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 7231817312605183361044) (lf 3260685) (lf 3260685))) (node (node (lf 118757323341960) (lf 136347495776267) (lf 118757323341960) (lf 118757323341960)) (node (lf 9371810785588483047582) (lf 136354743648356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958095064) (lf 1103500668712976446) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 111060741341206) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516209168) (lf 7822239236948668891180) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120453701) (lf 138001058430984) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 792708304429383688) (lf 7315742821) (lf 7315742821)) (node (lf 3309935) (lf 7305703376888051138596) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205138888510980100) (lf 900819990092513334) (lf 122058542137406) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 9150539923744552026166) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 16442900502) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 101164465258508) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 868363) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 119860189937736) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 6125057704176870785044) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 8412535038512355262492) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 9371954912317672259668) (lf 1597507) (lf 1597507)) (node (lf 59930162520133) (lf 138002265931850) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490121) (lf 8191102050933888303130) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 118760746303684) (lf 1130484879725854732) (lf 118760746303684) (lf 118760746303684)) (node (lf 17114718439) (lf 91268592222216) (lf 17114718439) (lf 17114718439)) (node (lf 3187075) (lf 93469628776486) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 136348502523915) (lf 12349423658) (lf 1204359)) (node (lf 6912598055) (lf 9371900847131911159852) (lf 6912598055) (lf 6912598055)) (node (lf 7449747535) (lf 1103500665357533196) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 891787498379329544) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 12886007872) (lf 118760812511306) (lf 95118293082253)) (node (lf 4228243495) (lf 1144014369366818870) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856315781190) (lf 1130534358689366042) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1720444884026638398) (lf 96766418878476) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10537312403) (lf 1008926172627337306) (lf 10537312403) (lf 10537312403)) (node (lf 172627486654490) (lf 1008916274808094792) (lf 172627486654490) (lf 172627486654490)) (node (lf 69825498701903) (lf 1130534359763107882) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408169) (lf 747680004065984534) (lf 3408169) (lf 3408169))) (node (node (lf 990895282651873420) (lf 126454307012636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111478853827) (lf 9371972933313251541088) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219142) (lf 5460866824533992112136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 972867685371379744) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 1008892084880637963) (lf 909831590682116158) (lf 2483134469)) (node (lf 162730942447652) (lf 7379562420672666271798) (lf 162730942447652) (lf 162730942447652)) (node (lf 12396644407632502259728) (lf 1103490770289606676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 1116998270033264704) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 136352327729216) (lf 4362477585) (lf 4362477585)) (node (lf 15101272277) (lf 16844980256) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 9395896332) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 1144037459110920203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 125358956118106) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 138002266783818) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 855785094336987158) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 6912811079) (lf 1130488177992351752) (lf 6912811079) (lf 6912811079)) (node (lf 61030211084387) (lf 6051207670890045292552) (lf 61030211084387) (lf 61030211084387)) (node (lf 3424613) (lf 999903577189629984) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 954857688062918700) (lf 14497022040) (lf 1105927)) (node (lf 59926672416805) (lf 119858981978166) (lf 59926672416805) (lf 59926672416805)) (node (lf 981901281160872082) (lf 1130500273559961622) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1144050661371723958) (lf 828747003226963980) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5435957261) (lf 14227767307) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161687) (lf 1008911876761583680) (lf 65425170161687) (lf 65425170161687)) (node (lf 12765570287955625000986) (lf 1130514568150859812) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211535) (lf 84672327663636) (lf 3211535) (lf 3211535))) (node (node (lf 118759605043336) (lf 1144050653854679160) (lf 118759605043336) (lf 118759605043336)) (node (lf 175926223028272) (lf 139653412798566) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 16845881406) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 122055857782806) (lf 3506497) (lf 3506497))) (node (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1130512367248523272) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 9127067656) (lf 1941677) (lf 1941677)) (node (lf 3391859) (lf 101166076264484) (lf 3391859) (lf 3391859)))) (node (node (node (lf 900799099506311300) (lf 12214255627) (lf 972885277557784644) (lf 900799099506311300)) (node (lf 130304007577741) (lf 981884781439172662) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 137999044313114) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 76971182915596) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 16643981323) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 13422641224) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 1103503965637296166) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 7305658332095684329492) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 9371765730346996776988) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 9371981933915436531796) (lf 6644359235) (lf 6644359235)) (node (lf 1603340847750594628) (lf 16845979722) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260747) (lf 765696604417376282) (lf 3260747) (lf 3260747))) (node (node (lf 368677) (lf 8486403088396713525292) (lf 368677) (lf 368677)) (node (lf 118760746303624) (lf 1130488178260787212) (lf 118760746303624) (lf 118760746303624)) (node (lf 17114718383) (lf 7969786148149640167432) (lf 17114718383) (lf 17114718383)) (node (lf 3416479) (lf 891813892429758502) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 104464745218086) (lf 548871)) (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 1130494775330652172) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973843120) (lf 999900281473581064) (lf 15973843120) (lf 15973843120))) (node (node (lf 614411) (lf 1008906378532012039) (lf 8191264204709729747014) (lf 614411)) (node (lf 8707709976289488486540) (lf 1008906379203444790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973368903) (lf 1130500273828397082) (lf 5973368903) (lf 5973368903)) (node (lf 2007229) (lf 7010510422517748121612) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 981901276059746388) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8486457146985404858440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 134702523826218) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7453340371076686266388) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875818004) (lf 9150449837458353291292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161584323) (lf 1008926170412744794) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 2007120) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 972878684917268506) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 819740897712504843) (lf 101166881570864) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9371927868729675431980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1130485979774369812) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 909801896888844296) (lf 2056419) (lf 2056419))) (node (node (lf 774704907479523466) (lf 981890280943468608) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 8412616123096857378880) (lf 12819243183) (lf 12819243183)) (node (lf 5973385289) (lf 138000118136864) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443678910) (lf 12349177868) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14295408773) (lf 1117012563684425818) (lf 14295408773) (lf 14295408773)) (node (lf 105565801250972) (lf 1035937872572366920) (lf 105565801250972) (lf 105565801250972)) (node (lf 123710025195679) (lf 138000521101360) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 10066591766) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 9372063005305799114848) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 6493884492663606050824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 972868784883023904) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 85771235967004) (lf 107764488208452) (lf 9463472261)) (node (lf 7181033515) (lf 8412580088802280210486) (lf 7181033515) (lf 7181033515)) (node (lf 1728595) (lf 1130525562193559572) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 7969660049559096819724) (lf 1040503) (lf 1040503))) (node (node (lf 1302663) (lf 981894678989979720) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 8486457142587358347328) (lf 11879686289) (lf 11879686289)) (node (lf 15101272265) (lf 2007072) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529))) (node (node (lf 14563860617) (lf 1117018059967332363) (lf 14563860617) (lf 14563860617)) (node (lf 140200686117023) (lf 125359358771296) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 138003608961118) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 12349259798) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293663) (lf 9371981903129110954012) (lf 53330676293663) (lf 53330676293663)) (node (lf 127007486189767) (lf 1103473177297993736) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830516477995) (lf 8191029983444245594120) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 655392) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 108864402407486) (lf 1122439)) (node (lf 11068532857727317475340) (lf 136351656640566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200349672429731908) (lf 1130512368188047382) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 25233924184) (lf 693631313797922828) (lf 25233924184) (lf 25233924184))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 1035933474525855808) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 16443015204) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 855765297221861396) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 8412697198885266473044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1130514570432561222) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 855768595756744730) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1130522262853320712) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 7969732104954111623176) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 8191246171619522560036) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 11140726822) (lf 548883)) (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593516682) (lf 1130507969470382092) (lf 119860593516682) (lf 119860593516682)) (node (lf 974931) (lf 8191210127429340741640) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 100062672109575) (lf 8191327255104513048646) (lf 1663115)) (node (lf 3288719403) (lf 1026920777712959542) (lf 3288719403) (lf 3288719403)) (node (lf 6376071191) (lf 1130512368456482842) (lf 6376071191) (lf 6376071191)) (node (lf 1126034063100707004) (lf 828755799320117260) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 7748434236364146507923) (lf 1026937269984591883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 8265123239698251857992) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 1130514568553513002) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 111060607123476) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 8412616103305648078876) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 9150612001129799385178) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 1130525566756962392) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 8191210137324945391642) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 10469212171) (lf 108863462883376) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9150611975841031946284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1103473178103300116) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 9127460872) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 1026926274868150279) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 9371846814931498893376) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 134702925594656) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 8191246158425383026700) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 1026943867054456843) (lf 3691175955) (lf 3691175955)) (node (lf 8523358271) (lf 123159530176596) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 1130534360165761072) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 8265123215508996046876) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 1103458883646619656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 666607513789169672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 111063023042592) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1144000075715018763) (lf 13289062470) (lf 10000375941)) (node (lf 94569476931722) (lf 109963377180726) (lf 94569476931722) (lf 94569476931722)) (node (lf 680003) (lf 134700240994326) (lf 680003) (lf 680003)) (node (lf 974903) (lf 7453160222693544607756) (lf 974903) (lf 974903))) (node (node (lf 1695903) (lf 1035937874518523976) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1130500274499485732) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765))) (node (node (lf 14564139157) (lf 1117019160485757030) (lf 14564139157) (lf 14564139157)) (node (lf 1144019871287656622) (lf 139653010145376) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738332016672) (lf 1130512370872401982) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506491) (lf 104463671476246) (lf 3506491) (lf 3506491))) (node (node (lf 10625756950164884652048) (lf 7084369473998944649260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177416278150) (lf 1103478674856214536) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355929156955920744490) (lf 84671522357256) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457387) (lf 7969741127546529169444) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 1144008871808172043) (lf 12751339582) (lf 1122313)) (node (lf 95119232770189) (lf 8412670160794827784246) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1103500666028621846) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 738667307118886924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 15436144742) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1144019866924957760) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675162) (lf 134702523793446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 972858889278324756) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 7822239228152575868956) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115624304816) (lf 8412724220483030745172) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007331) (lf 16443293766) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 972862187813208090) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 16845438984) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 747672310303211528) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473785) (lf 118758262374436) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 109960223064075) (lf 96768432144426) (lf 1204357)) (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1130514566540247052) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 7969876220142187741192) (lf 2056437) (lf 2056437))) (node (node (lf 9887652990688889487364) (lf 1144014369970962486) (lf 999910174259544138) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 9150620988537844842550) (lf 3154468903) (lf 3154468903)) (node (lf 5570617367) (lf 1130525562596212762) (lf 5570617367) (lf 5570617367)) (node (lf 1720444884563640414) (lf 7969759128750899150860) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5704491029) (lf 1144030862645379156) (lf 5704491029) (lf 5704491029)) (node (lf 4228210715) (lf 9371927884122838220872) (lf 4228210715) (lf 4228210715)) (node (lf 69825498701915) (lf 1130525563669954602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 693636808134836246) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 119857237147676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042054213) (lf 9372063002007264231514) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 16846143582) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 747687700647411744) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 981870489734168604) (lf 130853695766576) (lf 2483101701)) (node (lf 2617548809) (lf 1116987273641803820) (lf 2617548809) (lf 2617548809)) (node (lf 53331750412361) (lf 134702523645972) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 8781650052977196253192) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 105560230330375) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 138001997414432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 8191264172823892541452) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 1117015861950873696) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 136353669906516) (lf 69823350956063) (lf 69823350956063)) (node (lf 9371954918371161129118) (lf 134703463465030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 91269531746326) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539297) (lf 909831583300042784) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 1507408) (lf 13221666949)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1103473178237517846) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 6125012663782550487052) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 1144024265575612488) (lf 1140957193) (lf 1140957193)) (node (lf 20669825044) (lf 9371927879724791709760) (lf 20669825044) (lf 20669825044)) (node (lf 52232909905947) (lf 1103489671851704356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 118759605059732) (lf 136348770959466) (lf 118759605059732) (lf 118759605059732)) (node (lf 1144019320927797406) (lf 139653278580836) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101313244) (lf 1130522266477199422) (lf 15101313244) (lf 15101313244)) (node (lf 3375425) (lf 10066984982) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 8043600165833586163756) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1103486371437723656) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 891787497707929608) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 7969786163542802956324) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9731907717) (lf 900819990360948790) (lf 891820483728162884) (lf 9731907717)) (node (lf 97318390243469) (lf 9371900852629469298742) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 16845553686) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056411) (lf 855760899175350284) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 1138794) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 123158724870216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 1130514568285077542) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 6493992585651732906004) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 8486322014807327686684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 1026937270387376212) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520101) (lf 1130522267282505802) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162443) (lf 6494019610548032061466) (lf 3162443) (lf 3162443))) (node (node (lf 303139) (lf 8043681230626878980140) (lf 303139) (lf 303139)) (node (lf 972888033719779464) (lf 1103464381473275916) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055)) (node (lf 3219847) (lf 7305703377987562766374) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 774704906874748956) (lf 7453340383171314171946) (lf 1335431)) (node (lf 6912663591) (lf 8265123224305089069100) (lf 6912663591) (lf 6912663591)) (node (lf 5302214727) (lf 1103503963892465676) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 7969885227341442498568) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 12885426187) (lf 122059347443786) (lf 95118293049477)) (node (lf 7449468967) (lf 9372062982216054931510) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315781142) (lf 134701180551200) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 14093884494345342271550) (lf 855785093665898508) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14295408787) (lf 1026940570868416602) (lf 14295408787) (lf 14295408787)) (node (lf 21072527386) (lf 9150593976835685220424) (lf 21072527386) (lf 21072527386)) (node (lf 8523604059) (lf 138001058758704) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 855766396733489174) (lf 3457321) (lf 3457321))) (node (node (lf 8117414155484147122316) (lf 10469851164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571876035) (lf 9150621011627589025888) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219110) (lf 5682227753418909384712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 11006148640) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 1008892087766876188) (lf 104465953325118) (lf 4630618117)) (node (lf 162730942431240) (lf 105565330604086) (lf 162730942431240) (lf 162730942431240)) (node (lf 1513254010252492816) (lf 1130512368053829652) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 1144019867529101376) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 139650862661696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136903762026697) (lf 134704670638112) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 8191327223218675843084) (lf 3449251) (lf 3449251))) (node (node (lf 10134659209) (lf 1035953267681312868) (lf 10134659209) (lf 10134659209)) (node (lf 96114251527134608588390430) (lf 126458467762266) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690051161) (lf 16443179088) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408183) (lf 891813891356016662) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 12819095703) (lf 12819095703)) (node (lf 6912794691) (lf 134699301470216) (lf 6912794691) (lf 6912794691)) (node (lf 59930565173291) (lf 6124994647185017716744) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457381) (lf 972886377069330464) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 14899675230) (lf 73735)) (node (lf 59926672416781) (lf 123157516910646) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 134702523662358) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 14228217940) (lf 2214731785) (lf 2214731785)) (node (lf 1396149973036613654) (lf 9150593972437638709312) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 12765570287955624935450) (lf 134701180911652) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244303) (lf 738671705165398036) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1144050654123114616) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 16643981418) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 738675003700281370) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 9150404810258172526636) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 1130514566271811592) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 6272631650169745866760) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 999900283352629284) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 12214951990) (lf 13153992772) (lf 1138699)) (node (lf 130303739076749) (lf 9150566945342316298294) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 1103472078994309146) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 972854491231813644) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 16644137080) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 136352864600136) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 1130525563401519142) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 8191102047635353419796) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570650179) (lf 1117009263874359380) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750594596) (lf 1130534361910591562) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293515) (lf 8191120065332397817882) (lf 3293515) (lf 3293515))) (node (node (lf 6778363941) (lf 900814490588217388) (lf 6778363941) (lf 6778363941)) (node (lf 118760746287240) (lf 134699569905676) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144045712428351662) (lf 96766150443016) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3441021) (lf 101166210482214) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p33696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e365c686170c4e19f418d874710121cc416981f50406163454752178c7a198a5c6cb8d03ea4752908c08b0cee05e40ba86810cfe00a400b80ff0416451e13b81a09a3f202c3d0c7fd0f412e3668f831b0e8e1d4440487610e62204c1698203225a185c313867d0b1a19dc28f8b8c9a3f19d468f8bad0c86451a68fd2110cea2bbc18d874710121cc41898d33191606ec1ab82b1054e33c468f823505a548560fa82030b1a2eaa909c2b70bc21812908c67506b20d3c6ae512ba2561d1a907c7ed0fd5483637180b4a41732348b58c62a4130c341b65207a2d6322a902c79d0f6a20423c7c7fd0f1d480e1288d0aa4030d648fd51ff8cea28e419789eca3fb19d451c833913b947ee33a91fb06560ce457751fb8cea2a741978a4aa25f0d748978746a3f3191c28d869aa3eb022c8fa51f783760d5a8fac24f049a00a4066914aa2d706e48b551f1811619dc8f851f3811619dc0198035181e30e48f8c0ff031e05da8f7c3390635201e4048807227914d629a8bbca3b3109421091d8a3db03fc8bb51eb83c2082a8b3c0bb0182459a5fad1eb23da2fd40be8bfca3db060c0bf8c28a3d730ac63e8181180147a633a8357061a0d4a8f3ccb9034e31a28e2d1c5189a069462851e58346329c0d281a7190a45ac62d51e3826603e407a8c288e43092405a86b30e41478633b8d0f21da34328efc70f23bb1f9436451db8cee108c21391d999ee43b467a51d781d202d28eac2d3223a0c6a8e9c8090e8d474633b91cf811e103a8e6c0e501c22f028e5c2d3239344ec33151c7811202928e2c1a7035a31f28e1c73305a547063fb86d0a18b184c33d90c50fb51b0e361869aa2e31b0c89e47b98c2645c43dc51bf80a202828dec431235546ee0d2817f237302d404a91b78db61fd436751b5827e066a35ec771016a1af437251b38dbe02d28d8c7e50ed946be031806519e946b633b840ea35719dc33a853aa35300a41284d238cee108c2138d2521da348a8b5c08b22d5469e8768d6ca34b1bc409951a381f21ae235dc6bb01691ae635c80b48e5f1f9437846bb8de21f9436f46b98d721b8215fc0b50dc60afc35d872ea343020c0428c84a33f1fd43765169816a45a4362519d856201ac176822c8dfb1f4c37e519b86b207328ccc7690e15465e33a836705da0d3a35cc6b90de604ca8cac0890145464e0d681328e2b1fd438a5191861a0dca8c7c7f70df1463607c84d902cd462e340867d050e0a2c04682ad0efb078c12847698fea1da2359c7f70db9001e0b386f90dfa1acc35c86dd0efa02d400384068d5f1abc8c4c70b039d45e607c9178908f1a0433f8089011606741228846a30f19d41a980d306b210548c2c1cd230702d48b4870aa30319dc8bfc08b02e945f61ab82a706e5458e315861f00d201ac1839162a2f702ec16551798db61b7435786b30e161be40e7851502cd45de0dd914aa2eb1bcc3e98718a2e71bb43fa86c48dd31c343fb86e8a2e320243ed4215811a08523e6c7fd0f9945be07381cc8e371c6c05a86bb0dc545ae33b916a842b0ab4126420d841a006410a516d811645ae0828178a2d31fd436d5167809e02828b2c677084a10846b9cd7321da35fa8b1c67522c3031c0648356a2bf19d48aec0bb017a0d5a8adc06b056245660f0822ca2af144c2ab51558c7a1a6485dd0bb0cc1454e33e8602a2a301b41c183cca29f006c8a6c02d04151b0e40386c30ff31fe433d514b8cee42f6045817886a318f485e434f86a203341a75149819e0d4a3a2c5f50d4d1b063608744a28f0c6c3a386c30fce198a88ed11d0e8d07ae0f581ed0c653cce10f8f32a28b19448a1c4c30c6a0c4c33751418c6a12fc335513f8222055289ec63d0d35443e8878746a2771fa489cc7fd0e651afe3f586bf0eb60d7289bc6af0f0610fa89ac64b077a1272899c6550c6a0c443375131a1ba00ba897c6c30ead44b6324869aa2571b0c3ab835ea2531d5c39ec8090e79449e265910ca24b07241af5123824a066a890c73506be1afc3ad511f900e44764048730a2370b5486fc67b21be1cd288cc21f05c11f7e3ef86128f231fb43c8479f8f3e202438051178cea1944353511586ce1822889c7a50f6a1d3a888c8090f3d443e40487e6a21b18d4335510b8d7e1d0417151098c261e8c3f687dea20f1274882c78d0f2f20243cb45718ae218ca881c70522031fb439a50ff85920b0c0694571805200ac2b850fd86461a3a87dc2ab049543e63f587ed0f6143de31b858b0d1211f287ac64906660b82879c4a721e3112423350ef802e00ac1d650ed811e10ac1c58412a1d702ec05f8532a1d30f6c71150e780da0f22872c76f21c71f4c37950e1818a032c01747bd8cf61ef486fc7ed0ffd43760f281e70c65436e036842b079143663288530a1af01b4335865307a14356301860b0552434e21a80d2a1a3040c22e46718ca619c2867c417088119ce2628672a19b18d433950cb80ce03bc03e50c98fea1e0a29acbdf09b22faa298c535019e14c2863c67b06ba1fec3fe8758a18b20243fc50c3855e0932860c6630afe42fe3f487bb8ffa1eea85ec6630d3242ee3f390b99012201a85bc10d02e542d625b8666a167190c33250b188aa115c01750af86560c6226dc4f90a2a113426d50ad895a12bc55250ab895a12bc52850a995be12ac55650a7843e08f21f4c3bd07d1) (ReplayFast.packedGroup 6 0x33406382330932366c2d78d7098ab151c221421782be08f40de81bb22d6068c06680c100be19dc10b8c5118c631cc06f829d24ca49b49339147016a2fe436d80330fea1b3c11b8c552492316c934817702f60914049526da2d6085c11c8c5c842f01bc936821724d7037c8e68ca8842f49b4935916b037618ac30f82170616057c11e81bd0346033c066805f047208dc6908d2b1952333c93087d30de61c44939927524c549b60dd8d5d24da033411b926f24d645ac0dd862b0c3e085c185815f047a06f40d180cf00be49c493087d324ea06f466492731b2d49d633b8675065e2a02939c7110de6068c060805f0cee04cc079851502ee05ec0e7526d846e49bc936927199d2492468d526f81be3322936d26b02be08f40de81a3019e033402f92610fa61bcc3888cc924c7068c060805f0cee04cc0e680f324c549ae0dd926b05b63572935c1bb22d649ac11c919aa4d745ac8a38bf9006606f463992650376318c14e8c5101be068c02f80cd24ce02d436d87f50e161b3c05d80c10cee49a40bb817b039a024c1ac8253059549a68b58c5101fe309c0c18094a28f45ac0de8c7324ca06ec631829d18a2037c0d1805f019a499c05a86db0fea1c2c8f8823718aa451c38f5267810a020462d925717f1499633b8421084a31a48768c66a4c705ec0bb519b9a420b6c62e514782f645ac0d18c5518a2466c8a34ca1834602ec06686810cfa0a24650919b0595498614b81dd010a19d43708719016a089c2ca85e50bfe45946cc51f78cea0a9c8fb46b3802202d435986b0999f333c682877d811a1df292fc2ef2431497615485fea493078c924525b882634923b2c7e50ec949660f182868ee31d543b85257811209ac12651b7a36e02d292ac1e30415494e36e80b4a19302d422190c90db549461548602a3c719dc8f18133011603cc0bb524f834646048e2524d811a0b72925c17b02fe1c7c6065249811a09a4127524782f60732922d1df039946760f0919ca487017c06b809300ea49068ee86d2a47f03e4099523d89f2113428a84dca47719d439a47eb80d6456239ac1bb054e0d4a11ec23d0e6a1fac91cd217246f1fa48e1c7fd238505d604586810cfe19dc15282cb017603b40ba922da29603fc0d0521585760d82449c08b0d0219fc33b801700aa014444947358e6a1faa897c2a304a11fae11e81d1193601bc9128311061a2bb4197912e8e6b074464d806f244a08f490b87eb0fda1d6c101823b03ea0c3439a8aef865e0d723a3c6270c2e19f42c647358c2e189c33e858d15c508f60e88c9b00de4894188830d22d619d45778bad047a1cd416a82d3022208ec0aa836109461d7c33387610fe51cd611e81d1193601bc9128675061a2bbc1888bad225e45ac340867d0e761cc439a876110121fb43f987470eb60c7c1b08241056e0aec33391ff09460a1c8f88154847b074464d806f244a19d41868aef225e45ac315861f245a0c2c10b835b047a19d430b86270cfa4852897d1d5063608ec897522d86520bb40dd91d523d208ec11b82a719d948968b5862b0c3e054c8f68304a447202c3a4c7fd0e9147ee02f80df034e073409991bf8e5e1c3a614c1bb05620d4a5d2c67f0cee19d45c6c55b0a6129f63c587550db1223e1c183c88daf1c9c3d586d68e6703b413b82ca8e3f02240768277237d1996907875a85bb07a4155825083a31a0433f82dd03a2066c33a8b8d0cca0ce44e58677172a30a430b8629022e2e0423f84bd174a14c428a8c968ccb1a0433f82dd03a2066c6148b8d23f60ca41b686170c5225e408b8a7308fe05240a88c4d0cca2ef20e8ca7d037a452c079808b0cee05d40bd8b8d0e66488c38f888f240206a433a81330dda1fd438581d1153b14f42984a7d971a0b74911871f22d61a048fd832906da19fc30b862914fa311c332922d0626054423f922494fb19dc53e86750a3e2a72911c6750e3e2a7433b8a7d22d648dc91c81bd244631ca91cc68123f60ca4908836ea46f45ac34091fb06520dbc62a81fd058a277291ac277014948ce8b58c768e3f45ac38f8c76a4630a94116522f8cc647f633d87e90ffa1fea38fc2db0d0247ec194836f056e48bc8fe81fd047b0b4c39b87d90e3e08f2917c2c523f548ae3ec871e8e672e3491591fb06521a0433a873306720dbc63e916b18a20b6c6529159194207f41628a388e670b745c691fb06521a041b68c7d185645ac62886650e662f026c7c017008e224e0d081768e6719fc30b86290626054454d847f198229cc259855b150d199607a8681171a47ec194836d0cea2a7419e833b1126223c16e806f02660c4c0aa86f31536128c3e9863d0cca1c943f487fd0e661d24169831f03ee07f412442dd971a19dc16e808b01fe05dc8a581bd1b1d48b65f586770cea2a7453e92238a2e488c5434d8f8d0247ec194836d0cfe19dc33a81250626053c2aa922506722e545c08bad174a12a428a8d8ea44b19dc33a8a9d14fa29cc54d851f0952363a16ecb8d065247ec9128c4d0222322c18982dca45719d44ac833911210b7633a82dd153a2a6c90fd21f05a90b765c6867506720b745d69229a3920b52913c68102960db2912c68102820db2911c67f0aad4886189836ca43f1cec3b087f3242d487608882d4a2b30a948ac521ba1f215328a3c6810cfe033405d91470595486633a8367069d)) (q (ReplayFast.packedGroup 6 0x12646344d2d817603040514cd385b208b2048c0cf018219dc048841f0832103c6ba4091819e19d406685ff0b2a085c048924d2342068c060805f0cee334c68d8d8905320f7405a86df0fca1db420783c306f635f2691c6770f0e1e2c3f287550eda1b941e180b506ea0dec14c84131a1d33a68d08c8519260a6466ac5472191334e6ae81bf0386333e63b84991b2d1c7e38f8cc4999b47743c34ccb8cea4762650d1d11acd321e33e860a986b1b6c05a4c3198560a4c6854217842e3402607c4211ae9085e10b8091047208dc64d8d2d181b33a49248c07862e346a10bc217037e357256bcad7053e0a846794ad79a060a746af4a9da34e35e210bc21718ed223e06680c103ae07741288c5a8e4b0b1410a471f838632c210bc21719911c663fe87dd0c251b4629e84428d930cac93a426f8cee19d4521833915ad085e10b8ca11a02070c06f80910346033c060805f0cee09bc36486d10e1e1c443f287d30d6a1b8438c8239043608646438d2b010603e405a801108420dd492d471981be068c067805f000208e410d8d2b016a10848e88d248da3068c06f81cd03a619d413782d9069e1a0436483730386024411c8c871a5605f42a28c35029e34a2364c26f05b2070c90c8d470d9208dc66946c98122322c04180df0346033c060805f2492492c6849179052e02d421091ad1a7909be048823904de321c64583670e4909be0d1823901be017c04180f9247e47ec379817b02fe1f4c39286e10e3208dc3688367181a1c7c66942179942037c04881a300be085c13782390d92323469080f9247e47ec376817b02fe1fd44478c0f0d8a01d438f803719a91b2610b826f194203340608681046e1b241268a9d01f247ec0bd817f0e4a0dbc18b8c090e3e333254ec09119351b2613782170d021c941e4c2c506dd09be10b8091194203346418cf301f20f248fd8c0702f605f4618916704de0c5c67542179942085c680426fa4ae09bc676823b19950f260488c830106328406f81a3019a03040bf81cd0e220c5c3e98ceb0daa093412980330125085e04880df0346033c06680c700be1a0433f82db191a333c04180f9153a05ec0cd819d042e0734027836f0e1e1c4492b87e50fa6342c35a86c90dc20a5c05a8d2300ea00441e983bb06ea0f246a74d238176030401b923519a92a7616d8a9c994319d41ac8ca105b20d3c69182db042e2a764478091025a071433b86751a5e14c429e8a9c9a5f02ec06080310066028c6074a9d8122323406f81a300be01d436487e50e1e2a740e74ccf819a03040eb81dd24052a7605d80c102fa05fc61c8ccf181d085e33a82d9069e0b6c06f81a302f62a740e7870f0fca1b2410b888f9aa60f4c06780c707ba0f8c6a7888f1a992a76048867505b20d3c09681c50cee2a7210bc6810cfe02440ce867505b20d3c16d8c8d025a071428980df00be01d401b8239042e466a691c3590cea328416c834f065633ca667c04f014532861ac87251a012a0606780cd0cee18ac313861f0cea476c8b28d0319fe17fc0e1830b19e649d4900840319ee43b42db47258122326c0d1823901be017c041923f0de61f4c37087190e4a08dc36847258e4a2a02623c5950bfd2a0611b92708e4b017c0d1923f0de61f4c39287190dc2020c06f80cf0176033433a81dd052e02d41138595059617fc129824924c2179418b81c31abd1b460d180cf019a19d466781dd052e02d41138d230b2a17fc6974217819a495c3998ce5199a070c18b8cd48123085c91980cf019a030433b8675249a311c12191470121090e042808709324782048cc47249a366c91981bb0346017c0488d0b194e037c36880b50dbe090c3f2800323491b4692680cf019a19d41508d1d0bfe16bc24c8d0c848748cc9268ca701be06ec6858c471b36068c05d80cd0182017c33b86db0dbe1fd43f286cf0e161bc4099926301e60d641ad81771a0a05ec165824304a6024a048d26f1b3648cc0dd81a300be024400191f302660a6435d4091a4de311c6cd92330376068c06680c70182017c33b809102ee00a407981330de61f4c37080b505320a6c1178a811abd0246037809124d606ec0488c2b02f6311c0af823d0346017c05a8243048a1b42615c299051e3482048c17b188e48cc0dd81a3019e033402f8675012249bc12180b505320a6c6af85ff150316bc449c4991a9d090e6cd9233037645ac0d1805f0cee18ac30f86750db61b7c37087f50fca1f4c362870b0de201d409980f5048649cc0e7851b15020c141888b9705aa44ec85a4243980247c4615409182f649340af823d0346017c04880d70da2094c1218259016a1b6c3fa870b19420784449820a8da3035c62392330376068c06780c700be024c92186d107a61fdc36e80b509320a6414d8d4f1abe16bc1e74c47a49a366c91981bd0376068c05d80cd0182017c33b8d59198a345c06f80850532499405a86db0dbe1fd43f286cf0e161bc4931813306b20d6c079800301ea34ac0bb8c47059605ec8f8825301263082932c1bd0cee36646bc90ed1ada10646c24d99819e033433a841f084635b46cc91d98b5e17fa6cdcd9b037a365a6cdcd9b042f085c68051658cee47628a3c421085210948b285ff0b5e103c6b34d9b9b360b6406780cd018e030433b822d005a104c6be4d9ba49a057c11e8d9b0b8a346a6cdc2d92466) (ReplayFast.packedGroup 6 0x2d436d87f50f0635f493790cf1b2e151c664440fa4de10146078299010a038402f86770832495c36480b50d7a1b6c3fa8783234e325c6bc808b081d101607084350d9210cc2178415019603146078299010a017c05a86df0fca1bc42028d1b1a02218268dc0e10122017c33b8c8f22d605e4633802901e604cc16c92309a03038468d4405981e021414c80e1086a1b2420a805f016a1b743fb86b1086610bc06284051a5e34046ba4405810a038411e809100be19dc6478cf51ace05e40ee840501e603fc0088035187d34be07084350d9210bc20a8d1b8d7a32446bc916b1a5d303e15480e101221a0433f8677181e4934642808b230205e407f8d1b24ce35c607681a09a370384642916b18b6022c21a84331a2e126466a4ca18ed21b12496c08b1259303e1548091181e4694036927d1a35303e6b882a901c2031421784350866328466a8c0f0d920a746804d7181ae038c9324d01882a038435e8861992621848b5849918d9335607080910cee323c4968d0c994303840488677190624b46754c0f81c2024433b8c911a1e24b68d481788d9306cc0db8c7322d6325a35ec08707ba340216ec05f010e1af48ed40e185ba037c0708ca90d920b7406f92888d930b7407180d701c2349c6a9831724c909be364826e85bb0b746434779816a0dec3bc42dd925a0a9416e8415042e303c10b8415083e47446ba4217882a106420e8417042e332c6504c0fa2f2454a16ec2dd1b11218621a8d848ef349dc36e42dd925a0a9404882dd035e49c219dc54712390b7619d8c0f125a024433a82a506a60b748cd8677235a0b14491824510c10cee19d915305ba35c4496433b85ba0cec92b8d968677454c1ee892d249a466c041805f0ef232c4289833b19a91de649682a505ba19d42ff8595249a144c1ee919b0106017c33f85570ef20c5c65347798cee151c62a891d1a450b7649682dd232e1de48a984331a7145968df81d28ef31de48a94c0f925a465c8b2477985ba24b48cb84351a8e0b7449680910cea0a941ab82fd086a19fc2ab832924e249348cd808300be19dc8b38779016a091c5ca8b878a362e1a3bcc42f05ba24b40488675054a0d5c17e8d2f0dba1fdc3bc919b0106303a8d5c2c50149459e24c8c5a85bb0b748a94cff9a2e10c46864c0f86f6101a16ec92d249a10d42198c0d05ba459a606c1af0362356219dc67f0a8e155c19d42dd85ba24b49268d09062e34ca16ec42f086a24b4926808300be0b7405a8d1b0532357216ecc0d125a0a9403582dd0b2a08cc1798cc509323142606c92d249a466c041805f0cfe155c60680b50676151c6ac82991a2d0cee33b867517162e1c123833b1a15303649683dd054a01ac02f86db0dbe1fd43f287830de20b742ca823305b20bcc62a923f18e50b7636f87e50eda476c8f082dd1aa124b6048892d082a30348a991a5237a303a606c415083246ac54e492d981a4a1c9428c0d054e024433a8353233619fc33b91ab0aae24b46528cff0a8e24748d6492da3e60a9c048867506a60d9c194919b0c2e19dc30f91d9235a19b44968351124d4a1e15380910cea0d4c1b38d40a3b34a240488675054e0d4c1ac928723b14a260488675054e0d4c1b38caca50f020c02f829f016a1b6c3fa870b0a8e074a942d153012219d460682a706a60d9c6a08c0d086a47cc21982a7012219d41a98367250a34e28f9c1b123e54a1660682a7012219d41a9836719e210d460682a7012219d41a983671a8e303406282a7012219d41a98083250a0a5c162824d1a354a161ee805f016a1b6c3fa878318aa3322607c4150cee46948768c0f1b094a0e3c18442a5031fdc3bc527f811a0a8c0694c0d981a357254ec6770836105c54e4d0180be44da606cc0d1a0149f6046824d24f70b1c0694c0d846e303293cd1a522a549de3fb8779080d49d62a38b3aa4e7032c315861f24e604f40a48302a4e706bc06880c5010600a407980fd04a2059c18b8c3285bb0dec18b82dca4d7454c33a82b501220d4c34091e906e5466e8cd86770cea0244935853aa4e3057c33a81a5238a32c417e8356a4db19dc209c08f082549ae8cd9269886a454a933c06b054a034a932cc1b240634428d2c6270c3e19d48d2526387c610f2665c2b31995496e313861f0cea0aa42ff91bd0b6d35c61528d70a34b0aa48d25257812246aa925d24b1ace35ae20b8d6aa497107c20c8d7499db0a4c14e8ceca46b19dc33a9233886a14ea901c2a324ad47660488675054e47641a952018066025a371c0b50dc61eac3ea85f2a337466c8a951f3834a33128cdd19b1b2d476e20b805f06f6476a8f0c05f23b70f741e151d986ce351a89bc0b5226e1b6a8d6d0ff06ce458a8cdc677233613646be51a78836038c1ee85150885337604682af04a200b433b842f08250b76687808d05ba0abc66e51a58b6e17fa8cdc08f085e103a66ec25119ee078c11b8cdca2f3332c6b54091a4de02428b3cd0d062e353a048c09122a545969268d08a28f1b843e987a91a16329c68b8d1d0d2a14842a38d108dcb1b9405a513b98e6136463450c998f2108c6344d738fca1ad210bc6771ae502460488217019e03346b8cccb1ae142d633b8d4f1ab243b426c8d509b37478426c8d16812302448a94d5f8932345a619cca702fa30ca6a6c0cf0176030433b840f0146305c26c8c209a5f))) (q (q (ReplayFast.packedGroup 6 0x16c2646c1e1042131e609b810e98c7105c2118d8a986302ec05f853a81c303846ae4c01981e32f406e8c00981f039c06c8c1a980f107c6b54bef81222fba070cc0701c130362198cca980f49346034c09811a430a5c6c067009601f2430c675065e29a2070c0e1190d1ea637080b48df3105c8eb4405882e02d407480e7195103860708c9a8677011c69640e19aba35f40708675019a030404886810cfe19dc315861f06760c2c3d49203049a0b1413786f9033a10144308bc9171a33c2430c2db18ed1016137816108091ea6315861f06760c2c07087a910c20c5c6044b8d82a22e32604c0bb018e024433f86770cea2f34023853100fa2e2e263855a90c31a0433f819d062e329c6758c0918b605fc16d896c8f531ea419dc0e1019a0304315861f038221849249203049a0b1419d8145060609bc37cc4d91b2d0cee041809117922ec45f58bc106762f14031829d08421be2430c0e1038221841db8c0d062e19fc2ab86770cea34446538d9b1a2e151c53c83391715303609c80e097c719fc2ab86771a22329c6cd92751a2d218643080e0923b052c0cd4861819e49e23d4c1c501c11be601e91ba81c303848a944058cea25f4197896881c3038404682a304a2024437c84350866101464b8c8f177a1ea424c8c4c880b038437c8433086a02341518251012210145ec8d591a9e1ea448e46f9811a0a8c128801f24f91016041840501c20234151824d04a609449019249235e08f492586f90f522f8c4308c6897c708f430f862b061646bc0419203011a0a8c12881d7049a094c9248be301f2303426c82c504dd30366c28d6d19ca30841bd803d01ba025c0088d730da52f8e33b867522762d1419c8a5c8f5300a400f862b0c3e0514181813c8df302445e48be3178a2ec414e803d01ba1a4e8db809681c303848a984058d26323420286c88d273034202d1bd047903868a9862b0c3e03841858091055210146468bbd1906313403380ef05b61be4626823d199d134634984d0880b03842028c0f00da0edc21991bd055219dc3d480ef01a60c5c85a88e4981f08f418b8d4f1ab2247624c8c6290c3359c24c8d788f53024418b8bd8880b0aa4315861f061602445e68d0b19d6316c03380ef05b6101437cc43310fe034a202cc5b047a357c68640e1a2a60aa40348441012219fc0708bbd192631f407780e7080a469406991bd0aae325c2a388ea81c3038437c91a5237a1ea40488beb028a351a3d4d1bd076e1ea418b90b48f5319fc8de8557055201a40488677062e2f646a98cb101de151c48e80d28df303842208405062e148236ecd7501ce32e2290cd5301ce32c219dc0911782039c5f140e19a1e0cec68e842319d6018c0488bcd01de321422091a10d0219fc65380e10a4202d406c8c090112011c35ed1b50145148633b86750a7634742118d1709b2451a070cca71a1e34742118ceb00c6110407080b501ce3442070cd1d084633ac0318091179a1b7c3f2876d01c233fc1bd86bd1a220f0c1ed81471a29038637087d30f521b743fb86f9194e108c685869509b214842a280e0867734441548091179a03bc6428d0f00d2110433f8677194e039c202923501a6155c68b84d9067511062208299052e33ca220cc0f1a15101621991af086a10548d080b50db61fd43c1840510c2324c63e8c970a8e1102449c4d91a8d218618b8d5c880b1b743fb86f91a16343c6428d0d1a2e136424580e1a4e63452048c40518f2024433a82b106ae0bb41a9868106e6224c2028c79012219d4158835705b20d4c1ac886124d219dc045809102f203cc8c0817b22d6038461891fb036a3312618cc51035631ca11ec43523490386937840518f2024433a82b106ae0bb49268c3101c20244202867506ae01bc91240e181c208f41238c84999f325c24c8c8e9863101463c80910cea0ac41ab82ed06a61a0444983730cee022c048817901e600a48c0817b080a19d4158835705fa0b641a98359249a01ac02f8861199e02fc20a8085230e02d46188c5099a748ec8fb8367060d31e663c926b080931e620280e1012218ac30f8675054e0d4c1ab8367240e0c1a618c05f0dbe1f943788cd302652a761ad81cc89ab2a7463c44d189aa13448624405880a321a615cc2b18623412430c6810cfe19dc4304ccf98b647ec6534405880a454a54ec5c518b51af668e859b19d5101607080910d0219fc33b82a90d7a0aa407080910d0219fc33b8ccf153a333c2028ce919aa33d4070809100d6332c93390ff191e0b1c0ba4cf5999e101407080910c56187c8d2806d21fe09bc185916b193533561db841907ba469492b8cd499d319dc4724cd581c21b24926806b24de024402f926721fe0b1c0ba8c9719d231f2667cccf01c210d43648433082a032c062926f0552024402f867719aa323c042829922d605e405a8c6701e61b7c3f286f10266346c16d8cf4999f10d4449916b199d303e14e8cea9127038464d44058552038404886810cfe19dc20286bd991a022c8c08179003a03fc35e80e1241610d4219840f91263562202d26f0552038404886810cfe19dc202840f153b324c430c08b230205e400e80ff0d7b35c4069440fa4de101407080910d0219fc33b840f0d7a332c647808b230205e493380ff1ae11af633b926f080a4694876840f181e0a6404280e10122017c92d86c9153a) (ReplayFast.packedGroup 6 0x2f7c0a88d7722d631a42478ba51af10a460018179249a30ac340836f01c20a440a58151042e10ec06681bd0a420dd4660848f19890dd60d984d101ca0d6c1ba4521884236621bac061010e022c33b837502ee05ec8c244d19a52123c695437580c201ac01480f3045a0b641ba813288770384001868106de49346158291042e022c33f9181034203ac268843b0a410dd637987d30dc20dd2290ccc1091e2e9466244d180d6105406982b318c510ee070918102f6000c9268c2b042e06cc0308087087603941ad91848877000c694848f174a34aa10bc08700064934615868106de03848b58c5118ba0d6c21d8217083e43246068c668877493403288b718ce303426a4291810e45ac0488bd1239a2ee45e0806103660d6c1488bb501ea10ec0de8beb084202d436d86df0fea1f9438586f103a604cc16c851504dd10ee048916b1772018404386770cea46040bd81cd0e221f4c37080b5082a108429d8bea852302445e68bd10d0219dc33a867d23e203fc5d882872296095c8ff89e7037a27c42e085c709a22faa0bcc00301c245ac0af809102f2482c5ec8d511a4205446ab82912302103e0de848f1ab10a466ab8cb119e60a440d38ccf080b05ec6a980e5010e1be42a486af0db505e6070916b199e000c048817917be33dc69291e7197231a40a582db01ca0d6c620817502a21bb46bb87f50e16074c2a48d7482f30384001916b0c56187c185868106de05e40a886170cd50dd60438405016a349c0728cbc842f45ac6288c5d035203941ad80b50db61fd438581d3039a31c42a2817b18e606f48c0417984de057c0e88403010e33b48b58ccf0116024433b8bc917a247345dc8bc105b606cc1ad80b50db61b7c3fa87e50e161bc40ba8bb501fe491c0bb417581ea04ca001c00301c205d46a88d3302be482c0488bd9184e01ac077814b187203d40a88d5700fa0f4c65881a71aa6148420b854902f248c40149153229630340de840e82f3018416c81330dda1fd4941417580060a94926806b01c245ac340862b0c3e19f40bc836d060a05d48ac923104660a245f78019005216548f880ed00fa452c0ab83d3019e068c0de83f11a7a057c0e8826f0116021c201821700c232b46a08d391a8e039c6918c54842f45ac0458c6d18a231cc63380e718aa0194691417981c2000c0358179246200a48a58bef003202ec0a8814b005a45648a9867f0c52185c23f806b00fa189c33e8c0d07ea16341d9417980064934070916b05b22fbc0a5817923ce343c6348c410532018407a81330de61f4c370916b18d201849268d0f010a479c36e8d75042e02d20bcc67d0c062fbc0708c27000601ac07781510cfe156c186814b00fa0f4c16c815f0cee19d460683f50a621b240bc86770cea03848b58bef00060544298924d0532316c68a848f1a2d05e633b86750cfe156c8b58629181a14c46038087054a185c23f86270cfa1aec399858d02f2033c2ff85950f0601841d983750eda1f9436f8787016a2b5c6608cbd198a150c21d4ad78cee19d429880e722f212646c2476d80c21db437883c3026603d461f4179811619dc0bc886180560eca35dd16b0d0219fc0d08c010f06018435d91e28f0719dc33a867f0ab614c46388c730916319a220c09117a9000e07080031aa202445ec808b0d0219fc33b844124060a8c128802902ee06840a58d32888302445ec8c2700ce03bc03e83d3010e32c40af920b034e45ac66784411aa6148420b80b50db61fd43c18d33082e02445ec81511aae00362a4843c800703848b5862b0c3e0c2c5f7808b0d0219fc33b800324060a8c006400381c245ac315861f0616000c56b8681188e0db44304c278092309a430c15f03a245ac4308d3c984f022c340867f0cee363a430c4d5184e2182623cbef02a2052c30f8c4719aa03bc023808b2355311e340867f034246040de81a302be07448b5808b0d0219fc33b8675180206840bb80f3188e33dc65c8d7f18d231046bc8c1705b61a540c1897c988f333c04384d518c602d436f87e50de204cc613c2db19d617146814003855203848b5862b0c3e0c2c5f7808b0d0219fc33b800324060036128802902ee0684913814b1835000e070916b0c56187c18586810882000c006836d183731dc43082db19e121864308a3e801b2fbc30b861f02a20034335c66b062900365f78151029645ac6678359001a33dc8f38cb90dba31a46ba8c411aee0b6c07a854922ca04ca006cbef01de022c00680472355275e10190c0801b19fc5f7814b01de0aa4006808500ce45ac0af81d101161a0433b867d051206840bb801701e601f41e982450cee19d46138a270672275a001c0e122d618ac30f830b17de03bc1548441001a02140af81d10d02012c86583d3188e0db4165873304a634f4600826f199e100c63081b3016a332c36d80030fea1a4c3c1843f1835311e5f7861f02a2311c66ad10d0629309e6678403184d333e030806318b1309e60086810cfe06849278c27199702d436d86df0fea1f943c186f1087e04cc16d8cf8984f1a0433f81a1249e31b45fc8c51184e039c01d8692988f012c86586170c4e19f490880cf234a0fbc162858b041900368b58d0f19d6329c8f28c5b1a22021c03182db082e039c05a86df0fca1bc438b813300c619d4079800d2296089c0678c4681c3038464d4ca987e2)) (q (ReplayFast.packedGroup 6 0x18d4339407580be01d204bc081012d0926042824882cf020c0b343c380ca0f0a049c081012510260438408844f018c113413380c204ca203c087080d025604080948133020404c47418fda1f7a39dc7ed0f891cb63f6879a8e571fb43a046b58ffa1ad2381c7fd0e051aa63f286a88dd71f9437547278fea30d2352c7f50d491c963fa87768e471d843af471f8ec21d4238dc7610e751c5e3b0872c8e131d8438447118f6a1eca385c7b50f491c1e3da879c8df71ed43c946f98f6a1dd237bc7b50e0d1bce3ec87ce8de31f643e346ed8fb21efa355c8090d551b8640487ca8dbf1d543eb46dd8eaa1e2a36dc7550ecd1b263d587d48d7b1f4c38846a78fee1a9a35dc7f70ec519ee402867a8d6f200c33d46b58ff619ea358c8010cf51abe3ff867a8c271f8c30946ad8fc2184a355c7db0c25004635b80108d531ad400846a78d620042352c6ad002119c615682508cdf03e4336c061232519ae28791228c5301ac91846178ca645022c9c6750e89164604690fa8b1f18d433840a9811202a22c6c6370b1908b6035822c881b023c2064411811e1042118c06b046108be035822e846701ac1194251811a0942125c08d04950936046824c849f0234127458b8cea1aaa29ac6750d4d148633a86a489eb19d4354447f8c7211fa277c67709dd13c633b84f089e719dc27944ed8cee13b21e5c06d079504f6034813c8143022405040a78112029a26ac6370b15134631b8592890b18dc2c744838c6e1642240c639090911f631c8480887718e423e440f8c72120a03ec06700f9102e31a866c880b18d43374403811642da0b9c08b02e505c6045817082ef022c0bb44018cee13d21e6c06d07990f3e03683ce8147100405143d18ca644321dbc38b21b50e0602590ca86ff02445f5437581222f9a1abc09117bd0cee0488bdc852302445dc426f81222f6211ec2530415085e13381d18e6e06663ec872a832f0c84141417983321a340cb40b580da0f42052c72f0ea5028e001862b0c3e028c8b58cd28147000c33a80a3069e1c9405180a5000648640bc8440814b029464d8003054e19d4051835703864864340867f0cee067405a8217172a26d45fa81d1029a15545c34217800619d41ab81c3112502d604885350169029600180a3243211040528179808e000c153867506ae03041a7915f2355029600180a32432322c05186810cfe000c0ce80a524320a9c33a835703860d3c33b8d090aae0b140bc824512c505e60bc81d1998a05fc61041798cee19d41228a270a36287a052c003054e19d41ab81c32432224a051c003054e18ac30f867501460c1c0df83530e4a074430f862b01460c1c10b80a50d0219fc0ce813f02f1085e30f862b060e03bc04480470d0219fc35e40a58006187c31580a3060e06fc05291bd047a454a052c6810cfe06740e8861f0c56028c18380a518fa325c64985570a8e09bc4cc40a58d0219fc001819d03a20a9c33a861f0c56028c18381bf06a619dc10b80a505223312052c6810cfe067433b80a50523136441d826f827e2fd2052cd17014a308210bc00323e60744077861f0c56028c18381bf22c60a9c04380d3082a085c6528cc5194e018c14b84d922a610cc6008779196d091e3aa8780842f47cc001861f0c56028c18381bf054e458c0e880ef01a6021c6849153086630048d7813f17ea091c8c341d181461102052c17f058a211c41140a385b2029400182a70cea0d9c1a980bb01821a0433f8bef03a2011c0a5819b01450746340867f033a052c0bccbf5133d02d60488bc119361a0433f8677033a2ec40bf89b4814b029400182a70cea0d9c1a981c30182497c8e28ccf010e0ca4340867f016a49249018215225e0674129801902f2052c8f18bf50dda1bc43fa87e50d9e1bec0e88c7d231a1c7a0e8c253010e085c0e88bfc842f021c07c81671a9a074606c809882f302445de8bc10a6a2f145d880f9007a05fc06c809302ce1b3c070c7f50ded02d605a824700060a9c33a836706a6070c0678c8522a646941db8be2816b000c153867506ce0d4c92f91c517de02940e18087065203840bc8c01016a31f438f814b01f2108426c8bf5000d05e600182a70cea0d9c1a986810cfe247419d40b5819e471466786810cfe0674607814b23c62fd437686f30fea1f4c38586e124c2073454080b481c31a0433f8677190a329c68b84d902a2052c2aa8d15033630cc2a289ae814b000c153867506ce0d4c0e180cf0176497c8e28ccf056e021c194867718b23134628888f18e644ec21082cb04a6038462d80a5052e2b4c1248b950e461c9c1ae87e50f561d6438b877f0ffa089c20587dd0c8a0dfc1c0861281c3000c92f82a70cea0d9c1a981c3189a44ec62886810cfe19dc901819d17f205fc4cb40a5810e19d462d84d5052e17fc636859501ce1c6c113400382f234f4070800302f218ac30f916b060a1a041b58d33183602949268c2a814b038400181790882309c033815f0c56187c8b5830503a21a041b5808b0cfe19dc33e826f0806306c9268291229605dc06680bb037a08b40f08283014a06840a6821706ea32b2148cc2700ce45ac313861f005203fc116823102ae02f41598ca900f905e6070815f012205e4148920b17b205446ab840f01c2057c9058cb1000634846a881a700c24934615840523010a4607080910522) (q (ReplayFast.packedGroup 6 0x1e7c0c450b78bea42d632b8520a15311541d75097872e421e2b0857c8c1f183c6b850858a1a155a7d6c659068613d265ec4ff19793e1e3458689033a1ff63fe819a9f07159c26a4c8b8b1a135402c8c8a9e070e7c1d3802e90c3005c4304ee786660d7a771c4bd18d102a602980a89da7087c8014ed189861012767c3a307f53b1e2808bd49d4b4074753825720553a7e32685632189164e32b85929cff023c045850909e139de328840a9ce7194c2054e6786f61aca67bccf70a99392e26484049c871ab437d84669c83058491e4e3f8a66162a71dc6b50fd212b43304d9b8bc20ca429a4d8f9dca3b440bf8e4091ef23dc6c74d99822e365e16a871b0fe619826c7cd5310b535662f085349a9b022400a808d004a08441444d299a9a34a418b8d589b17022404682870502177c69c44b9897210ea6c4c57f1b0b1bb439b4d538642022404682c51aa535fe044808b0a1e04940cf4d2f864634ba6becedf02fe38ea47bc8f7004a094c00a820b03fa02347e94d799c96395c16d8e5e9ab302240458d591a5135de86f82d291ef091447b4d758ac215fa6a6c08d1a9a35d40bf81811dc535d66a68089011a38fc0be8e72984313fc25986b70d5e1bec6104d738bae23da6b3c08f0116141c6b34d7188d235b616a8d6b8e361e526b3c45309e5357e00a8025041535666ac82db1d8e3c5c0c18e4a9abb0304011813c9ab302240458f611d9a060c72b4d57943e0a226a9c5dd050d35462eb8245063e172c6a7c6f30e991ac635886ed0af93536044808d011639647b181831d9d351e1448d39802a00941084be797ce172a691cd231f0534a6044808b1a4f34a46938ee7030239da699c7490e7d34a66948f668ea700cc03a92410ea5237e47584b311bd34be044808b0a1a0672696c18302fa399a695c741101930e661c86ae98db31b42334d299da6060c72f4d2782fa05fc7214d25830239fa691ce9f02fe3eb2690cf031f0e06047524d1f855607a41174d1da2e604ca68dc2a51a21098689c86b504c20b5a68ac5d7048a1fe48e9831883df07bc0f886329a2307841174d0d80c607643524d0b88660f3a684cea700763c12403c8070fcd341685f86628b0715842c14d039a3e1372680c2a7069933fe15382ca99f3333421f4cf78e221ada3dac0430f6933d604682ad01a533ce158822c99e3042c85e4ced80b200ba675c65b0c6533a60dc81050279339607691c699ab44043ad4cd3a1721a5a667c55f0afd332e22484a508d132f62248cbc998b146c8fc854d19831c444084cbd894a47e42348791101932e6285868e996f142c21d4cb18caa102a656c0ff02e132a631684d4994f114c21d4ca58bb6182a650c5db0d1d326e31a83b5864a177434743ab8756006c1da4c9780b20ed2649c6270d1d322e1c283ac98fb4434310858c98e71e54638c71b05a531b637d86b698d3141c229847e98cf17545ec4c638a3e138a630c453081d3176197831c98b30ccc1714c558c5a163426a8059070e0eb2394c6e10e5131463a5910105a931362548c4108d1311e1d190f689bf145c26f4c418df630fe3f8866098731e442344c358c7a1982619c2ad06a530ae1cd86bb0f09309e3f486609843483c234860f0cc1306e2b58569005d2f462808bd0981f114c2764c0d8c4613b2603c2c124f52ef627d8bbc980317f40694bfd8cca0d7a5fcc12508fd2fd608b818a97d712a45ea4be78de61ac25f1d1d30e012f7e3fc91d3063d2f760f1824a97b3021c0428bc097ab47f43304bd1810602045e6c1c903112f2691e87a3178b483c3304bc18ac2173a5dec44b09c12ee604384230e4d2ed600b820a97630e0c1f690e6974b07343868092972b014c8ca4b8780aa084256bc1ad036206bc7a64a818076018406c8a2702ea467c3674a278306024a50fc637042127c628681a093cf00e41ec83c3194201d24dacebb0b363ab24b1c1b9020a05c2201c4e7080524762638558916f024c38681ce912706cc16d813284930a5c0ee8248911f037401f8096908f05c48bf810d09d920ee02991c69047180434745ab8b321c62212c5ab0836109484245aba12e106484345a78b4e16ac31948098d16180a1c7c50f0d1d0e361c7838d0c6520168ba813290070e241d648018bf614823ffc3690d1d1ff602791c685530aa416547fb802646523fbc04f23291fb607680510fd91fd619285dd05111fb613b91c68fcb070c3ef47e380b20eb2386d1c10e191f8621880b48fbf0ad486947dd88620f3a3edc6eb0da51f661c1843121cd1f5e16991390eb20d723eac549039d004687180108fa70e0c87347cf87060eb23e5c02d075d1f1e31a868e8f8b1a2c30547bf8e4e46223dac46502351e4e3c9834c8f670e0c05a47ab80a246523d2d0dd04251e76219838307951e6e35587308f270ad42904285808e4652140c2850d160a023c5c6a3056a0d523c1c7bd0b051e0638386ac8daf03e40d286d30daa1cbc35e8133039a0b641ac834c8493024c36b82488eff19ec391835e87130e241c386328ef345cc337427f80a209fc8e34777883a10fa3bac17b23291db639e873086131adc388854a86030c043128308800f021c003469381021a4a16ec41f05b91d9e07192628ec7106c62a47618102490a3afc63521ad1d5685690a882eb069c0ba4753810248023a8c05504151d161f390e88ce7) (ReplayFast.packedGroup 6 0x7ec0a790a09c1707ec7884db7a2720b5a6d7c0cb018e16e240dc06d1e1916e68c285388b6b16e431085b48ff707ec780806900ce056c1e98331099a11e43fd4819a0920f6482747fb80da07ec3edd04b0eeb0f64823443988f213320fdc1fb103610e2227c11b08be133221cc06d209d07ee40d806d00d23d4c40d8db700da07ec786443781721fea0fdc3d3066210e440d84371c16133422f80b900da004c01a80f503f63f040d3844f1d5e1dd4035806d201600d4064811b0dd61c3c0e6823704720d647f387332059113e0c187da83f710dc01a83d30662206c6db8e0b099a0f9c6d780cb018e14cc2298507081e07ec01080130be60eba0fdc45f00ba23ec40c86670c821fa43f391390f2e12742278e2502f60c9408d88570dce0b4c0fd86a49c4b031c05c806d003a004c8ca882d02e2386e70d8f6b030239ea70dc18302fa398a705c3e700da42426dbc43707ce206c650c06d029e42422f9c637194117c631e8696886f12ac40d806700da388440c806b1bda01a46e184370872032c063805d0042387c0a78db71bae03d40d385330a72133c34891cd0d72494c37282db25021b7c70586a31c4a17c42f985630f02113c203840d1c354736035806d00ce37b414f829d1c4a1a8c705481b87ba10dc21c8067232e3824033806b07ba37d445583db1c66032c0638539029e36ec40b80f5034e461440d8e110d4638e42cd88ee9037017416d829d0d720ef440d51858cae46128e2c32f227946fe2298507029e103a8dec0cb004210328dac37b080d372e09581529b5f032c06380670cea19dc29b837e9b5b080c1694da1a32a367a6cecd9f1b5e36740bf8dac9b3f367c6d081811b95367e0c1817d1b3d1f6e04a87db0235464e8228e02a20b11248829134a2cb019c6dd50a78f1e1ebc78ec4ff0a9922ae03480671b91205e0338ddc866322ac1989197238a0c4440b88b51e392226498888923253c7643d918511de087c8c948c98596182a40bc8ab066245948cb4331a39a3c7406580c9018e0cc473b8cb106aa205c46b91bf236a226a40bc4cb1e390cc68e68f1d094622ac33484cb09860c4444d88c9118a21d427f84490662205c16987390e22153439882d30e6e48ac327806d00d61cf485388cf0b6e157435550a7843e0b841ad90a6902f07d410181fd119a462442a4331918a112432784ff102e128c02e802100260e541d8846722ea1e343ca878f237a1cf43cb871b0f5e087c24e849f05a60b542a682e108320efc098812f008207dc07383310d65473618991c5881622d482f51bf899621d28dec4cb119d46ee2ed84d48d7700e403a839b0d761b1a8dbc449226946be19082c506e541161ee83e320890c3e32a830f0815465e0368067212646061ee8e34a2c30844899c5df0d1d3c768c090a5226601b403383fd1e3a22ac03680670042004c8cb916107b60f9c1f083af1c25465e03680670e8a21d410f88cf2187194c8ba4f2989223ca24f3c37713cd3c76036806707fa3c727fbcfcd04763fda78ec8ab218601b403588c90a923e94035806909223c72861c06d00d6019c1ed83e71bd922ae86188ab230137f611a82371bf9461e6c282d2a30322d488651658196031c29c50c59222087c44048b58196031c45a50c39156429486190c4a2c321d41e89186a18b01a47ae48899112087c49850c3892201b4849504180da01a40338e311b8e12447104cd3866640124acc651221922d632885389157460425180c9018e132c2619041062619a418883552186334c45588b5232d22ae327806d00d645d42db85b90aba1784455893b122e252c4ac84ff08924312455c06722ca4584455516580ce1a5c40887110a9613fc4519161866646ba669c06d00d622244408897111a13fc32385b90a96178466987aca18716548cb821f1112430c44050418986132c2518cb11ce641048b2888ca083031c8c080cb0a7246dc658840b0ca6458482091bb077a0ce44a851bb818e460406585392082132c19c88d6a36f01b482651b5866614e482051af8c9244b4405880d22721cac16982e1046e38428d6c333225a46ae1ae91a98e46204a6ffc2351bfd43162ea90c4a34f1a3c28783aca34b14cc27a51a18a121a3a882d10508cd466e80782371fd5461e10f88cea303194420584c309961944251806d00d60c4c18891872302465e0358067232e233c4988911111a13fc224864f0a961ebc3d8878f0e5a119c24e83d91be9465e8c988c9118a430e27f90c30a95464e036806b231b0ef480650c388921ebc3d891390f1e1cb42339135072a0b4c0fa820303fa233486191898bbe13428c3d185116a087c8b2c87511124594440518580da01ac8c0c5f50b7145e611b8e2e916b24c4488888d116a13fc2a587af0f621edc89c872d0e460b4c11a835d0892193c16d849ea2eb01b403591678ace16da3c0c64b0f0244d28b2c4ff089244d42a587970f59458e035806906860c026abc6871aad457e00d8021004e00b4858847c8ef71d943bd515988660f2a136c1e904da16428a9c3850825451e32c853489cf139c85e513b83d608b2897c061036a4832891c3930c6543ee27490eca1ef0a5c11350e988f20ff286fc1090279436e075807ca1af2ff433350d3864a06744f880ff21794326217839308191b863708730a18721a489a8854a1831fa43dd857c8313))))) (q (q (q (ReplayFast.packedGroup 6 0x11c86d4403837a100a860c2732182471c00c801b049645ce068840ca1ef020c042831ea18302f405f824b217700b420650318b3616ec4784bd988622ec247ac125081d23b6102826690b3078411647298bb623b42ee85d30102021442c820511ea099c3948bd8a05b0d0c8a34ff783fe17646674fe7854a08ca7b7c7bb0e393dae0148017042139a60f082309c5b45cc03a4e27809647aa29bc43503861a8c29b4e0383ba43da6fcc0550255376627d8dd88b8b415483085c52039376628189969a4b39a46928f6e89370f7424d4da98cb6159c2d847459b5238bc3a28e32931f2c1408b898e9b5347948e84965822e32f2273c10d09cd1f7e03380eb0fbd0a1607582849263114c277490b8c660e24455c56f005d088631e82208b2307a42c848199fee08e4701481783fa080c4b247fb8bba0b2a1dac50d07691f6e191836c8dcf0a9411745b9810603e40d686b2886f18fc2af90c10cc50eee25484ad1215024604884370776024445543bb80d20f747ab435789f6112c233423d89f6112c9124221a1761a5a048d20d047a0f4c01080131ed602420fdc6bf0ccd02460fd8091102d07ee1ab843723e64834048823d237a088406580c703f60ef424c89310b72465a110c3d30042004c1d780f507a601ac033805d0042004c3ed80810076389c6f78dd9083e0dec0d3818301b20eb422f84bd0986046c1dd86e7233e1a9411081748fb720640338da907a6019c24c8e2d1fce1f6c3fd80cb018e02e400985330662133423784f3238e40b48994d6189d205ca5d2c20b0905206606480c723d2000a227c67106dd0eee07a87270dce113a1dcc18304ff03645d2423d9032024621b83dd06ae47cc0359219244e08f4807919b04720f4c1ec83dd1ac2024405c827f206209dc6fc423d87ba466c75e83dd00d6403c0c1808101be00d402e8013003e0ee437791c1047a024a1dcc1a701be00d407a8175043608641dc83bb0d65466e1ee806b2335489e1ee8fc6a43348341e987db243148963c78466a43310dc1ec83dd20fd35863fd8d60a4231174319520d86ae044440d4e69830605f4734520b846a0d82903c6232219480e311863106150dd61ba868ea403110434751ff80d205628fdc1b50265126e83d83e3211910de21b849aa3ef02e400991c6893701b47e14437a3ee07ec24d83e3086e0d5c06f803507a601b4010801323f603d40d381cf0e1e1bac08d845f23fd07ee29e81faa3ff0eb483d51fb80da01a47a951f780da423221bc35702f6060c03684371d6130fe24e8707187d47ce1ab91d98222478a879d1c1012540b6063801d032205c2784cd6b21e5380e11b8fd49bf3032405c87ff059507ee2a381fa9baf08d46fc48898306036404a449b80ce01b470e849b0e8a387a24dc49b097a0f4c0108013075a206240dc06700d2055237cc62d081d126e033806d1c0601a46e1881b1c3e375c1e980210026387437c8547093619a4261831110320ec48ba88888937019c0368e1d00d2370c40d8dd70df2151c24d893707d60e5440c46f980da019c0348dc31036387c1ab811107a6032c0638e21066207ec29984cd126e114c2838641081e0e541f5c6610df20faa40dc48f0956476240cc06d00ce388c70c83d51c5d0d5e40c80671c12206440d8356852301a403384990521206e033814f1b752066784881923e6206a40cd02d00da20628f3c25b012d45962ed8f829e130f64816835700da20640a78f08a05b0d5c1e980210026479c1d68479205a0f4c0108013075a11e48b251e79036479c8f9c14f06ad479e1e980210026479c1d651f18e360b5a8f3c35708f2478e034806702a51f6e010801308ea0eb221cc01d002604aa1abc35700da10e43ed51e18a26155221cc06723ca10e41ed8e2ea3af41ec1f291e0a39b0f641ef90808fb74744036806900ce387c2478dc28873019c719435787a6473421c835723c6475c1ee83d907be156c3ed907ca3cb0f7c1ee90a0a3af473421c835723c60f4c03691e507ca0f9c8eb9076a3cb01b41e9908b07c6475c83c51e386ae10e48e683d300da019c8f18e1f1c3a0f848eb8e12a3c7019c1e991e31c560f548eb8e16a3c7019c1e983db07ae475c70a51db900e485a8ebc7db0ab536be0d381d28ff7008400986390c6e0ec23edc021002611ec1d64357a39a10e43ed91d71b5e053c25e83d500ce38041e987fa8147028c1ab4dafa39a1f6c0338daea3af1f6c8f291cc8fb747348eb83e3072a01b40a787daa3af10e48e683d3029e12f482487fb8042004c1d64439a39a1fec21c8067029e382221cc33107a601b40a784391031328611b8fdc8ff7475c3fd91db077a328449851db80ce476c71951d7a3ce47348f191d700da053c40c51e7a39a478c8f2c06d00ce053c70151e380da019c8f191db1c3d478e8eb806d23b641e48f0c3e32115475e3fd8331126e475c8e651db8ff6476619884af126d475e25783d30042004c1d6847900da019c70f91d1a11a0f9c84851cd80da3c348b2902d87ba3c427f3c02100263dae25e83ac9c17077c35547fb80ce14f40fd87fb1b7214f47054e7b8ac217542bf4e638ace16326ffcdff1be9382e3fd8e0a8df31be43f84e259092072445d4e0b83f6019c70584ab1c55382e03381fb1b5f053c7024ca187be36bc85247fb9c161fec71284ab194138961ef8e0b0ff6) (ReplayFast.packedGroup 6 0x4b1e96392c8a7174e2c91e539789aa4e5602c820aa727132c4ac4bc98c822f229c8c6b52563202c958538f885a473a9c6d11109b94e2e3d1879106ad4ac6323851b25614e262659320a70f144c19853859e0613529c1c58d09aa453602c914d07594e06188840aa6ff00a4016845ca6fb02fc29c537b8d6a202c34b5379885a10329bbc5fb0c054dd6159822ca6e712945a653718ace12125f5c64117d54dbe28984f4a5e7176c73152eda5da4bca9b6c39526d7176c268536994ca4d9e2eb89d2a597176c9655365966a175c5015363803200b41d6423d847a4d8a675c6370ace33aa9b1cb410bae28129b0cb4b0bae281a461c09111854d7e321863f14e14d765ba84b716194d6e32182e0a6af4d5c561535985760d729abc4b715454d4e32c831496e72dcc25284ad26a54d568508fc90a8e42925b9cb7309524d525b9cb73095e2c0a9aac4a7163d4d4e2558b0aa6a3473c835c42d085e4b4a7dccfb920da15247de4fb98a8a150c7dc4fbb9f7641ac2a39070833f022c044819ea69f13e452e534d81a214ca9a5c11b0dd2073a9a4c3850819468e03091a2a68f2d7c2eb8a0ea68b143c09284c109014d0e09281a0a66b111c99a53418bb61f1a99fc62308de44328d5d1ab0d314cf628f85f0a67716dc2d9843321cd4ce693e833323554cde0888d96a66b48742075333a1ba082a998c1fd05a54cbe3218bd4a65b1d641b0470983921c240c650a7894a429a995c25b05ad4ca61c284109b6f36dc333532789f22d02992c3290d7d4c8e26193218626433298fc111263b130c63447098e1219ea98dcd85199d4c6627c8b3ca62f0ccc8fc5315854a1812989cb4309f22d32988d311171213f44de531189f214044db48f58a1e23d2987c6890c053ffe7ff82391c094c3655a84f9156519960e48664a17f42fc330530b870a015c1d74a2d83fa28b2984c63d0c7e2d724fcc4af13f136266c482d6a60f26842808b4ca60b130423f5303968e14044cd5301956a14044bf490b8cb6242a773c1c91dcd4bfe283845300b201542074ba58bb62e9297ec5db0c054bce9798b2ca5f7175459846bf8d7e198a97cc60325ef1fec30452f586661f5a682c5d51a0a421a979c4f9165d4bc627d8b3ca5634ac434b52ef8bc6191434b4c278e32309a976c4fb09fe2cea975c6150c3216c2974c4cb21994b9e22486aaa5cb194c189840aa5c7146c34b52e185961822932c4a70892499296fc64d0d554b762b185e324694b6e2568b6ea4a34944305525da4ba182a925c7110e0e1bec32384490a36492a6b6cd6d19054b661888cb0a5af48dc85952d5a46e1982969c6510a414b46262910ca59f18fc3315123840a0b4a1c8c391224547c68f8867aa59b398c2da86091b521faa965c1f51cc54b16962840ca58f17549634ba5805a006c5d252c581a202fc96252c996a6176450652c78bae2822151c24b05464792962c2cb247d2e961c9838517494b0e25992c1822e183a95fd2bd132a140459752bd89fe140c4cc52bb83921dfa95cc5d5156d183e3078d96a56f08d41ae52b58baa2d1a959c5d516a94ac62f08602a55f17544cd52ad881a10bc30152aba47e1032954d27308194a9e1018ccea54b196427a52a389662d1a853c51b214e320a67bc51b19ed4a861c5842b08194a7e2ea86b4a53b29ac1998b6ca5370c540a952998ac217543dec7bd0afd4a5e15a8606a52b36dc33052938c8e147c3615291819e0d5287cc54d21f21982947c74b0c7a2f12946c09111ad4a2e04888d29137024444d528981222342943c161063d38ee3208e3aa50b00a4015825101a2104a938c0cd019e49c2156c2ad250706ec1a94bc18baa2f0293ec64906661a6293dc5630c7e1c64930511da23a0c6293cc32f242e443c18c5113a2262ef23e0c6fb0f8149de21782af24e149d6209927387260e1426a41f183e2078c2c6527184a200b42095219a4322032937c79b05a949ae88f8698a4d30e5426a5267837204140b952659ad611a2931d2370ccd49863f48662a4b7159c92d525f839206328f3d1e708d1496e32985b0a4af1cc4169525389960fd26dbcdb70fd1493e0e489c8a48f045c923524b88ce12741ea854aa3b7145c8ed524783920b5466a83608ccb0d843328662a44f1124913524380360842920c6150d1d48fe2178606989b1124626523b863e44741694807900e198291ac3bd0b3917462b185e30ba148c6064802ea44f045c626c64118992ff65fe90b2a44b08242415219a41e485a906c6b50fd2485a8fec30d060147ce19791d4a3d7055c1f98152a3d3045c23691e79ad60b5a462c091118947961578604a3af194427a4d95998e36542a38d86a3a30ce48f792230d31473631e8bd4a33747f43335197862a350a869c2910d1d425e28690d2916f036445b5031838204f26abc6831aad358606f81ce85bb038c16e47df81121f7a66ec03d23cd332e8e691d6993b175484b4c9181ba0252513c03b144d318e2268c6289bf13e426f476381ce1d8a3b0c0330ec112e628584b8991f06f46b04889807622222c1c5d50b053216199912c8f17070c3c54c8389fe332a0bac06102e90dfe0418677010e32448768c8f010a32149268c8319ba3274313861f20610cee33b8177005645fc06784130376000a148c0c700ce01b419d8677019619d4148853b06fd139e0de84e6a1b7)) (q (ReplayFast.packedGroup 6 0x3fbc719823720254f3619293578bb60eb400c820916cb0a2414582c104a128465b290a48613146c184459f8b3e45949ab83a10bb6398c02c85671422506c10581e109464f3499d5357a8a6167a935c32f24d60b4a2cfc59f27b22842132c24504c94ade25493d2945b13ec558459f9422167c5b184ad174228b4335c63f2391167e2cf866b1422128c51ac12518d119ae5b98a108b3f167c2ed87511469167e3a88a112836167c251866b256e18b45fc52b78bb616345da90bd019a033c8bd94148b3f4d5c9769459256e167a9f0c4bd0aa928d69f08808942328d450853e1a7b6182a508d4011421487e12293310dc31b842e546e98dd2046a51ac75119ca520461a87e90e9228d44f1921f27c251caa41c1bd02f15206a408a0e840308041695481957a51fe197943d83fa50f2a3ec1fd1aed51ee1d08455081d4ade9a3931328ee1ad43ac4a378bae2aea51ad42318691cee12083188b3f27bc51a8a37065e19142b185e30d32202c406881322721cec39182d3256e167aa3cc1f505a551de1979358a8eb2cdc27f8b4ca7c3057c9f0545b811e516a8bbc681000645dc0ce5473865e0c6a91fc5db247e51a2516ca2d05a551c627f8ab0a8df02dc06182caa8db02e406482caa7c705b49f1522d8d1e48b40ce546b8a7213c2a34cba50819462e068918aa8bb091418c54538bb6514aa2cd35d28ab5154a2c5453a2ca4534731541ba83632928bdc0cd22f5506e3a8850f0bb6506c30193db229a4592a0dc5db1cc61d4497e93dba8360aa28f6c5db0b19462e05f82ca8ea333942ed86370646462c28693df033a06843a891ed0791462e1918ce50bb618dc9ed850f0d1e462c2ed850f0ea1324601f8c908ea318dc191868f0c4e51743a88482a7b70c8c67285db0c6e514c9ed868f0ea2462e162918b06dd1d46191819d0342512c3a853978c5e07949cb53dba7b6176ca265467837642f29edd4530bb64f6c091820b005a15ac1d684d4a8cb091491d53db8a12514c6728179176a42f405d8b8d03724f6a5dac0291769518e718901128c308e4819545f80b21352a29c32319ca176c31b94530d1e189c241945d852206740d0808b289603fc8f680570006516e1c2802ea8b34d849065457882215a41c28482a8ab12cc9b2920ca8a7339497e85db1cc614242c684d10c1615a487782c3075a17fc067805727d9514619c8a66884b0b14145442188421092227c2c5089e0a0aa27c20b289b0b14305544b805a00a433b90bd22ee033ca24d26d0005510e2ed9442a88f147c28d8b88a24344841695445823a507a26bc7490e32135c18d543b860605241855439856208ba672d43b19ca176ca1c80512887082c2b584d4a8830ad42ff4bad975a28ea62cc64918b12a7e1958a9ea87f0cbc1af543da6b23354169543b99ca176ca1884d0a87333949b554358a12116c0b69435286f4de427954358a124fa4277840d02da4382a19c44d08922daa3b6c2d30eda316288ec245223950c613b860aa85f2dcc5809237186950b632d94190c6550461979410a2ab0cbc8aa542b83fa48ea818d03102a550060fe9400a8530c1c0848632a84f02f405d8352a84b506c30354238fd2469e89c9330975b09145d64ce580a6469c6728ca4a303424c8c090a2a84312f42ad5419859a5062a0fc315283b04dc0aa541b817a02fc2ff5419859e00ba8d3d1a7282f09dc65254158bfe1822a09cdc90932388a814c2b3045d2ba68119073062e3e5234ec6970d3a19141978ae89c0f400470382392051504619c8a4c96cb146c5b2540f82d2066aa06c3ad0ad21632911c32f0d36488c18e51a780a60c942ed86370b1a189c2b491a6927724ec28a8928a817129448b54099c1240ac11c9002a80f04740bc540582f205540dc813721794ff6226851f22694fee28790b1005e048423f535da7fa4fec9ae540382720552a00d26316c54ffe3188302a6af4d5c5568acb09622b7a9abd357096a12cc55253fd96562e0c2588ba6a7f712d42598b20a7f30cbc18c4b658a3e2d929fbc2d107114fd619c8a408a6f14dc0e08300a7e71cac40653f18202040c31953ef8a1e06829f6d0bd02f14fae71987611d814fa628484eca23b0b4c197911ca23f447c93e53e7843e43d29f2d0b90d392e7e10f8b9ea12f034c04e9096a7c7116c27747d786561f5a9f0c11102f14f7e286868ea43348642f853dd813a0a1a9edc4cd02a94f66251850d0ab54f5e22c840ca7ab004c010806700da0ecc1fd4d89840a36229e9c4af15454f46311843aa79f02f405d8354a79b188c5fc53cb89f629729e4c4fb16814f1e264910ca78b13241e847c18f820d5a968c65525a14e369c687f8a787191c9028696a783194c96853bf968613ec59b53bd872e2bfa9ddc4c912b14ee627f8b30a76f43fc1b9457fa30e15fa455c56d11554816902849e900f18f44034583a30e160a5e4c4ad17914ed62ec85d5146d4ece2fa8602a763164c4ed4c278c86309a6b5cd6b08d51ab632786aca75f0e5c57b47c18f82160a681c647089a147c681869aa737475c9cd8532a753143c9d447418c9e1d029d6c4ff09f22db29d5c15f03354ea68a1862327494e9e642911fa23e0b4a9d2c125098611fa9d1c5610b954e861018d75a30e35d27b7cf6f047d4e7e66a82d4a73b087c2cf539ba22e10d48eb5399885a14ca964c4c312b1) (ReplayFast.packedGroup 6 0x1cf43f887110fd2248427c854b01ce3d0a2e3c63b0cae196433087f10e221f9c39e87e912020ca4470854b0a9a039c4908f430f421d2431d844d09b60c6438c85c711213d0e3cb873d0f421d2489c805d05c20b8c22684db247a0b541698319093a382c1bd841f00820a5c2dc4e3780da019c710859b1c6d248644191191241240648088e189f22382480c3c90b160dbc31d86210026007c10586010b1a4b1c5ea457980d6019c6f98f7500ea05f492244a1895a239a234c8e708ce1284480863b0cae196425686610fd21e3c89c84950a2a144c3108469111a2484a5782d31222309c0fa84ff21e215e471d8395127e174c241491f822e0b52234c63b095a19843f484950a2a11a427f8513123e52bc46d44698c76196425686610fd244e424a84990a2a06d4289862108d2247ca5782d30e3238ec0fa855f0ba61634486491f812244e431d8623118e241c16a84c10e3204442af847d0746247a77ec50f024a4c12234c78f095a320c08b84690c2a0a4444188250a120c8c34785d31c7511a6048835900da01ac8ec821f1dfa402207dc0fb01ea11a2480c8e70a3624026e4c5d30906252a250c8e708ce18ec25084ad0cce1f9c39e8f43061a528417292d500d2019c11b8dc89e87119c47384ad0cce1fa43c784a1012252ac28d80691e8643162608f3191ce01a403389171f4a320a434c4c118d1128632c865711ce119c31d84ad0942223433387e90fce44e439e82e500d2019c1699331046e08d443482c51b81128647384671e6218ec25686610fce1e5c25094bf0c764312a5fc06b00d23cda862c5990d553cc647385150cb2195c289806d00d601a422484931e6252fca5790c4a97f01b4034806b1e62196410f8882a95f188ca5754bd8bc20882a5dc59b04413d1603482db1e893e9608881529dfb01b4033806b1bda053c77e8fa52967045c08c91df81be07348ef807488cf52cc47d43f7889213fc036806b00d2019c8088f59211e52e440588110f1e492c23388d3072a0fdaa5cc63b0d361a5c16d859b112a196c4a754b78c7601b403580690d361a5c19485e10b6a47f432e54b391ce52cc19854b587b241fa49dc8e70a3624eaa59c651271252c604894aaa95f141c8de84eca95b01b4035851b0932123c4a8821f201152ae28d88d6a953143c87e54a7874646eaa52c51b12b9528e1918170a943146c44b50f989fe12cc87c549fa4fa4fcc87a549d80da01ac7fe84992001526e89c86ab0d6a13dc99a549986560b82a4bc1f504820a0aa4ac7e929271e3c878549180da01ac034865b22ee18bc1855163861a458a37cc6f90905523e2ed948d87463e0a49bc3bb1226129449b548b83de0942a44c5af205110862898420a74b143c9d253a38baa4e8aa43c6750be5421e2ea90868fbf070c3ef4cdd81b63372513c0d9144d4f8e28493e28ea3177c3a84ca78a0e329a725c6550622392a35cc0610d714cb61f1803900e94cae025913084c34cac12fc25f04c24cb2995c6b50d5e1d64880932b06c133062a58cc10d35506e282941aa90b15b487354818ca2148415a91d6a8b31a2c303545380ae0eb2881d10305a930062fd8c00a52f0a9c94b54458a522002a17c347068a034aa0dc5250aad4e7e9cf943ea82b0724280854ca4bb4974301540d8116023c2795401826e0c1a9f7c0eb238d4f4e2b483a109a928b65168ab2a79b50342685231818648c29aec62f0c420c128c7d18f0d8d49260bc8ce902a516b62d6863293e30c8c4f8522d889611aa11ec7e9047a4d92900c1c306a5479657984ff15ed45de32d85b699cb0dd4143490b88a6115c85e459f8822000a051c0a30b3e0c94672812527dd1d462b582070b1911b692683750b6507c60f8825086eb17e412840a38146159c2ed8c8b22ca167c7318209075a0e0c010802718aa43bc10383250ea2339431b846d24920a1c1c0920122ee0dd2236c0a30ace176c8b2859f1cc608241d683830042009c62a90ef040e07d4192875119ca18dc33f850d23ca0e041ba846d0fd6242c17d84cd02b511b62db865b26ba13343a2942e86eb0c5432d890b05d216da051cce50bb6167c19280a305160a1c0f191e48147167c1928ce50bb618dc051846d279a48b41ba535da8022d8a1bac3810b3e0c942ed837488db0adc23687510a1214345b18abd288e0cbc1ae875721724f4a051c46d0b3e0c942ed863726ba346c1c0928b040e43bc104945b01464f7c1d68383099a50163a28afea8030c541a7941120854d762ed859f19ca0c949ae4a9f953e2bc29e9c69b0c8a2d6a1bac637099a2dcc1ba446d8b3e0c9467285db0c6e11b491693d2a493492412882af0c1148b69ef89f1033a48b433b811d28ce033c9ecd1cf00054f4e672859f064a11b49e982070bb618dc2668b7327b20a1c1c08374a7b349248f2446d8a1a11b42668b7320b94f4e2ed935d85120a2c9ae858ca6af15ac8f6446d8bb611b49ab859f19ca0c9423693cd040e08243a8850d0bb613348f282c10702511487085ff0c05479614391e504a14f362ed82890516120c9aec2c10ad609429abc56909a9284608e8c7888db14342cf832519ca176c236935d279a00b45b281f524c511b61ca8751062a143428484f70b3e0c9467285db26ae00b45b2860b070213342988b73186a1fa43c79405022211b450853578b3e0c9467293569fdf))) (q (q (ReplayFast.packedGroup 6 0x5262022c2250446166435986131c86011463843f7a2721e3c16990f10d6a0e540fa85d30af6120c4a2433788923c743d787b10f6e44e4396872305a6127c1b0835f05b608ec6e943358662239c0358069098223cc9838e251e4615347d384970b561eba16ec32d08d20cc40ef928b0c461464196846906620bc432c81df0c7601a40338913089212743cc913905ba0b52178c1df065a119c2348331103a239c31d805d12ba0fdc17884a11226133427f844907a61274383872d10221ec434d86970a9a152c19a8337083a072c89b454f89824a2a178c1df065a11a41fb8331251613042348331065a077c23380cb018e14e42a785650cb6253c1e082d900d601a479a83f712ba2074473806712260bc41948335066e0c040a78fa91dfe072c08986b885e332f4802811105e2054a2b2c95d0192031c035889506aa334a2a7c0cb018e14e42348331065a25740ef84670192019c25089130a9e22541aa83330b7246b22a7c4490c76196c4a7859b0b3234ac34b44a183be0cb42348331251613041fbc0cb018e14e4198895d11ce119c311806d00d601a41fb908f20223d6448994b910221c44a0a88f3109111a6234832d11ce529432c81df0cae253c18a84a08a33239c03684c111e638947df44a1912a0324063806d00d601a42508f3f1ffa0b6c1a6865c894301ac0348499043e3cba234c8e70a36194432a8653112e0244a5584cb0a3625440358069295a3cca233c8e711760cc4328851b117d0cb60ef832d0a9e239c31d862108ce146c45f865910e2226c96b81f50cc21fa43c792d71b2e04442348869114511a627f90f1072a38ec2e9857b090622c2233c8e70a2a229a196c32d0a9e128432c893a865b153c0ef88e7065a13dc2838509003a004c095863b0cc21fa489c865f00d2019c23392c302a6146c9a9891688cf0074009812b00d2019c0a9851b0b8e0c52196c8e70a9e18ec0ef86230a2613bc0af87690356072c0e4832d1b2e044416c8468865b239c31d86610fd21d2487b91390122017428c851b10da171c41284671102365c18d82d3065a0c7c2248113023246cc0ed87190aca1aa23b4c54f11ce1da4280883711ce153c28d863b0cc21fa489c887b0b8f19642e3884c90db52ac32c8874906f18ec33087f30e460cac1af4825912e195c44647698c76239c33087f30e460d843f887110aa203a402e835f052606dc20d87e90e9243dc04891368cbb01b40348f3d093240ea2a7c8e703be032c06384a10cb214e444e863b0cc21fcc391806b00ce15e42a7835d056e381c17890050b7308e4707454f8cb218ec33087f10e225054426854f05b21f9c3cb87e92272171c494844d1792127c0d6832d0b71171e30a850905a64cc4101886d12960c942ef90d28b7319843f887110fce1e5c3f487a109f211345e484db0a96127c0418417234515e619788068a9f1fcc39187f10e22072c2a780e906c1128631d81df1b2e0444234c65f00d2019c94d446780d2019c260913f1b2d0b76088929a83bf128441b80cb018e171c29c846911ce119c32f83590c760b7432e84cd07a620943b486610fce42e4a5b86610fe21c443f387970fd21e843c7805d122e24a49d68c83089243e426d923d0a960464613849f093a039c0d3837b083e057c2bc81df043616e2412c2dd0c760c344128329100e3104798465d80d2019c32e8769061a056a3b4c8971106220232ec0671c6201ac808889120b641c41b3946085bb032c06385390c4602e4036806b00d2019c02e8021003a004c16e83d3098240447ac8e31211e23cc209919502e6426c75f8f93010e0dec20f803301ae06b403a86c50ed2467c39383c3044a19ba16ec0cb018e14e4473865f0c7601ac0348067251a02443308221100e231c3f487e70fe20a8419484f9089a2f243d087970e22209456b84db093e12742a5865d10ea165416d82dd1be51286250846691e7143c5fc483791ce119c2568836912301ac034901105b63d6241bc8370196031c2e38539295d215e063806900ce00741868171024a054a41bc83702be171c23488e708ce18ec42b8891104a0ca434d880b11c31d2418d48918cbe1974036806b044217842da48838cbe19742ca83590c7619840e6c44909fe1fa43f387f10f1e42e43cb87112496320c878913d0be212742a5854d022e0ddc0d484270399215e32f83590c76245c27f844910ae209432e928d112e16541e9866121f21fa43f387f10f1e1e5c3888c8321e2127c24e854b022e0ddc0988419039b039c0e691990785215e31d832906362f143a548378196031c2e385390c4600842068400904b01ac03491fc8b8f171c35086030b8e119c25080c7019614cc41286890c46032c0638021003a10340b884f2904b185419182910a121a3c31d86610fd2188c8de84f302be1d2418f85dd11e6091442b45c788ce239c25084690c46171c41291bd27d120962e38623018e02e400e801302e213bc344868d0a0e465431d8659106e20946cc8880906f4b5c6cb81f503fa109442e8117103d171e31d86590cc21fa43d080b90026171c1908323014220dc4418e41104920de048863b0cc21fc438888e10a9a152c07380c7003a42f43f3879706b24b5c6cb804111220ca40d48901106e113424f82db0af12406035806902fa060c6bc48e189f2140441b48918c76195c32c86610fce) (ReplayFast.packedGroup 6 0x7845c348b586860dc2458c6390cee141c34748a78892191c8fc851b094a4812451c0f5034e4d2a44dc5050a1a05ca198c50f06611dee1bc84090ef60e6a44bc04727dd225612c8a0c911351241c280028edb43c422491068ed322243b4876c9123143c207488d8d0e1a140cd488983061db2441c18302fa395a43dc62327fd21c604280831f0121b65758339149121a60f082fd19e50abe157825090af193410f9498909b3f848158837846a400a412d42f09e9207625d910c901f203c0c0817d1cf1203e73081831ed11ebe3d78e448f5b1eb471e47d59c8e3b6c0bf8eee8f633b540bf8ee88f5f3bac0bf8ed68f5b3b340bf8ee08edb39d40be8e5c8ed306047b2472d830606047b8470d840607f44ec46db80964cca34bc949040a21aa0eac0d90306222438681d48cbb00dc03a4613846608bc17a81ea8b8f0c8c0ce45c3834e477a2ddcf1509323c322dcc1a91e3116ae1bd841f0785169601980748b47070486f457f802e15fa2ccc1bd02e1165e04280831cb1084e2c382128aff00ac1d74565805a00ac9fb454f8a1650822a6c6db0db1152e0258211041614662ef84d48943039c3ea449d9ed604f2155cfb91f7507a60f482ab04590e2e215838b016900361ed800c88ef0e149bc41978bba065a234c5050a4a13ba233c2b30465109e8e5860d0afd0fde08b85030c1d0f262fa85b0877f105c21f421380b2084a1bec22904150cde31684ef09e60e4c9bc43359a561a6a07dc67701f50cc6858843a865b1bc440742dd86420f2210dc05928b50866324876c83bf166c82741cd806a03dc0be80df02ce463c03a41198b4a046417241318a0e24c2089c21f0b4503ee28487c680bb0ca49b7401181f601140ef801100ba239c0988113112e254418680c9018e0d4ca4841138946199c3f390b90122146c8fc82210bc20cbc089413181f601140ef801100ba128c06580c70a72239c0a781cd0a3652f409841cd80ba128c47386670fd21e3c89c80910192031c0358069112e235c18684c1122e13fc878839506a60c2c169862f1c7607d41018dc882630244035806900ce146c11081311e6a3ea46f9812f1dfd04c603680690b3638dc7e08f511e1604be06f8175006a38b207dc04503be004425188e70cce1f9c85c80910c82032c063853900da01a407d851b23f24c5c11085e1022604bc16d859b1ea104be036806b00d2402c79a85970233125c35541138a361904251806d00d6073408988cf0b76159c2ae88d1119a17544eb411380da01ac26085b5122103ee0ef80110946024446b84c111ce245c27f86670fd21e3c8788395089244e41698c2717d607d4101855d1b91017625188e70cce1f9c85c87e90f1e024406580c70a7203ec02e811281f7128c47386670fd21e3c04880cb018e14e407d8113a18a235a07dc6670fce42e4036806b00d2146c8fc8221209a400419485e129760c042da888c80bb01ac28d82dd23f100460ef80cb018e14e402288e7019201ac03480110222053c02e833112ba03ec44a8301060e0ca431891f9197a0d4c405891310ae1d24092847709de0c6c4248161124903ee0a7811109460cdc4ae84ff066a32f410d82db293901760ef88e7065a5292008c1df0196031c29c88e723c602440088331099652aa008c091094601b4035806900ce01744ae94a5103a4a2c260891309fe004410d8119034e22ec0e5811301f64e9c11a91ac81f722ec94584c11226112427f8647103a128c09791f91982202c40688130f1e1cb4391835d057203ec24e84190d7104be19788ba822722ec03580670aca37cc77f82d9006a01d40898d1c823313fc10d881d012201b4035806700ba0d6418688950262046416d8df329663bfa08cc12f089213fc4b28cbd0232086210dc4490c8e01b4035806900ce127c9e18dc71e6a3d443cc84270b36037c3c789e721e1086609891df1c4237cc098864705b6086c10c91f91982202c07384190e320df435940119bb63bc47d48fc11e4a00d40898010866f153c489433589fe15343d7878f23b2320a196c4cb2961004624b86470a3613fc2a687af0f5a1e3c85c8e0b21e247e41bb80111125077e40d804503be0cb4088910d12ba19046cb432d91ce01b403484ad12ba0cc4247848b0a8a3c82178c06900ce056a0efc0cb018e14e4473806b003a004c00f81df025605ec28d9041066224dc8088091047208dc8198fed0416094c13b87611d7d0b767a29000844701b403383fc83bf077c49d83310196031c29c8223124a113447386470662044416a873121724444355869709b6170c4a94223a082191c473811100d612b480882372529077e06580c70a72114c28384ef018e00744798170808b188c11182dd274a088c32883311276188c45a82dd0a1213bc0af88e70caa5284022854503be197c233940b23de1d243ac943e85bb0114251806900ce05541118651066224ec45a8623018e0074009812b0a0e05c4277422391ce0114256804503be188c47382dd0446389216ec1df008a128c034806702b64d4c47380cb018e01b403494a50a723c942488fc0844b46a4a1f4223894623cc49b404583be0cb423482f105ba0cc4311863b11ce119c32b894f0cb24a2c44a83351226112427f83bf07822074310806b00ce017419b81c703960fdc39f87990446127c097804484470cc432c88950c76)) (q (ReplayFast.packedGroup 6 0x1b143658c2d01c21af4027812b02f612840b38ce101f2050c62946c784a60b141608861007203f434286870c721b1c60c8c0307c609a46ab80750d9a1b743b18c1f0da210d41df8c150826133c2748bfb033a06940e68df917e51b463bb8c228d8f03f41298ef100721b1c3688cde8d8f00e431c80750ec21b1c0bd8183238237e44478c4290c300e464f8cbb0e660f8c5ff86d1911e3c7436941d9984a289c5fb41058c6e1a1c16385dd180e49fc0448d4681fb18dc31a82c7058a005c7b58105173603f407f81d9062a047416c86d118a631fc64f866f01be438c3658ef10b4a465460146d1820a2e6c08e8017058e1b4406f80d7232a2ffa368c1d91736053c34286d10ef3156c3b846d1858a18d40ec831505b22e6c0a780ff01fa041464a8ef118de1de432e43b198ea19bc64c41d9820a076406f8caa83b32e6c07e81050c6e3dac66881d9003a008c603841500de00ac00b86350c72056c69f8d83076234d479783e30da107665cd80fd18be03fc64486371ed6334408280290d0a186c1608cf9038635142778cab01be218469a8f2f1e161b140ec919f19de19bc16c862890c318dc31c88609e1704145cd80fd0c6e3dac66880ff191232ac06f8c5f010600dc02f80f31e5e1b14352849906f234dc8768d3a99f3185430e8305045a35a25cdc10500de18dc7b580f30c6a0b1467c81a3026a054c18a82d9173630b46298c9f006a04cc06f8d1da1c61b2c77880749737041401b8cf90c3a186c09a810f058a18d4082806f02a60c5416c81bd03462e6c07986850c723c942ab84cd07a63c2c03a8d1d18d53c86a4486029e1733e430e861b026a043c08281bd0d0e1a14a0782c707a63c2a67ccb9b020a18dc7b58029058233e409b8149045a33446b4c23719dd33e631b8f6b020a2e6c00e8023180e3c9420a802b002e35a466f8c2d006a33e420a86370c6a18e41d88cd707c61b449964d69820a2e6c00e8023180e3c9420a86350c7200dc6b48d831de201d4368c6cd0dba1b442664d83820a00dc20a8cf987a633e403a4d69803a008c60382c70bba31ac7988d6909323c846c14f318866180a797cef10cb93c9607180df19752e6e5cd8d9099b318d48cb4b9b820a0b1425186850ab601bc5cd4cbd8ee233425cdc4a30c6e3dac31a8771283e33424a4c77118a6124466c47718c6e18d422289490952080c5cd44458c6e18d431c84a5095a32f2082c2c7002e041403e82c5003a008c16085dd0c0611142fb80d3026a068c2ca83d301e6361c5b78c7505b204cc37a87711e4a16bc6b78419078612441bb8d9107e63592792c6150c3a186c56b83070376052c08744458bba180c01584451e4710cc05a4445858e04142ee844502a2051c0a68f211dc3351462f84991a6d11161638017020a01f431b863910c20fd2082cbe11dc22efc162878905b203cc08280fd01fe2edc5dd81ad02661bd436e84448f1318d418a8bd2888b039c222854917ca053c5e94105858a0b1c2ee8f2117662efc07386850aae2fa43b185470f0e1e2439786bd0356005c0e7817d1e4632245e9810500fa317c0ab849907e234da791c6371ed618d418a82d9026e05d4629811712913c2e31b8f6b1e4600dc7854f2381c6005c1298c4900ea1b1c36691c10dba3c8c6618a27232a307a791c41b087d3c8600e80230c3a186c86a81c1037a043a78ed1dd00e93c6653e843e9e1700d46164eff9a3e346c1444b6f8c6a2dba6abc02d0036355a778cd871dc33b841f083e31b222fb4777c1511a913b861e986370c723b7e1d58d649db73f8480182371c113b5e9cb820c8217042c0b84acd94ee0cac5664ecd9cf2182a765c3dd07aa386273cc0ef1ce3013403e4e6f99160eaa733c019005a0ec2730c503166534962868b8a879318b431183c892a3045c4a84ca9a166443c85747d59a4a1f5225cc3a3195212e272ec50d1b8d239647584f911c91fd6044808d0fe9395e013802308b9391e06280c1011e022ca354e4585321ae271ec653224d38de0448023002a022c0ce812a9c5b05844254e25898e0ff26bec501257534a66be8eca90ef39bc7af81811dbd20ae43b8d291055386e20f8e669bc3113426e4da781ae1d4a6d2c1811ce11ebe70d87ae9b4736946f08da304aa369a6f0c25704b23782710c0c3018223dc1a64e0f8a0a13ca705c0c3016e4be2703c95902a239da6fbc17f039d377e06280c10a7136966d28ddf04b637da6ffc02d00560b426fac5dd0f8d37ce2ea93a09bb742fc8434dc98cf224a26e3c6750d1d370e9938b4a9b33177c1d492249b2f0a246bcc0ed232934ae28086b499a718d431c8b72997b080c5bc4c718c86472a5b7c3151a9128a610181fd1451270636087c8929318dc31c820316dd1ee62ec89488afb1ee42be49b98c6e18d44dc89c09883038c99649b98c6e18e44d384b313712fe6342855a978b1a1430d80c5170f50342994ad78cb60c2a18fc245063d279e101923893b319349ce49d788ce3f9c302495da0063d1c16d904292a7027414549518a06446a1c7c639064a0e3a4a5c1ff1cf5252610284268f9700643e5493b82c24752498c2b105da44ea494c203084d24962ef858c924317d497e491793d609145734901920237fc6f44901920208e411b8fd892033f4411d8ffa91a306b40d88f5c918f017c03080651b8522fe11a8df49177) (q (ReplayFast.packedGroup 6 0xc543c481d9009204fc03e812b029a317c1e9817b19b2069c69f80e70a92128438986dd001a110c69b8417254234ea0ecc2c50c6a013c16c8315186e094c0ec8c0b144e1b5435e8183006e1e2434286371a7e076c62f814719b2156c65e84a1034612720edca270db21b7436a86bd030600ec06c8635062a18e40d388b7094214f466c84cd07e20f4c69b8419087d07661628635009e0b6418a8c37006e1e240338685058e1774135827721b6011c6838cd1171602140ed8771008233640a383f107e6317c3638d3f1a6e34d403081a701ea34c4073841906ee0a64359404f806e0b1412981d900d60ec432e878917c22edc07381a7009e054c5d982ed150203d45eb8baf04d62f2c3bb8317082a106c5dd8105037a2fa2027c2c5006e19741d88bb717c21e2413481d900d603f430a861d0d0e0b1c16085dd029e0c1414d83751dfe08bc027802d082a02d21bac2291e410a6e30a861d07620b1401b865d0f1209a40a78305176e2f840ec806b01fa1a1c16385dd17b610640278eff04520a6c02a8a1e8537076416280370cba1e242ee86871dfe08a41ba404f834e039c31c808904d6013c0c78bcb02f62eec04280f90cde1ae4397829b0e1e2fc40e787e50a8e2fa232ec269029a076432e826902a20ec434385dd0dea07a43148c5f19a230dc1448d0703ae018407a81750082436c04286ef07e20fcc3538d3706ee34d237ac1d90cba09a40a883b100d6185430e8687058e0b042ee83050d8e0064023822f06eb0dd414446c782a21a1403e8b8b07e2180c77087e503862f1232ec04b08890ec61348037028e0ec2134c6850ab6197413481d91a86334c03c844519790dd61ba860284d309a40ad465d83b200dc07e86370c6a0b1418a82f305da19740aa8bd711761b1c31c826b009e2f2c0c7831717751b1e34385dd249a0a2232ec14b03b20b1431a831505e61b1c32e8c448d8f052c31a82c503b20c5417682f300d6094c3a98c6f0d8e35540d380f502ea09ac86d86f51a260f4c36e8317192a360407387630eee21846c64753858a18d418a82f30cbb177434286350c72156c5b98079088a2524301824988660922222c63719190926a4485af005a02d20ecc0370c2a187431a82c50bba094c0ec8bc7049233ec6778315029605141858c2f18ae2a042478c0519fa1f7c301424982a233ba0ecc03703b2092413483b182922f4a134c069058a00dc3c48139020a105431a863904a62f945fc8b7307a62f84073854908862f4c3c2814123822ecc5138771175e09dc5e1424983b204fc0a28c3703b20b1409f814717f2051401b82c11a861a1434382b704a61dc4668873304d206846058d0701b2060c01d824913723dbc73d41d984a60ec43a981d9088a054462f8a81029a054461b444582a2302a0ecc753088a0ec416282530ef2223432e81d9182631945408c3c83b3039c0068785238212440ec488d8296317c2488d368ef3185430e8cd90d8e052c1834753888a0ec401b86150c3a0b141298789176e2f6c5d7830715022ecc0a7849117c9003620c800c888b0ec401b86850c2a187434386350c720b1c16285dd04a601b4222831506161d4c5db8baf15022ecc71b814f17ca180c3f2848f17d11d4e30e8615058a18d41d88445062a0c2c0a5815104a61b1c3428687034218d431c855b0cba15243a98bf7184a060c4d284a913791d4e342855b189201b431b82c70bba094c3b88a811806123c69c8c1f03864352363cc1d18de2a04622465d9832310c5408c6a888b00dc34286150c3a0b1c1628253060e1e246058c5f150230dc024814d00fa350c5c58d3f0a92297a1d8c6150c3a0b1422283b10c3a185431a82c50bba0c541858603006e01b4219810503762fb40a5888d050911161358037058a11145f68d1918ea361c6b7814b010a0a5c0d380e70832038462444458c2a18741d8c30716dd038607a86b8806f0ec406f8d49058a18d418a803705de0bb416c86c701c203f4778865d0d8a467c11b863918ae05d43378c2f1902063c02743b19a920b1431a8315006e0bb40708237194500de6638d490762052463a8d490762053c62480df01c20b1431a8d49062a0b6401b8d1d02e90ec6363826b1a321b1c0378635058a352407083150ef21d4c0aa863901fa013c0c783b1195e0c5c63d43b18c6a0b146a480e1062a1de43a98d5b0d8e01bc0aa863901fa013c0c783b1062e32521d8c1a90d8e01bc31a82c51a92055431c80fd009e063c0bd831505b211146b0870f0e5e0ec2222c44501c11d4e0a082f30ea51de616286351a920c54070806f0d0a04440aa82f30ef208dc67d4777810a39123a9c237185d1b1e0708037058a3bc43a980e300ea1b148cf86c7181618d418a8b9b05b22fcc3bb814917fe05d45fb47778d0a1dda5cdc685029e1dde3bc8c1c8d8f1d4c0718ef10d8d1d4e77882531b4e3062363c2530ea5013e027812a81c30b0416280e101be035c64f873317fd038677880e101fa18e412986c70eee2e6c6598c110ec205ec0c18df918752e6e1348d570c6e18e4447c0590765218620a81bd02091dde31c8c9f19ae300c3b0817b030630b4368c05702551b1e13b8ce681c30b04162825300722184363827719be0f8c03a91dd0d9a1e1c07083bf19b5038613b8cdf01fa1b743b18ce3085a473c26784e918fe069431c8075039a) (ReplayFast.packedGroup 6 0x3a760f087eb045a0acc3044e9b892240d2749c14b1f6938de7818210991b38dc6464e459e2612447864c8d8096323271bcda907de3e0a718c47321a116e66fc86d1090506b618886551da106960d281ad034e06cc7b341a58b7206940d78f1e8b7316e478b4e2b8a06045c8f84e1f80d600bc117822d08b633aa70ec42f2052454c22d85ac821706ec0854e1b94a20ef454248959d4e40747f085c5112915160d581b51e4d150e2a28fc70a864d523bcc77900f915162a293549c2f2cdc28189a09c2b10d43034e1382f2068428494669bef02140408e929a7f177c69f87511e053756245848f1e91374e0de842d229600ac9364dd18c4a18bc2d94dcda76a28bc2eb8ba89b4f080c6c7d31b1b59363619289a09b0b1a2c9798d8384ea182a6c0c68d17151e06255844d0a2a1e026bac2cf18f134ce32285170d3530b6616835e90af34dc69988569ac30cac8958d369ab713d438885132829350e6a181549aaf02241404d55a52e0d4a6a3c2b506a534fe69f84d49a8b080c8e14d438056006c095418782c2045c0c34d3f9836082426849898ea24e124bec65f062925a64be8969131134ee87786d092d30ce44b44d3981b2025a69bc32b063525f6197832b12f934d60e4943e9a6318bc6174571821615c40b84d1d8c5e0b3c9c24d199eee3dcc11c8dcc9a2717545b04ac9958e178c5644d078d1a1a2c19b848287ef2ac41fb897e99fb4a3ca394187a206061a0f6c11703d933e686484ec99eb05f4a1f41ed83924e7a0edc1db03d91bbe08386ee88db18bc312862b0c6207bc2364cef9d7e369c7184ced980a13ca671c33923f130fe320844d0a2a30fa669d447172d049e08f8127005d31be0d28cd2839b06940e6400d81ce00325fdc64725c509962eb8264917f08ec45f4b1780522c5a5fac50317e92f362808bcc97e7107c8da4b9b8a1631ba2d2c61917e50bf61888b9a84270bf45fd41e783ce084a06bc0d70b49065e1628196884b17742124c0f8a0e303a2cbc0810b2d06e60dc916c8d3b019c995444f8bba113a2f8c5f10d39337e167942899b717745b24cd98baa35d258bc017286923b62ec88ec884b0c842124b0f8a064b0a4dccb170a362c3a274c4e91371335e02a913099a703646fb4cc3846208bc16c828d0d7125260dd8cf48dc706dc34a86e287bf176c2fb83c725990a6e4a4829b07be0f6c1eb8e149293252466183e507c23872661d07707ce384a4a4c94920f133068c9904a97e71884317862717e522ae0948121115532fe1588232997b01bc0aa4cbb8a36330265cc5dd071d32d639582e09967087c2d04caf8c9a4462655c22f1a3615ac2c64ca38592329264fd21b0ccd20062968800992b194c92d91671cc60acc42c40f180f602740784c8987fe1ecc1fe4c8188a63bf263fc32324110e9609383a508f9044e32783bd022531ee323832f15de46a434d4c6f897611fa635c4bd11e5319627e81612719317e08893aa98af18dc8994c5386524a925fec32b063605f45fe4c4f8a164f82622c6391971310e10f900c987b10d492e49499292422a3d2d2ff0f49061e08b8503030d10de21b8395259e1fa4a4d87e6908f211c2784c3b8ade094261bc10705a11c860428720986b2ed46fc4c2f860a0c1c1588768985b44a41704c2583d640a2611c643245d15361018d76873300fc1cc854d0129307e10291c2900f0cbc8e68c35100e1fcc2a08723287d307609b830a983312b43334c15865e47e2609d0ff048d304610682110bba49620e7c1a7039d302e31782cf059a3c0c8dd4c0582e205dc0de84ec98070e348734bff8a0647a23c9c79309e92fee0df82b106992fde1958339155d27660438e1a938344644e089d890c30c84430417381fe05ca5f9c38d07992fc6a238ba68b03080c2c082d697d312cc5ea4be197c22fa46ea82371f412fa611d82351ba52f867cc8dd104723e5a5e5c5dd1f0d2f1629884118386164a1c9c39308212efe10191ca977717545a04baf975e3e7c7f885471fd52ebe5d78bbb046e3eac2a39014977737742a38e34975f45e48074b9b899619542024a9f8bba513254cc325033516066c28580862f410c80e83171f11291e2ee860a84b3096474e8e8304aa3a6a4dcc1bd2731252614d83e31c3d1dc6035877084c7098c0e882d291770e8c23e862d237522362ef848290db0c94430c5dd11611bfe0e185388dfb18bc310830289b3106c0db8726848f0c8c1b741678836037426c81670dfe1bf412386d5080e001404a425990c2405c12c8fd890c3096c12b8fd28fbf06ec0bc478983c2346c106939522c91de605e822c8ee30784353476983d608ba2d6c5a90b591d4e01482508e27196c11485b28deb156c344860a8ddf06fc09e43c386f60f0a363c06701de034a359c085053246ca353c38919d9197687380bf00f91276628831a887f0c9404e81a0876311fc4798cac86eb3004303429b8536385c1ee907c85370f541ec8e2a84d71da46c7426990da0cac54c41ed95260cac57241db865e0ce452341d9865e21b2082d411153d03f619c8a44812700b40f691ed0765013e06e84171e32024a01bc037009e2efc0278635058a03f418a8caa81fb019c02786150c3a04140a88145197e313c3a98491091e0c2c65a8cc3038603f2082c04f195503f62188104809f00dc07e86350c720b1c162804f05b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2494a3648778122237c42a89110c8212a422486610cde1fa2434c85500d6019c43488bf112a23ba434c89d01220d743ad920f10d2199a42ac09100da019c8c28e25002102461aa887506224a2c43b8091040623340fe88550bbe07d444e806b00d2019c45f89251cc618bc31088cf061618fc992487786aa21d4188928b012221dc4678895a46e4b3a43bc0910cb645d446692891b924a6243ac895012221dc46980c9017201ac0338013142a24043fd88750406233439693cc90eb024444a887510ee234c0358067142a240432782b7113a0b4c97a873111ae46144ac88cf09864a24462856325cd28560488875113a004c00f81f504220b4c8618731119e1cf4326821f27ce0b8446b83290ca2475c9e3938692fb086c7a6495d895a327a46fc06d00ce130476748d18256055244ac35500da019c18a84cb07f921de4be835586aa21dc44a8641077622ee0348067266e054a44ac8c300d2019c260815a90ef230c3fbc4c70fed0d561aa88fa90e3190487c47f78446230a339c4bd196d0d5665886730192031c73b835501221fdc43a46738ce639dc008486980da019c25183fc8fef01ac034895c8fd701ac03394628f1308ec6f8478784363d2a24dc49b1c5e52d4846477980ce47fa24dc49b1d96388a3bbc50f09011cbe3108623097e311a396c5db098631f2387c4c111751b9e31c93f108e6335a36bc56b03c21632337d13905a61c640fa855d23d9197625684a9142916b682f904f04db12647a340e981d216bc304860304da17742d6454b8a9634a22d6c3b721b6013c2d788948b5316a40c0817f1dd916a6724817d1cf9152e43b818302fa3952222cfc71d7a2a0478844438a0a142c22e443d9d4e060c7da40e98cba0064074865d003201dc86d85af009e08ac186880919b64b82209cf5d1f963b0c5408f1487873f2c2a490a281d308b406890e681330fbc8a8404f80960784027807d017a02fc68880990fa603a217dd08121220f54850409980960784027807d017a344404c8381042203a42c4820b21b6361467240998096013c03e80bd1a22078404c877885eb02040438e64851f273428f89b6809f0784027902900960844373820b0bbe1812146c417087a29f404b4279810a02040438e9484af42c4207421b84361264247906284374194248907082eb049c23e4133889a2b0207cc6770c66116c07c41038a1a2a6207cc459005d013e02781e101d3012c10885670a9502ce4ca89a11bb22faa056c2750f8902660f08da90421013e056804f1eae051482b404f80960784108924d07460e7c0f081032052165402780f907a60fbc04c80ad02ea1064059808b0112321c0998ec91eaa3cec79c8f1b1ca20f0c074803b04ae0604879876a8267012c01182b310b207848148595088a051417d85ad08ba133c82a841907861dac9408bf2816716241cf8103056621640f090290b52013c07c83ef015a05d4025844500ce347478180b310d20424001942c81670e7c81485a90b2a0acc20c806507a631dc7aa8f3b1e72387c0598087078603a41478f1b236246cc0d188d1035e10d429d86a31e9d040e027860881f3078407c8103045a03449a44103870a0784081813281f30e14025806703c2516c04784450566216464394191c39013e0f0804b00ce346c3f582a50f1208440818279073e013c10d80f8809f012c14687eb01320784108878904a6346c08185a904ee111402742bf91be23fa027c06707a633247798e811f8a02cc01d872d009d0a363f5809900960784108839f0f12094c68d81030b2a09dc1e983ef07e602b40ba841901ce17dc2fa840d051a003422187631eb6429429e81390a710a361e987870f0a46c48e083c31e1e289c75c41759ea605148274133a2e608ba056c0ad07e604cc2488fc8826702b41f78fc281f3023c21784131a3a387a059c39f01163c0c086942c815b49341e983ef07e603e409982d9025a02640f0804b016634442ca81030422055c1cf919d0bee103472280e7034e03d40ba90e50159086e217926c815b02b481090672112105c3bb40ad883202b2081c65b01320fcc1f7804b1b5232342d886890c5a15b423f83b281670fbc1f980f902660b6407381a7025a0264025806701a20a3415982b1054a222474d8e450166040c07a909d2122408c839841f0eed04ce07381a700c207840f487eb045a456c05e828d05663a6c0819091204641cc20c808506b60afc129825710763b02081c0e7034e01842a484912042419c84a808506b610748c18dae81f30fcc1f790a109224232059c1e128b60b3c222821102ae161c17a863308b64ca204cc0990296415a04cc09901fe03cc7498ebf034e3a7416c83f307de04cc397870f016642447c88549094231bc0bd8eb101d61fda059c0f3034e039c07f82cf0096078420c80b30922364c08140b39a3e21c4661409980ce078410d8ebf1d3a0b641f983ef07a6012c71b808b018634442ca8099211a426420f866e8133026403f808b02963afc74e82d91d260fcc1f780e701f2413a04cc0c31a2216540608089011a022c75f8e9d05b23a4c1f983ef07a602cc337809904a6389a337c0ad0ede438c248866f1f2902b61e184912139026605690211d623e4414c817f20ce1b5c04c40f9834e106424886b901f23e5274dce9b205d040e0818ceb04213afe09f814b1e8d) (ReplayFast.packedGroup 6 0x236e57f8af9052224a457c44378abe18fc21b41898312138246bc2452745234e27e8af491a309145e048cf9316140457b48cd955a0cac52b48ab89ce22ac27a48c58686388438b48c38a5613d245dc50f08fe120422a83af00a60682455cc0f28cd22761ca877691270e5499a8c26910312b44fc48718f261f7c27a485d8376066a42ac50f28411b9e320922e814f03b4053401180221b9a12bc01104ad03e600880f882eb00440ba48498022335a093c011024d21060088d3e906700444c4482d80223472412c0111155206e0088948902b004460547f78022304a353c0110d4d0dd600883748fd70044a1647e58022306a3bcc01110490cc600883308e2f0044a1745c3802230022ddc01127f515ee008941889af004484b443980224eda202c0111e050fee0088c06877700443f2433f802243fa0ffc01121a9034e00880d2805f004401740cb802242c2036c5dd276501ae2ec82051c55019e5798af900ce13dc178406780ce01b40358af903fe032c178c2910a9907fe32888010c6a19d429284f5216e04ac0dd817108b615c2095c52508d24f5c278406b80ce01b4328880100d62c1409586750a12326c4fa85d91546060c8f2867b0e2e2c240ff82bb04c901ae03680670ca22004035812b91ee004419183130fb60d1c9db406b80da019c28481830256060c57b86750a12326c03589f309fe088e3579101224506762528c6c825719d464d8aa7163227ec27f8b230bae19ec38b82bb03fa0992036caf300da04ac0ce82230523175457e422380da25444c5419d964a263c626412b8a06262a036c19d15f2088c8f28b7300da04aa111c067033a2be428486750bba0c9434783ab16e613340368d62833b019c0c1c525210904ae4f985d9089231b2036cb7323ca01149d7806d1c75032e28184ff1319031e2dd8ec8814b080c2af92df24ad0286264855a81230d0c63f406d8af6498a035c5d90baa27fa034c3131ced019e57a8af315f22bf42ea84fb0a99011658593bd16490086261910c803f14942904011812200441898091002201a403382f111ce01142029143099623147d28d6c803b04449144013889230e2008c8c30fee004c0088507126e13dc284801d12260294424401d91b64b044164011802600440368067098201ac40d401191f61fdc00986850142024418680c7002201141488021003a007c28983bb09ea1174320832905a2198431987e90aba135c48384490e31031e04880130fee144400880a1008a1a3434480cb018e007429989370c8213d4330832906ce1fa43f58749029e384c8fb8319292e4b5205cc449184d028600987f7014223ea052c449022e35c2050c0a10c8222ea050c06d00ce128c1dd877900d711ec1fd4013802613041114013814a1fdc49b819d11ce0f4c04880c7017201ac033801d00260cfc095814f008a00444678439102a0c84a518369014223345f081830b8520563fb88e7033a029419f8091008a00444678439061a24dc1e985c3102a244c40fc1171ad9205614886670fd244e440a888126624b5c42e820318ae243240ac5012581170e0488359109220cc3208667089221c43f487e70f1e1e5c641849f006a170a21cc09100d6019c28988d109e903267cd8fdf0a8e3f72052c8cf0fee04ac0ce809105220cfc186814f008a004442a80a501ce0324341868b08720d9c411853481930a440358067102a2334064868f17862f3c11a8bc68193024406480c70172019c00e8013003e0c84a51881e902b0244148806d00d601a403387ff06ce2f5c5d98bc7176e2f6c0d9829d05b603d420c88150d7110e606480c70172019c00e8013003e23340b88439103f02841258d9f1b46207a21cc0c7003a05c434585d3052202e4033801318ae3684420433f833a01a4033801d0026372a095c19d113902960ce87f70196031c21c8539003a004c095806b00d2019c0a988cf1bde1a44048835900d2019c6dc8dc51bca069c07a82351bf60d9c706829d05b6224c052833e88731fdc048806b00d2019c21c8153008a004427a88cf11a30d9c4804439833a10e244ec06900ce007400988d08307060c0be88830472396a0cec8fb0fee233c0ce83bb113a053c46b88d300d6019c48048d781220c8c8fb81a091a70b14048489d81220c8c14888d3113a1a3a467c013003e233c10548d380d6019c009801f143e2f9467d823719c1067604887f711a60c8c473829100d601a40338013003e056c3ed815309460ca408888e1033a1a3c50f8cd11ad22f4a0cec09106460dcc2e988d704fa06740af88df18422202470cd6d1225237e85988e10fd1235e03580670026007c1058eda91a71fdc0489163002123360358067119a234c6d982351b69234e11b823b1df1210642489291081233e04883210522004c00f8a1f22c1233603580671dea36c411c8ef685e31324178489d8bb64f5243ac50718c121a611b8f2c90ab01ac03383559f3e377411b8faa8123227442a835510ea0c444348091098223344a289130f37157c224864b0f3636b2466c86901221304466890d089249ec4a048cd8c7e2efa44ec22301212156434885506aa21d4188893f129e22563208bbe90d3024443487f7008921de192828290d321d44348355062223ea434c87500d601a44348329061618bc44a81f505a61c6c3f992cf10ed225603580671202)) (q (ReplayFast.packedGroup 6 0x4ca412c8250eee190c33187e9227227944c1891f158927962ea8d1b1845209644987770c86198c3f4850b097a2b0c0888ee309020e54682882513c92b0e32192289127224c3bb8ac29303190c33087ef0de21fa489c82d303ea4bcc4c0891f15462c8c5634981930233244c24ac39586190c85686610fde1bc43f4913905a607d49798aa115722c8e2b183bd19652b0e32190ad0cc21fa498089e5a5721ad2449c777112627943218ac30cc21fa42ed93011586190c5f48ab093cb13041d1870f291e36945eb8e6920ba400c10f8b2291271ddc9808643156e1754917477791261ddc4f288551a4a143432f80a31242338419292b717a92fa63c7844921e2304c38c4bd5999232324f2c6431a4a143432f885519c24adc19289e503fa4b523bbc77711263494321845f256e19843f487bb156e32745504777912634943bb8855256d1dde3218bd51a4a1ddc33087e90f7644e46f247779562143419281a1013e31ac25e90a90eed2f56321801c91272ad45ea889315862ac427f84490c8632dc93d8ab897ab2ad44498643156e17545f48ab09127190c44990ad1bf64982449c893024a190c32f8db317aa38749864db39b66228412b4e1d8a1e51ec6b38e0d02be190c33087e90e92197c12b831f13c5383622994370261224e55b850f112537ee9a283950f76421c5f28ab69be3372453746bf8c860b4c35f823526b5048609481210fc9095e192850f19c2369442083a30ea2082412b4de59bca37be99889e89bcb080c73d4db38bae278a664c44924f5179622486410cce1fa453085610e311676664896c8783158c2f283c10b3930fe33a8cb8962f0ef430e47139b66265a30ec4ad187d11b630e846c81270784049410b8c4a042a2b7c56f0e251bbe0dd917e814314340504387870e38c233fc02b162d0bd604182f485f30be437740478d0219fc02380490341270632689c093b301944ec4be989fe2fa2227c321089d32ae1528caa8127006404941678362059a1d8c90b0761224e33387e922721eec2b08893210d3746824904f07aa415a4d2c4ad1349372e2ee8c44961b4c645a3442d961a10340678cad085911a6976919a821718c408584689b8b23948cd4907895e241a412c98309fa2b3a2dbc8f3268a209431183ef0b6d330e661899a817312a405c4a6d895a12a45364db99bb202cc6dac4fd165936ce27c89989b6339844ce4daf933e140c59a4da587464daa3b0c17f0ec1368e31886252276374238bccdb032a06fa09ac169026a07120dfc62d0c5e188408781c1037e13d2134c71705b907660ec82689b43520c2994d518ac635426cfc52f181d2f2e05d83471796091c0de86010b15220e22d852f02de10023d6c7ad110636947b04d93a5e22cc267dccfb166135c695192da8443180c2f082209ad34ee45a34c3d923a30f43014d6396fa12cc5d04a71950a12cc5384d478bb618dc87e4d3f86562afa694ca5f09fe296a68fc96d0a02297a68ec9a30a062ce268dcab10a0625fa67dc50313351b8e21486e299f30f1c2994ce594b6140c4b64c8d9416323455c4c7d8a0a31f23d5c7ab050531f63108c7c99c3521c0514cd7961a31a266ac9f30bae2bf2085c525021613d2668c2770c11332627e8a5c998713f459e4cb78cc21fa489c8bd50ba651e47314ca98aca0eb264fc7310e7a43d2646c2451951321e066934c98ff175c4cf4c7d8c5a149467c801e98ef0c9462b4c6f9e461f842904bf79a3e2fda630c1f51aed31365da914f0416117486e43038cb20c341814c4780a201540d04c398ace459c1c1933a98430bcc0aa4c1d8692196465183431f5a034c60dc1c106150d261a485fd228d304e2ae92689067177c4194c0b81a202d2603c6211839300605e8b9497ef08bc152828286c70d8c34749f993f20ff25f9c5db24b92fae8c5925c97cb0e8c9a24bdb845e40a498a469d8d3a10141fc4bd7829e2f4e0a583fe94af12a452b4bcf823a50722fcc65b0bf208ac2d94bc787de013c8b34ac3895a12a45614159a7e205625e1d36109664d924d2c4a913492f068dd87e38fc616325dfc1bb1a8d1eae3d58286860b18bc1824b758c5e2dd2182c62106092dd69cb858c860b0c1c5ba8304976f146ca0a4bb38ad6049a309c2a50c252dd636b9438918719641a588c296b30cbc9494b258baa2d6202ed41500ba44922ddc39d0b752c8e2568ada96331414347420f805a006c107442d826210b458647fd895a2c722e3c7fd0b8d2c362298507161333b407f84f2960b0b243054ad781764df2560c6390cee114c3194aa787f6291a3fdc7fb03fd29f6a49880a81e3034c1fd80f094b317743024a57895a2dd250fc05102f128561a480d293f71a0c30549f984922b5a2b6c56f0ad9263e29c81bd09e52096287862d104a11fa4c4ce7102a915b6316856d024e11fa2dac5b50b6610c4a42494f802e027c709429185222be24a4d2c70d691e9622987a4928b147c8e249419f5a10d4816493f8a06489a49bc2cf2801244e1698cd515dd1e9631c86770f49095e09082569223112408b91e68443146c256822091a7234c4c5490d89f6112c6b582d4920f12a458648fb8a3e26e2477c0671601236e46d8bf71479236e195832f14b107be0f7824e80cf236c964806691cf14cc3c948e186860b7246fc639295122d632c8fad061a2004297833f1169) (ReplayFast.packedGroup 6 0x1fa43358d2b12c119ae2a78a068b7b508c3334113a5e6153c08988810b7a12de25b8cd48b7b2d2433593308227335433387e922724cc43f786f125e6282c4e9863f043e044c1de85a10b7a28326cbd1c92661308e50384b7119e308c4e84a5398462a1425b8a5291a712bc4694a6d94da1ad26b9c26b1ac7258c0a94d4d91b60ef40ec4c0198020942609cc1326ca0d5c5024d378bb615ac5ed8fee896b335425a93649a2b17644e9413b8cb204ea67ec49b07f2019a67cc07b191133d63f280f899e73e9c9058f9c83e718cc0f980ca8b6317d42d84a158696285209dc34b02760c2a66ec0cf0819334e8758533059603141ba4c7f98fe2582660c8191bae37b265bc285093532d627f8a0297cf34546cd8be692a717744a945b18cae42d429a85b1038633e2406d19b101a48ba659c9a109fa2d0a64eca1b094a28aa647c1c91ac12a5e327864b152d10e61b68347100210e2646c13d0a5e100253ac4a514e9310e1de8c429907176c263860b24a24ddc8bd86c7191131c64de84a51355304e9b285d706ae2d02591cc8317110ad615a8c12808b2c8c022480f8d16341c241808b0fc91ec640787b11c9131ae3508c0e842b302410a853498af45fc0dd8c27837a13d2095cdd902550e261c4921098274a0c90084ee94e32ccc27d8b3e901b18fc3218a7081fb203419780fc97fb4acc5af4bf19a16180a5f4cc8f18092f5e19c832f147d2f36068929095c319dc8d0480d95c20cac5454699803600b404780f9239d0f6e3248699196a203217dc2fb179a41fc1ed907a97ab2cc42ec8a02979b0f841eb908c96f3384483783dd20cd2dc66cb828296472c8c5b88b78959b2b3419793f490b735cc42d4b71872e2d52591c397166d2c66122886a95ef13bc2008689255929e633b8b1894db13f4532c501167528765f8851519a51e763ce8744937319dc9ec49739b7638bc6d58dcf1b3a38a40b3c0f702cd152e2a58d9c91f73f1c1ee8fc287cf1ebc6ce83d9101e39241f3817f1da90f9e77483d91dd50f9647d83e707ca0f8471743e79c320f9c83f48fba10242841f18e329157176c2b584828a97152c11b87ac8c5318a4679836e8f131e246fe8de704723f5a3c4cff90f123f3a43fc5af1a1521f628a9134806b23ec4dc8515164100ce01a80331c91074e06f81d28eeb415c70483e320911c0e66087030eea381243cce0920ae0f7482748478fba342c9694703a08a0f5470046938e7e32ba2f2c6770a12315a2cec3a9025221d22a8c4571155136659f84f91691118e96e8b3e88372a8496e8ab8825736d44ca401f918619642828525003e211c217840d025600ac0b8431f88a638341c284f2852713f44cc42578c7e18f46b14115a8e633d416a40b981722994231841b063e095c08a80b90cbe0a4c692941b0145106e12b81150172106c231c31f017225b449f8a5a8837106c9b386e68837197c2ef832514390c7e2a7811484af095c05c8a6085274f2c52d425795ee045405c8ac50fd21eec843839504ae37c423185e484af13dc25e8ca7090204942ce418d92e613f453c411581722dc408a84f71a52347c5918be5024a51ec706815f2156190433087e90e92347c6948a3f19fa0c7c5348c3f13a5045608a818d017229b20c6c0b916e2045452d86670fd21e3c3f38641089243c41ca916514c6158c355411581722dc408a9367223604448cd870f2155045605c8115095a297a08ac25301722dc412b866712da1fa43f887f3147e297c43e88790e061c4439181c9282a44941b085510a26106c0db8293057a1364367818d022a1a4c5e6815f0262058452e418d8cce1fa43818db719ba063212bc65f17ca42ac8cd85d710fe095c4e94b7181722bdc6948d1f024a19045918c6910ea128c1ca8ddb14c12c8e9a78a5e95ef02e44dd86e6958b190433149bb8baa298225ccac50e3102e625c86430172198c426c7e90eef44e49988a0c89672cd427f8b4a817312e405c84b30c86198c3f4913908d512ce2a78b23097231c40fa86430cc61fa489c865f17aa1ddc259891f16e219949ab92f3056e0c54118884c89672fa425c80b90c86198c3f487770cf22f542ef8c7103ea1e3c4dd89a909662bda3bbcbd50bbe190c59186630fd244e425c82d5022231c40fa80b917ae190c33187e922720b543a4899f0eee2ff25f4c0b90972190c33187e9227211ac25c8c7103ea190c33187e922720b540888bd50bbe2f5c05c899f16961ddc7634bd789820e8c241862d08f92f5625c86430cc61fa489c8dad16a511ae4cf891f1669040e308846a817302e459186430cc61fa489c921d02061d240af8d36817312e45ea80b9169613fc2ef86430cc61fa43c784b318e207d457bc44915ee43c205ccbd50c86198c3f4878f09722d2c5a984a909fe43c45eb857501712f5e5a584ff265d2f5625c8b3509722c8c32186630fce42e461f8b4b262e2d82591c4b915752bde6138395158b15742414289811a02241444ac38bba353250ec6371cba279669280a292a71fd41fd895301a5260e4208ce0930312a450e48e58cf236e237cc68d0d161be2449cd6711c920962568b2e8eef12bc2568af68d7f12a459844b98972190c33187e70e7a1fa489c832b0d7d042e085863289731ddc44988250cbe0c5425c8ab109522604263905c8973176c25c8aa1095e12f482e41338892))) (q (q (ReplayFast.packedGroup 6 0x1fcc39183410bae09641c286750ba60d241f5868d07420ea42bd84b508e618b462b9457050a414c69085c104e2406a142c01d0cb2315c31b86590cea1f541388285184207ca2bcc22f039233ca25cc0bb0272262225ac6370c662ecc23f43eb875219d431b948716e211c4a45425984b20fac4b044618a9e02a2096c667233604b43f443eb80ba4d821a0c7f30e461fc43888b4b157601744cf412b8152024432f8da507d60d0498486630fd21fcc89c87490e462034095875482eb120c455862d0ad205d220dc4af0ff90d061f580a91b4a0d042578b00868302a46d293090a160fac2518091242e1fbc3f386f1217212d41a08aba87d702a46d285db0122106c23083eb072a120c4558569169e2d7458083bd0c3a24141b88b4487d74c2433087ef0de22d845a78b5d157e268c5808563077a19942d0823907d5118620d80a91b4a118498486610fde1bc43f49139072a2d845ae8b0105a6158c1de85a1046e0faa230c5db090618b4339441ba61219843f987230fce42e43f786f10fd21d2489c80a91b4a024423084b90836305408a899889732aec4cf8d351695118698480a90a16369404883f7097a19843f3879721721fbc3788461096b0d0420d446186822b9c55593fd15a50fde25e838486e3049c43a4259946e278a096ca6d0e2504ae25684af022a2632054c12b003a02a412c812d095a1134596801f165d0966054812b003a196404883f70cce1fc43f987110e46096400f899500ba2cba12cc12b165a1134096cb3524f62cca095c0a9003a197c09592bd003e2392095c4a90cce1fa43c7812a815302a4096824b89522092096d309012202a433187f10e2204b41fb8b39165e2edc4ca412da61202a433187e90f1e4afc095d36d21e102a698480a90bbe024412586630fd21f9c3f9874921721c8c25a8371025a2cb42308b2d02562e042df825888c302442308ac926790dc6251863714f214141b883411b024ada25ac4a90495118657782b719490dc66c08906868347848e242c59a760552125d36b01220b14125868d01220fdc59c91570af10b1698482c51a3636bc6d88d1d0bc64552162c395292a198212cc44d0d55092e9b580a90bbe4d5c12582c7172a336a125c28b284a2e52095cb6d250e26b2054c091068204ac162801d06924d5c125936b0152176c9bb83710946197412c8cf905950dc695f839523364d94a4a8666858b3294a378c82825704ac32f8b73058a4afc8cd42c5a57e2f0c162412b8682007400f8371096a190409543718cbe2394162919a86830244182412d825618f431f8d1d138e04b45be412b825648ba182c5db17d6329212bc257178648ba162d365258231fa0cbc0d1229102469798090824318b409088908123024400e830d064618dc2ed91ed153e328c9b5935706e22b845ed83050c4220ec1a0893727da04fc76d4091803a065c04884b926e20e8c95f8e630ba60b141a18567124a11848cd44b98122369400e82c506860244652836706ca065c1a085db23da4dac9ab8bdb060a12e431686210ad20e9c49b89630a22438429c8af688ef18b43138d3088c34afca2a8a56858b4bcc162801c86e3176c8f6935717b61bf20cbc091098e024400e81970686176c9798c3c832f0074186819706d9024600e809106864bcc162c30d08ee0dc2048c65f014611841628090870b335c6348ca7070a10b2048c01d01221a0443092f3061a176c25b84610e8e0d9423b4747901a22c41b688d306521d1a430c54f0d03024432f8b73012212d404884a3120e156c27b920c88c3197c051801d08c20244340854f0946203425b923f19ae234c906480d895a12bc5904747a2e212bc01a44b7896e4d82340c65f01222dcc00e8091094646440cbc68d0ab5024600e81970122065c0d0c65f014504a628781290341171e28683230b8d065e97981968cd74fc42dc4197994a0b140cb447786da1a2c8f68cab0df9065e00e830d032e4d5c23b4197803a32940cb85db09a20c3416480a71ce24c2433087e920ba11e489c8d73266225820cbc19726d511de1a1902d205219aa161ce0f08ee13ba0cbc19726c6329416482c31ce208bc76d466b8dfa47b2307cd671b8911861868460890b1a0431b84850df218b43178143185d154670a8538897318dc649858c860b0c142c64371861a0dc2230c32106e5065e186801d8cbe00740cb80b9064616f2227c6230aa1065e05c8a9f089e4bcc0cb8d2926d22032227c0b908c24d5c2274461803a02e423083230cbe16f2230d2f30bb6183c0cb92ed0c86198c40692290fd24d945e1878f18260e5423084b88c1f007428480b90cee351a0cbc01d032e0c8c05c45bd8a1e369467041978bb618dc3a393de803b02e400e85bd08490076979801d032e4d7c6cb8a028b7b328c5ca936a832f12a400e819719ca183c08b896c832f4bcc9ab82310172190c33187e9227248a408b933112c20b142128285120104b608b911a8227045c6b5891e803b369408980b90642153c21282c521b6065c1b783292156128c32186630fce1cf4171812d003a05520cbc0b90226065c21290db058a218497983210a9e0dbc2de8a5f149e298c58b8a5c8b7b0ca40f48be10cce1f9c39e87e922724bcc9ad821f16922cfc4ce8bc902fa0b52089c54f25e6044c2de8c231b2e18fc3218d1f14a516f608985bd0cce) (ReplayFast.packedGroup 6 0x1d1e9bf90dc8e2f1c5c3a38755046a33042488dbe8eab378c2488dbc8e8f206411d82391e510e361c68c6e8e2f1c5c2488f2b10d2370239acdd512f91cbe7f88e35046e405238bccc11fa91c4e6ce85a907ba1eba388c7dd1a161482387d1c905ad1bf658c89568df302342e289568dc747ac26a46bf8bbe196c7c18e630ace2f1c5e7883282430e8c09084d48d63192c3b645a98b523db42d48d2d1db111162228f56819718b46cc80ca865b146c1964681976a1f92339d17b231614ea332cb5b141e35445af465d8bb6529c38793d317650df632d916525e630e402c837c865b191c977832d25b9190e2d2915109a918fe117937f0ed1187640991f8851b1294146460f9436045c4b3460d84064a62303c98d051a2c0a2f2c9410a663eb22e0c5d90b81172653e8bfa8b8308143de45bf8892192c72145bd896219141de851b0ed90a4e65a8a0682531c4c1498a64813f027c094443f8a1e049421f45bb819a033c2ff45b7811a355a198c5bb0661167689c8749097115e68be836c8ae310c4219858a8a87187c92044d3805a490a25cc2d518be0c6a235c57306832a7c0c6c20d0305042e833859b200d02ce0c6850109f225c200fc183003a007c55b899b02162d1c0e49303097202cc5ab84ad12ba435c2898c528217007c00e834119f6330c33b84b9021602ce00f801d03062adc059899a8683007400f899b0a9e2cc435f92c0816702cc90b410b96ae196408542e391460b8a059c7e90fe644e43a487230229007e494801f0972060c2ea89e716c219645a58c19095a0d0200fc54f003e02cc2ea89288167267c59a8b0f1695007e23584b90cbe134c4d1899f003e175405944d39252175449f8b3488d7372490b87e9227248342ea846a821718e42298c7d021512e60c180b8896b48bc30686b0890b15cc5fe440388062fa218fc507063d11ce2838e0c8783192c1e042cf8cea237a09dc2cf02750a4e27c829288d31cbc8a0433b867615c2230c4c10b6d0fae19288ba831313f40c4439185421b8a12fc67904bd0dc62fd87f686070d0c18142cd864a253a146c503122109c63238cba84b3144c2a14257859a20b211ec61306150686963892883072a7c0c1823d040606820c1c23d125236b40c18d14847b190400e86630fd244e4109d331141107ee251889c83e72d5c689892883430c347f041838c8647220bac14b090105a66e48d68826f37fc1c8412d893605446e841238116023c27840a9967a02462ec8a0480bb0c8c570405b864a179200ed2f300ba02a402d801d26ae02448f687f510820c942ef8349290e4ddc4a981690e2d024602e805b01521fd4420935723da177c048801d0c4218bc316832517ee04dc508830b0e6a04b2054c05b1b4a4dac00e81750cb2016c1d383950152017404891ed26ae18b431781830246128c8f685db074e2f6c0d0946f194906862ed93770c5e0d243f2813b01a632940778c88830718dc33f8509281a33d20bac0a900b60e9c1ca805d23da4d5c317862102ea4bb412b812282eb18dc33f85091c8e33d20b5c3a10752359c2bd867f0fca2b0202dc17500ba016c33a8cb926ae0c942ed8cdb013e4f3202dc5db0152017432f805b0b7a05ac24186f902420444449885b223505ae02d83a90152017400e81750cb2197c2de816b0692093404885db0c6e060c25184b711e618b431881a111261b9a0c1c05b00ba04941d083a9015200740ba86590cbe16f40b58349049a02442ed86370cce1fa43a481830af60684316856b0fca23cc1178c792876057c194831a834304941a486590cea07cc319846f0972334c952821305da055a0c1c85b0c1d05ae33f8d670b3a1f944078ac1074215ea02dc0a90bb6197c02d8183090615745b98667109a197c5b9846926c233542eb8a0b0f022812091c667047a11a202dc175003a0d242ed865900ba18dc33f880115c2060c4078d07002a048c0b5819101a601dc02d41838cbe02a42668b730bb647b49e6804d1a6d05d60d0805c815302a442a805c81534dac02e80a90a1a176c00e81830cea31dc04883950ab6128c33387e90f1e304c3bb86b502ea18fc53841758cce1fa43c78c130f9a48bc5168a710ac649ec0ba85e1228e181c19482b703f505d62e484d308922cb2096c671050504ae06e828c8153017428685db0c06497421a855680bb04ac251805d015236941c288d30dcd04ae230801d012202a409585db00ba1964307812d070a22c41938271237e121202ec01d0256196405485d300ba128c6d2834908c2106c25b81750c7e49ec9148447022211f423f868d07d505d62568b4880bb1184095801d069202a433387f30e461fc438887e90f42174c32c80910682175c12c805d02ea09c4455848304a208bc317856928760dc409383290df20a0c15b835d156a25fc7208ab284e30ea41d0846f08f211ca0bac0910256007432c86670fe21c443f9872308c201742e980a904e205d202ec8eb1062017445044738692196433a86370af618cc2b587e5045e04ec63c8c5710020a161fd8ca484e30244095801d0cce1fcc3918461069209c401288eb106215e44504271803a02a40958da508c20e1432c85d30692024433387f10e221fcc39183410bae09641f5868d07420ea43f387970cea15ec25a844704e2265c4cc899d10fa262a138c01d0122196433387f10e22)) (q (ReplayFast.packedGroup 6 0xca486343eb83f64212029c1fb210a14ac264856700b200740298569088612f4a2980170b4a15ac29485db0aa610940bb83ea884b00742b3856b0bb610922a9c52b0992159c02c801d00a615a422184bd28a615ac29485db0aa610960a992670849154e02c801d00a615a4221852b097a514c00b85670bb63154264852903f618dc0a485570c160c543138613047a26842a581bb113510965ed854b13410fae212830d17b60faa29dd45f0b1914ae0fd8558893f233424f4529888607ec2ed86370a5216349b586270c5e18840268c4f100514a622185db0702182a0bfcf8902fe3ed2221c1fb123910fe7418e8d046e36aa162c5d7241907ee0fd853b0bb60b144c685290b4d0b1622181fb0a764e3c28985db0c6e02ec06781bd0386070429582dd00060ed465282b70c06497497991651b0a1fb421f868f188a196c2a982c5178e095c4fc443f81720c540828d23087d0b165c682c4888707ec29d85db088614a429585a787f6182a221c1fb0a764e3c2ed898d019e070c00184430b764bf2221c5db0c6e4bcc8b283d10ca64f04739890b041230e425d82e9100507ee2ed81fb08864ecc4a7444383f6176c29d8443277619cc4c685bb0c09110e0fd8707157a2d7c40c8a0e83f74bf438e8c310e0e14ec4be85130bb648cc1dd81bd0b76171c979854f08862e340fd93c11b020db4186863b286625b4337880b28a21a7a221c71d246606f42dd938f0a7630c41dd80030b8e153c2ed860b25e645940e0863712f6154c76b8bb5229e110c2d380dc92f74bcc2ed86370ffe30d40a9471d8a7625ea383c7070aa613dc2ed930f0c1610d438e82a90ce603bc4908c890f0e3354373471d8bb61c1c30582b7261e10d400e81e30a1a154c28581f50a7625f4289897b05920cfc1dd81bd038248645748bb51bf232f44c0823f234e1c72383c53b271e176c383897b131a06f40e180030bb618dc00e81e30c161ffc18b498d986207fa4bdc5db12f6182a383c5db003a14ec31b80b9131a19d4490852b1b8e0d2432c86030ab634443518706931b176c4a7c6730c151c1e8a78bb5217a50ec19386310af6212450f453ba5fa0314060853b129e02dc38381f511fe262616986412391253e06280c10a7602dc00a85db0c6e256473b8553097613146e392fd0c164f341b4894e92fb178497e497b8a5214ac19f496d972e273451d8bad02c250aa4b0d3311431257619f832692af2ca4500882d8ac620b24a7c2750551250619385f28e0f170c00e88fe890715a4241449f932624ec58a428f851e10fa184cbb523d9078e0f182a285ff0bfc3b440e195e22e9c0e489cc8027191c28d8449094a33dc00983090d6e4dec36181a901ce1c1c20e82a101c2127a494c0cf017e03140ff47fb819e02fc06880c50ff52446103801c8fe3072486b86670652356c3f8490b8ace13545d88c94875f01641d784bf111d103e3168587081d241e4eb8fd08f9f3e0c7318c9500b21f3a1a8c32f06a12416a4a8c1891f72b7c5d1881914551ace0d786b28fd71fac89d43c39202309481b8e3904763fca12cc25907864d5243ec1052085077e80181df20c11ed606081bd10fa00ba232c4350d4651021ccc98f0a61037602c83fd0759003e64886d30dd6037423287b5001e0e62475c0e51539237e652838123d91d566208ccd0ea9234e64f82d4812b037478c8094801b1b74006409784a6025a45dc6d726e912ce6258c490d1d0a4e1028d8e82d305a414988bb103212ca149c4f7257e4bb433b8d471ad205a41028cd9096505a614988d302d21fa2469d4750496199a0b4d13928ea0b4c0fa801d02d116762ce880a917751c455a429385264afc27b8c9b0cee4bb2451c4a7236d228605c8aed06562a6a44ec44b022e49ba3cec67b0e3e35dc0fa90c706320adc12088768f13143c0908ce082071bec081437197960dc206fc0df0f7d1e1e3ce83e48e2f1c5c3c447358e6a1e1a448c1fd141d04ae82b8d0920aa04ac753488180de0b4c39b922b047d21f6316862f021d21de2ee887690db133c298417f82fe3a9a434c20d19ce218610181fd145d217600d8bef10b319d403e80bf22ba26e2426cbe317e920c632482e127e644b2159c5670ca64cec42c80d10566439c92d4225844a3052416c5d7243d209619c8cae8dc3175c12286e105a9206615d880f83fa074613281d126611ff626183d0822b1c8c38d871f02291fde5568b151656264c3e6c16123e51ef6595832f15591d8e98491ca84730ef411c42078412081c017407581ea47ea019c03300e915fe47d8ddc8adb1d8c793423d8c4218bc11e935c896b269463844618bb6180c864842f269246ea21fc9cd18f6261a0f2c1e5186d08e68178e23047240321f5c54b12f6259c4c989c503fa0ef410f8fcc877f176c939840d26f210bc2c54331877e0de46154229840607f44f441fb978e3e0a0d0c1fd142d027e0d0886d013d04e602c805316c9027e3d78125034215cc04f84c1064a143c09c81fb0afe42f40cd41fb8a1e103c485819a8273215409287af034230fc29883251b92143c42e8139038a057c0fd85d517762f245a5409f887e0c94561850f07d615b404f83310ade17e411485f708c2500c06941a18ae606820fdc4b503f6466a3d7c46b01711e865c8821f14fd1dde8ac86028edb0d3c0014767840a160a3aac4170ecd) (q (ReplayFast.packedGroup 6 0x6fe8b292f3192a0e0c15940dfa24e188431d86510ca647b407e81f51692037c2928a4481bf0b4c398873d195d031e2208a9f08460c542ef8bf108ee127c0638a8515b6037c261872d259207d41a78ba10436086206fca850c9e2a7c56d8933165e129c224866f10164bf42f0927d174219d4328895923ae1e4c0a781bb01be46248dd8209037e1f9206fcb2f02d2177c31b83950aca390c2ae87e2818f177c54f8423062a2fc423b84410ea208c42128527165e192c2ef8bf108461d4411880c7043a0d3c06f810b1381087696985e11382037e308866f0d25031e24f88871116386c253844921264034848866f043a05240a8814f0f861514a0980c71f862a1c08b83c101bd149e2208a9f08460c54261872d259244340fa863b05a61cc439e8caf0a4b2a1c54584bd8bc649aa23bc441153e108c18a8477093f294458d8b1d0c9a32bc2b1873f22721c64169844903ea1cb459744778bbe2a7c2118315093e110425e895902a211da25ecad716f2054473882fa893f1e2c0e18d010c0911de97e846516f1110654f8423062a1d441948441231246ec0fa82090c4215a4886912709460524261814f165e03f48eb85130f6a4e6c02d860705a61cc43cb91b7150a0cac56d444188820e0c231cf2325f911061ca8329153e108c18a8751046203f4964939312b2475c0b48b2f0946144c2208a850c9e43c422487951c861c6c2ae82d303ea47b2220c42506561102221c5630b7d110670d86b0884b29146218aa488471d4411890030172100c73b834f01fa410a201cb9f15110fae0fa893a86e311d41d5413b908204ec14242a18d1a3032132c64b246904862ed8121014506be1b882ce830308142b085d7048a0b4c91d85830e6e1cc402181990de6474c47682650b96173c18c80db03020a8421181af23710f9e46b8d9b28b90f660fa801e87270f441b3c5db22ca32541f683830566398a17cc9df065627ba161cd6f07b2359215ac203171d082e2fd85c30a5e1de20d2c2750c09043e2ee92b080b314ec6264053822a19ea015c0530a0a2e2c0d280530a0a176c13c84ed0a4a014c2ed8279034a14140878059005633b202cc0530a0a176c13c81a509da148c92e92f322ca01642a783ac834b176c93981a4821f18dc2ed805314f2016c191820b021e0ad41be8304856b0b0c15a810f0416014c31b85db14f20c8c02d86770c06329412b8ceb27b50b0e2ed80530a0a2e2c13c42b580a614142ed8d67281a2e2c62a410f80a6176c28285570a46156c31b820b14f20c8c1a7810f0c0649748b288bb17b2459c329828f862a21f213cc45318a9082ea0d8052821f014ca0d810f0cbe27920d2c0530a0a4de42ab410f80a6141431b85db14f2007408784d5066e31f40d28bb50806155a0d2c5db09aa15ac310862f0c5a4594190827517b602e44b18605056a0c2a087c01d0b0e043c2ed80530a0a2e2c8778c5519163014161410f803a014c08785230a4e359c31b85db14f2182c13a895c821f014c282855680a7110c29580530c3e12f42ed862109aa4d8c29d810f04f20e5431d862518aa1324251831519d619640d286670fd21fbc3c786f104160d5c5798b3916664b7459a420b968a2bd42318b40834b18dc029861f0bb618842c6852b097a110c26a93630a76082c1da84c9072a07d425189a117fe2cda087c52b0992110c029810f0cb2028c2ed84bd0c42163426a90ef051e094c6fc81a4851f14ac2218053097a07ee2ed86212705043e29584bd0886176c029861f0c42163426a853b075a07ec05c838326c607d426485290c6e082c1da8879093d014e22185db0a5612f402984d50a764d8c13c810e83f746bc8a7410f8a56110c2ed8053021e07ec25e8c55099214a45f786370c660b9c18a41fb8a5612f422185db00a61354877810f0a760eb42c68c8b000607ec27a84c90146315431b8633070614a40a781f5062a0ba40bb8c390c160adc6bc87630fee1c4c147410f8bb6014c26a852b097a110c29d90ef26c6163426481fb021e13d40518df90416094c0d2c52b0992110c05185db09aa12f429d83ad0706322c294853d0c1621e46bc812a821f176c02984d50a5612f4221858d18aa110c87785290c6e0fac6fc844102a60be431940538a5612f422185db0c4e15ac02993cd021e143463b820a821f159c2b585db17b6110c29580530a520694087926702a609e431784c9062a1bbca1d4279897a176ca2793cc834b14ac25e85db0886014c9e6856b029e0694295814f028618dc029856704f211dc05c42798a56044425e85db08864f340fa84c9094650cc9df91e7166d043e29584bd0bb6110c02993cd03ea189c31b862f1006159c2d2856b0ad2157462a84c9094614a40878279005e35d405c8a9706ce2c2c58a889d13250d9e65b83e7134109e62b385a524c6022446a83e71095043e31785db279a15ac2b48c55021e23dc017410f821e05240d2d1af0415014e21285290a5615ac00b80530bb6134410480550ace2f6c02883eb02ee0e4c1518279088616940fd836709ea154c346836d093649740a48415118e06944c587b10b5236743d68d271882038c14e91688aa707ec2ab43678ace176c22185a50a52182c1b3849b04d6262a212c5290a56132402985db09a208242b383eb0886169425e81fb11ca182c15b918b0936497466a8aa109ea) (ReplayFast.packedGroup 6 0x1fe004800300fe02ba075c19101d501fe28d869500fd02c61978872815f1c3c437400b8b2a02c4057800900060204042838b001601fc28d81371bee122c1de8e970996236209bc191032606fc075c083010a21bc91d820526822532005c0b1015e00242ca838b01d606fc00540eb810202146fb859b1d0a03ac6148e9081d70dfc09b40b1815e00240018635010247d42c88c09055a093412180cd02da13ac0f786550ca604f41c588f1016219c407581371d0e166c75441378d2a2304195889881d73acc24c8e528163000c121850923ea43040c887c6815f000c057824d049e034485d40af810602147bf80b1010a020c0048003010202bc456893d10c624d462e85d70e9a066497e8a2904cd02be0418085015e3df2058c083010a3dfc00480030bc2020c0428f7d00fe02be2a38f6280ff020c0438085115a24f4431893518ba175c6a785cc8013000c31a86750ca2002483580af0162475ca40821500fe04dc206407f869601fc0698083010a165c7bc80eb01da0bb468c40b1815e002400186510c6a020c04280b1044e0c447bc42278cea04dc9bc40b18ca20852057c6510006085400480af09d2475ca4081bb06fe0d32004c0030ca2020c0438085001208547bd400980060024057c675001718d40c881930e521a3a004c651010e020404282151d29000e0438081010a000c38382730ec63a5417a800923ae52043a9946680131de4001876305ea020404380851d2a002475594271035002604387630102000c0048ebb0e0e09cc1c78eb68013000c04080870ec60bd45df8eab0e0e06e472782731d6e12642478ead1d6a00242658d0a80130204043800b001202bc05885950b5e3a2416d8805044d1de638380030ec60bd40438081010a3a5406880cf12591d8e139870700061d8c04280810b2e06e47268e9921da12646fb476384e61c1c93b92d30ec630cc121827325a61c1c0018083010239ac736838f1cbd1d8e3839270871f1a5449e8515125509ce3838003010602040428273037a070c17a8e5924ee445c29842738e0e000c9cc90d90c6a021c0408c1705ea42f467884e7005218cc2998081010e021474a80d1086a10c461d827311e10dfe040808506223a3a139c9b5045e3a22001c00306fe09cc2848c9a84e71d8c001837f0106021c0428779071e09cc9a88f7a8ef323744718083010e10e23b1c3250bba03ec001837f1972020c04387631256246421cc43917791d8e19285dd01f6000c1bf8cb90ec6238c04180870872137a3b1c083010e0214456891b165e444c62e461d8e3e1872001c1930006326a338ce8b1d8a166c7574243a4e24a1485e400386fe512c33b81bf0ce2094400180d1239d06fe1bf916b010e021462d8d0f0486374c68b405d80ba06fc3afc4c92641185e015890e837f017430b895518ce06fc3e8471d977a1e7c5fa46178056251a02ec05d0e3a185a39dcc5121ed1c76471843909b7021c26d461780ba020c043893912364c8422684c302d2138421cc7a7037f1c7c87b405d80ba23f421c8083010e0204042871d127a24d441e90f70e9a1d3c37986f70ba2319c5fa88f1125e2cbc30b830f037d1c7638e873b010602145ef473b8a0220ba38ec9030ba643dc3a492b080bb23a447e805d0e1f43dc3a59101266110e631a83230e522b8202ec7290ca218d403f805d0e1e10e4410470fa28a140404180810e1e440c0c5470f8ca201fc08b885f08730c4c19084388e0f142433b8c9a8ddf22a4460941b115914fe403853f23891b0e4d08abd03922d320b3c26b1dca3ec47d98e751eca059c7d746b184d6268234fd25905151a4e18a8b5b0ce73b4c53346678d122dc43448c0116c918460978c748c0f19d428889408b9f08bc68888aa8b97286c4168b7e8b8f255c5ad45b18ace16c22e0c3c10dcd16a62fa86088b4f087c80545a58c6a19d4328838c8b3f10c43af458383fa080c5148d6d142d160610181fd1411156e1e6915122bd13663a2915107c9011e023885886d70dac76944b7864237d2254c32324410dae65f8fe706d5067e43c812a825304a42a7819e825312a459a84b70252175437344b78952092c0948b7725f61b9a125c02b033f092c0cf8111024a0f64320870e833f067c257c01f090307d44c4419f833e04a437384ad08374ad45a5419f894623cc2878129003a2f940fa8d77096e0c940cf845708aa2442094c129094613dc2ad4129883604a420d84a3070a05a220dc169094628d40b4863909ee128c2c1841b0b0223cc0928675088e188c316863108aa115c24083950782190468284af003a1dc499d927b09b112be2578af88b0712b40b48be5268a370c32083951a0a2d1a2c0c12902d213dc251841b101a049424084ad0c7a0e546828b47003a07d491c4575994238122acc2c10bfa18122abd3a7066646b411a88308aa7157c2e045458cfe0c9a295c573040608347f44529822e040e10182d70b02040c39c4527a18e35dc33d82b703ea1c7c39d82828a4b1b5c5ed449f98e643c223bc1a911d511060808df8884b13ec91644238c822a5a1e0c89302d104b609682fa87070c944a941138a06044a12ec50104b6097438442b38c8e11241978c150d860cd44058575292508961a7867710ba167a10ec02b15f106fe2ed81be84372c7c5958993155a037e0e48224818f2a7c2ef80df018e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a4373400f8f72190433187e922720b4c0fa801f0172281432c834911861fd4a2284d6801b43749ca4005a1b63a9c00780bb017e035407790572056003403b80eb029a04fc09b8fb51e8e41742a48ea7007e05ec0bf8173076e133c82a8417000a1e148674005a502470420380051a7100fe0d388b7007e1f4c82440eb801e01dc0068fb501de40ac06a90db1d4e3424782813d087a289c36986d50dd61af423b904302563d1c0ab80f5034e2a040e780eb02360b6429e835908be4f3c73b84cc82573a9c7828a270daa1af482b814720ba152425081ab20be1f641db904907c204aa006d04f001e415c07790db00ee05b482e800d027e12447a3400d9f6a3a9c782813d144e003436c416d8002003c03b9057083201947da80ef2056035486d8ea7028e05347a38f05034e126482f813d01d62a04513835906b60b6436790430e4e1e2c14a9060827b40ac753813784a6096c75292551fc1003e007905f026e04f4827413780fa01247828e710036006486d843d026e439a007d0db00fa0124007843d1e09003e03e801b02da003c873904e82db10c4827800f801e415a09ec48b20ba051c136400f800239c4824837700ca01f40248f05171a3f8401890db1d4e32441ea86d3001e1d9482e839b028e3d1c0fc80f50d5104de20a80d120923a9c215843320aa415c1bc8c910d9e1c9420482510b8903ae86d814d1d4e34241dc8f0481bb4054057cf3709324032055cb4d1342207c59b40858ca20db447b862105ba0dbc16480b10b16178430085c3010a128c0a481c502be02ac0fa81830b1a2182055c6510cae18ec96a8664810b0b741b7865711ee02c42c58601056e188405580af010a07d4106914f09aa3c8c44080dc810b18842c686511b9a1944430865716b61964042821f120d02c6296852f067d02be31188f3070902ae16e8183015608342ed88b081570dbc30a82b705ba18ec0c181f5041a2ed42ed83bf15c230d409486610fde48ac043815500de08fa043c6590c4633a4646408596b6369c54840838f42145420140818cb2299a03fcca308c201fc2e1820b06da14bc150407f8b1614b4297836d067e516202ec64923a1002e0158bfc80130604000c0010fd21d2487b4001958a0024000800b015601744318bd10e0a440447e82d3123e36b40fa885f0e5a219a02ec00b000223f401588671c96132442883d111e236b410f864d0abe1cdc39886f10e7a168417284970149002e0408085057607f41314001801623f49648001015e01fc02e8083022e1cea041c909165e229426d879f17a1000603f80010106021c41c8439106902be03f8001015e02c4075883909f620d2075c4fd0a062422058c8fd015e13dc25d85550a2601fc47e800100ba020c04390f70e761d3c088870b1736111c2718839115206146b080ea815f153c0418087015e1c143809101222202c403f80011072247c48440eb9c962212057c07f0002020c04080af10722fd448440af8002020c04380af106a2ef43d191011b5a04da057c083010e02bc058c44d09c102be3d19101015e36b430b40af810602045fa400b80fe000404180870102002c495884f015e1c7448c40af81d6002c2a7893c801703ac47480af0016017444f84fd11fa0174041813d0e16204428f8d031c963214058413d8106021c63141378056210a075c0ab00ba01fc0418087010203ac49588c1039211340c440eb8106021c0048bd10e02444426f80af91c601fe03f8001015e213ca0d883d21ee1d2c38f910101d620d40b4867b026e209c16981f50f221124252874121e215742bb8395111a210a09bd2d911f903ae39d8111263a23f2057c8fd015e4c7c39d40af81d6020c0408137283602bc597413780fe020c04080af123103ae03f80eb17a21c048e990f681d7133c47e800100ba020c04086ef1052140487b874f0dee2fd40c5931f114902be42690f681570004417407f80ba020c042800b00fe22e462e874b0e9e440437b8bd1126a00ac6d6894280ff43dc0058087010a1d343a786f30dee319c2e888f111fa194c02e808301022fd403f88b3121e2f4440e892e80ff020c04285df00fd002e0008083010e0214422800b0bba1d343798c670ba2210c478807f9cc607d491d400b80020174041808518ba20a2004c05d113d000e33f8982800323f402e80a100fe0004005800900060c4404180870102021469e8ea11f0a40640c982ad207a0cbc07540018012002c057834f0eda020c043808100022264195831b1f163aac3a6819103261bcc2f9894d18ce256a000c0030012002c057834f0eda18d404180870102021462e832f0e3e3e2c80f8eab102606440c9818f1e0e3edc00090690d36139c31d81ee8003020c0428c5d0e3e204c0008c1511150006041808518ba1c7c3a5872b065e05ec32480ab000204dc0b4854108be0b8a09bc67b0ba61f1a057c083118222b443991ef0e3e204c671407f80061c3c429400b8012000c057800301060214005942b10a5002e00585130106021403f400b800600240058085026e020ca15413781060214429886f00ff191c911400b8012000c03f81370016146c431400b80fe002c47880830102021418e874d03321bcc09e89350bae319c13392cb125d04f6001800900fe146c09bc083010a24f4460886f063a1c7c3a4875912b6175c1af85410cf5) (ReplayFast.packedGroup 6 0x427471983490d4e0dec66580d32102035435d40bd8056176c093800d099a248438880bd0a6a17f465286c7280902f69a38127099a05a4194815d017a182c15b86c70e8a431c556415d99fe182a093d17b0c1504962f0829b0b8d03361d08482801b0034652409581721a4a006c15d0bb64f4c006948d074631bc26083f4801b003404a85db02ba033433a946f00234f4c093856b00210036092800c802347b400884d4801b176c053800d02f1029e3f680ed10761342006c02b02ba07842ed937727a61034928800d04c602543c480a70372113c0a98e7911e9029e287845309e6367c43a81910d8e05ac9244095819a176c04a8327116102562ed937703c24f4c873800d02ba029c04a8c570d61025600e838110f2413c82b8f051d4e342420c843d0129098e42d83c111fe318400e400d8bb6003412dc3811cf21342006c5db27a607844908777001a126c26a84d119aa103c57f84f70dcd003612d892103c219d40ae800d003a47b423a94870c6e11bc30983a9019a00ac18a8199231645ec1a487e501a615148758baf11f50036237800c84b703340f0815d005631a40aa8315231645ec17791a483c30574010400d8c6e00320aec657019a196405c8621294e00ac2ed93d30b1a1ddc0ae81df8cae19445ad8659062a39a40ef90030d42020e041905e82bb1884a5386570bb64f4c3bb858d0a761944066865901722d6c6b388b10a8a00bc0f08315258a31ac0ef40cd819a0e8c0ae862111be176c0ae86210b1a195c06681f507464544328863b0c6e472c30185e10b8e136443c867508ea1ffc305415d819a05742ed82cf074223dc1318507116211cc400825b180a05bc19f860a84c7176c47b8263068e2c142e1860284c7033401588f702ba0e841d486370a6a13d42fd85330382093c8f6856b0fca047c3da415d8746176c33a86370c5a18c413c845708e20e1c237858d11ee1dc418188df0cea05740aa83630b4613d212dc5db25560d941df40cd8bb60b3c066850708a621d45848ba5085907fe02a824e819b07fc2fd88f7019a0d1c19f8ca4819b23dc32e802b019a45942e785db04b613d487581ff0bf614cc0e088f70bc219d431b8d0b04c64dac0fa8bb5229e3b5c26a849b061618b4424847d0946130c2e3842325a9098e2ed8b8d09a1096e2ed862109a9093e33a933283ff46ec31085210a6a0d1c47b802b0bb643ac0ff40cd819a03441a285fd1c7d093689c94790039090e073822a847f18dc335423792ce203c4e4422da1de4d8c16840138aae086424a80a480030004009422b80021efa113c001072107e6000912e83df000435c41cf800234320acc0010d49043600086e4821300043d440f3886a1a8c37f40d796be091450740658ace47b42b380d722ee013c827810900ca0fe206bc56701ae0fb48dd40d781e604246a5865b0ace18dc2d78cdf0b1e035c47f883281af45942ca83ef1c120f4c08485af20060b6411b8fe10ace17e45ee9409203a1fb47018ea70e2a1b1406b410981e6159c32d85b31b5215bc11583c50ace16cc950810d07da0fbc084410d8ace14642c885c51ce62d7a084c5670b66352c31b858f07fe0e9c37c87eb080a04240ac40f3839e07bc2b3801d22ee413c8dd8065809e38242c4905700ca415421792a880cb038c20c806507a616542d5837b0ed61dbc8d8928121c603cc12b846d05ee022c80e90430d663e22079c3a31a96159c31b865b19d603cc1c484cf080d03ce16c80f3021204347a3866d1f1107be1e383c520ae04a41e9857320ba0fb41f890491c12103401c80e3066241520e7c567003a0f4c2b9865b20c216cc6d4804f078e0f147049057083a04a482e83ed0a3241242c8840d007217143bd9054837f1a2c2c692f30ad62f6a0ced231045d0666a378900832707f4a32418f879e342c5f880d1017e4bda0c4caaf18862baa0b9c61d0631019e2ec8d76801f15cc348800f07a6019c0c4820d0316080c0b9418b8ca219d431a85931ce60a9c09e893105da4b249bf822c82e71a44033800f031639dc328910d02e614aa0c5c691001e0f4c423418980ce080c348800f031216a42b9820d07a6211c1de8fe8831316a403480670ae62b445108205041a0aec7ec4185882242da0c0cfe902e73fac0a883dd1bd105b60dd81bd23ad019e9dd8066827b194485b85f50b69019e0b6813d0406461c033416d82da37cc491416d8bba4ddc5534157a9164dfc12840679776333c59f4059923e045c932400f968a003c02c806727262d0a09ecbc5216d03ae5a2800f00b2019c9c98b8f27662d6c5c985d51b4d016602c8af5027a03ac01581570c4219448dd94a728662e249a39313072a06745b54157a24e2d0a09ed393124d03ae01585b10bb603ac4eb939316b60c547698a7e826f1d442ed81f1055e0b0430240eb8ea2176c9bb8bdb0275016609b80eb11ee176c9bb8ca3118a016412382b7271228944078b9280b3197409e802b0b6201642ae9127027f2d6c4db8b6b2866192c08b86ab0f1a2c8a02cc5db0c6e19d402c91ec827b00ac310865123da529c5c489b703ea0a345b5413792424bf458885e1153e2c4c41689f6801f003c03bc0770257120400e411b88ba18dc3a3869c81d7176c9bb8ca31aa609a203bc46b1679003e007803f931207d400e8b3c801f003c3dc8bbb084e07d400f8a05187e)) (q (ReplayFast.packedGroup 6 0x2e406a8921001a00ac04280dd00d20ca4015801d00a20e542ed8b7501aa2484053800d02d201e489c878f21e2046452089d5010e29ca08cc21f20060c542d2939318864cc44fa407981ba192c0348329014e007405c8051072a01e42ed8b7501aa2484006873f0eb21dcc3cc81192232046c2d29393024e28f452083bd11460fa42a38fc2824f0d749ac82b70472274208dc9df26b2293208cc7c30e7e037432580690652029c00e80b9005644645438563151200ac9c98a5125fa178413240dd80d20ca4053801d017200ac028839500f20354490800d02d22d6c4ac93930946037439f8759023229249ac89da823305a4327811902360b8208cc35d26b222fc24f8a1881bb44e43c790f112c1021e15d85d7218d01a6015800d014e248406a801d00d201441ca80790bb62dd405c8085099e05a404386511cee25642d2939323ae08540a785130232049c0ae816b01ba29548828a7281bb206406e416b93b6206454a415d82ba05ac1958b7882d727f440c8b2682bb310c19588571bd63e8c0e68efa824f049c0ae89171fe905766218aab08862a8a093ca3d231a292208cd1170bc205a408c811b1492273c4168a4a8237087c55489eb158e3c249984119a3ae144c0b4811902360aec0fe93310e621e5c3eb8a55152a228c539411b93fe28cc62189dc8233206406e821f06562de44fe40dd93aa110c9d8408781720c545ad90432006228417c821f10322932042c4a312b20c540ae900280d301a4053801d017201442ed8b751242003401586750c6e2ed48a785870712077c2b880b480d3007401585db23da188429a84f50bfa43ac464401d80d2176c9bb8ca3014e231447b805102d64944069800d0056180c2f08ca528d224843d98127072a035400e8b5b0b96021406e8883041614bc04381c481bb00ac2ed80a71242035403c8051072a049c08c93770f66328c462816b001a329447b925101a6007430185e116b6172c04281a309460e9c8e3839f06b205a434880eb28660d5c3c6879522221c6c06e85130d42137408d816106aa10fc998820104fd03760e281490106400a042c4a30d22057c67481bd09ea16b41b480dd010a100c9c580ea803b05ac2518921014e108c00e81f525a905ae08c85db26ee248403c8c8882bb2d6c201821f14e90466006802b16e61334028807901aa003408c412780d224842ed83d30c8601e4006802b099a1d1208cd14d1fdd01fe9bb80d30b861814153853480a301fc2ed84d11abe13545da87e500a218dc316862103fe4ddc053800d00560464303811d0fbe239a08ecda109e9046603f85db09a2357c26a8bb50fca014431b862d0c4207fc08c832327da05e47098c268233176c268802b09aa188403f8bb50c6e18b40ff8079014e00342889487194a0d941b4903109e9042635e8108816325ac08c899080ff176c26a862126ee51a449084d1229e31bc6af8bb50fca014431b862d03fe15740fa8079014e00340158ca50c060fe424d82b70bc2335403f84f508024fa419481bb067e02f408c8a3d14a235f44b5407f8c06178415b80b1023a05e40af807e823b02f45278119843e192c16987370e621bc439e8118817b26445838b1b248e2aa203fc07f023a02f440789fc823b203c4f040bd90ae20644e8407f94aa2c9c42b8aaa80f3176c03c84d50c4202f203cc5db24a2329430180ef0bf60b2c46288f7023a01e403f8369010901e62ed9251194a03bc165811d0c061a842fd88c511ee1b1c44b83590bc2003470380791242049c0a2814b038a057c33281291f923c4c12c81d51d81049e2ed9251194a03bc165811d0c42003418486030bf6231444b8e0700f200ac3ed85b902ee09ac25a905c823b32942ed92510c0617ec07782cb014e231447b86c71cf20fbc1cf85e1009a0adc70380d51242003401584f50416070408d91ed003a4d5c3da87e516b6052c08e9003046e172c40f8402823719d45da811a817b19d431b84d109aa18b436d40798bb600ac26683f300f2510c26840a7a5b2029c32c85db01aa2dd405e81258696306c95240bd82ba049c2ed9377069202f4363860a817b176c0ae816b001a02f48a78bc102ba05ac05e81f50bb6180c32c802b06fa1c440068b730b0e498c09240bd8bb6180c0ae81270cb24ddc8f690c9017905ae093802b06fa003431b816a824f035400a80b71abe01f409391ec82bb03540158659001a0854095815d0322176c12b9377183906462ed86031242176c9bb8ca519f20aa20aec2bf0dfa408a06ac5db0dae24845ed40a79242176c29286370056003449084cd02ba05ac32c86750bb6095c1c69377069250ec1a58ca50c061b1c23283f9074e029c09580d511f6093c5d740a792421964006802b099a176c0ae82572876180c2f0834b194a029c31b816b0c0e06440a7817902be04ac3324191860e24dc0a193ec82d70d2432c8675116a3eb4816830d0c7e14dc2f2415d9242176c0128d5f17b613448f683f3024f18bc181819881ab2484093812b268e0352093d3930bb6275c04a40d58c6e18c431186750bb618b42c68d5f12420e3422d91bb0ee20e54223800d00560d2406a83290696329415b86c707fa128c0b490c718da2b2a06ad20310f605140a483fc817b248400685db005619d431b85730e2231542668b73024e02f400e80b9176a3b5c86e86db2122) (q (ReplayFast.packedGroup 6 0x442ef8659254a008c1a5803300fd00ee01580aa80670b1c65240238006020c16c80110056094c00a8027016e031405a802300fa00ec019874504b2232a019c08f0112022c2668479009e00cc0a48713230215fc2228547107d00ee01380c5016a00ac9b581f50936235446584ad24c5008e0018027018a02d43a88023002a06740158a9f011e022c04182d90022177c129803b26d61464316862f0c4210041fa83d3094607d406180c128760ca41a9869101d647549318e2c80770f4c04780890046023404583a3057e1b4401d83f30066013e82b819f02ce151c82f403382a205240658413088a25cc07180330d8a1b348cf86dd00ea15b201dd01321223b048118f95214a3f2484e8f1301b200ec14b81dd036203dc4ec4003810600443a8802b0bbe18dc2b3916525e642dc095865b0a760e540fa800322ee16cc61c83ef07da17dca4692a9009e03740328631102a022c200404f8bbe52341e9802b04a605ec35f8089057e4faa001ca9f0bbe1d44008808300be196c2b385f925e6459431b804f05d20bb404a83d307be523406780e11cfe000a070c8890c660e2472b813501e1033e54f8083025600ac00890b725e607d48b283950bbe159c29d865b0ea218dc1298065143a037455e8da919a22ec43048cef056e03844898b82812b017c17982ed05d24bcc02785670bf209440fa9165072a14ec32d812b216e0b6401586370146019450e87f70c6e2fbc319838720ea40947ae8e351e2a0a640d980f500e607bc20a87d324ea424c20f909e80cb03e456082bf02d5017e2b3853b0cb617e409590b725e645942ca802b0c6e019461c804f20be287402f904305ee0d4c06080f880bf382402f905f0f7a01cc1139061049221e2041ca9f062a02e404a8a9f002242dc0808082817b2bdc939840081072a7c18a80b900221d4401592f3124a08c431686210ad2400c04a84f50f2606ec57b8082812b0d3c43e40118ea202f406780c1015a00c4008802b0bbe14c433b80f326820254104925d0c6e159c32980f881e704ac01580ad0a6202f40608a9f0ea2070c00885df0c6e03cc2b3853b01f2196c14740f3815a02f42ef80cf24b902f6056802b0bbe24a429c40ad924204dc01885df015a02f4144828326ee0fea05ec5df286202b409b8031153e00ac2ef8287017a03cc3fd853281e700c4a43867500222a7c31b84e50c6619643288100817b177c09b8031050e0b1c0fa80ad0ea22f6c0088a9f005618842c3937700fe14cc04580231ace016c6fc80bd1aba4b6415f80f324c6212a079c17f02921f5205ec0231bf202f2065ce491b763b743b08ef2817b18dc33a838d0056382c079830b02024e4c096882a815b1d442ef8bdb0062521c0088a9f0182033c29781c10386049405c80950412505c05685690f6a1a4c4ac814f1ced02b63a88675153e00ac31b85190f66077c353863327e2032c08e8510812b070405d87510bbe24942688b650ad204e45ca81950f6900c62ef80ad124a18840158a9f0d1a4bcc31681070ad21f840df8325002220243e280f3056e0b1c13d813b034614bc0de81250062381c04a4031953e02e401892c91b4a0c5443c8afe806300ac2ef84d1124a15749798a9f04a602549c980c7279a34ec018854b06aa10fc05e827f065625c44b5878112ed04ee9bb8b8700fd041e92e80cf0ff61542056c5df1b0500462ef862f0b1a02b40084101817205e2008c15b02ee04040ad81770022177c9bb81c1050904063a8862f0bbe1564490822f26ee2a7c70388df02760c5408340118c5e14640ad81771242177c31293770f66521c2c6862b0056094c0808153002211040ca817b045a4b645b984cd0e8a4faa0a9c62f0a32521c015815302aa11d42668311045902f65bc8d2712d602f410f900682031d442ef8559124208bc9bb8a9f02764e4c42083150202054a0bbc62f02b6177c9bb8519072a16340fa853b0056009c06085331ace016c1d6802b27260afc931816b922a2ffc425415b8056377c015853115ae177c317858d03ea14ec28c86250c562a7c0bb81071ce2056c0f287d90af632c49e9800310f205aa0adc02b02b6054c23c823f01f61332083c62f0bbe210408081070dc505de3128a9f02ee449c40a831482ef18bc28c86251ce205dc188910d098608b20bbc5df0c5e14ec54f802b00060c54175857b27a605da0c3c02b08d214420bccb5b1cd20c543394177899a350a0b5cb7324c6086a0aecb4d16be2bfc1968b62824f266428d89a2824b1964092411b8c8a12f208cc52f25490386015824b26e503760fa8989153e00ac06e8b4517062734070818681bb00ac54f85e103ea03744c389b7137a0cbc169851727ca1cc206eca9f005603745b58b8903da2b5206ec1f5153e03743e68ab081bb00ac54f85e103ea045c16b87310e7242e437d8425072a459450e85f081ab1eac1578019232a1a7a001c509064a000a057cc3f0019021e19987230e361b041ae82d3046a43d2042c7fb17e5019e2ed825b00d2236c2ed825b17de019c03c85870e66176c12d8069031e275c015817b0a1e1424737853110f246043a28305084206dc0a4814f04a6231c2bf80af053a087c2228547048501e62ed825b00d2063c24d88da80d3063c01580690a1214c483a8b79006901a613780678bb631dc5f54051840a019a00ec0a7003a) (ReplayFast.packedGroup 6 0x16600f8067262201646bb8b8f0baa2e4a033c01f056a01664db92f316b6037c5a28b930ac604fc001c003001900be02c8b43005e2d1431e83d92395016618784af16864c84264802100b2019c037881f136101be991802116cd019e99181690626019c5358e7316d2154c50983210101019e02c800f168a4c8c0b483132712017499084a3072e019c1018bfe80cf16f473989b280b34c8c0b4938900ba26bc02c8b2e80bf2d5c73d8b6080731b7c364810d03f2018c16f403793f600dc033805f10fe00e202fc05f006e186430a806f26762fb400d90ca80df019c01b8d0b007300e46b7406780be00dc02e806717da03bc73c807d1aca006c1e68d6f07ae3bbc6c8406780be00dc30c86150b664bac5f680ef00fa006c074405f806e017c1db806f00ba18dc31a863907560f94266853d1af6361c3aa8d6480bf00dc02e86370c720eac161403980ba18dc31c8d8707aa3b7a01bc03707a61a14343868300720b646a4806702a2053c0a48bed198e184425940398072017c2638bf880bf017c1ca83f91dde0fd202fc6390c8218dc3d78d710cc21fa43c7805f010618e431b87af1ae2190433087e90f1e017c0b48904810718e401986370f5e1a0c1108b7a80bf18e40b490f1165d00e61e986850d0e18e4341861b006e00cc0948d491b22131c1f883ed029e05246638bed1b0e35942598c750072310409781a70d960b6435e8b6f06b2477c0e9817d1b2a326421890fb073100de01b805e80cf04a46c8405f8c6e18d4434405d80ce01749e2805e80ff244c909926a80bf017402f831100ba39cc033405f80ba019c9728aa100ba0084477806700ba01fc02f80750ffa05a202fca5100fe017403383d100be130c0b4939080ff01fc1484075810e19ea033cafb00ba01d403382f0810316541b540138406004a03fc02100b901e62af83390c8a087c41288310e7e1d0c38c86f109261682033c05d00ce01d60108af880cf19e46d3405f8d161a2433e805d00be15cc47780751542019c4f98205223a2bf203ac05d00422be4344867d096e080c10683131fc1019e345805d0cfa1a246fa405fa6822be202ecaff00ba017c10e8573158a1fa414886b480bf2bfc02f8dc915f1017e015805d95fe01740958af880bb2bfc56287e90ae60a4435a8169119e027c21b8afa809f0cbc25c4033958a1fa489c804f123e017c01a8033158a1fa40b486b50baa267a027c033158a1fa401a805f02d2019c94f89a8806700d4027805d0066029a027cac50fd200d402f8169009e24fc033c02f00be00745978ab102521fc2027c9bf255e1ad201ac05d0256017c0b48035030a013c5988b5119922d4a027cac50fce1fa435a85d5164a2cd42af804e806b019c1928ac3005e17741a4801d00ea0e0c05f803506ea0ca415b8ac50fe61c8c44a835d156d01d60338325158617741a4801d0cea1df4034803707f63dac2698ae10e8e00d422e821110920b32034c5dd064a4f741ba406780be05a456287e9014e252202fc4af00ba2b143f4805f0692230c00e94450056143433a832507060ed4561803701a6311c04e8c1080bf019c3dd802b28364b1c35a93c925e2017c73d40678056506c5ea86b51b26307c501406582a2001202fc2031b25007600e865900bb00bc05c403b8abe158c5d4401d8076194432c8083003900ee01d865116a900ee01d86510cae2d6c0528449166d00ee3288080805f2a7c017403589ea10d429a403194520b4a017c18d153e0072010c02f264600849c4831303f6102a017d2d90bb60e4c6528021003a2faa010c021006200442ef8ca504b600bc3a8856717b62ebc01d403180421884893402f8042159c2b48587005e118c929402f804200bc65282770b0e177c97e8567153e00c42dd8d5525b201e2018c02100221884205910d153e4b640a78870805f00843138621005e329413a85f3221a00ac2618510805f008431086270ea2177c2b38bdb0aba18b401d8a9f0c6e016c01885f30c160b1c01a81f50b0e004497e80bd0bc2022c0af8963005e05bc1fd807f032e10cc11e925304b6126c52780b1191e01740c440358ea2177c26881390ccd00c6010862d0d1a00c409184ef09da00842b385df25fa3294928842f07f605b42ff40218bbe16346c192d9006a008402f8a9f0bbe163428c839503ea00ec0329393224e0e7c1a786230ca64bf4791801115ee258c03383f3055625a456684a517fd019e89383fd0cd216b2032c6770a7618dc13c8c8b21de0eb43e785650ca24bf46528085080216ec0b840358042017c01585110bbe2a7c02f92d9006a521c11287c6806b449c0c385428043177c01a8543004100d628c846911be177c4588a9f005611d423d83d112b244342ad85310caa0d3c3a288db006a41d202fc5df0a76146431b92d900be019433a8651272632a2032c02b0a32017c0b492d90bbe03ec54f858d072a00ec298834f00ce019403492fd0bc2329413b94070556057c56684a50b924e2c5a240698a320e7c1e885df0a761d44870925c80cb0f440324067a5b2132c1b3806591be2a7c1a785df0b1a182c160806703b201a202fd33f2749013e32592e6805f15a43a885df040e00bc09c84d0807700ac96c80c68067197c011c12b00072a7c0158023157a2d8c01d800316b600cc0fa8da502b900ce197811b169a493c89040238106)))) (q (q (ReplayFast.packedGroup 6 0x16d41e48079027a062c09fc139031904f62c983430c5103162fa8603018a02ac1e085dd0bb6062c06f801f027e4a62062c0c5004e17d4873860307921a24a0640ab8a9e4eeca0d813d003a00ac00f80ab0252037c2b085d501ae2f9a055d41b001e4eec055844d0a2619d404681210056007c06f85d518c902ae33a808d28364eec090800f032e0ca40b080ab189e04b20cbd3bb216e05b433a808d28360574015801f01be175400792a50256113474f419582a6372a0c8c2050251063e194818da18e049a0c4c12702ee1dfa0c3c1691aed060e08b812082ff03cc54f8325024e143c092832f0b3a3052019c023064a00ca0bec6451a6619bc40540af839202ba00fc01f16a900ee00f803a82f3007c64e400b803e002a06bc01f01ad05de00f86c282e3007c47d416f803e183a0b6c01f16b505ae00f886082cf007c448415d803e32ca022c01f0089056e00f848482af007c70b4155803e37320a9c01f1b19041600f8104827f007c34b413d803e4efa09dc01f268d04e600f9312826f007c9884135803e4c1a099c01f11fd04c600f88bc825f007c4af412d803e2cda095c01f14cd04a600f8a0e824f007c55e4125803e2d32091c01f11f1048600f89a0823b007c4de411b803e259a083c01f1435040600f8a2a81f7007c4f740f9803e28ea07bc01f10d503ce00f8b6281e3007c5d340ef803e2e0a075c01f13bd03a600f89cc81c7007c4d540e1803e2ff2001c01f0005037e00f8b5e81bb007c0538dcc81b3022c18b40cfa7c6003a063c453001d004e07282950025017e02e814f00ca1dd202ac1a1022e205a027c3a32376015434040339afe029200fcac50fd2093400f403187ca017200fc03303e600c400f81f50066485c02f87e880630d0444a80330062031c0678325158a1fa43a491390a1a013a067c895001e2b143f390b90fd244e40698945019d031e44a8033006219dc04680c70646034c0bd8ac50fe61c8c3f390b90fd244e429e8895019e2bbc1a8943f238a51dc15c82bd085206ac432822a81a72eac518881915c9033e44a8dee818f00c456287e90e9244e42868033112a031c027cb57009e2ada063c677011a0632018c031064a00cc44a8ac50fd244e43a480cf173a0b4c0fa80c7030613dc0278ad8819f2b143f48033019e07d402fc7bb00bd033e01880330306225455b889516ae2b143f4874922720c9419791db001e142402740c7806622545ce863d083648ba02fd23900bd00c60c68ac50fd244e401887e7217200cc44a92c70d6a2d5c29f8ab6806700cc0638c3f095d032e50a811901a5031e0958ac50fd244e444a8212818721d400740c189da003a05ec131001d024616c8bd71a7d021e02e915905f5020e32886751ce604f42c990b70bea0ac4176808301220f24218808681730c7c43a40b7898a4c82059c4a700b902be05782610e1102c62268de10c964422057c67904be497c38286f722021d7416b825d06c102ae08b849c8153177403b40a5815e048201bc03702ad028601b83c2813f00dc17f409d806e1da204ac0370d31024601b8da2811b00dc1da4089806e0cea043c0371805021601b8822810700dc4984081806e1ffa03cc03703d501de01b868e808f00dc319400980121b8201fc2c9284900be577825527f1004e214822a801f003c01f8ab2801f00bc00980a1001d00d6381805c801f01dc0b4802f006a017459d8b2d00422cf40078397168a0c4c2de804680ef00bc9d48012808f39cc59f4035806a00bc9c48077008e00fc521802f0026132c89383d10c462b449d28133014901de17e802e808f00fc0179389159d00fe017803f001e2d1403b804700f2024403a407980ee00bc01f800f168a004c0bd820300ce447c97a93a7043203942a081ab08520a54030822a808f01e427b804680f300fc017800f168a01dc03a8bbb007d011e017803f001e2d1403b833305b20d6400983250bba326c2a1834f224e011c1374077805e4b6452e40678666448202cc32f0a4d00fe59e8035804200be0098b43005e2d1401a80af187e00fc562920f01521abc42a8b0c807f00bc5a18013168a00d461f87b9140900be5a1803f005e016456287e90f76252a017c059007e175c3488b4300260b14017802b02d21704090402f807e01641228b43005e49e4567403f80ce00fc5a1406780b217545a18013005e1b9c0338a2d10aa4c32033cb430dce13dc0098a05064a2b143f487492272013a02cc05916862b143f98723005e2b4ca3b8a2280b32d0c56287f30e461fa43a491390026016457782b727f20904a3c887680b32acc017c0771685004e257802f00262b54033802f00b212bc56a8e4b148613240078b4507a201e45684013802612bc5a1401380420164264801307a22cfa009c08300b2392c04089b1002625c2041cb45001e2cf2040c0591c962974322832f10ae087c469817d185901be1cb805c80cf0084567405980b2019c0108b3c80cf016496c8059001e2d140338dad0e6e1cc438d91390dda42e439e8759010219ec0598169190a43d422f84c3024e087c03783d1170902066d691390eb21cc439e90b900b2003c5a280670baa29741998c8524fa316487a835f06ba10a40da829f01ca00e400985ee80df003c5a28d7d1dce4a7426183d1254e29ea02cc05900cf00bc5594059967601640fa89891685) (ReplayFast.packedGroup 6 0x429a03fc023015e03a498b800080d70114015816b0046032400591f080a70474080800b00d638ac00f81f526d501160118003001600ec077805301c500ee00185dd0046002c0448045022e0cbc0a985268023087c1ed400b8276002c0708133002203ac06788410051002e54f800301e604b401d800b024900ee28b867900fe007c01d812680ff01fc197812680ff112c0be816d25e6459407581f5072a01fc8ea890d02be044454c40af822e02ba06ad33103fa085a065c0c700d21304055843b073a02e605c800e810b301404240a381463822007c08526f2003a064c1830259011602280ee8177192461640b981fe301466e8cac80ff000c09380f301721a24197806d0a1e04b4225850d024a05f40b68e6303ea191c03f40b9803e056c27b80b7815a35da047c08f0109026e0c882d28113008c88d4045822e03a200bc045016e153c0968117002e011405b81208107056436740458a9e005c3af802b153e007c0b5816f0bb201148c38584802f0c8c08889f1210a005c1b982471a5e020c04d83bb2229020e191811113e22a7c842801706e6091c8e38003061a457200bc50d0646066c0de8d2f067e020c1648a9f13e2471c00b8088816301a406040ad8406007a055c0c700d211fa051c0a320ad029e28f851501e1029627c8124813b146c04e941480bb0f5402e40a387ba0172050c3e300b901c6038805c80e701cc02e409f877a017204ec4ab00b90256258805c8113133c85e400f89de003a042c4f3001d020e291800e80db142400740698a0e003a032c505001d016e33b800e808f0084052403b894a0aca000c4ff000100de001925c8053000c05140278f6e1c8c90a4025800603ca011c15702ba0fdc09a401d8236072407d4015852604a2006c12700422ada001c00d0cb24e04001800d0cb2008c06f801d003d000e00a85dd0c0a037c036816d0ac6000c007800d0156009c19492a50a2604e401280bb005203540a98161016100a6055800301be005400681390046007c2ea83490cb219d461f80371aee07d443b4027800602ac09c800d11c2037c011801f0baa049c3ce8188804b17749bb8003015614ca011c0150006003c00680a700224a941948025001a029c00892a506960d242ed81f1002a01a401140259b1616dc1f58152802b000c007800d00da0adc00a85db0042029c0088a9f26ee05b406f82c7254a158c1948a1502620d74226864b0d561d5a00ec01d02510056055801502d2032c06f860d003d005600a800d0cb202ac33a8cb900064e0400f80df026e183200ac0cb003e000c00686590156037c0128015068640b40d7816b026e4a6200ac00d01960374001800f015605ac0b884f91aed000e00683490cb201b433a8801002a114c2838d67019202ec014800300761b1c19f82c7010a02741938027062219643d2845302d63204479805d0e220602001c00d0042029c02d80028077291c0068659069219d400a845300da027401d8507008e0c7c05c84f30876050c1c58301029633f2023c00d0cb20d2433a801508a601b404e8d67019202ec3d280890a0e32041d88065120100ee0068659002a00a440080ab06861a8c607840d2192025417380ac805318240068659002a359c30185db0bba1a2c29a80c90176141c2298801069201b433a86c701da027c01382e7008e0cdc9a18088802b003432c8801015605a400a85d30106032405d80cb00520adc300833f031e14d2014c609002a176c03680cb02da00ec0068083019217742e98659015619d42f081191a163c8c1078459014201ec01440a181b2028208cc01f015605a408c839502d61e0a08cccfd01b203de1fa82fb00b9036603d84cc8197003432c93808193196440083490195020e2ed85dd001a19649c0802581be007c00e80f6802b003432c8801069201b4301860b004a029c00a80830a5e1b1c06490290492006401683b319f9032600680250156029c06480dd02d6061a064c00d0cb2182c01280a7002a2004041852f06921b1c1888026818b28a46bb4083801a196401280a701563eb495280ad05da020a056c20d081605c40b580c88107182c00683490cb2200400a92a506961b1c012800d014e009c188800d014e08340558fad175e05c2013c20d1db500560068659004a0854053860b0c0620040368015004e02d41d98cfd010602b47d6946e815b1a8c0a880d8804b182c301800d0cb220041a4806d018a022c0128015004e023c11780b5023213c427980ad0d4621ec90183b30292020a08cc68d0a122b0c075c0210045031616386591002285408c83fa810f136402e402980da17ec014408387ea021a014cc890f0e0172006c00d0ca2449c0068651221a0034261800d0ca2102c8868021075601b4423815119f9007610282d30e6e1cc437991d307cd0036036816d025600a47698315153e04a499887370e621bb439e8ff7195e007c194800d01be00746ac882c805304ac036816d01563f9c2338233046232fc014802d0a6a162c06f8c87003a11cc0af85990326215c61f824713c501e60fe8ed301d501b62d4865700f2449c03680df12420adc0b5813c80f30adc0c290b7018a248403c852d07f6020c0b580df027b07440944079818a0adc2c98329030a02ac9d985d300f20cfc041813e80f342dc9d9868b0ba6164c15b83290cae17d405586750862)) (q (ReplayFast.packedGroup 6 0xcc4d34035806625ba010c01d15ca229c56c4019800e4ba400392d9000e007401e900300c6006401080d1017e2e34702803520960edc218843320a24164969829f179a40fc0238fff00e601c48138bb90e660b2c36780971d4500d600c8021017e2e340514021800e0084003803d2006018c00c801f0986325c269820d208e439c129904b006a0ddc0a3814d21b6012c7a08f011d463ec410880f50086289c0eb8082808f06a47d8403d800e0064739800725b239a200cc00700423f742c08fdd003e094c00c9027007a3a8c140823b1c0a051c0a68f411e023ec454082d903d220da01ed0db0476381200cc007003e350400c8ea321b609f413d857520060a9403b8e73045e0dc4016800e8033001c1298fdd003e00f473982c70582011c0a3814d1cf201f47a08f011f62411c00c801b01ea289c11783cd0d9e400c8258377039d011e003801f098615d4801822f005a399c007401590da01a406380470012012405580cb0876047c00a403b800e01a4063843b073a0f442cf838b007501262618006808f001c06393a4808b13240034015a616005201fd207000d00ce0018007003a2ac40198b2f039200c40108b3104062b348904033800e007401893bb00662b3400393bb14ee00fc65793c516f900fe003873f227236b40108b30806f4f140034033806600740038ab10aae147c032851309921552019ca5b00634b6400340258c1a29ca00ec0070626001c0108025006646bc01880070ebe00742c1801d00a900ce1018031a35e08347f0402f80de040a015c3cb006900a628a851f169d0096003830f095246bc0108e73197e083476d8007064612a4187802500064c8486d814d0fbe15e2012d389000d008e7398006803b4c8c003400f879a00d2005c00700d2142c4ac886d221a19543298623219a4c8400e800b028a02641a78024801700a4003910d0c46003c005801d0042433428787cb0422008a014c029000d003e00386892642003c015807b24a22322015c007001e00a688686530d12180c1fe84331911003e003910d0ca61a245f8800f0d123b3407b402787a2001a011c6890016008c6bc860a80471a34344828b003a008c73c800e8047001c34481ad003a0f44034850b000621b4990839d00462f343018f2307fa05140124023800e0f44011402584b2001c001932101fa1cd2011c689006d007e8668006803b001c23e90cd221a194c5e9814b010d002e1d2801d08fa0124005401d809a003e003910d0ca6021a005c057006100260108007800e0024019800a800f001c09380090056000c0798129001e007400f8007024a05dc09080270139007e00580690012529c6d28569005e103a00ec00f001601a4063801d008e002200ec08b011d003e09d800f0012002c001802b025e029c023844d18ca03a2007cb59001200ac0524009803a0024007800b000605fa00ec00301e6001c0938009001e002c0bd801d065e008c00f80df0ac2191c22683348047003c004800b02f6147c00ec05b0329003e012800f000e51fc09340178c8e1a6c289851f0179003e00380090006007c00580fb01f2003c42a8100801f305440591390135002600381270242000c079800b022a0cbc4098647182a1a6c0928513189d001e0018a9f0252001c00b80df0056007c2b085d91b11001e0078007008a008c05b4007953e003c0b5801f01be15840bd8045007e03cc091812501ae02dc0048647266207440c980d502e602942f485e70e6e1cc435580db067a1bcc228800711a1003e007800b153e523c0148023003a011654f813a807f2a7c094401580d20212007ca9f002a002c007803f1abe013c022847900bd011600a800b007e357c007804f000b021c0a58004807f00540058da50bb603341e6816d007e027c0b3830d1fb500fe00580151b4a176c4eb80cd079a05b401f8079013e3f6a01fc00b002a369401585db13ae000c00780cd079a052c0a0814f007e01a4022403f814e21b401f40458bb6016c0408716807f05b44eb812b013e169a007c045002a000c00585db00a60e8c1d491ed0ad600fc151807d001d011600a800b0006014c1d183a903ce495446f800f802a002c00185db00a60e8c014860b17de002c2ed93d30056011403480c7001e02046b140538016176c015936b0186078c022c0a710da035c812403b818e02c200aca9f02da055400f8a9f002900be03480c701710076a3e8128801700bc01d81fd003a2a7c080800301f205ac2ed816900164e4201dc02f02d2002c6bb402f825a037c001802b015a007400b82d70e62007c2b080f30892191c355401d824e011401d801d001605a43fc91d30d6a1d640018d7700a603bc017810680a705a40058d770d6e1bec3fc91d30d6a1d6400190f1094a05e401780f08077002c093804502d2000c2ee803b064a014c0978d770a4e07d41948105015a1d4401491ed25e6095c5fb8c071081014e197879c807704b401d8126808b04b400e800b008a1c6c015801f0cf6008c27d805b011a04a43b380de808b00ac6d6801e803b049c0968003003a002c02285dd064a014c0b4805901e5014e015801f1a4a01ba022c01d00160114029801f00de349400581690189014e0158170808b13fc1ca8d7703ea4dac0b5401d872a0114096806b00a60074011800300161ad4405807e803b000c07c816f003a) (q (ReplayFast.packedGroup 6 0x2d74018800a801b00040238007001e001c004800d000200c40088021011201fc53140118062004400480010086001c0138a8c80230024006851b0aad002e004800a801f000c5ae400b97320084542400580120032000c009000600140058031015a000c000800d003a005a005c013004e01140018011001e004c0138033005621b4014800a800b00140378013004e128c0088015001e00b41ab4015802a004c00680210062006a00ac013004e000c00a804500710056028860d147100160018005002a37cc00f4005801a0014011802f006e0aec97a80188047004c0138011001a0114007803b0a2e155c00cc03100450016006801300fe0084018809700720012009c003000e2d74018800d003a004c0008017a672447c11a949e802700c40068021000e298a008c00d000e004400180310026005c01a8019000e25dc01089c6800b0014012403b800a2cba01cc00502d100de00281a0806b00146d84033800a0eaa017c005142d008e0028a6e803f00145c04015800a2cc2009c005006200cc00a80130069005e008800d00fe025c00b4019822e00ba008c005007a003401880110006000448f801f0e62006485c801d24f900060038a8d00022a4a00fc4490225004601889750022004e00f8012802f00140378169000614a430689cb006200844bc400d801a001c0238058801b003400280570046021400b4023800a0eac02b807100de008c27d800f041a023c7f24023800a015c011807100de43c4016c7950e3636b2011c005016601c200bc037000a01c403780070a5201da006c00500ae01c4037816900ca025403185d512a2017c0068223009900360028071001e080c3e04007800e005c00640078012001a008c0031385001e01880170046001c0088a608047005c0018b5680230ccc0084017800a1e6c0388017000e1914101926a802f1e6c00280031671003e02d800e802b001401989ac8017420c85180a11c6900160018031000a005429e800b10da031c04580ca8017001400a8055012201ec15540058092002c040862300fe001423f40158122153c02a845f002a0124011802d007205840b18165169e147c00b90711f7a41b4405913905a60b5402086e9094100e67c68f8f0636147c246848f0e96442c545402d8016057c24e8111007d008e05e80ab02be044424e40218406008c88f401d803a1784016807f004e00dc04484a3009205a4010803902d201c4037844921e21e5437d878f0e361ab489185610096043c0274021805a00dc013804902d2128c348801d0bc200e4030807900e217a42f3809b00a61a44662802104e225940d380e7021245ba01cc0750ba6180a016c02d000e2d42016c00700b20074011c333000e36b410185570e62019c97a84290e7a06ac14a80e5007237cc2f7401d800e00745468001951e00dc5418027009229bc4dd8000803b001c531801b806e009c0248169040635dc94c85d3150e351495840078062001c2f185950bc2008c016930f003600245c5860302d2174c2a68a8e803702bc044861f0086006c005803b003a01a428f872e805b00b402e4069801208342ee81a5015100b6021800b0112188c23f802d21d201aa02ec0090b2a0174036806904062a3a036c0430012134c44780f680bb010c118809301ed008e00480070b2a1a442f0805d00aa008c106870d1fd2029c7f140238d2201542f0859500ba008c2ee89d7065e042a035c07b010e002c9e840699fa2166c7f4405d879e2fc430485dd0119008e0188073000f087c035805d00d61914003802300e201bc2af80b3089216fc33c857c804701ac003855f0c8a165404f85a10f861f2438c86c1088e11341728069091202940249090800f01ac2af83390c8a0b8439f87430d821c6437888130b4247e424b844d0892121c01180711eb6001c055406b8bc601ac199943d0bc617ac2f685e1043e01ac199855727ce02ec39f872b035644e43a4875b05a60d740fb82b7057a002452c88650e420c62035c00900f10186004806a80bb0ccc32282e11a8a1cfa01fc03f08fd001e0a08006805b052c003402b82a2001a011c08300f62cba009c05f0026019c9d382d30432447c97a81c70396150428e873100c20a540868d770e7a1b7c95793e70bdd007e101899a8027019c9d38219223e4bd40d580610025006e003804900160fbc0ba401980de2d5a003c031000d003e03680a2800f008c00f80430032002400d84d3003e0024003800e803700640048edb046608c4068802d0f9600aa00cc01f0092010c00483ab0032000c058807d00360f3402a805c8163006405f915d079e0176048903900ba40ea057c231046600b460540a5876e1f74060409181220294534401d8862002c05a87b308aa10ea006c01d0019024600e8090815b007406940a7803a3532003c3af000d029600e8bd68147326c003409da5a2001a04dc01d03b5026600e81d8812f4f1c003408f803a08a2046c01d2315022e9d280068113449c0034087a282001a042c01d1a35020e262800681034434003407f8ca6001a03dc4bf000d01e600e8ae280ef00744c24073803a28fa038c01d156101ae00e88ae80cb007455a4063803a2aea02fc01d12fd016600e8ab880af007455b4055803a0d3a029c01d15b1013e00e8adc809b00744f1404b803a27b2023ce3d000d010e2658006807b) (ReplayFast.packedGroup 1 0x140008047000e0024000800b00062d743238083013a007437a82b7013246aa005c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33696 : (runProg 6 (evenMask 217) (s33696,get4 s33696 0) p33696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h43 h52 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s33696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨(R u26 (R u20 Z878 20) 26),Z5256,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1871,(R Z6044 u80 80),Z1871,Z1871⟩,⟨(R u120 Z2908 120),(R Z6840 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R (R Z7813 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5487,Z1123,Z1123⟩,⟨Z2186,Z6242,Z2186,Z2186⟩,⟨(R u126 Z3199 126),(R (R (R Z6944 u52 52) u80 80) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4550 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5662 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u62 Z2364 62),(R (R Z6444 u52 52) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,(R (R Z7132 u28 28) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z657,Z4981,Z657,Z657⟩,⟨(R u1 Z1678 1),(R Z5785 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6674 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3670,(R (R Z7341 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R (R Z7671 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z928,Z5287,Z928,Z928⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6866,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R (R Z4428 u38 38) u102 102),(R (R (R Z7844 u52 52) u104 104) u116 116),Z294⟩,⟨(R u7 Z1149 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2213 43),(R Z6296 u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3254,(R Z6995 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z473,Z4630,Z473,Z473⟩,⟨(R u126 Z1541 126),Z5692,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,⟨Z3519,(R Z7195 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5010 u38 38) u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1746,Z5846,Z1746,Z1746⟩,⟨(R Z2637 u52 52),(R Z6716 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3735,(R Z7412 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R Z7738 u28 28),(R u1 Z43 1)⟩,⟨Z1023,Z5433,Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u56 56),Z6148,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6891 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4467,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5609,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2283 76),(R Z6336 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3339,(R (R Z7032 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z575 76),(R Z4678 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1585,(R (R (R Z5728 u38 38) u102 102) u117 117),Z1585,Z1585⟩,⟨Z2458,(R (R Z6552 u28 28) u104 104),Z2458,Z2458⟩,⟨Z3575,(R (R Z7252 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1782 43),(R Z5972 u80 80),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2729,Z6753,Z2729,Z2729⟩,⟨Z3782,(R Z7471 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R Z5458 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2145,(R Z6196 u28 28),Z2145,Z2145⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6924,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4522 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5637,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2320 u61 61),Z6386,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3386,(R Z7069 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u29 Z609 29),(R (R Z4926 u38 38) u102 102),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5749 u38 38) u102 102) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6610 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7294 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z5235,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z6010 u104 104),Z1829,Z1829⟩,⟨Z2825,Z6795,Z2825,Z2825⟩,⟨Z3840,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,Z7614,(R u1 Z12 1)⟩,⟨Z909,(R (R Z5262 u38 38) u102 102),Z909,Z909⟩,⟨(R Z1894 u38 38),Z6056,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R (R Z7821 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,Z5492,Z1127,Z1127⟩,⟨(R u43 Z2193 43),(R Z6254 u28 28),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R u126 Z3207 126),Z6965,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4559,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5668 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2384 126),(R Z6456 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R (R Z7150 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z676 u30 30),Z4990,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2605,Z2605⟩,⟨Z3692,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R Z7694 u28 28),(R u65 Z31 65)⟩,⟨Z958,Z5292,Z958,Z958⟩,⟨(R u7 Z1997 7),Z6108,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R (R Z6872 u52 52) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4439,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),Z5593,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2245 43),(R Z6308 u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3260 u128 128),Z7002,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z484,Z4646,Z484,Z484⟩,⟨Z1553,(R Z5703 u117 117),Z1553,Z1553⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,⟨Z3527,Z7202,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R Z5017 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,(R Z5858 u117 117),Z1758,Z1758⟩,⟨Z2652,(R Z6726 u104 104),Z2652,Z2652⟩,⟨Z3754,(R Z7420 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z1046,Z5438,Z1046,Z1046⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6162 u52 52) u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3031 57),(R (R Z6899 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R Z5613 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2287 76),(R (R (R Z6344 u52 52) u80 80) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,(R (R Z7051 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z582 76),Z4688,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1597,(R (R Z5733 u38 38) u102 102),Z1597,Z1597⟩,⟨Z2472,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2472,Z2472⟩,⟨Z3591,Z7258,Z3591,Z3591⟩⟩,⟨⟨Z774,(R Z5052 u117 117),Z774,Z774⟩,⟨(R Z1813 u107 107),Z5980,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2740 u61 61),(R (R Z6762 u52 52) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3792,(R (R (R Z7484 u52 52) u80 80) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4234,Z7784,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5463 u38 38) u102 102),Z1103,Z1103⟩,⟨(R Z2159 u58 58),Z6212,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3107,Z6928,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4527 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,Z5645,Z1369,Z1369⟩,⟨Z2336,(R (R Z6396 u52 52) u116 116),Z2336,Z2336⟩,⟨Z3413,(R Z7074 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z626,Z4953,Z626,Z626⟩,⟨Z1643,Z5763,Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z6634 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7299 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),Z5241,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),Z6018,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2840,(R (R Z6804 u52 52) u116 116),Z2840,Z2840⟩,⟨Z3859,(R (R Z7550 u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z7627,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5267 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6070,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z6854 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4354 u117 117),(R (R Z7828 u52 52) u116 116),Z247⟩,⟨(R u7 Z1135 7),Z5497,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2198 43),Z6272,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3211,Z6973,Z3211,Z3211⟩⟩,⟨⟨Z440,Z4570,Z440,Z440⟩,⟨(R u76 Z1430 76),Z5682,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2396 u102 102),(R Z6476 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3472,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z686,Z4997,Z686,Z686⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R (R Z6694 u52 52) u116 116),Z2611,Z2611⟩,⟨Z3710,(R (R Z7381 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4080 u38 38) u102 102),(R (R (R Z7725 u52 52) u104 104) u116 116),Z35⟩,⟨(R Z967 u84 84),Z5302,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z6120,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4446,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5598 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R Z6316 u80 80),Z2253,Z2253⟩,⟨Z3319,(R (R Z7020 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u43 Z512 43),Z4654,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1558,(R (R Z5711 u38 38) u102 102),Z1558,Z1558⟩,⟨(R Z2448 u107 107),(R Z6534 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨(R Z2660 u116 116),Z6734,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3760,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R (R Z7754 u28 28) u104 104),(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5447,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6176 u80 80),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z3045 121),(R (R Z6915 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4498 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5627,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2297,(R Z6362 u28 28),Z2297,Z2297⟩,⟨Z3373,(R Z7058 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z592 76),Z4706,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1602 u93 93),(R (R Z5738 u38 38) u102 102),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2480 u64 64),Z6580,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3596,Z7275,Z3596,Z3596⟩⟩,⟨⟨(R Z781 u12 12),Z5210,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1817 u107 107),Z5988,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2745 u61 61),(R Z6779 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3809,(R (R Z7499 u52 52) u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4318,Z7791,(R u20 Z157 20)⟩,⟨Z1110,Z5468,Z1110,Z1110⟩,⟨Z2167,Z6220,Z2167,Z2167⟩,⟨(R Z3121 u116 116),(R Z6933 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4535 u38 38) u102 102),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1374,Z5652,Z1374,Z1374⟩,⟨Z2345,(R Z6412 u28 28),Z2345,Z2345⟩,⟨Z3425,(R Z7079 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),Z4958,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5770 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2556 u117 117),(R (R Z6648 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,(R (R (R Z7305 u52 52) u80 80) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),Z5246,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,Z6026,Z1853,Z1853⟩,⟨(R Z2849 u56 56),Z6814,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3863,(R (R Z7564 u52 52) u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3931 u38 38) u102 102),(R Z7646 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),Z5272,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1984 7),(R Z6082 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z271 u38 38),Z4367,(R (R (R Z7835 u52 52) u104 104) u116 116),(R Z271 u38 38)⟩,⟨(R u7 Z1143 7),Z5502,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2207 43),(R (R Z6286 u52 52) u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6979,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4587,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5687,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u43 Z2406 43),(R (R Z6486 u52 52) u116 116),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3503,Z7179,Z3503,Z3503⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5005 u38 38) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1734 u38 38),Z5838,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2629,Z6708,Z2629,Z2629⟩,⟨Z3718,(R Z7400 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R Z7733 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R Z5309 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2048,Z6136,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6883 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4455 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1187 20),(R (R Z5603 u38 38) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2279,(R Z6328 u80 80),Z2279,Z2279⟩,⟨Z3324,(R (R Z7025 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z525 76),Z4667,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u29 Z1566 29),(R (R Z5716 u38 38) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2452 u107 107),(R Z6544 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3569,(R (R Z7236 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u43 Z1767 43),Z5964,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2664 u116 116),(R Z6743 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3775,(R (R Z7456 u80 80) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4211 u38 38) u102 102),(R (R Z7762 u28 28) u104 104),(R u65 Z71 65)⟩,⟨Z1082,Z5453,Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4511,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3380,(R Z7063 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z596 76),(R Z4718 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1606,(R (R (R Z5743 u38 38) u102 102) u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6592,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3615,Z7287,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R (R Z6788 u80 80) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R (R Z7520 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4325 u38 38) u102 102),Z7799,(R u76 Z182 76)⟩,⟨Z1115,Z5481,Z1115,Z1115⟩,⟨Z2177,Z6232,Z2177,Z2177⟩,⟨(R u62 Z3191 62),(R Z6938 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4545 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5657 u38 38) u102 102),Z1379,Z1379⟩,⟨(R u62 Z2351 62),(R Z6432 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z7096,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R Z4962 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),Z5777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2570,Z6664,Z2570,Z2570⟩,⟨Z3663,(R Z7333 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z868 20),Z5251,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6036,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2858 120),Z6832,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3873,Z7584,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z5258 u38 38) u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1885,Z6046,Z1885,Z1885⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6841 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4338,(R (R Z7815 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,Z5488,Z1124,Z1124⟩,⟨Z2187,Z6244,Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R (R Z6957 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4551 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5665,Z1389,Z1389⟩,⟨(R u62 Z2367 62),Z6448,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,(R Z7133 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨(R u65 Z1689 65),Z5788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),(R Z6678 u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3689,(R Z7353 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R (R Z7683 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z932,(R Z5288 u117 117),Z932,Z932⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4430,(R (R (R Z7846 u52 52) u104 104) u116 116),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),Z5588,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z6298 u80 80),Z2242,Z2242⟩,⟨Z3257,(R (R Z6996 u28 28) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z477 76),(R Z4636 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1542 126),(R Z5694 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6508,Z2429,Z2429⟩,⟨Z3521,(R Z7198 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R Z5011 u38 38) u102 102),Z705,Z705⟩,⟨Z1752,(R Z5848 u117 117),Z1752,Z1752⟩,⟨(R Z2638 u52 52),Z6717,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3737,(R Z7414 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z1027,Z5435,Z1027,Z1027⟩,⟨(R Z2055 u56 56),(R Z6150 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4470 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),Z5610,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2284 76),(R Z6338 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R (R Z7034 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z576 76),(R Z4679 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1586,(R (R Z5730 u38 38) u102 102),Z1586,Z1586⟩,⟨Z2459,(R Z6554 u28 28),Z2459,Z2459⟩,⟨Z3577,(R Z7253 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z751 71),Z5046,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5974,Z1788,Z1788⟩,⟨Z2731,Z6757,Z2731,Z2731⟩,⟨Z3786,(R (R (R Z7472 u52 52) u80 80) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,Z7778,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5459 u38 38) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2147,Z6200,Z2147,Z2147⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6925,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4523 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5639 u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2321 u61 61),Z6390,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,(R Z7070 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u29 Z615 29),Z4929,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1633,(R (R Z5752 u38 38) u102 102),Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7295 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5236 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z6012 u104 104),Z1831,Z1831⟩,⟨Z2836,Z6799,Z2836,Z2836⟩,⟨Z3841,(R (R Z7537 u52 52) u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z7615,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5263 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R Z6062 u28 28),Z1897,Z1897⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6849,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4343,(R Z7823 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,Z5493,Z1128,Z1128⟩,⟨(R u43 Z2194 43),(R Z6256 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3208 126),Z6968,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5670,Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7155,Z3469,Z3469⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4991 u38 38) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1698 65),Z5822,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),(R Z6688 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3696,Z7364,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z961,Z5296,Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z6112 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),(R Z6874 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4442,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5594 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2247 43),(R (R Z6310 u28 28) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3261 u128 128),Z7003,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4647,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u29 Z1554 29),Z5707,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2437,Z6524,Z2437,Z2437⟩,⟨Z3531,Z7204,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u102 102),(R Z5859 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2656,(R (R Z6729 u52 52) u116 116),Z2656,Z2656⟩,⟨Z3756,(R (R (R Z7421 u52 52) u80 80) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R (R Z7749 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R Z5439 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z6164 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6901,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4488,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5615,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2288 76),Z6352,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3355,Z7054,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z586 76),Z4690,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1598,(R (R (R Z5734 u38 38) u102 102) u117 117),Z1598,Z1598⟩,⟨(R Z2475 u64 64),(R (R (R Z6564 u28 28) u52 52) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3593,Z7261,Z3593,Z3593⟩⟩,⟨⟨Z778,(R Z5053 u117 117),Z778,Z778⟩,⟨Z1814,Z5982,Z1814,Z1814⟩,⟨(R Z2741 u61 61),(R Z6764 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3801,(R (R (R Z7486 u52 52) u80 80) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,(R Z7787 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5465,Z1105,Z1105⟩,⟨(R Z2161 u58 58),(R Z6214 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6929,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4528 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,Z5646,Z1370,Z1370⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3415,(R Z7075 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z629,Z4954,Z629,Z629⟩,⟨(R Z1654 u128 128),Z5766,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2542 121),(R Z6636 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7300 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),Z5242,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),Z6020,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2842,Z6809,Z2842,Z2842⟩,⟨Z3860,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R (R Z7628 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z5269,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),Z6074,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6856,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨Z268,(R Z4355 u117 117),(R (R Z7830 u52 52) u116 116),Z268⟩,⟨(R u7 Z1137 7),Z5498,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2200 43),(R Z6276 u104 104),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3230,Z6975,Z3230,Z3230⟩⟩,⟨⟨(R u26 Z450 26),Z4582,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u76 Z1439 76),(R Z5683 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,Z6478,Z2401,Z2401⟩,⟨Z3475,(R (R Z7168 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z687,Z5000,Z687,Z687⟩,⟨(R u65 Z1704 65),(R Z5833 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),(R (R Z6696 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3713,Z7392,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,Z7727,(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5303 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z6124,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4447,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5600 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R Z6318 u80 80),Z2254,Z2254⟩,⟨Z3320,Z7021,Z3320,Z3320⟩⟩,⟨⟨(R Z514 u12 12),Z4656,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1560,(R (R Z5712 u38 38) u102 102),Z1560,Z1560⟩,⟨(R Z2449 u107 107),(R Z6536 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,Z7223,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),Z5031,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u102 102),Z5958,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2661 u116 116),Z6735,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3762,(R (R Z7450 u28 28) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R Z7755 u28 28),(R u65 Z68 65)⟩,⟨Z1076,Z5449,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6916,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4506,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5628 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,(R Z6364 u28 28),Z2300,Z2300⟩,⟨Z3375,Z7059,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4714 u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1603 u93 93),(R (R (R Z5739 u38 38) u102 102) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2481,(R Z6584 u104 104),Z2481,Z2481⟩,⟨Z3609,(R (R Z7276 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5211 u38 38) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,(R Z5990 u28 28),Z1818,Z1818⟩,⟨Z2772,(R Z6780 u80 80),Z2772,Z2772⟩,⟨Z3823,(R (R Z7510 u52 52) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4319,(R (R Z7792 u52 52) u116 116),(R u20 Z160 20)⟩,⟨Z1112,(R Z5469 u117 117),Z1112,Z1112⟩,⟨Z2171,Z6224,Z2171,Z2171⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6934 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R (R Z4538 u38 38) u102 102) u117 117),Z387,Z387⟩,⟨Z1375,(R (R Z5653 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3427,(R (R (R Z7080 u52 52) u80 80) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z647,Z4959,Z647,Z647⟩,⟨(R (R Z1658 u80 80) u128 128),Z5772,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2560,Z6652,Z2560,Z2560⟩,⟨Z3653,Z7320,Z3653,Z3653⟩⟩,⟨⟨Z859,(R (R Z5247 u38 38) u102 102),Z859,Z859⟩,⟨Z1859,Z6030,Z1859,Z1859⟩,⟨(R Z2850 u56 56),Z6815,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3864,(R (R Z7566 u52 52) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),Z5275,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1986 7),(R Z6084 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z284,Z4422,Z7837,Z284⟩,⟨(R u7 Z1145 7),(R Z5504 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2208 43),(R (R Z6288 u52 52) u116 116),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6980 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4623,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5688,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u43 Z2407 43),(R (R Z6488 u52 52) u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3505,(R (R Z7186 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5006 u38 38) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1735 u38 38),Z5841,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,(R (R Z6712 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3719,(R (R Z7401 u28 28) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R Z7734 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z982 20),Z5312,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6138,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2280,(R (R Z6330 u80 80) u104 104),Z2280,Z2280⟩,⟨Z3326,Z7026,Z3326,Z3326⟩⟩,⟨⟨Z531,Z4670,Z531,Z531⟩,⟨(R u29 Z1568 29),(R (R Z5725 u38 38) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2453 u107 107),(R Z6546 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3570,(R (R Z7246 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1770 43),Z5966,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2665,(R (R Z6746 u52 52) u116 116),Z2665,Z2665⟩,⟨Z3776,(R Z7457 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4212 u38 38) u102 102),(R Z7763 u28 28),Z87⟩,⟨Z1088,(R (R Z5454 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6921,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4514 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5633,Z1358,Z1358⟩,⟨(R Z2316 u61 61),Z6378,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3382,Z7064,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4719 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1614,(R (R Z5745 u38 38) u102 102),Z1614,Z1614⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z6594 u52 52) u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3616,(R (R Z7288 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),Z5217,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6790 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3833,(R Z7524 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4326 u38 38) u102 102),(R (R Z7801 u52 52) u116 116),(R u76 Z185 76)⟩,⟨Z1116,Z5483,Z1116,Z1116⟩,⟨Z2180,(R Z6234 u80 80),Z2180,Z2180⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6939 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4546 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,(R (R Z5658 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u62 Z2354 62),Z6434,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z7098,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4964,Z652,Z652⟩,⟨(R u1 Z1672 1),Z5778,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,(R (R Z6666 u52 52) u116 116),Z2579,Z2579⟩,⟨Z3665,Z7337,Z3665,Z3665⟩⟩,⟨⟨(R u26 Z869 26),Z5252,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1868 u116 116),Z6038,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2859 120),(R Z6834 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3874,(R (R Z7586 u52 52) u116 116),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,Z7602,(R u1 Z7 1)⟩,⟨(R u26 Z882 26),(R (R Z5260 u38 38) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1888,Z6050,Z1888,Z1888⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z6843 u28 28) u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4339,(R Z7818 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5489,Z1125,Z1125⟩,⟨Z2188,Z6248,Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z6959,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4552 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5666,Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6452,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z665,Z4986,Z665,Z665⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6680 u104 104),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3690,(R Z7356 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4062,(R (R Z7685 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z935,Z5290,Z935,Z935⟩,⟨(R u7 Z1995 7),Z6102,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6868,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4431,(R (R Z7849 u52 52) u116 116),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),Z5591,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2243 43),(R Z6300 u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3258 u128 128),(R Z6997 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4642,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1546 126),Z5696,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2430,Z6512,Z2430,Z2430⟩,⟨Z3522,(R Z7199 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,(R Z5849 u117 117),Z1753,Z1753⟩,⟨Z2639,Z6719,Z2639,Z2639⟩,⟨Z3739,(R Z7416 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u117 117),(R Z7741 u28 28),(R u1 Z45 1)⟩,⟨(R u29 Z1032 29),Z5436,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6154,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),Z6894,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4474,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),Z5611,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2285,(R Z6340 u80 80),Z2285,Z2285⟩,⟨Z3351,Z7035,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z580 76),Z4686,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1588,(R (R Z5731 u38 38) u102 102),Z1588,Z1588⟩,⟨Z2461,(R Z6558 u28 28),Z2461,Z2461⟩,⟨Z3579,(R Z7254 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z754 u80 80),Z5049,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1794,Z5976,Z1794,Z1794⟩,⟨Z2735,(R Z6759 u104 104),Z2735,Z2735⟩,⟨Z3787,(R (R (R Z7477 u52 52) u80 80) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4229,Z7779,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5460 u38 38) u102 102) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6926,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4524 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5642,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2322,Z6392,Z2322,Z2322⟩,⟨Z3390,(R (R Z7072 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u29 Z618 29),Z4931,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1634,Z5761,Z1634,Z1634⟩,⟨(R u57 Z2521 57),(R (R Z6622 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3635,(R (R Z7297 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z6014,Z1833,Z1833⟩,⟨Z2837,(R Z6801 u104 104),Z2837,Z2837⟩,⟨Z3854,(R (R Z7544 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R (R Z7616 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5264 u38 38) u102 102) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6064 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6851 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R (R (R Z7825 u52 52) u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨(R u43 Z2195 43),Z6260,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u126 Z3209 126),(R (R Z6969 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4566,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1426 76),Z5671,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R (R Z7156 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z678 u30 30),Z4995,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1700 65),(R Z5824 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6690,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3707,Z7366,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4078 u38 38) u102 102),Z7715,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5297,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6875 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4443,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5596,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2248 43),(R (R Z6312 u28 28) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨Z493,Z4648,Z493,Z493⟩,⟨(R u29 Z1555 29),(R (R Z5709 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2441,(R (R Z6528 u52 52) u116 116),Z2441,Z2441⟩,⟨Z3534,Z7216,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),Z5020,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),(R Z5871 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2657,Z6732,Z2657,Z2657⟩,⟨Z3758,(R (R Z7444 u28 28) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5441,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6172,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5616,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u107 107),Z6356,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z587 76),Z4691,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1600 u93 93),(R (R Z5736 u38 38) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2477 u64 64),Z6572,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩,⟨⟨(R Z779 u12 12),Z5056,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),Z5984,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2743 u61 61),Z6767,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3803,Z7494,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4250,(R Z7788 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,Z5466,Z1106,Z1106⟩,⟨(R Z2162 u58 58),(R Z6216 u104 104),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6931,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4531 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5648 u117 117),Z1372,Z1372⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3422,(R (R Z7077 u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z632,(R (R Z4955 u38 38) u102 102),Z632,Z632⟩,⟨(R (R Z1655 u80 80) u128 128),Z5767,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z6644,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R (R Z7302 u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),(R Z5243 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,(R (R Z6022 u52 52) u116 116),Z1846,Z1846⟩,⟨Z2843,Z6811,Z2843,Z2843⟩,⟨Z3861,Z7561,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3915,(R (R Z7630 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5270,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z6858 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4362,(R (R Z7832 u52 52) u116 116),(R Z269 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5499 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2202 43),Z6278,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3231,Z6976,Z3231,Z3231⟩⟩,⟨⟨(R u26 Z457 26),Z4584,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5685,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u43 Z2402 43),Z6480,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3498,(R (R Z7170 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R Z5002 u38 38) u102 102),Z696,Z696⟩,⟨Z1712,(R Z5834 u117 117),Z1712,Z1712⟩,⟨Z2613,(R (R Z6702 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3715,(R (R Z7393 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R (R Z7728 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z971 20),Z5305,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2023 71),Z6128,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6881 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5601 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R Z6322 u80 80),Z2256,Z2256⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z520 76),(R Z4659 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1562,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1562,Z1562⟩,⟨(R Z2450 u107 107),(R Z6538 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R Z5032 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u102 102),Z5960,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2662 u116 116),Z6737,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1077,(R Z5450 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6180,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6918,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4508,Z334,Z334⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5630,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2306,Z6368,Z2306,Z2306⟩,⟨Z3376,Z7060,Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4715 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1604,(R (R Z5741 u38 38) u102 102),Z1604,Z1604⟩,⟨(R (R Z2503 u80 80) u128 128),Z6586,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3613,(R (R Z7281 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z784 u12 12),Z5212,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1819,(R Z5992 u28 28),Z1819,Z1819⟩,⟨(R u62 Z2777 62),(R Z6782 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3824,Z7515,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4322,(R (R Z7794 u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z1113,Z5471,Z1113,Z1113⟩,⟨Z2173,(R (R Z6226 u52 52) u116 116),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6936 u28 28) u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R (R Z5655 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3430,Z7082,Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),Z4960,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,Z5773,Z1659,Z1659⟩,⟨Z2566,(R Z6656 u104 104),Z2566,Z2566⟩,⟨Z3658,Z7329,Z3658,Z3658⟩⟩,⟨⟨Z864,Z5248,Z864,Z864⟩,⟨(R (R Z1865 u104 104) u116 116),Z6032,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 Z2856 120),(R (R Z6816 u52 52) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3866,(R (R Z7576 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z924 20),Z5276,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1987 7),Z6086,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z6864 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,(R (R Z4426 u38 38) u102 102),(R (R Z7838 u52 52) u116 116),Z287⟩,⟨(R u7 Z1146 7),(R Z5505 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2210 43),Z6292,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6990 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4624,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5689 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2409,Z6492,Z2409,Z2409⟩,⟨Z3509,(R Z7189 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5007 u38 38) u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1740,Z5842,Z1740,Z1740⟩,⟨(R Z2634 u52 52),Z6713,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,(R Z7407 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4095,(R Z7735 u28 28),(R u1 Z41 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5431,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z2052 u38 38),Z6142,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4464,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1199 20),(R (R Z5606 u38 38) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u76 Z2281 76),(R (R Z6332 u80 80) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3328,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),Z4671,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u29 Z1569 29),(R (R Z5726 u38 38) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2454,(R Z6548 u28 28),Z2454,Z2454⟩,⟨Z3572,(R Z7248 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u43 Z1773 43),Z5968,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2720,Z6750,Z2720,Z2720⟩,⟨Z3778,(R Z7458 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4214,(R (R (R Z7764 u28 28) u52 52) u116 116),Z88⟩,⟨Z1089,(R (R Z5456 u38 38) u102 102),Z1089,Z1089⟩,⟨(R Z2131 u107 107),Z6192,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3069 u107 107),(R Z6922 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4515 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1360,(R Z5634 u117 117),Z1360,Z1360⟩,⟨(R Z2318 u61 61),Z6380,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3384,(R (R Z7066 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4730,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5746 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z6596 u52 52) u116 116),Z2507,Z2507⟩,⟨Z3618,(R (R Z7290 u52 52) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z6004,Z1825,Z1825⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R (R Z6791 u52 52) u80 80) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3835,(R (R Z7526 u28 28) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4327 u38 38) u102 102),(R Z7808 u104 104),(R Z190 u84 84)⟩,⟨Z1118,(R Z5484 u117 117),Z1118,Z1118⟩,⟨Z2183,(R Z6236 u80 80),Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R (R Z6941 u80 80) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4547 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1384,Z1384⟩,⟨(R u62 Z2358 62),Z6438,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z7100,Z3446,Z3446⟩⟩,⟨⟨Z653,Z4965,Z653,Z653⟩,⟨(R u1 Z1675 1),Z5782,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z6668 u52 52) u116 116),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3666,(R Z7338 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5253,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6040,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 Z2860 120),Z6835,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3875,(R Z7590 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R (R Z7603 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z897,(R (R Z5261 u38 38) u102 102),Z897,Z897⟩,⟨(R Z1893 u38 38),Z6052,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6845 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4341,Z7820,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5490 u117 117),Z1126,Z1126⟩,⟨(R u43 Z2191 43),Z6252,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 Z3206 126),Z6962,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4558,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5667,Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6454 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩,⟨⟨(R Z675 u30 30),Z4989,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5819 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2596,Z2596⟩,⟨Z3691,(R Z7358 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4063,(R (R Z7692 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z943,Z5291,Z943,Z943⟩,⟨(R u7 Z1996 7),Z6104,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),(R Z6869 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4438,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),Z5592,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2244 43),(R Z6304 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3259 u128 128),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4644,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5698 u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2431,(R Z6516 u104 104),Z2431,Z2431⟩,⟨Z3524,(R (R (R Z7200 u52 52) u80 80) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z5852,Z1754,Z1754⟩,⟨Z2651,Z6720,Z2651,Z2651⟩,⟨Z3741,(R Z7419 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u117 117),(R (R Z7743 u28 28) u104 104),(R u65 Z62 65)⟩,⟨(R u29 Z1038 29),Z5437,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2083,Z6160,Z2083,Z2083⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6897,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4482,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),Z5612,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2286 76),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z581 76),Z4687,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1589,(R (R Z5732 u38 38) u102 102),Z1589,Z1589⟩,⟨Z2463,(R Z6560 u28 28),Z2463,Z2463⟩,⟨Z3589,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z768,Z5050,Z768,Z768⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨Z2738,Z6761,Z2738,Z2738⟩,⟨Z3789,(R (R (R (R Z7481 u52 52) u80 80) u104 104) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R (R Z7780 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5462 u38 38) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2157 u58 58),Z6208,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6927 u104 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4526 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R Z5643 u117 117),Z1368,Z1368⟩,⟨Z2334,(R (R Z6394 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3412,(R Z7073 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨Z1637,Z5762,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6632,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7298 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,⟨Z2839,Z6802,Z2839,Z2839⟩,⟨Z3858,Z7549,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R (R (R Z7625 u52 52) u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z5266 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6068,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2940 57),Z6853,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4353 u117 117),Z7827,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5495 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2196 43),Z6268,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6972 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z436,Z4567,Z436,Z436⟩,⟨Z1427,Z5680,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6472,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,(R (R Z7161 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z683,Z4996,Z683,Z683⟩,⟨(R u65 Z1701 65),Z5826,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),Z6692,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3708,Z7367,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4079 u38 38) u102 102),(R (R Z7716 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5301,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z6118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4445,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5597,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2250 43),(R Z6314 u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3318,Z7019,Z3318,Z3318⟩⟩,⟨⟨(R u43 Z509 43),Z4651,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u29 Z1557 29),(R (R Z5710 u38 38) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2443,Z6532,Z2443,Z2443⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),Z5029,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u102 102),Z5954,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,(R Z6733 u80 80),Z2658,Z2658⟩,⟨Z3759,(R (R Z7447 u28 28) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5443 u38 38) u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6174 u80 80),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6911,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6360,Z2295,Z2295⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z588 76),Z4702,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1601 u93 93),(R (R Z5737 u38 38) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2479 u64 64),Z6576,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3595,(R (R Z7263 u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z780 u12 12),Z5209,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1816 u107 107),Z5986,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2744 u61 61),(R (R Z6777 u52 52) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3806,Z7497,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4251,(R (R (R Z7789 u52 52) u104 104) u116 116),Z141⟩,⟨Z1108,Z5467,Z1108,Z1108⟩,⟨Z2164,Z6218,Z2164,Z2164⟩,⟨(R Z3120 u128 128),(R Z6932 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4534 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5649 u117 117),Z1373,Z1373⟩,⟨Z2344,(R Z6410 u28 28),Z2344,Z2344⟩,⟨Z3424,(R Z7078 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z638,Z4956,Z638,Z638⟩,⟨(R (R Z1656 u80 80) u128 128),Z5768,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z6646 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7303 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,(R (R Z6024 u52 52) u116 116),Z1848,Z1848⟩,⟨(R Z2848 u56 56),(R Z6813 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3862,(R (R Z7562 u52 52) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R (R Z7641 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z917,Z5271,Z917,Z917⟩,⟨(R u7 Z1981 7),Z6080,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6859,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4366,(R Z7834 u104 104),(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),Z5501,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2204 43),Z6284,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6978,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4586,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u29 Z1461 29),Z5686,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2404,Z6484,Z2404,Z2404⟩,⟨Z3501,(R Z7173 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5004 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1726,Z5837,Z1726,Z1726⟩,⟨Z2625,(R (R Z6704 u52 52) u116 116),Z2625,Z2625⟩,⟨Z3716,(R Z7398 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R (R Z7732 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z5308 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2035,(R Z6130 u28 28),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6882,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4453 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R (R Z5602 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2259,(R Z6324 u80 80),Z2259,Z2259⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),Z4666,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1563,(R (R Z5715 u38 38) u102 102),Z1563,Z1563⟩,⟨Z2451,(R Z6542 u28 28),Z2451,Z2451⟩,⟨Z3568,(R (R Z7225 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z6741,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3764,(R Z7455 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4210 u38 38) u102 102),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u65 Z70 65)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6182,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z6919,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4510,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5631,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6370,Z2308,Z2308⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4716 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1605 u93 93),(R (R Z5742 u38 38) u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6588,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3614,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z811,Z5214,Z811,Z811⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨(R u62 Z2781 62),(R Z6786 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,Z7518,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4324,(R Z7798 u104 104),(R u76 Z178 76)⟩,⟨Z1114,Z5472,Z1114,Z1114⟩,⟨Z2175,(R (R Z6228 u52 52) u116 116),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R (R Z5656 u38 38) u102 102),Z1378,Z1378⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3441,Z7084,Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),Z4961,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5775 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2567,Z6660,Z2567,Z2567⟩,⟨Z3661,Z7332,Z3661,Z3661⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5250,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1866 u104 104),Z6034,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2857 120),Z6818,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3868,Z7581,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,Z7654,(R u65 Z26 65)⟩,⟨(R u20 Z926 20),Z5285,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1990 7),Z6090,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),Z6865,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z290,(R (R Z4427 u38 38) u102 102),(R (R Z7840 u52 52) u116 116),Z290⟩,⟨(R u7 Z1148 7),Z5508,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2212 43),(R Z6294 u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3237 u61 61),(R Z6992 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u76 Z470 76),Z4626,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5691,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u43 Z2413 43),(R Z6496 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3512,(R Z7193 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z703,(R (R (R Z5008 u38 38) u102 102) u117 117),Z703,Z703⟩,⟨Z1741,Z5845,Z1741,Z1741⟩,⟨(R Z2635 u52 52),Z6715,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,(R (R (R Z7409 u52 52) u80 80) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R (R Z7736 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5432 u38 38) u102 102),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6144,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4466,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R (R Z5607 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2282,(R Z6334 u80 80),Z2282,Z2282⟩,⟨Z3333,Z7031,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z574 76),Z4674,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1578,(R (R Z5727 u38 38) u102 102),Z1578,Z1578⟩,⟨Z2455,(R (R Z6550 u28 28) u104 104),Z2455,Z2455⟩,⟨Z3574,(R Z7250 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 Z1779 43),(R Z5970 u80 80),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2726,Z6751,Z2726,Z2726⟩,⟨Z3780,(R Z7470 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R (R Z5457 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2136,(R Z6194 u28 28),Z2136,Z2136⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4516 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1362 u25 25) u28 28),Z5636,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R Z2319 u61 61),(R Z6382 u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3385,(R Z7068 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z599,Z4732,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7293 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),Z5220,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z6008,Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6794,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,(R Z7528 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4328 u38 38) u102 102),(R (R (R Z7810 u52 52) u104 104) u116 116),Z194⟩,⟨Z1121,Z5486,Z1121,Z1121⟩,⟨Z2185,Z6238,Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z6942 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4548 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R (R Z5661 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u62 Z2360 62),Z6440,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,Z7104,Z3449,Z3449⟩⟩,⟨⟨Z654,(R (R Z4980 u38 38) u102 102),Z654,Z654⟩,⟨(R u1 Z1677 1),(R Z5784 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6672,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3668,Z7340,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z877 20),(R Z5254 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6042 u80 80),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2877 u117 117),(R (R Z6837 u52 52) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3876,(R (R Z7592 u28 28) u104 104),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33696 ok33696)
